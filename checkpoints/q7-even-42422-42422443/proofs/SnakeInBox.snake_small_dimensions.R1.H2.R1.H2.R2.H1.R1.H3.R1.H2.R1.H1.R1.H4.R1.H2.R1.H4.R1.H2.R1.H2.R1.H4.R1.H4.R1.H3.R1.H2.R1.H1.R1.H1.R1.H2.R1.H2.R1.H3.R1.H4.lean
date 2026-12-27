import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit033355
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit033355
namespace Q7.Orbit033355
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit033355
namespace Cert033355
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert033355
namespace Q7.Orbit033355
open Cert033355
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s38962 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1958111) (lf 990902975072010314) (lf 90117)) (node (lf 4362346521) (lf 1117010368419266646) (lf 7674737340853250474026) (lf 4362346521)) (node (lf 663623) (lf 8265123215508996046876) (lf 663623) (lf 663623)) (node (lf 123709890896033) (lf 828737104602660872) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 5033517067) (lf 3326251) (lf 7231871349203642138632) (lf 5033517067)) (node (lf 15772016811) (lf 1134986279256490000) (lf 8707709980683172020280) (lf 15772016811)) (node (lf 114912858300559) (lf 9298275998224501112872) (lf 114912858300559) (lf 114912858300559)) (node (lf 16712016041) (lf 860280997248581652) (lf 16712016041) (lf 16712016041))) (node (node (lf 936836693155233928) (lf 3359067) (lf 8560280116893024223240) (lf 936836693155233928)) (node (lf 31339772796967) (lf 927837185984806936) (lf 8560226106682844512324) (lf 31339772796967)) (node (lf 6241820693) (lf 1117005965339246644) (lf 6241820693) (lf 6241820693)) (node (lf 16443662547) (lf 936842187357421610) (lf 16443662547) (lf 16443662547))) (node (node (lf 14698111115) (lf 13086752792) (lf 882786895388868628) (lf 14698111115)) (node (lf 35738222026781) (lf 1135043453861691416) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510733439131) (lf 1117005965339246668) (lf 121510733439131) (lf 121510733439131)) (node (lf 1121531563521933496) (lf 1044957721445335096) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1089541) (lf 2105569) (lf 990907373118521426) (lf 1089541)) (node (lf 30239724216359) (lf 927820693310210064) (lf 1062952873400696880) (lf 30239724216359)) (node (lf 1663051) (lf 9297942731852075089960) (lf 1663051) (lf 1663051)) (node (lf 1990887) (lf 1004423672310235144) (lf 1990887) (lf 1990887))) (node (node (lf 9887797105876965343236) (lf 3408183) (lf 909801896485978120) (lf 9887797105876965343236)) (node (lf 129754989936780) (lf 1008885487811264528) (lf 9002920936257845018680) (lf 129754989936780)) (node (lf 44535523155985) (lf 8043618181331607306286) (lf 44535523155985) (lf 44535523155985)) (node (lf 1941613) (lf 909808494965243924) (lf 1941613) (lf 1941613))) (node (node (lf 14161436819) (lf 3539297) (lf 1062926485121531916) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 138546787024920) (lf 8117504252211544850506) (lf 9076653868811560468630)) (node (lf 134705007206549) (lf 954863182198439990) (lf 134705007206549) (lf 134705007206549)) (node (lf 112434676557187077582389300) (lf 107764957872176) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 103914386186381) (lf 107213658521640) (lf 9002839851673342902292) (lf 103914386186381)) (node (lf 532543) (lf 7895990175650529263644) (lf 532543) (lf 532543)) (node (lf 53332555816989) (lf 1135043453861691468) (lf 53332555816989) (lf 53332555816989)) (node (lf 9298289549712696230074) (lf 1044940129527726140) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1613957) (lf 3260685) (lf 1099005865245966440) (lf 1613957)) (node (lf 1035923583082487942) (lf 6420223621556246741008) (lf 1044949469739221040) (lf 1035923583082487942)) (node (lf 44535388921925) (lf 9150422822457658785832) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908965) (lf 105012756086796) (lf 1908965) (lf 1908965))) (node (node (lf 9731956875) (lf 3522881) (lf 8117396129536604045320) (lf 9731956875)) (node (lf 11215908654132681310224) (lf 9150548910053085855760) (lf 8117450201319434911804) (lf 11215908654132681310224)) (node (lf 63228026216531) (lf 8043735274921919152174) (lf 63228026216531) (lf 63228026216531)) (node (lf 7449960527) (lf 105014500917286) (lf 7449960527) (lf 7449960527))) (node (node (lf 116558702747794) (lf 3277173) (lf 8117414146134136815628) (lf 116558702747794)) (node (lf 66524279119913) (lf 117653516058648) (lf 66524279119913) (lf 66524279119913)) (node (lf 999917328870719638) (lf 1116994970222952506) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023543) (lf 129755190755376) (lf 2023543) (lf 2023543))) (node (node (lf 8117414155484147122316) (lf 107214866481210) (lf 8117513229723985657876) (lf 8117414155484147122316)) (node (lf 680003) (lf 837755296893321244) (lf 680003) (lf 680003)) (node (lf 105181121531399715726983244) (lf 9150548947436481200212) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 139104664527069) (lf 945863686705791044) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 22541666230281) (lf 3473693) (lf 6124985639985762959368) (lf 22541666230281)) (node (lf 11342766217) (lf 783705504295010320) (lf 7453367409167124955186) (lf 11342766217)) (node (lf 59929625468997) (lf 9150512894450206359592) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638257831) (lf 1004417075508805644) (lf 15638257831) (lf 15638257831))) (node (node (lf 82209907356971112272592904) (lf 3342667) (lf 8560172030501967134728) (lf 82209907356971112272592904)) (node (lf 1089973376620322962) (lf 92362466721816) (lf 8560280145480326545468) (lf 1089973376620322962)) (node (lf 8929188018558074372242) (lf 102259682132020) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 15906709713) (lf 1098983323579875366) (lf 15906709713) (lf 15906709713))) (node (node (lf 3825410069) (lf 3408255) (lf 8117477196528920117260) (lf 3825410069)) (node (lf 94905178124558541550665770) (lf 1117005965339246616) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510256153) (lf 963886874261880896) (lf 6510256153) (lf 6510256153)) (node (lf 2039929) (lf 1004423675128807474) (lf 2039929) (lf 2039929))) (node (node (lf 1269911) (lf 119859854393420) (lf 8117414160427787976742) (lf 1269911)) (node (lf 5302181895) (lf 981870486714155036) (lf 5302181895) (lf 5302181895)) (node (lf 9298167940976811344028) (lf 105015977697340) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1007711) (lf 936857580520210502) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105473) (lf 1044957722653294666) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 1117012567442522202) (lf 846777889042399280) (lf 6510092321)) (node (lf 581641) (lf 9298275991627431346204) (lf 581641) (lf 581641)) (node (lf 9445746397716005126304) (lf 1004406080123928584) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 13624254603) (lf 3178801) (lf 8117315064743311228936) (lf 13624254603)) (node (lf 102816082649227) (lf 837748699823554576) (lf 7674728341350577111096) (lf 102816082649227)) (node (lf 131405532717255) (lf 95662612316206) (lf 131405532717255) (lf 131405532717255)) (node (lf 7315742763) (lf 122605479002132) (lf 7315742763) (lf 7315742763))) (node (node (lf 1812111379) (lf 3539291) (lf 9003074032256896827400) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 1008901980485435416) (lf 8560235113882099269700) (lf 93696104730989123407855638)) (node (lf 64327672045637) (lf 1008923970718318644) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315731) (lf 1044940128319766570) (lf 16846315731) (lf 16846315731))) (node (node (lf 33537050976269) (lf 117660831105048) (lf 6789203541226405904404) (lf 33537050976269)) (node (lf 68723570860061) (lf 756690504405811228) (lf 68723570860061) (lf 68723570860061)) (node (lf 138003407855819) (lf 1008922871206674508) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615707) (lf 1098979471933562936) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1062964968028889170) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 1008885487810838544) (lf 936856480001851440) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 1008898681950601256) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1990851) (lf 1062954524547579912) (lf 1990851) (lf 1990851))) (node (node (lf 86321394720907) (lf 3391803) (lf 1062924286098276360) (lf 86321394720907)) (node (lf 91277957943850287122137102) (lf 7896134284241535614992) (lf 9002947957855609290808) (lf 91277957943850287122137102)) (node (lf 6510223437) (lf 1008901980485582894) (lf 6510223437) (lf 6510223437)) (node (lf 1639370194860933196) (lf 1004418175557320724) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 29139004497941) (lf 3260771) (lf 7305739392490930634764) (lf 29139004497941)) (node (lf 31339772813337) (lf 963870381587218456) (lf 8560280153176907939914) (lf 31339772813337)) (node (lf 1098999269653364884) (lf 9150512902146787754038) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641320661) (lf 111057050353712) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 121506840682645) (lf 13086752820) (lf 8560136008302017871892) (lf 121506840682645)) (node (lf 1564859) (lf 819740897712701468) (lf 1564859) (lf 1564859)) (node (lf 51133398229021) (lf 9150539936938691559502) (lf 51133398229021) (lf 51133398229021)) (node (lf 68727329235005) (lf 1062972120223285308) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4765048839) (lf 3408145) (lf 1099008059235991647) (lf 4765048839)) (node (lf 31339370061863) (lf 756683906530738192) (lf 1062970465587003440) (lf 31339370061863)) (node (lf 51132458688581) (lf 981877083783823400) (lf 51132458688581) (lf 51132458688581)) (node (lf 16443547845) (lf 1004403881369075724) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745222795) (lf 3260741) (lf 7231970428395444469768) (lf 11745222795)) (node (lf 1466419) (lf 9298167898639304491024) (lf 7453376421863937851452) (lf 1466419)) (node (lf 102158438002440724053245970) (lf 8265105211006091182126) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1958119) (lf 1004403883113906214) (lf 1958119) (lf 1958119))) (node (node (lf 1237015) (lf 3424633) (lf 7453367388276404027404) (lf 1237015)) (node (lf 66524816023577) (lf 138546787123224) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510272597) (lf 9150593969139103825978) (lf 6510272597) (lf 6510272597)) (node (lf 7986667575) (lf 134155384815664) (lf 7986667575) (lf 7986667575))) (node (node (lf 778273) (lf 1116999922454822970) (lf 8560054953404329705510) (lf 778273)) (node (lf 1728707) (lf 9150422815860589019164) (lf 1728707) (lf 1728707)) (node (lf 123709890978005) (lf 9150593983432754987092) (lf 123709890978005) (lf 123709890978005)) (node (lf 9445872513900345131228) (lf 1004423676336767044) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 79790579942186610048679940) (lf 3440927) (lf 7231790284410349322248) (lf 79790579942186610048679940)) (node (lf 128104447402121) (lf 8043564121643404345360) (lf 8560172053591711318066) (lf 128104447402121)) (node (lf 100344827939109294114947140) (lf 8265096200508301541416) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577781927) (lf 1004423672578670604) (lf 16577781927) (lf 16577781927))) (node (node (lf 82209907429036952849055752) (lf 3490125) (lf 8560181037701221892104) (lf 82209907429036952849055752)) (node (lf 33538661834773) (lf 92364077334552) (lf 7453376426261984362564) (lf 33538661834773)) (node (lf 6241820755) (lf 1135009369000722484) (lf 6241820755) (lf 6241820755)) (node (lf 140753462198504) (lf 122606955397162) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 3959660571) (lf 13086752803) (lf 8117504218126684389388) (lf 3959660571)) (node (lf 103916399648923) (lf 1008922871206674456) (lf 103916399648923) (lf 103916399648923)) (node (lf 991329) (lf 1008923970718318656) (lf 991329) (lf 991329)) (node (lf 8121032761) (lf 1098983324385181746) (lf 8121032761) (lf 8121032761))) (node (node (lf 1237135) (lf 136352529055820) (lf 8707745999584586399782) (lf 1237135)) (node (lf 118211393151111) (lf 7822347314543632957468) (lf 118211393151111) (lf 118211393151111)) (node (lf 1826911) (lf 630578720997998600) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 1004423676470984774) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1597573) (lf 8658034785) (lf 1098989367538212938) (lf 1597573)) (node (lf 123156108116112) (lf 702640708586242064) (lf 936849882931986480) (lf 123156108116112)) (node (lf 5436383241) (lf 783718698434543656) (lf 5436383241) (lf 5436383241)) (node (lf 942183) (lf 891817738707189768) (lf 942183) (lf 942183))) (node (node (lf 13624500363) (lf 3162419) (lf 6789167505832317108232) (lf 13624500363)) (node (lf 1941675) (lf 963849490866372624) (lf 8707746009480191049784) (lf 1941675)) (node (lf 8781650092566125297862) (lf 1116988373152989230) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726091) (lf 1004403881905946644) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659219) (lf 3293533) (lf 8117234002149041668108) (lf 10134659219)) (node (lf 135802102669491) (lf 102258474123288) (lf 8707854102468317904964) (lf 135802102669491)) (node (lf 121510330785989) (lf 1117015860944044084) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007157) (lf 1098971775352168490) (lf 2007157) (lf 2007157))) (node (node (lf 85835946946058649289785356) (lf 138551552344088) (lf 6936804515414115024916) (lf 85835946946058649289785356)) (node (lf 68723570810909) (lf 8264898035527627112476) (lf 68723570810909) (lf 68723570810909)) (node (lf 8191345281055680184474) (lf 1008923970718318668) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599019) (lf 1004410481660166204) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 1044956066809110620) (lf 10000343173)) (node (lf 127005338443943) (lf 6420169578360718196752) (lf 1062957271447273520) (lf 127005338443943)) (node (lf 129207314800843) (lf 819747496258879528) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852597349) (lf 1098953083654496264) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731940485) (lf 3522875) (lf 8560090965708674318344) (lf 9731940485)) (node (lf 1071961176664260774) (lf 9298086833846011674640) (lf 9003002001051137835064) (lf 1071961176664260774)) (node (lf 15101206735) (lf 954858784151928878) (lf 15101206735) (lf 15101206735)) (node (lf 16980484331) (lf 1044916484390510612) (lf 16980484331) (lf 16980484331))) (node (node (lf 83418980840616371656237074) (lf 3178861) (lf 8560117989505461846028) (lf 83418980840616371656237074)) (node (lf 66524816023607) (lf 102259682131992) (lf 8707854109065387671632) (lf 66524816023607)) (node (lf 1761367) (lf 9298167919530025418806) (lf 1761367) (lf 1761367)) (node (lf 136905641205973) (lf 115461539381296) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 103914386137229) (lf 136347495333923) (lf 7748515297854340235284) (lf 103914386137229)) (node (lf 96716463925156082222497824) (lf 954848888547082268) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 53332555767837) (lf 8265123242996786741326) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658288700) (lf 891820484734795844) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13355786375) (lf 3178773) (lf 6789032397843495747592) (lf 13355786375)) (node (lf 57727112241161) (lf 7895963147455695224848) (lf 6936804531906789441586) (lf 57727112241161)) (node (lf 51132458688525) (lf 954855485617045544) (lf 51132458688525) (lf 51132458688525)) (node (lf 7047274567) (lf 882782499154460684) (lf 7047274567) (lf 7047274567))) (node (node (lf 13892968591) (lf 3260743) (lf 8117414143935113560072) (lf 13892968591)) (node (lf 102816619585683) (lf 85766202163224) (lf 8117477222917199183932) (lf 102816619585683)) (node (lf 118211795902611) (lf 9298167915131978907694) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040943791) (lf 882796792805621798) (lf 16040943791) (lf 16040943791))) (node (node (lf 12282159251) (lf 3219847) (lf 8560172032700990390284) (lf 12282159251)) (node (lf 136351858475176) (lf 119852807847960) (lf 136351858475176) (lf 136351858475176)) (node (lf 794711) (lf 116553870311488) (lf 794711) (lf 794711)) (node (lf 16712130775) (lf 1004406082942500914) (lf 16712130775) (lf 16712130775))) (node (node (lf 188431) (lf 117660831105088) (lf 8560090982201348735014) (lf 188431)) (node (lf 125358554259650) (lf 963856087936139292) (lf 125358554259650) (lf 125358554259650)) (node (lf 121510733455517) (lf 9150566962934502342742) (lf 121510733455517) (lf 121510733455517)) (node (lf 9335178535360133824700) (lf 1044957722250641476) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 79174032212100) (lf 3211559) (lf 7748299118475156291592) (lf 79174032212100)) (node (lf 128105521160329) (lf 837748699420852240) (lf 9002947954557074407474) (lf 128105521160329)) (node (lf 1695823) (lf 8265105207707556298792) (lf 1695823) (lf 1695823)) (node (lf 66527500754985) (lf 1062954524816015372) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 88520417976457) (lf 3490127) (lf 8707773004689676255240) (lf 88520417976457)) (node (lf 64325524332597) (lf 981877083783626776) (lf 9002902928456405270596) (lf 64325524332597)) (node (lf 51132995625029) (lf 136347495432244) (lf 51132995625029) (lf 51132995625029)) (node (lf 140753327947984) (lf 1004403883382341674) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 6107389979) (lf 954870333050617872) (lf 8707809035685718540300) (lf 6107389979)) (node (lf 138001260109979) (lf 1008923970718318616) (lf 138001260109979) (lf 138001260109979)) (node (lf 12691900407449786155032) (lf 1117012562409111616) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 136905775456441) (lf 882810542673657912) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1826959) (lf 963886881576763476) (lf 9003056034351061729318) (lf 1826959)) (node (lf 963883583311200390) (lf 9150512887853136592924) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 778319) (lf 860278797419986952) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 1062958370959122502) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1204363) (lf 2105597) (lf 1044949469739343952) (lf 1204363)) (node (lf 1384581) (lf 819734300642705424) (lf 882808885621522480) (lf 1384581)) (node (lf 860241) (lf 7895990182247599030312) (lf 860241) (lf 860241)) (node (lf 1925349) (lf 1004413776705437704) (lf 1925349) (lf 1925349))) (node (node (lf 42332338626571) (lf 3375413) (lf 828737101985349640) (lf 42332338626571)) (node (lf 1548429) (lf 927820693310636048) (lf 8707755016679445807160) (lf 1548429)) (node (lf 8781650092016033906830) (lf 819750794793762862) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250187) (lf 882786897200971796) (lf 16846250187) (lf 16846250187))) (node (node (lf 12013723795) (lf 3440993) (lf 882782497342357516) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 117653515960344) (lf 9003074065242245660740) (lf 7010591510958326464662)) (node (lf 117112149942421) (lf 100060658925622) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528306044981) (lf 105015708942384) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 85837127663780156267462668) (lf 963877533110681628) (lf 7748461254658811691028) (lf 85837127663780156267462668)) (node (lf 16980091067) (lf 6862972507520915324956) (lf 16980091067) (lf 16980091067)) (node (lf 1810525) (lf 1117012562409111628) (lf 1810525) (lf 1810525)) (node (lf 16846315707) (lf 936852082962071612) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1155205) (lf 3293449) (lf 1098999263142862940) (lf 1155205)) (node (lf 127005875364007) (lf 7822122127965194256400) (lf 936859778536783920) (lf 127005875364007)) (node (lf 981897982089117834) (lf 837761893963087912) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852564549) (lf 1004384090159480844) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3408193) (lf 7231952413996934955016) (lf 1171471)) (node (lf 35737416622121) (lf 9150539902853831098384) (lf 7305793462074738245692) (lf 35737416622121)) (node (lf 123159329751184) (lf 7822347324439237607470) (lf 123159329751184) (lf 123159329751184)) (node (lf 1941733) (lf 1062972117538930708) (lf 1941733) (lf 1941733))) (node (node (lf 117108525670547) (lf 3342701) (lf 7305757406889440149516) (lf 117108525670547)) (node (lf 35737953542185) (lf 1135009369000722456) (lf 35737953542185) (lf 35737953542185)) (node (lf 118211661586583) (lf 1116994970222854202) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135043461982863572) (lf 120952655151152) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 6936696433977169445004) (lf 138551552344116) (lf 9002893894868871446548) (lf 6936696433977169445004)) (node (lf 1597507) (lf 1134992876326256668) (lf 1597507) (lf 1597507)) (node (lf 68725718556749) (lf 9298167932724164952142) (lf 68725718556749) (lf 68725718556749)) (node (lf 139105067245805) (lf 1004413780731969604) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13355901063) (lf 3424537) (lf 7453115184498247565320) (lf 13355901063)) (node (lf 57728185999369) (lf 9297915697060171284496) (lf 7305757427780161077298) (lf 57728185999369)) (node (lf 44535388872717) (lf 1116985074618302504) (lf 44535388872717) (lf 44535388872717)) (node (lf 6912794663) (lf 909832137485139980) (lf 6912794663) (lf 6912794663))) (node (node (lf 26939175854089) (lf 3195211) (lf 7453367386077380771848) (lf 26939175854089)) (node (lf 102266796662930) (lf 1008892084880637976) (lf 8117504244514963456060) (lf 102266796662930)) (node (lf 120410953375891) (lf 963870381587218484) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040960233) (lf 990896932522786854) (lf 16040960233) (lf 16040960233))) (node (node (lf 14429905047) (lf 3506557) (lf 8560181039900245147660) (lf 14429905047)) (node (lf 16644513960) (lf 954876376337989656) (lf 16644513960) (lf 16644513960)) (node (lf 712729) (lf 136347495530560) (lf 712729) (lf 712729)) (node (lf 16577781975) (lf 1004411580500721714) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319063) (lf 138551552344128) (lf 7453313359374526644262) (lf 1319063)) (node (lf 1026937276495052932) (lf 1134992876326354972) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 139103322218653) (lf 9150593986731289870426) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056879) (lf 1098986074036666436) (lf 1056879) (lf 1056879)))) (node (node (node (lf 92368641532036) (lf 3162411) (lf 9002677715489687502856) (lf 92368641532036)) (node (lf 10994736874783047434250) (lf 954842291477315600) (lf 7231970454783723536440) (lf 10994736874783047434250)) (node (lf 100949364644900102929432590) (lf 9150566937645734903848) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136904835915945) (lf 1098955282677751820) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 720655664502898824) (lf 3227987) (lf 9002947931467330224136) (lf 720655664502898824)) (node (lf 11363716799950966136882) (lf 95661001654296) (lf 8560199085085080240196) (lf 11363716799950966136882)) (node (lf 46734814781461) (lf 136347495530548) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896979) (lf 882798991828877354) (lf 7986896979) (lf 7986896979))) (node (node (lf 14698127515) (lf 107214061027352) (lf 9003074034455920082956) (lf 14698127515)) (node (lf 9224227824150619963546) (lf 1117012562409111576) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608357357961242) (lf 954876376337989708) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 1004418177973239864) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214830097) (lf 1117009268907638868) (lf 8117414162626811232298) (lf 2214830097)) (node (lf 5436399685) (lf 9150539909450900865052) (lf 5436399685) (lf 5436399685)) (node (lf 1827023) (lf 74773166424072) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 936859779543466058) (lf 2056383) (lf 2056383)))))) (node (node (node (node (node (lf 155653) (lf 1958079) (lf 1004423676739420234) (lf 155653)) (node (lf 6509830169) (lf 1135024766928781398) (lf 846774590507466800) (lf 6509830169)) (node (lf 7047094343) (lf 9298140883638609985564) (lf 7047094343) (lf 7047094343)) (node (lf 1153045214564942032) (lf 1004403881100640264) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9597722763) (lf 3457327) (lf 7453232278088559411208) (lf 9597722763)) (node (lf 12550758539) (lf 819734301314039824) (lf 9002857885863061717048) (lf 12550758539)) (node (lf 131405666967751) (lf 819750793317351470) (lf 131405666967751) (lf 131405666967751)) (node (lf 1117020816129425576) (lf 1004396185324437524) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 936836693155217544) (lf 3391835) (lf 8707854069482969071624) (lf 936836693155217544)) (node (lf 31339772796951) (lf 954858784151683096) (lf 8707800059272789360708) (lf 31339772796951)) (node (lf 7852433477) (lf 1008922871206674484) (lf 7852433477) (lf 7852433477)) (node (lf 16443662515) (lf 945860936517435434) (lf 16443662515) (lf 16443662515))) (node (node (lf 14698373275) (lf 13086851096) (lf 936830091722620948) (lf 14698373275)) (node (lf 68723839311931) (lf 6420223628153316507676) (lf 68723839311931) (lf 68723839311931)) (node (lf 138003542139083) (lf 1135020364117164108) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058410315186360) (lf 1062954527768805432) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 872488965) (lf 3162371) (lf 1004423677276291154) (lf 872488965)) (node (lf 56628540203047) (lf 954842291477086224) (lf 1098981670956531760) (lf 56628540203047)) (node (lf 50033081294923) (lf 819747494782468136) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892547) (lf 1044940126038065160) (lf 1892547) (lf 1892547))) (node (node (lf 9887797112474236461066) (lf 3424567) (lf 936823494652854280) (lf 9887797112474236461066)) (node (lf 1433647) (lf 1116971880478769168) (lf 8117504242315940200504) (lf 1433647)) (node (lf 6510223439) (lf 95662612414510) (lf 6510223439) (lf 6510223439)) (node (lf 68726792478797) (lf 1004413777510744084) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7748434236364146507923) (lf 3162467) (lf 6936777489418304241676) (lf 7748434236364146507923)) (node (lf 1515577) (lf 100059853537304) (lf 8560226109981379395658) (lf 1515577)) (node (lf 134704470204565) (lf 1008906378532192310) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434528969722038816768052) (lf 107758515421232) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 121506572230797) (lf 107214061174830) (lf 7231970434992514236436) (lf 121506572230797)) (node (lf 516155) (lf 8264925057125391384604) (lf 516155) (lf 516155)) (node (lf 51133398294605) (lf 7896161339924160348238) (lf 51133398294605) (lf 51133398294605)) (node (lf 2072701) (lf 1044938474623066172) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1105927) (lf 3293453) (lf 1099005860212703327) (lf 1105927)) (node (lf 1035927981128999046) (lf 756683905725431824) (lf 1098992666072973360) (lf 1035927981128999046)) (node (lf 51132727140427) (lf 92364077531176) (lf 51132727140427) (lf 51132727140427)) (node (lf 16443613413) (lf 122604942131212) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731956871) (lf 3547567) (lf 8560117987306438590472) (lf 9731956871)) (node (lf 1369129474381430824) (lf 8265123208911926280208) (lf 8560172059089269456956) (lf 1369129474381430824)) (node (lf 50033618214931) (lf 8265096203806836424750) (lf 50033618214931) (lf 50033618214931)) (node (lf 7449927727) (lf 860285396503117862) (lf 7449927727) (lf 7449927727))) (node (node (lf 116558232961156) (lf 3309941) (lf 8560136003903971360780) (lf 116558232961156)) (node (lf 66524279119897) (lf 119852807749656) (lf 66524279119897) (lf 66524279119897)) (node (lf 1108007568553951382) (lf 1135009369000869946) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147479) (lf 129757338239024) (lf 8121147479) (lf 8121147479))) (node (node (lf 8117414157133615890572) (lf 954870335869190202) (lf 9002956945263654748180) (lf 8117414157133615890572)) (node (lf 1614019) (lf 837755297698627612) (lf 1614019) (lf 1614019)) (node (lf 105180088500219139439820828) (lf 8265123246295321624660) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 139104664527037) (lf 945863680263340100) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1677860873) (lf 3490077) (lf 6272559592575707807752) (lf 1677860873)) (node (lf 15637749927) (lf 783705505100316688) (lf 7674728338052042227762) (lf 15637749927)) (node (lf 51132458639373) (lf 9298086847040151207976) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911047) (lf 945832893937762316) (lf 16040911047) (lf 16040911047))) (node (node (lf 82209907429028706310520840) (lf 3375437) (lf 8707745983091911983112) (lf 82209907429028706310520840)) (node (lf 33538930286643) (lf 819747494782369816) (lf 8707854098070271393852) (lf 33538930286643)) (node (lf 8929206032956583854226) (lf 954865381221548084) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 17248919761) (lf 1098969576328912934) (lf 17248919761) (lf 17248919761))) (node (node (lf 3825410057) (lf 3441023) (lf 8560199054298754662412) (lf 3825410057)) (node (lf 94905178124558541550665754) (lf 1135020364117164056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 991317) (lf 1008922871206674496) (lf 991317) (lf 991317)) (node (lf 8121131113) (lf 1044940128856637490) (lf 8121131113) (lf 8121131113))) (node (node (lf 1269903) (lf 123158389325900) (lf 8560136018197622521894) (lf 1269903)) (node (lf 47834057990151) (lf 1008892084881031196) (lf 47834057990151) (lf 47834057990151)) (node (lf 1135030266232520860) (lf 107764958093380) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 974959) (lf 1004417079401119814) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1106053) (lf 8658067577) (lf 1062960575552520266) (lf 1106053)) (node (lf 10805813393) (lf 1117015865977405536) (lf 882806686598234160) (lf 10805813393)) (node (lf 7047012361) (lf 783718697629237288) (lf 7047012361) (lf 7047012361)) (node (lf 1153045214564843680) (lf 882810539452432392) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 13624270987) (lf 3211569) (lf 8560036922513145774088) (lf 13624270987)) (node (lf 1053944579064422538) (lf 837748700628860944) (lf 7748515317645549535288) (lf 1053944579064422538)) (node (lf 113813078204559) (lf 954858784151732270) (lf 113813078204559) (lf 113813078204559)) (node (lf 7181262891) (lf 860285395295158292) (lf 7181262891) (lf 7181262891))) (node (node (lf 3422724115) (lf 3178845) (lf 6789068428839538032652) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 1116988373152940056) (lf 8707809066472044118084) (lf 93696104730989123407757334)) (node (lf 51132995510293) (lf 1117010363385823284) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315699) (lf 1062954526829281322) (lf 16846315699) (lf 16846315699))) (node (node (lf 51129237020685) (lf 119859854393368) (lf 6936777493816350752788) (lf 51129237020685)) (node (lf 35738221977629) (lf 7822176177757792567324) (lf 35738221977629) (lf 35738221977629)) (node (lf 120410684874907) (lf 1117009263874179148) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615675) (lf 1099000916973879352) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630618117) (lf 3260675) (lf 1062972121699680338) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 1116971880478343184) (lf 945863679390810160) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 1116985074618105896) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1089999768121016514) (lf 1062924286098661384) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 9731940491) (lf 3440955) (lf 1098953083654111240) (lf 9731940491)) (node (lf 91277957943849737030778894) (lf 8043708236831480463376) (lf 9002956965054864048184) (lf 91277957943849737030778894)) (node (lf 5436448785) (lf 1116988373153087534) (lf 5436448785) (lf 5436448785)) (node (lf 1639378441399517260) (lf 990873288258060308) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 46731190542357) (lf 3309923) (lf 7453313345080875483148) (lf 46731190542357)) (node (lf 66524279136309) (lf 1008906378532012056) (lf 8707854105766852788298) (lf 66524279136309)) (node (lf 1098995421161226388) (lf 8265105215404137693238) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664576213) (lf 122609103093808) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 103914654638221) (lf 116561319460916) (lf 9002857866071852417044) (lf 103914654638221)) (node (lf 1564855) (lf 837755296490618908) (lf 1564855) (lf 1564855)) (node (lf 68725718605853) (lf 9298113889528636407886) (lf 68725718605853) (lf 68725718605853)) (node (lf 68726792364093) (lf 1098983325056270396) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 9597689991) (lf 3457297) (lf 1099008066416705644) (lf 9597689991)) (node (lf 26940786663433) (lf 756683907336044560) (lf 1098999263142838320) (lf 26940786663433)) (node (lf 59928551710789) (lf 1008898681950699560) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007269) (lf 860290892316508172) (lf 2007269) (lf 2007269))) (node (node (lf 13892706443) (lf 3342661) (lf 7305757404690416893960) (lf 13892706443)) (node (lf 32439284441139) (lf 9298275985030361579536) (lf 8117459208518689669180) (lf 32439284441139)) (node (lf 102158438020455122562727954) (lf 9150548926545760272430) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1958095) (lf 860290894061338662) (lf 1958095) (lf 1958095))) (node (node (lf 3691192343) (lf 3449251) (lf 7674728317161321299980) (lf 3691192343)) (node (lf 66524279021593) (lf 113254932774936) (lf 66524279021593) (lf 66524279021593)) (node (lf 712789) (lf 9298167921729048674362) (lf 712789) (lf 712789)) (node (lf 113038991888536552793096246) (lf 860288695843356722) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 221207) (lf 13086851136) (lf 828753594659766310) (lf 221207)) (node (lf 1613893) (lf 9297996768450533867548) (lf 1613893) (lf 1613893)) (node (lf 139103322218715) (lf 9298167936022699835476) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345131196) (lf 1044942872669356095) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 92918464454791) (lf 3490079) (lf 7305577260705321746440) (lf 92918464454791)) (node (lf 12416524425) (lf 8264925050528321617936) (lf 8707746006181656166450) (lf 12416524425)) (node (lf 100344237589254090412032012) (lf 9150539916047970631720) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15503777959) (lf 1044940126306500620) (lf 15503777959) (lf 15503777959))) (node (node (lf 79724190736521) (lf 3359055) (lf 8707754990291166740488) (lf 79724190736521)) (node (lf 64325524299827) (lf 927833887449874456) (lf 7674737355146901635140) (lf 64325524299827)) (node (lf 5704933445) (lf 5100798004) (lf 5704933445) (lf 5704933445)) (node (lf 130857723298000) (lf 860285396771553322) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 6107144219) (lf 107212047581200) (lf 8560226075896518934540) (lf 6107144219)) (node (lf 138001394393267) (lf 1117009263874179096) (lf 138001394393267) (lf 138001394393267)) (node (lf 794649) (lf 1117010363385823296) (lf 794649) (lf 794649)) (node (lf 113643749955258445950943288) (lf 1099000916571226162) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1564823) (lf 954876383787122766) (lf 8560226090190170095654) (lf 1564823)) (node (lf 127007486173319) (lf 7896134290838605381660) (lf 127007486173319) (lf 127007486173319)) (node (lf 794719) (lf 1004379691844468744) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 1044943978019749958) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1138823) (lf 8658034753) (lf 1099000918181838922) (lf 1138823)) (node (lf 319523) (lf 756683904919994384) (lf 990893079265738800) (lf 319523)) (node (lf 860229) (lf 783718699239850024) (lf 860229) (lf 860229)) (node (lf 942187) (lf 891787499385962504) (lf 942187) (lf 942187))) (node (node (lf 7453250302387237781643) (lf 3227955) (lf 7674611221371986198536) (lf 7453250302387237781643)) (node (lf 12684976269) (lf 1008885487811166224) (lf 9002893914660080746552) (lf 12684976269)) (node (lf 8191291231262545068174) (lf 1135002771930906670) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726059) (lf 860290892853379092) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403094675) (lf 3318163) (lf 8707529812508821061644) (lf 10403094675)) (node (lf 101717107859607) (lf 4295393304) (lf 9003002007648207601732) (lf 101717107859607)) (node (lf 134705007206611) (lf 1135030259721961524) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528306159669) (lf 1099000916034355242) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 85837127537679366701088780) (lf 107212853215260) (lf 7231952420594004721684) (lf 85837127537679366701088780)) (node (lf 11658900736126696767540) (lf 9150341751067296202780) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 9224371956933029675162) (lf 1117010363385823308) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 1004411581171810364) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1122437) (lf 3326211) (lf 1044957723861254236) (lf 1122437)) (node (lf 100616656707719) (lf 702640710196887568) (lf 1098986069003108400) (lf 100616656707719)) (node (lf 120410416439435) (lf 7822239234749645635624) (lf 120410416439435) (lf 120410416439435)) (node (lf 7047258181) (lf 1099000913752653832) (lf 7047258181) (lf 7047258181))) (node (node (lf 10537279629) (lf 3178813) (lf 8707664918298619166728) (lf 10537279629)) (node (lf 1071961176664260750) (lf 7896161305839299887120) (lf 8707908139066776682552) (lf 1071961176664260750)) (node (lf 123709085573265) (lf 1008901980485681198) (lf 123709085573265) (lf 123709085573265)) (node (lf 1941739) (lf 1044957719029415956) (lf 1941739) (lf 1941739))) (node (node (lf 83418980840614172431630340) (lf 3244397) (lf 8707691942095406694412) (lf 83418980840614172431630340)) (node (lf 31339772715033) (lf 981886979388424216) (lf 8707908158857985982556) (lf 31339772715033)) (node (lf 5839151175) (lf 102259682181178) (lf 5839151175) (lf 5839151175)) (node (lf 139104664461525) (lf 115455096930352) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 121506572181645) (lf 136347495456820) (lf 8117450179329202356244) (lf 121506572181645)) (node (lf 96718788228421268288241696) (lf 981870486713958428) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68725987057741) (lf 9150566958536455831630) (lf 68725987057741) (lf 68725987057741)) (node (lf 114852675792889672121417788) (lf 1004411581708681284) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11208351879) (lf 3227925) (lf 6936606350433440595976) (lf 11208351879)) (node (lf 31339370061833) (lf 8043537100045640073232) (lf 7231952437086679138354) (lf 31339370061833)) (node (lf 59928551710733) (lf 963862685006004264) (lf 59928551710733) (lf 59928551710733)) (node (lf 7047274535) (lf 1004410478438940684) (lf 7047274535) (lf 7047274535))) (node (node (lf 7600842263877932630150) (lf 3293511) (lf 8560136001704948105224) (lf 7600842263877932630150)) (node (lf 133603213631667) (lf 85767007469592) (lf 8560199080687033729084) (lf 133603213631667)) (node (lf 133605361361107) (lf 9298276001523035996206) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040911055) (lf 1004410480183771174) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429642899) (lf 3375485) (lf 8707745985290935238668) (lf 14429642899)) (node (lf 16644513974) (lf 123151745384472) (lf 16644513974) (lf 16644513974)) (node (lf 8120967255) (lf 117653516156992) (lf 8120967255) (lf 8120967255)) (node (lf 16712130743) (lf 882810542271004722) (lf 16712130743) (lf 16712130743))) (node (node (lf 778255) (lf 119859854393408) (lf 9002812839971183280166) (lf 778255)) (node (lf 116561454579844) (lf 981870486714056732) (lf 116561454579844) (lf 116561454579844)) (node (lf 139103053766813) (lf 9150593984532266614870) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872510601273245884) (lf 1062957277017636932) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 756683911430455428) (lf 3227943) (lf 8117233999950018412552) (lf 756683911430455428)) (node (lf 1044936279962468488) (lf 79169132593168) (lf 9003001997752602951730) (lf 1044936279962468488)) (node (lf 61028197556295) (lf 9150548923247225389096) (lf 61028197556295) (lf 61028197556295)) (node (lf 13282196222757368004648) (lf 1062926485121916940) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 114908697043081) (lf 3539279) (lf 8117504215927661133832) (lf 114908697043081)) (node (lf 64325255864341) (lf 1008898681950502936) (lf 7674755369545411149892) (lf 64325255864341)) (node (lf 64327672045651) (lf 138546787123252) (lf 64327672045651) (lf 64327672045651)) (node (lf 1990771) (lf 860290894329774122) (lf 1990771) (lf 1990771))) (node (node (lf 10537361555) (lf 1008913528579162128) (lf 8560280119092047478796) (lf 10537361555)) (node (lf 7010609527555859234970) (lf 1117010363385823256) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1794139) (lf 1117015860944044096) (lf 1794139) (lf 1794139)) (node (lf 141303956283625) (lf 882806688410271800) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8191210140627507527822) (lf 981901280086278228) (lf 7231925411090868355114) (lf 8191210140627507527822)) (node (lf 1035941177349128326) (lf 7896161312436369653788) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1843423) (lf 1004393985495842824) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 1062972120894373958) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1597579) (lf 17249050849) (lf 1044957723055947856) (lf 1597579)) (node (lf 1876137) (lf 837748699420622864) (lf 936852081955274800) (lf 1876137)) (node (lf 663561) (lf 8043564134837543878696) (lf 663561) (lf 663561)) (node (lf 1990885) (lf 936823495659749384) (lf 1990885) (lf 1990885))) (node (node (lf 42332338626565) (lf 3391797) (lf 846751500763267080) (lf 42332338626565)) (node (lf 1941693) (lf 954842291477512208) (lf 9002902921859335503928) (lf 1941693)) (node (lf 1712209) (lf 837765192497971246) (lf 1712209) (lf 1712209)) (node (lf 16846250155) (lf 1004410478975811604) (lf 16846250155) (lf 16846250155))) (node (node (lf 14161207443) (lf 3473761) (lf 909804095509233676) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 119852807651352) (lf 8707773038774536716358) (lf 9076653869361651925158)) (node (lf 134704470319253) (lf 954863182198341686) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528305913909) (lf 122607894986800) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 85837127663781805736230924) (lf 981891931620196380) (lf 8117396136133673811988) (lf 85837127663781805736230924)) (node (lf 139100906021021) (lf 783712101364776988) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332555817045) (lf 1135026961187029068) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250203) (lf 945860937725395004) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 13221601413) (lf 3178765) (lf 1062977068226936936) (lf 13221601413)) (node (lf 127005338427527) (lf 8264843985735028801552) (lf 990902974870536240) (lf 127005338427527)) (node (lf 1053955576127045770) (lf 837761894768394280) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906709733) (lf 860278797688422412) (lf 15906709733) (lf 15906709733))) (node (node (lf 3154255887) (lf 3440961) (lf 7305739390291907379208) (lf 3154255887)) (node (lf 26941189333009) (lf 9298113855443775946768) (lf 7453367414664683094076) (lf 26941189333009)) (node (lf 1728595) (lf 8265069182209072152622) (lf 1728595) (lf 1728595)) (node (lf 2072813) (lf 1098983322371915796) (lf 2072813) (lf 2072813))) (node (node (lf 117108525670533) (lf 3285391) (lf 7453331359479384997900) (lf 117108525670533)) (node (lf 35737953542169) (lf 5100797976) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116164759) (lf 1135009369000771642) (lf 135804116164759) (lf 135804116164759)) (node (lf 1117027414004498644) (lf 122610311200816) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 8117288054694580748428) (lf 954870335600754742) (lf 7674737328758622568468) (lf 8117288054694580748428)) (node (lf 565315) (lf 819740899189112860) (lf 565315) (lf 565315)) (node (lf 51132995575837) (lf 9298276019115222040654) (lf 51132995575837) (lf 51132995575837)) (node (lf 139105067245789) (lf 936856487451033668) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13356032135) (lf 3375389) (lf 7674476113383164837896) (lf 13356032135)) (node (lf 89464347826477860678582280) (lf 783705503489703952) (lf 7748479285549995622450) (lf 89464347826477860678582280)) (node (lf 59929625501773) (lf 1134999473396219944) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040927463) (lf 909804096918732812) (lf 16040927463) (lf 16040927463))) (node (node (lf 26939175837705) (lf 3244363) (lf 7674728314962298044424) (lf 26939175837705)) (node (lf 133053390700723) (lf 1116978477548142616) (lf 8560226102284798001212) (lf 133053390700723)) (node (lf 133605092909203) (lf 1116992771199516724) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040960209) (lf 1044940128051331110) (lf 16040960209) (lf 16040960209))) (node (node (lf 31337759301653) (lf 3539325) (lf 8707754992490189996044) (lf 31337759301653)) (node (lf 1531963) (lf 963883575726948376) (lf 1531963) (lf 1531963)) (node (lf 8120885273) (lf 138546787221568) (lf 8120885273) (lf 8120885273)) (node (lf 16577781943) (lf 1004413779524010034) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319055) (lf 116553870311459) (lf 8117396146029278461990) (lf 1319055)) (node (lf 1630279) (lf 927827290380402716) (lf 1630279) (lf 1630279)) (node (lf 139103053717661) (lf 9298167939321234718810) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056863) (lf 1098986069003329604) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1138699) (lf 3195179) (lf 6272640657369000624136) (lf 1138699)) (node (lf 10994736881380117200906) (lf 981863889644191760) (lf 7305757431078695960632) (lf 10994736881380117200906)) (node (lf 100949364644899552838074382) (lf 9298140890235679752232) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16712016101) (lf 1099000914021089292) (lf 16712016101) (lf 16712016101))) (node (node (lf 7674566190327676371080) (lf 3277139) (lf 8117513223126915891208) (lf 7674566190327676371080)) (node (lf 93091568025198314593337364) (lf 837765192095219736) (lf 8707773037675025088580) (lf 93091568025198314593337364)) (node (lf 64327135158293) (lf 138546787221556) (lf 64327135158293) (lf 64327135158293)) (node (lf 7718199347) (lf 1004410480452206634) (lf 7718199347) (lf 7718199347))) (node (node (lf 12550627475) (lf 13086654488) (lf 8560036929110215540756) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 1135026961187029016) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357895706) (lf 963883575726948428) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315284712) (lf 990893079467360312) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 4362346525) (lf 1135023667417153620) (lf 7674728333653995716650) (lf 4362346525)) (node (lf 581701) (lf 9298113862040845713436) (lf 581701) (lf 581701)) (node (lf 1843297) (lf 122604673695752) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 1004417079669555274) (lf 2023663) (lf 2023663)))))) (node (node (node (node (node (lf 90119) (lf 1827007) (lf 1044946177043005514) (lf 90119)) (node (lf 4362346513) (lf 1008926169741606947) (lf 882803388063301680) (lf 4362346513)) (node (lf 5436399625) (lf 9150593952646429409308) (lf 5436399625) (lf 5436399625)) (node (lf 1013431976714698912) (lf 860290892048072712) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 10403029131) (lf 3506479) (lf 7674593206973476683784) (lf 10403029131)) (node (lf 15772115115) (lf 819734302119346192) (lf 7305793459875714990136) (lf 15772115115)) (node (lf 114912858267791) (lf 837765192095268910) (lf 114912858267791) (lf 114912858267791)) (node (lf 1925227) (lf 105013292957716) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 3473755) (lf 8707908112678497615880) (lf 1204243)) (node (lf 65424767508519) (lf 963865983540641816) (lf 9002947964452679057476) (lf 65424767508519)) (node (lf 5704818709) (lf 1117009263874179124) (lf 5704818709) (lf 5704818709)) (node (lf 16577880275) (lf 1004418177033715754) (lf 16577880275) (lf 16577880275))) (node (node (lf 8043618171440365453450) (lf 113262784528408) (lf 990873288056373268) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 756690502795198492) (lf 33539064504349) (lf 33539064504349)) (node (lf 121510733373595) (lf 963886874261880908) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410180968632) (lf 1062972119954849848) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1044950569250971730) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 963849490866044944) (lf 891820483057057840) (lf 88858040197222780681601030)) (node (lf 58829979639883) (lf 92363272126504) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990891) (lf 1044909887320743944) (lf 1990891) (lf 1990891))) (node (node (lf 9887797112474035109892) (lf 3506487) (lf 990866690986606600) (lf 9887797112474035109892)) (node (lf 26941189349415) (lf 1134986279256686608) (lf 8560226100085774745656) (lf 26941189349415)) (node (lf 5436465169) (lf 954858784151830574) (lf 5436465169) (lf 5436465169)) (node (lf 68726792429645) (lf 936830092729516052) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1220629) (lf 3195235) (lf 9002812825677532119052) (lf 1220629)) (node (lf 35737953558581) (lf 100060658843672) (lf 8707800062571324244042) (lf 35737953558581)) (node (lf 1098999269653364932) (lf 1116992771199696950) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 112434676543674628493180980) (lf 122608700391472) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 121508719730843) (lf 1008913530592428078) (lf 7305757411287486660628) (lf 121508719730843)) (node (lf 516151) (lf 9150368772665060474908) (lf 516151) (lf 516151)) (node (lf 51133398294557) (lf 8043735292514105196622) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366109) (lf 1044957721713770556) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2617319431) (lf 3326221) (lf 1099005867393450088) (lf 2617319431)) (node (lf 1035927981531652230) (lf 6715371526736136437776) (lf 990907372917112880) (lf 1035927981531652230)) (node (lf 59928820162635) (lf 954855485616947240) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906676933) (lf 1004400582834143244) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745239183) (lf 3178821) (lf 8707691939896383438856) (lf 11745239183)) (node (lf 1369121227842846736) (lf 9150566924451595370512) (lf 8707746011679214305340) (lf 1369121227842846736)) (node (lf 102158438020456222141603906) (lf 9150539919346505515054) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7449731119) (lf 1004400584578973734) (lf 7449731119) (lf 7449731119))) (node (node (lf 954848892909928580) (lf 3252619) (lf 8707709956493916209164) (lf 954848892909928580)) (node (lf 35737953443865) (lf 123151745286168) (lf 35737953443865) (lf 35737953443865)) (node (lf 1108007568553853078) (lf 9150539925943575281722) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147447) (lf 134153237332016) (lf 8121147447) (lf 8121147447))) (node (node (lf 270363) (lf 963877535123947578) (lf 9003001981259928535060) (lf 270363)) (node (lf 1630403) (lf 8043618171436002656284) (lf 1630403) (lf 1630403)) (node (lf 105181121531399715726983196) (lf 9150566961834990714964) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 139104664395965) (lf 1004418178778546244) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2751602697) (lf 3522845) (lf 6789068426640514777096) (lf 2751602697)) (node (lf 101716168335497) (lf 7822203192758487072784) (lf 7748515314347014651954) (lf 101716168335497)) (node (lf 59928551661581) (lf 7896161319033439420456) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911015) (lf 1004418175020449804) (lf 16040911015) (lf 16040911015))) (node (node (lf 82209907429036952849072140) (lf 3391821) (lf 9002893888271801679880) (lf 82209907429036952849072140)) (node (lf 31339638579221) (lf 837761893560287256) (lf 9003002003250161090620) (lf 31339638579221)) (node (lf 8929206034056095482002) (lf 1008908577555300404) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17248886993) (lf 1099000915765919782) (lf 17248886993) (lf 17248886993))) (node (node (lf 84626873552489231146975240) (lf 3473791) (lf 8707773006888699510796) (lf 84626873552489231146975240)) (node (lf 94905178124558541550600218) (lf 963886874261880856) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 696345) (lf 1117009263874179136) (lf 696345) (lf 696345)) (node (lf 66528306077753) (lf 1044957721042681906) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1564827) (lf 136347495530531) (lf 7674728331454972461094) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 1116978477548535836) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135028616763703452) (lf 127556167467103) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 974943) (lf 1004418178912763974) (lf 974943) (lf 974943))))) (node (node (node (node (lf 1138821) (lf 8658067553) (lf 1062960569982378058) (lf 1138821)) (node (lf 15100813469) (lf 1135030264486920288) (lf 891813885987192880) (lf 15100813469)) (node (lf 663621) (lf 6715398561528040243240) (lf 663621) (lf 663621)) (node (lf 876645) (lf 882780300131205128) (lf 876645) (lf 876645))) (node (node (lf 11476885643) (lf 3244337) (lf 8707610875103090622472) (lf 11476885643)) (node (lf 1548459) (lf 79169937997840) (lf 8117450199120411656248) (lf 1548459)) (node (lf 131405532717199) (lf 963865983540690990) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040960235) (lf 1004400583371014164) (lf 16040960235) (lf 16040960235))) (node (node (lf 5570207763) (lf 3244381) (lf 7231790286609372577804) (lf 5570207763)) (node (lf 101717107957927) (lf 1135002771930857496) (lf 9002956971651933814852) (lf 101717107957927)) (node (lf 64327672045589) (lf 1008926169741606964) (lf 64327672045589) (lf 64327672045589)) (node (lf 16309182643) (lf 1062972119015325738) (lf 16309182643) (lf 16309182643))) (node (node (lf 51131384569877) (lf 123158389325848) (lf 7231925398996240449556) (lf 51131384569877)) (node (lf 68723839311925) (lf 7895963154052764991516) (lf 68723839311925) (lf 68723839311925)) (node (lf 138003407790235) (lf 1135023662652096588) (lf 138003407790235) (lf 138003407790235)) (node (lf 8255135803) (lf 882810542942093372) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 1099000918718709842) (lf 4630683653)) (node (lf 100617059377319) (lf 1134986279256260624) (lf 990899676335603760) (lf 100617059377319)) (node (lf 99740291233316286277107722) (lf 1134999473396023336) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1876069) (lf 1062972116733624328) (lf 1876069) (lf 1876069))) (node (node (lf 10537246859) (lf 3473723) (lf 6789203534629336137736) (lf 10537246859)) (node (lf 96218744414351) (lf 8265069165716397735952) (lf 8560280143281303289912) (lf 96218744414351)) (node (lf 53331750395921) (lf 1135002771931004974) (lf 53331750395921) (lf 53331750395921)) (node (lf 13429788191944845590604) (lf 1004423673115541524) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 46732801155093) (lf 3342691) (lf 7674674273965792755724) (lf 46732801155093)) (node (lf 35737953558569) (lf 1116992771199516696) (lf 8707908148962381332554) (lf 35737953558569)) (node (lf 9003002017000365523092) (lf 8265123229802647207990) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028069) (lf 114362027737136) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 121506840682637) (lf 117660831105076) (lf 7453367392674450538516) (lf 121506840682637)) (node (lf 1564847) (lf 85766202359836) (lf 1564847) (lf 1564847)) (node (lf 53332555767885) (lf 8265105228598277226574) (lf 53332555767885) (lf 53332555767885)) (node (lf 114852675792889672658419804) (lf 1099000917242314812) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 10134560903) (lf 3490065) (lf 6124949611188743929864) (lf 10134560903)) (node (lf 57727649128487) (lf 7600815242275805528080) (lf 1062977062656868400) (lf 57727649128487)) (node (lf 42336231399437) (lf 1116985074618204200) (lf 42336231399437) (lf 42336231399437)) (node (lf 1876165) (lf 1004406080392364044) (lf 1876165) (lf 1876165))) (node (node (lf 11745222791) (lf 3162439) (lf 7453331357280361742344) (lf 11745222791)) (node (lf 92487031301390908245950482) (lf 756690501989793816) (lf 8560181066288524214332) (lf 92487031301390908245950482)) (node (lf 120410953392339) (lf 9150566940944269787182) (lf 120410953392339) (lf 120410953392339)) (node (lf 1958063) (lf 1004406082137194534) (lf 1958063) (lf 1958063))) (node (node (lf 5838675991) (lf 3539321) (lf 7748515293456293724172) (lf 5838675991)) (node (lf 136901614297257) (lf 116553870311448) (lf 136901614297257) (lf 136901614297257)) (node (lf 8120885333) (lf 9298276008120105762874) (lf 8120885333) (lf 8120885333)) (node (lf 16712130803) (lf 860290894866645042) (lf 16712130803) (lf 16712130803))) (node (node (lf 221199) (lf 113262784528448) (lf 882796790993518630) (lf 221199)) (node (lf 5704884293) (lf 85767007764508) (lf 5704884293) (lf 5704884293)) (node (lf 123709890977949) (lf 9298276022413756923988) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345000124) (lf 1044942878508122180) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 92918464454789) (lf 3522847) (lf 7453151213295266594824) (lf 92918464454789)) (node (lf 15637881001) (lf 9150368766067990708240) (lf 9002893911361545863218) (lf 15637881001)) (node (lf 100344827939109294114947084) (lf 9298113868637915480104) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076870068535266164902) (lf 1044912086343999500) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114908697059469) (lf 3408207) (lf 9002902895471056437256) (lf 114908697059469)) (node (lf 64324987412501) (lf 954855485616750616) (lf 8560181070686570725444) (lf 64324987412501)) (node (lf 7852433491) (lf 116553870213172) (lf 7852433491) (lf 7852433491)) (node (lf 140753462198480) (lf 1004400584847409194) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 6107127827) (lf 878287698908119056) (lf 8707800028486463782924) (lf 6107127827)) (node (lf 102816351084699) (lf 1135023662652096536) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120967193) (lf 1135024762163740736) (lf 8120967193) (lf 8120967193)) (node (lf 136905775554793) (lf 860290895269298232) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1826967) (lf 1008919579315667022) (lf 8560280133385698639910) (lf 1826967)) (node (lf 127008023044231) (lf 8043708243428550230044) (lf 127008023044231) (lf 127008023044231)) (node (lf 778331) (lf 666607518017028104) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 1044943972181205062) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1204359) (lf 8657838145) (lf 945870277333106768) (lf 1204359)) (node (lf 352291) (lf 783705503086870544) (lf 1044936275599491120) (lf 352291)) (node (lf 565257) (lf 7600842277067709333544) (lf 565257) (lf 565257)) (node (lf 106994141370981130044981282) (lf 1004411577682149384) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1155085) (lf 3309875) (lf 8560054936911655288840) (lf 1155085)) (node (lf 15906349227) (lf 1116971880478670864) (lf 7674737348549831868472) (lf 15906349227)) (node (lf 8781650092566125297806) (lf 6863008546213539004462) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943819) (lf 1004406080929234964) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 3375457) (lf 8560036924712169029644) (lf 12013707411)) (node (lf 135801968418983) (lf 5100699672) (lf 8707908145663846449220) (lf 135801968418983)) (node (lf 121510330785941) (lf 1135043453861691444) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727597867093) (lf 105015306240048) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85837127663781805736280084) (lf 927848736091652124) (lf 7453313349478921994260) (lf 85837127663781805736280084)) (node (lf 11658900734477227950108) (lf 9297915703657241051164) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 9224371956933029609626) (lf 1135024762163740748) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980598971) (lf 1004413780195098684) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221568645) (lf 3178761) (lf 1062970465587028060) (lf 13221568645)) (node (lf 127005875314855) (lf 702640711002193936) (lf 936857579513495600) (lf 127005875314855)) (node (lf 129206509461643) (lf 8264961092519480180776) (lf 129206509461643) (lf 129206509461643)) (node (lf 7852630117) (lf 860268902083624972) (lf 7852630117) (lf 7852630117))) (node (node (lf 10537246853) (lf 3350935) (lf 9002812823478508863496) (lf 10537246853)) (node (lf 1071961176664227982) (lf 8043735258429244735504) (lf 9003056044246666379320) (lf 1071961176664227982)) (node (lf 14027448465) (lf 1116988373153185838) (lf 14027448465) (lf 14027448465)) (node (lf 16980484331) (lf 1062954525352886292) (lf 16980484331) (lf 16980484331))) (node (node (lf 83418980840616371454885892) (lf 3260781) (lf 9002839847275296391180) (lf 83418980840616371454885892)) (node (lf 66524279136297) (lf 1008908577555300376) (lf 66524279136297) (lf 66524279136297)) (node (lf 65426780905495) (lf 954865381221597242) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298276040563618513108) (lf 122609640030256) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 121508719730837) (lf 136352529055796) (lf 8560172037099036901396) (lf 121508719730837)) (node (lf 96718788228421268288176160) (lf 1008892084880834588) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 53332555702301) (lf 9298140911126400680014) (lf 53332555702301) (lf 53332555702301)) (node (lf 114852565098911132447113276) (lf 909834889686761540) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355835527) (lf 3293461) (lf 7231754255613330292744) (lf 13355835527)) (node (lf 57728186064937) (lf 8264898028930557345808) (lf 7305739413381651562546) (lf 57728186064937)) (node (lf 51132727140421) (lf 981877083783921704) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927751) (lf 891789698409218060) (lf 7449927751) (lf 7449927751))) (node (node (lf 1187857) (lf 3342663) (lf 8707709954294892953608) (lf 1187857)) (node (lf 133602945163411) (lf 954848888546885656) (lf 8707773033276978577468) (lf 133602945163411)) (node (lf 120410819158163) (lf 837769590141796404) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040911023) (lf 1004411579695415334) (lf 16040911023) (lf 16040911023))) (node (node (lf 12282159239) (lf 3391869) (lf 9002893890470824935436) (lf 12282159239)) (node (lf 136351858475176) (lf 136347495530520) (lf 136351858475176) (lf 136351858475176)) (node (lf 6510272537) (lf 119852807848000) (lf 6510272537) (lf 6510272537)) (node (lf 16577880279) (lf 882803389875388466) (lf 16577880279) (lf 16577880279))) (node (node (lf 86441664369572614215221262) (lf 123158389325888) (lf 6936804525309719674918) (lf 86441664369572614215221262)) (node (lf 125357547602052) (lf 1008892084880932892) (lf 125357547602052) (lf 125357547602052)) (node (lf 139103322218709) (lf 9298167937122211463254) (lf 139103322218709) (lf 139103322218709)) (node (lf 1056891) (lf 1062957271447494724) (lf 1056891) (lf 1056891)))) (node (node (node (lf 92368171745412) (lf 3309863) (lf 8559955857719852957704) (lf 92368171745412)) (node (lf 1400875) (lf 79169937899536) (lf 9003056040948131495986) (lf 1400875)) (node (lf 100948774286038799349235726) (lf 9298122875837170237480) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16712016103) (lf 1062972117002059788) (lf 16712016103) (lf 16712016103))) (node (node (lf 114909770817677) (lf 3162451) (lf 8560226073697495678984) (lf 114909770817677)) (node (lf 64325524299797) (lf 1116985074618007576) (lf 7748542345840383574084) (lf 64325524299797)) (node (lf 51132995624981) (lf 116553870311476) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852679251) (lf 1004406082405629994) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537361547) (lf 1116999919636250640) (lf 8707854071681992327180) (lf 10537361547)) (node (lf 9224227824150620029098) (lf 1135024762163740696) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398278219) (lf 1135030259721961536) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283577) (lf 1004411580903374904) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1318945) (lf 1008922871206674467) (lf 9002812842170206535722) (lf 1318945)) (node (lf 1035945575395639430) (lf 8043735265026314502172) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1827035) (lf 1004396184519131144) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 1098987168514957382) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1597587) (lf 2105593) (lf 1062963868517261392) (lf 1597587)) (node (lf 15302197380) (lf 79169132363792) (lf 990895278289027120) (lf 15302197380)) (node (lf 7047094281) (lf 8264925063722461151272) (lf 7047094281) (lf 7047094281)) (node (lf 1876163) (lf 945830694914506760) (lf 1876163) (lf 1876163))) (node (node (lf 42333143965709) (lf 3424565) (lf 882780298319101960) (lf 42333143965709)) (node (lf 1941645) (lf 963849490866470928) (lf 8117477220718175928376) (lf 1941645)) (node (lf 5436465229) (lf 837765193303277614) (lf 5436465229) (lf 5436465229)) (node (lf 15772246187) (lf 891794096455729172) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013756563) (lf 3490145) (lf 936825693676109836) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 123151745187864) (lf 8560226107782356140102) (lf 9076653869361651925142)) (node (lf 134705007206597) (lf 1008906378532094006) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329169461) (lf 105015977410608) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86322065875085) (lf 1008913529384468508) (lf 8560117993903508357140) (lf 86322065875085)) (node (lf 16980091037) (lf 783712102170083356) (lf 16980091037) (lf 16980091037)) (node (lf 53332555817037) (lf 1117015860944044108) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846250171) (lf 1004418178241675324) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1220741) (lf 3195149) (lf 1062977062656868447) (lf 1220741)) (node (lf 819750800968704134) (lf 9150287701274697891856) (lf 1062960569982206000) (lf 819750800968704134)) (node (lf 1053962173196812426) (lf 8043618178033072422952) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443580645) (lf 747674510333100044) (lf 16443580645) (lf 16443580645))) (node (node (lf 5301739535) (lf 3473729) (lf 7453313342881852227592) (lf 5301739535)) (node (lf 35737416622097) (lf 8043744265628499492880) (lf 7674728343549600366652) (lf 35737416622097)) (node (lf 50033618231379) (lf 9150512897748741242926) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980484325) (lf 1099000914557960212) (lf 16980484325) (lf 16980484325))) (node (node (lf 85771907383428) (lf 3482023) (lf 7674692288364302270476) (lf 85771907383428)) (node (lf 66524816023605) (lf 113254932676632) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804116066455) (lf 954865381221695546) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980628) (lf 127556167467056) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8117414157133615939732) (lf 1008913531129298998) (lf 9002902902068126203924) (lf 8117414157133615939732)) (node (lf 581699) (lf 8264961085922410414108) (lf 581699) (lf 581699)) (node (lf 68725718556701) (lf 8043744303011894837332) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719085) (lf 936856481008582724) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 7305658333200028598407) (lf 3391773) (lf 8559919828922833928200) (lf 7305658333200028598407)) (node (lf 10920940896786848227336) (lf 6715398548333900709904) (lf 9002857882564526833714) (lf 10920940896786848227336)) (node (lf 51132727140365) (lf 7822347321140702724136) (lf 51132727140365) (lf 51132727140365)) (node (lf 16577798375) (lf 1004413776973873164) (lf 16577798375) (lf 16577798375))) (node (node (lf 44533509398541) (lf 3260747) (lf 7748515291257270468616) (lf 44533509398541)) (node (lf 133053122240658) (lf 1134992876326060056) (lf 8117513251714218213436) (lf 133053122240658)) (node (lf 8929206034056162730178) (lf 1135007169977434164) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040927441) (lf 1044957720237375526) (lf 16040927441) (lf 16040927441))) (node (node (lf 31337759285257) (lf 3359103) (lf 7674755338759085572108) (lf 31337759285257)) (node (lf 33539064487979) (lf 981897974504865816) (lf 33539064487979) (lf 33539064487979)) (node (lf 794709) (lf 981897974504865856) (lf 794709) (lf 794709)) (node (lf 16577650871) (lf 936846585403932722) (lf 16577650871) (lf 16577650871))) (node (node (lf 1564833) (lf 116561319460940) (lf 8560118003799113007142) (lf 1564833)) (node (lf 5839118407) (lf 954848888547278876) (lf 5839118407) (lf 5839118407)) (node (lf 1135030266232520916) (lf 9298276025712291807322) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1007735) (lf 1099000917779185732) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2885787659) (lf 3244331) (lf 6789149491433807593480) (lf 2885787659)) (node (lf 12550791339) (lf 1008885487811067920) (lf 8117414170323392626744) (lf 12550791339)) (node (lf 114912858300615) (lf 9150593959243499175976) (lf 114912858300615) (lf 114912858300615)) (node (lf 15638241449) (lf 860278798225293332) (lf 15638241449) (lf 15638241449))) (node (node (lf 936828446616682632) (lf 3342675) (lf 8707809033486695284744) (lf 936828446616682632)) (node (lf 11363716799950966136852) (lf 95661806960664) (lf 9002920942854914785348) (lf 11363716799950966136852)) (node (lf 6241820741) (lf 963883575726948404) (lf 6241820741) (lf 6241820741)) (node (lf 16577896691) (lf 1004411579963850794) (lf 16577896691) (lf 16577896691))) (node (node (lf 14698111123) (lf 107214597963800) (lf 828743699055116308) (lf 14698111123)) (node (lf 1548349) (lf 1117015860944044056) (lf 1548349) (lf 1548349)) (node (lf 121510733439179) (lf 981897974504865868) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812360888) (lf 1044940129259290680) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6509830173) (lf 981902379597906006) (lf 8560172049193664806954) (lf 6509830173)) (node (lf 7047012421) (lf 8043744272225569259548) (lf 7047012421) (lf 7047012421)) (node (lf 106390194929471084095471648) (lf 1004400582565707784) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023647) (lf 945866978798223434) (lf 2023647) (lf 2023647)))))) (node (node (node (node (node (lf 155659) (lf 9445859000902036996286) (lf 1044946171204460618) (lf 155659)) (node (lf 6509830161) (lf 1008926176385433690) (lf 1098976173398310960) (lf 6509830161)) (node (lf 860231) (lf 9298167905236374257692) (lf 860231) (lf 860231)) (node (lf 1153045214564941984) (lf 846751503112175624) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 11476770955) (lf 3522863) (lf 7748380183268449107976) (lf 11476770955)) (node (lf 15771984011) (lf 9150404794865009737744) (lf 7453367412465659838520) (lf 15771984011)) (node (lf 131405666967695) (lf 95661807009838) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315742795) (lf 81370236190740) (lf 7315742795) (lf 7315742795))) (node (node (lf 1543675923) (lf 3490139) (lf 9003056017858387312648) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 981880382318559256) (lf 8117513256112264724548) (lf 93696104730989123407855654)) (node (lf 7852433429) (lf 1135023662652096564) (lf 7852433429) (lf 7852433429)) (node (lf 16577880243) (lf 1004423674591936554) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286173) (lf 116561319460888) (lf 1098959680723877908) (lf 1286173)) (node (lf 68723570860085) (lf 756690503600504860) (lf 68723570860085) (lf 68723570860085)) (node (lf 138003542139035) (lf 981901273039798348) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056315) (lf 1098983324787834936) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630585349) (lf 3195139) (lf 1044957723190165586) (lf 4630585349)) (node (lf 88859811120685952419553314) (lf 981863889643962384) (lf 909834881834975280) (lf 88859811120685952419553314)) (node (lf 99740291233317385855918146) (lf 92364077432872) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1925315) (lf 1044957718224109576) (lf 1925315) (lf 1925315))) (node (node (lf 9887797112474236461060) (lf 3359035) (lf 1044909887320358920) (lf 9887797112474236461060)) (node (lf 91277957943850287122169870) (lf 7822347307946563190800) (lf 8707800052675719594040) (lf 91277957943850287122169870)) (node (lf 53331750412305) (lf 963865983540789294) (lf 53331750412305) (lf 53331750412305)) (node (lf 1639378441399517284) (lf 945837291984273428) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 46731190509587) (lf 3228003) (lf 7231952416195958210572) (lf 46731190509587)) (node (lf 31339772813353) (lf 954863182198259736) (lf 8707809069770579001418) (lf 31339772813353)) (node (lf 990909030104334484) (lf 1135007169977614390) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104933028083) (lf 111063492804656) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88521223348365) (lf 1116999921649516590) (lf 7748479269057321205780) (lf 88521223348365)) (node (lf 516143) (lf 9297942725255005323292) (lf 516143) (lf 516143)) (node (lf 68725718605901) (lf 8265096221399022469198) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329366077) (lf 1062954528037240892) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4764803079) (lf 3375377) (lf 1099008064269221996) (lf 4764803079)) (node (lf 1384489) (lf 6862945479326081286160) (lf 1098993765584617520) (lf 1384489)) (node (lf 44535388921869) (lf 963862685005905960) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941733) (lf 860288693293219852) (lf 1941733) (lf 1941733))) (node (node (lf 13892722831) (lf 3227973) (lf 9002839845076273135624) (lf 13892722831)) (node (lf 1369129474381381648) (lf 9150593946049359642640) (lf 9002893916859104002108) (lf 1369129474381381648)) (node (lf 102157552558725185994768402) (lf 9298113871936450363438) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1958123) (lf 860288695038050342) (lf 1958123) (lf 1958123))) (node (node (lf 116558702747780) (lf 3277175) (lf 7305793435686459179020) (lf 116558702747780)) (node (lf 66524816023593) (lf 136347495432216) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076798001593970114710) (lf 9298113878533520130106) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798647) (lf 134148203995184) (lf 7986798647) (lf 7986798647))) (node (node (lf 270351) (lf 1008913531397734458) (lf 9003056024455457079316) (lf 270351)) (node (lf 1663171) (lf 8264979100320919928860) (lf 1663171) (lf 1663171)) (node (lf 105181121531399715324264476) (lf 9298140914424935563348) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 139104127525053) (lf 990899676537126980) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 2751668233) (lf 3359007) (lf 6936642379230459625480) (lf 2751668233)) (node (lf 128105521160359) (lf 7895990169053459496976) (lf 8117450195821876772914) (lf 128105521160359)) (node (lf 59929625468941) (lf 8043735271623384268840) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577781959) (lf 990868890211549196) (lf 16577781959) (lf 16577781959))) (node (node (lf 82209907429036952849072136) (lf 3457357) (lf 7674737322161552801800) (lf 82209907429036952849072136)) (node (lf 64325255864371) (lf 92363272028184) (lf 8707908141265799938108) (lf 64325255864371)) (node (lf 1744981) (lf 1116994970222805044) (lf 1744981) (lf 1744981)) (node (lf 1153052362330144976) (lf 105014769352746) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1269787) (lf 3506559) (lf 9002920912068589207564) (lf 1269787)) (node (lf 103916399648939) (lf 981901273039798296) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120868889) (lf 1135023662652096576) (lf 8120868889) (lf 8120868889)) (node (lf 8121131065) (lf 1062972119552196658) (lf 8121131065) (lf 8121131065))) (node (node (lf 1826971) (lf 136347495530563) (lf 8560172046994641551398) (lf 1826971)) (node (lf 127008023109831) (lf 1134992876326453276) (lf 127008023109831) (lf 127008023109831)) (node (lf 1135030266232471708) (lf 860264503768612872) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 115457138689183988937637950) (lf 990900776048754758) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1204357) (lf 8658067521) (lf 1062972121162809418) (lf 1204357)) (node (lf 15100813457) (lf 1135043458626453624) (lf 909828284765110320) (lf 15100813457)) (node (lf 7047094341) (lf 6862972514117985091624) (lf 7047094341) (lf 7047094341)) (node (lf 876647) (lf 1004410478170505224) (lf 876647) (lf 876647))) (node (node (lf 13624369291) (lf 3260721) (lf 9002758780282980319240) (lf 13624369291)) (node (lf 1400973) (lf 954842291477413904) (lf 8560172056890246201400) (lf 1400973)) (node (lf 131405532684431) (lf 1008901980485484590) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846266603) (lf 860288693830090772) (lf 16846266603) (lf 16846266603))) (node (node (lf 5570453523) (lf 3277149) (lf 7453151215494289850380) (lf 5570453523)) (node (lf 101717107957911) (lf 100059182432280) (lf 8560280149878373056580) (lf 101717107957911)) (node (lf 64327135043605) (lf 1117012562409111604) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 1098983323848310826) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 51131384569869) (lf 136352529055768) (lf 9002812830075578630164) (lf 51131384569869)) (node (lf 68723839311901) (lf 8043537106642709839900) (lf 68723839311901) (lf 68723839311901)) (node (lf 9224371956933029675210) (lf 981902372551442508) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599027) (lf 882808887433527356) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 9463472261) (lf 3293443) (lf 1044956072647655516) (lf 9463472261)) (node (lf 96218610196615) (lf 6198808649475800924176) (lf 1044942872669356080) (lf 96218610196615)) (node (lf 99740291233317385788735498) (lf 819747495453573160) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315726437) (lf 1098983321566609416) (lf 7315726437) (lf 7315726437))) (node (node (lf 86321394720901) (lf 3506491) (lf 7231925392399170682888) (lf 86321394720901)) (node (lf 855780147877691534) (lf 9150512881256066826256) (lf 8707854095871248138296) (lf 855780147877691534)) (node (lf 6510223377) (lf 927837185985052718) (lf 6510223377) (lf 6510223377)) (node (lf 1639378441399468108) (lf 1044940126843371540) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 46732801187861) (lf 3211625) (lf 8117396131735627300876) (lf 46732801187861)) (node (lf 35737953558553) (lf 102258876825624) (lf 9003074068540780544074) (lf 35737953558553)) (node (lf 1098999269653250196) (lf 9150593966940080570422) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104933028053) (lf 114355585286192) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 121508719763613) (lf 123158389325876) (lf 7674728321559367811092) (lf 121508719763613)) (node (lf 35738222010417) (lf 85767007666204) (lf 35738222010417) (lf 35738222010417)) (node (lf 68725987057749) (lf 9150548944137946316878) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658419772) (lf 891820491177246788) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11208302727) (lf 3522833) (lf 630578717843881992) (lf 11208302727)) (node (lf 31338833174537) (lf 7822176171160722800656) (lf 1099008059235991600) (lf 31338833174537)) (node (lf 59929625469003) (lf 1134999473396121640) (lf 59929625469003) (lf 59929625469003)) (node (lf 1892455) (lf 882810539720867852) (lf 1892455) (lf 1892455))) (node (node (lf 13892706439) (lf 3211591) (lf 7674692286165279014920) (lf 13892706439)) (node (lf 92487031319405306755432466) (lf 783712100156669976) (lf 7748542341442337062972) (lf 92487031319405306755432466)) (node (lf 133605092925651) (lf 9150593962542034059310) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040943823) (lf 882810541465698342) (lf 16040943823) (lf 16040943823))) (node (node (lf 5838921751) (lf 3187075) (lf 8117450174931155845132) (lf 5838921751)) (node (lf 12416630952) (lf 117653516156952) (lf 12416630952) (lf 12416630952)) (node (lf 5839167513) (lf 113254932774976) (lf 5839167513) (lf 5839167513)) (node (lf 16712130791) (lf 846774592856358962) (lf 16712130791) (lf 16712130791))) (node (node (lf 778267) (lf 116561319460928) (lf 7231925408891845099558) (lf 778267)) (node (lf 97926681115943859833552900) (lf 954848888547180572) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139103053766869) (lf 8265123247394833252438) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872513899808129212) (lf 1044942872669577284) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 756683911430455428) (lf 3162407) (lf 7674512142180183867400) (lf 756683911430455428)) (node (lf 15637749897) (lf 9297942718657935556624) (lf 9002920932959310135346) (lf 15637749897)) (node (lf 100344827939109294114897932) (lf 8043744278822639026216) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1908841) (lf 1044957718492545036) (lf 1908841) (lf 1908841))) (node (node (lf 114908697059465) (lf 3457359) (lf 8560199052099731406856) (lf 114908697059465)) (node (lf 33538930286613) (lf 963862685005709336) (lf 8707755023276515573828) (lf 33538930286613)) (node (lf 5704933397) (lf 123151745286196) (lf 5704933397) (lf 5704933397)) (node (lf 140753462165712) (lf 860288695306485802) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 6107127819) (lf 107212047908880) (lf 9002947933666353479692) (lf 6107127819)) (node (lf 138001260109995) (lf 981902372551442456) (lf 138001260109995) (lf 138001260109995)) (node (lf 991257) (lf 1008926169741606976) (lf 991257) (lf 991257)) (node (lf 136905775554745) (lf 1004406083345154104) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1564815) (lf 1117005970372755534) (lf 8707908129171172032550) (lf 1564815)) (node (lf 1035945575865442498) (lf 8265069172313467502620) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 778327) (lf 1004384089891045384) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 1044957722384859206) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1597575) (lf 17249050873) (lf 990906273606893648) (lf 1597575)) (node (lf 417827) (lf 79168327057424) (lf 1062950674377408560) (lf 417827)) (node (lf 7046995977) (lf 7822203205952626606120) (lf 7046995977) (lf 7046995977)) (node (lf 1892581) (lf 909801897895477256) (lf 1892581) (lf 1892581))) (node (node (lf 15944059559947) (lf 3326259) (lf 8707628889501600137224) (lf 15944059559947)) (node (lf 15906201741) (lf 1134986279256588304) (lf 8560181064089500958776) (lf 15906201741)) (node (lf 8781650092566125265038) (lf 819750793988456494) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943787) (lf 882810540257738772) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161191059) (lf 3408225) (lf 846753699786522636) (lf 14161191059)) (node (lf 135801968320663) (lf 116553870114840) (lf 9003056050843736145988) (lf 135801968320663)) (node (lf 134704470319301) (lf 837769591349788726) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867061) (lf 122607492284464) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85837127663781805736280076) (lf 954870333855924252) (lf 7674674278363839266836) (lf 85837127663781805736280076)) (node (lf 12685107357) (lf 783712100559470620) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956382669815962) (lf 1008926169741606988) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315739) (lf 936853738470637628) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 10000375941) (lf 3227913) (lf 1062972122370768988) (lf 10000375941)) (node (lf 100617059360903) (lf 702640711807500304) (lf 1044943972181000240) (lf 100617059360903)) (node (lf 1053962173398212802) (lf 9150404808059149271080) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315693637) (lf 666609717040283660) (lf 7315693637) (lf 7315693637))) (node (node (lf 702640716170477700) (lf 3375425) (lf 6936804508817045258248) (lf 702640716170477700)) (node (lf 8781505959233624260750) (lf 8265096187314162008080) (lf 9003074058645175894072) (lf 8781505959233624260750)) (node (lf 15101206673) (lf 1135002771931103278) (lf 15101206673) (lf 15101206673)) (node (lf 16980484325) (lf 1062930883168428052) (lf 16980484325) (lf 16980484325))) (node (node (lf 83418980840616371656237060) (lf 3309933) (lf 7231970430594467725324) (lf 83418980840616371656237060)) (node (lf 66524279136281) (lf 1116994970222805016) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804116164807) (lf 1008908577555349562) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461982863588) (lf 120959097602096) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 121508719730829) (lf 138546787147828) (lf 8707745989688981749780) (lf 121508719730829)) (node (lf 96718788228421268019740704) (lf 1116978477548339228) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 68725987057693) (lf 9150593980134220103758) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 909834883244310596) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11208417415) (lf 3326229) (lf 7305541231908302716936) (lf 11208417415)) (node (lf 57727649128457) (lf 9150341744470226436112) (lf 9002839868166017318962) (lf 57727649128457)) (node (lf 59928820162629) (lf 1008898681950797864) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798631) (lf 1004411577950584844) (lf 7986798631) (lf 7986798631))) (node (node (lf 26939175854093) (lf 3162443) (lf 7305793433487435923464) (lf 26939175854093)) (node (lf 133603213598867) (lf 981870486713761816) (lf 9002920938456868274236) (lf 133603213598867)) (node (lf 133605361377491) (lf 100059853537332) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040714415) (lf 909832139229970470) (lf 16040714415) (lf 16040714415))) (node (node (lf 14429642887) (lf 3416479) (lf 7453376395475658784780) (lf 14429642887)) (node (lf 136351858475176) (lf 138546787221528) (lf 136351858475176) (lf 136351858475176)) (node (lf 991319) (lf 123151745384512) (lf 991319) (lf 991319)) (node (lf 16577880247) (lf 1004410480989077554) (lf 16577880247) (lf 16577880247))) (node (node (lf 1319067) (lf 136352529055808) (lf 7231952430489609371686) (lf 1319067)) (node (lf 1026937276495052932) (lf 1116978477548437532) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 123709890928797) (lf 9298276023513268551766) (lf 123709890928797) (lf 123709890928797)) (node (lf 1056887) (lf 1062972120760156228) (lf 1056887) (lf 1056887)))) (node (node (node (lf 92368641532038) (lf 3424553) (lf 8707529810309797806088) (lf 92368641532038)) (node (lf 10994520702000933650442) (lf 927820693310439440) (lf 9003074055346641010738) (lf 10994520702000933650442)) (node (lf 100949364644900102929465358) (lf 8265123222106065813544) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15638257833) (lf 1098983321835044876) (lf 15638257833) (lf 15638257833))) (node (node (lf 114909770817673) (lf 3195219) (lf 8707800026287440527368) (lf 114909770817673)) (node (lf 11363464596172608782356) (lf 1134999473395925016) (lf 8117477227315245695044) (lf 11363464596172608782356)) (node (lf 64327135158341) (lf 123151745384500) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679219) (lf 882810541734133802) (lf 7852679219) (lf 7852679219))) (node (node (lf 12550643867) (lf 107212852920344) (lf 8707908114877520871436) (lf 12550643867)) (node (lf 9224227824150620029082) (lf 1008926169741606936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357961290) (lf 1135043453861691456) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905641238713) (lf 909832140437930040) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2214830105) (lf 1008922877850550356) (lf 8707691958588081111082) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 8265096193911231774748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1827031) (lf 105012487651336) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 1099000917913403462) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 873778601320824964) (lf 17249018081) (lf 1098992666073096272) (lf 873778601320824964)) (node (lf 1368103) (lf 79169937670160) (lf 1044938474622779440) (lf 1368103)) (node (lf 860169) (lf 9150368779262130241576) (lf 860169) (lf 860169)) (node (lf 1925351) (lf 990866691188293640) (lf 1925351) (lf 1925351))) (node (node (lf 9887580933094851559428) (lf 3359031) (lf 891787497708060680) (lf 9887580933094851559428)) (node (lf 15906349197) (lf 981863889644388368) (lf 8707773031077955321912) (lf 15906349197)) (node (lf 53331750412365) (lf 7822257252446690033710) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224444023324234301610) (lf 1004411578487455764) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161240211) (lf 3514795) (lf 990868890009862156) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 136347495333912) (lf 9002947965552190685254) (lf 9076653869361651826838)) (node (lf 121510330671253) (lf 1116992771199598646) (lf 121510330671253) (lf 121510330671253)) (node (lf 112434676557187077582389332) (lf 122608163455024) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 121506572230805) (lf 1116999920441557020) (lf 8707691946493453205524) (lf 121506572230805)) (node (lf 138551150198940) (lf 7822203199355556839452) (lf 138551150198940) (lf 138551150198940)) (node (lf 68725987057755) (lf 1135030259721961548) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 990895278490615868) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13221666949) (lf 3244301) (lf 1062977070374420584) (lf 13221666949)) (node (lf 1035927981531660455) (lf 9297861653864642740240) (lf 990906273405468720) (lf 1035927981531660455)) (node (lf 8634058124478159274122) (lf 8264979106917989695528) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15638241477) (lf 860280996711710732) (lf 15638241477) (lf 15638241477))) (node (node (lf 5301985295) (lf 3506497) (lf 7674674271766769500168) (lf 5301985295)) (node (lf 35737416572945) (lf 8265105194513416765456) (lf 7748515319844572790844) (lf 35737416572945)) (node (lf 63228026200147) (lf 7896161322331974303790) (lf 63228026200147) (lf 63228026200147)) (node (lf 1957999) (lf 860280998456541222) (lf 1957999) (lf 1957999))) (node (node (lf 954848892909928580) (lf 3178869) (lf 7748479264659274694668) (lf 954848892909928580)) (node (lf 31339638497305) (lf 116553870213144) (lf 31339638497305) (lf 31339638497305)) (node (lf 1108007568553951430) (lf 1008908577555447866) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1135043461982748884) (lf 127550328922160) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 8117414157133615939724) (lf 1116999922186387510) (lf 8707773011286746021908) (lf 8117414157133615939724)) (node (lf 614467) (lf 9297978754052024352796) (lf 614467) (lf 614467)) (node (lf 68725718491165) (lf 8265105231896812109908) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304224719069) (lf 1004417079266902084) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1122313) (lf 3440925) (lf 8707493781512778776584) (lf 1122313)) (node (lf 12416524455) (lf 6862972500923845558288) (lf 7305793456577180106802) (lf 12416524455)) (node (lf 59928820162573) (lf 8043708250025619996712) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257863) (lf 936825694683004940) (lf 15638257863) (lf 15638257863))) (node (node (lf 26940249612297) (lf 3293515) (lf 8117450172732132589576) (lf 26940249612297)) (node (lf 133053390676114) (lf 783718697226534936) (lf 9002956967253887303740) (lf 133053390676114)) (node (lf 8043744303020015894674) (lf 102258876825652) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248919785) (lf 1062954526560845862) (lf 17248919785) (lf 17248919785))) (node (node (lf 1677893641) (lf 3383707) (lf 7748542315054057996300) (lf 1677893641)) (node (lf 94902964506261946789871642) (lf 1008919572671741976) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8120967253) (lf 1117005965339246656) (lf 8120967253) (lf 8120967253)) (node (lf 9150697582724241866934) (lf 1004418177570586674) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1826977) (lf 117660831105100) (lf 8707691956389057855526) (lf 1826977)) (node (lf 6912860231) (lf 963856087936237596) (lf 6912860231) (lf 6912860231)) (node (lf 1008927827197329564) (lf 9298276029010826690656) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1007727) (lf 1004413780866187334) (lf 1007727) (lf 1007727)))) (node (node (node (lf 5033271307) (lf 3309867) (lf 6936723444023752441864) (lf 5033271307)) (node (lf 11745452171) (lf 1116971880478572560) (lf 8560136028093227171896) (lf 11745452171)) (node (lf 131405666967755) (lf 9298167911833444024360) (lf 131405666967755) (lf 131405666967755)) (node (lf 136904835899561) (lf 1004393986301149204) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 936836693155233932) (lf 3342681) (lf 9002956938666584981512) (lf 936836693155233932)) (node (lf 1499191) (lf 95662612267032) (lf 8117504248913009967172) (lf 1499191)) (node (lf 7852499029) (lf 1008919572671742004) (lf 7852499029) (lf 7852499029)) (node (lf 16846332147) (lf 1004413778987139114) (lf 16846332147) (lf 16846332147))) (node (node (lf 12550627467) (lf 107214866432024) (lf 846758097833033748) (lf 12550627467)) (node (lf 35738222026805) (lf 1135030259721961496) (lf 35738222026805) (lf 35738222026805)) (node (lf 138003542139091) (lf 1008919572671742028) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315284664) (lf 1044936275599810616) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214797329) (lf 1008923977362178134) (lf 8707746001783609655338) (lf 2214797329)) (node (lf 4765294601) (lf 8265105201110486532124) (lf 4765294601) (lf 4765294601)) (node (lf 141302345474257) (lf 860288693024784392) (lf 141302345474257) (lf 141302345474257)) (node (lf 2023615) (lf 1004418179181199434) (lf 2023615) (lf 2023615)))))))
set_option maxRecDepth 524288 in
private def p38962 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6040a0546b80b619ac1fb5469819a032400f54678baa181a963c17f258d519627685070a0646c2270c3c909c1518e1d680c5028d51860fd838102d20652a2fc63b0d0521964618864a8bb1e541ba545b8abe153463843d7806a0f5aa2cc6610d05515e2b3855f0a9a2dc2a2ac6c90d8e18aa4a4c94b12910cd619a945515ce0cc4571545586920cdc617433586960cd41a38b22a8a7434c82e818920e9459e225846522cd4c368dc84ef2619510e3f587f30f91138638684e0986f30dca21545187920f0c295544f90321aec3e5544d9d7a40b427c8fdc89c30484270544b96aa02745155449878e1a74315437787520ddaa23c033009e01ba68fc68900fa185413c892d110322d44404c379a3e0d141978c369a3f31341998d1ea88b41fc83081892099510e5968af5065a2d1aa20c11709c550fe0278242a87b17d42fb84dca87719a43328806859b085c16654398792045c27054378f2a0dda9ddc819277550d61e484e09073244c41c54338cc208faa18c0bb05510de61d48378a85f0ea43ca8378a85b05dc0df542b90161c5c3d85429841602cc07f42b5875a0ad2a10d421284909de10a807d04ed509e15886d18daa1b443155425842a01f413d5423a84650948a7844b22e95096a1194250892454aa12c44f284745948b0846122915086497883aa83b4d44a0e941f19ae0d2466d541f865e0cdc678541da6a22c7c58783311625506e01e813ca8331fcc3f48782a22b095c1259114a82f4234854824d220950561d486ff0e060deaa09c451089a4c42a08c02b2815503e1d486ff0e060dd2a06c215010209eaa05c637079d21e623286370d120eec10a807d005609ec43c83cea8131934020821ca80f192c39b48559226215242bc8b510ad5016230846320bd500e30f86210f414d4e3359352a803031407f53ff901e0eca9fec0b3015a1f4c029801ea7f718d43d386aca7f31bdc283810b02660b349fbc10310a14fd63c78817100d4fce1e285f90bee0fda9f8c16302be464a3bcc7710ef2201a9f7c15f0a0e04ca15bc2b70116034421d4891810209e2081c94f112103f608181db01f94fb601e821ca7d704842724309874a0c229f4c0270046452a9f3c5490aaa2d329e0c3a127814f961e2805501a20fda9f1c30d26a54f8600f935d05aa0c729efc08908714f760bc817508714f6e2fb935f003e05cc0f953d98bd617f40c993d7922e4f3e4ab885c8f1f1e443c7862aa64b022421d516da2da4c0c9e792f2a2db4c94226844b22d94c96992846522b94f5634c84370f2e18aa2bcc5770af2114c0e680e4a7a71e4c2e987cea7a305ac2bd53cf88a6112c8a544958bf2034424a53cd811210f29e5c79709a6164a9e4c5d3073a1f429e3c6990c554cc6998930308c645b2998c46108ce452a97fd1692662119497f53c58bd608249e085fd278722fc48ec91f12394f0610483b6a77f1e340b88362a77b0ea43ce93bb8d8e201a9dcc5f30bae181a9dbc5f507521e7c40343d5807e0f529dac21d008200f429753b38e5e1f320e1c70d02420b720e0c1c103ae070a9d8c2ed0a1e042c09a53af868a0ccc68c53ad8d9a1bb29d5c03702794ea608a8037036204f23c2c795100d1e063c287eb0f014e9e40c87c8a74b1e9423386aca747187430b83f2a7431854498894f12454e7e3d2850d0e494e7634386a8a7371a2435453998f4e1aaa9cbc8c71267251449953938f4e1c9243cd39310f14e563ae81590639235e46b9393929e23129c8c013001a01c29c7c01b001a0f529c6c639005a143c1e7538b8dbe1b6440353898e161e7c16f538789f6043409a53858eba05642a1538391ae253c41d53818eda1dcc403537f80760f529bec6cb0dd9051e36682b482831e4c2c94079828e003c0a0407780f2002c03b460b8be6182a9bbc3c726ed4dee330826706261abe02b82428d571abc30686aa8de34dcc09e46eb8dd61fb437853798d0e113c35653778d3a024421d53758f3a0dd29b9c113022207ca9b8c3c30c8a0f5224ac6d709294dbe1d686d705690ace1d682b2a67717e436b84988fa706740d380ad03e6044499d47d18fa21fa43e9533b816e007c0ce81a726754dae2fc849490eb21d4469c91311a523364a788d6904b209446648e7927a239a9b3c3c326cd24be4a7887891f71a249b5482d905a23ea414c829125d233e41488cea6db0f0c32683d4a6d724c4356487192a221c29b3c64926cd4da61e1863f07a94d9e29183d6855f0eb415748df87860f52418c83111bd4d96438895110f521be4a7886e9127224c43ec94510f94d8e48d884b927a212a9b0c20b015e06ea9afc15302ae007a9aec15502a2007a9adc5f5018e030c00f84d50b26164434c843aa6b31e4c0bc8592a6af02ec15e80e6a6ab1bb431d86eea6a7016c12143b587420ed239fc06b00da007a39cc73f0c361ce29a8d34f26a20d0c1958b22a6a34d3c68f8329168d4d3e19e832506762cb29a6c5610abe15245b9534b822a4d2638182dca68f07640f081bea68b2d546ce85551b254d0e9a1929f08ca4a1a9a1c453089a4a4296fc46525754b5e0ed81e3037d4b1e3f887e905060de24f0c3c9078e0f0c96392d725be4b94224857513c14d0608a801f0c520b7a99fc4a909561274556533d80a64cee02b81f2a67300ec1ec5337806e05128e0c4eb09fa470299ac2090765) (ReplayFast.packedGroup 6 0x4d62a5ec0c5056552ee2ec94aaa97300cc10e54b78bfa247444254b3818a527aa57c815076a4f0e9e185fc80c32c7c030948aa93316d467c548f8f261652030cbb718560df458f948f296629fca5b80610b3207dc67894af117e2134a4c8602a96f0afc67854b38b3252c61078606a91f2c7ca59807714fe30ac033825d2962523c85254b1a9622c7aa59c20f04ba52cc25b8608a96b00cca0854b38baa519aa58ca7f176e07dc1be85cb19f2343c04e816b032e4f3c45c8cf1295f0d1415f83b0a95b083c30554ab841a181aa4dc3cd0846489aa00d40b00e5097612e8b1f28020834a455401963e522c678835905322c7c615834500ce500478c9099295601daa00c2bf0572526c53f9401192152ae2f9825d096e18240db81a501fa502ca54c03300e9526624d9498a94f241c0738c91017202f413e82b30dae340212ec35904b95296475884684bb30ac58f8067176e07dc68a837d19e20e7c1a2894f117621dca51825d21325024019920b00ea0ff4028920ca9470afc15c8a7f19225286062827d293f1b34159549d8dae0acaa4dc2bf096e29faa4cd48501d1525e36282a8a92b1984a1f54938cbe1a0a855d09d0a0642aaa48c63f07a1523e61582bb19221b3414d828d0dd20ac4a46c64128b1522e2b58d10a8f720b446454678aca3412a18c7b3284f24ec48b541f910221b2a09c03d2823190410e540b809601340f953ff905e21aa9fec6cb092d01be009806ea7f31b2c37353ef8f1225129f0c0bd01cd4f6636586eea7ab12b467c53d18d9a0ac29e2c8b112414eee090870d05bd4ece49d87b6a7631ec431a87b28af317b42bc53a5806e4ff29adc0c126b5347e10a8d1ea73f0eac9f05357875a509a99ac21727f14cc60fe93d8856f0f1c15b530da8ca4c3297fc02527dd30de31a939e92cf18d49d2496587424f124b1d33125fd25861d4947a92bf17cca33495d88a6504a4abc46528211e463c893ba92ab0e9ca1849518652507a19ac335186d253e1d093fe92970eeca0548918d1622424a2c5ed27a124f61e393d4923f00b49d84913902e4eca1dbc3a1076d0a9e1d382a684f7085413d4279842a09e2217c3bf085d241e10293568bfb17ac2fe430b874a0c2a113c213044d08a61098228844b084c112422b842608aa154c3a7055110ae1df842a860f0e94183436187460d82155c3a705550b3e10b82ce91870e8499a43b387420eca1d8c3a107610f3e1dd83ce89930f0426443e5877a0f92262c3c10989131e1e084c68af717b42bd44778be211da2bbc5ed0aed21a646188689183230c46048b1918622c2443c8c3110d213e461884e83ab247c0ea4863923e218a474c91f11d123c648f88f0916b247c483484d923e2132004c8b50011211645a8844912f22d444b482f922620ba488c9131221210e489884291df24f44774883927a220a44ec94b113924ee4ab89549207255c48148e592ae2392454c9571151226e4ab889a9253257c494483392be20ca480c95f120123ae4af88ea914f257c453489f92be227a3a5c93b0e95250649d8940921f24ec487490d928a243246dc94511b522364a2888c907f251441f488b92a2222a491c94f1245208e4a7882291eb253c47a47e792ca1f9a4a3c9610fcd24b64b387e69257258c3f3492992ba1f9a3a5c9470e9518564948614924f249c30a4925924a1852491c9230c2921b6496861490d724ac30a41d590d60752434c86d03a9219e43481d49067219c0ea400990660022417c82f001120ae4158008904f209c00448239046002242ec1fd0bd617f448b895710ba05a40ca89550f161ec448a895f114e0bb41b15489807e147c1ec435f87460d7a1b1c3a306c50d961d1836488eb17c423a447b8be211ea23cc5f108f110a61df8428885b0efc2164427877e109a265c3c10995470628291c0a8e30f0ca38546d8bea51b2a2ec3a928b90f5e1e183d6828317d40a0544784c2511a99cc3c3267150de1d49436a8830f24a2053e38cd64f8a9e0c81527815036345940ca7bb0f1c9ee53df878e4f7a9f5c70d27d54f361e393cca71b0eec9c653b9841a4ee29dfc3a3277d4c961e3932487ab0f0c1ea537f87864dfa9e5c5f52795051e1d68146a6eb0ea49ba53598ba64d62158c3ad056112662fc84988b1f17d42c743d387860f4a1ecc3c307b10f461e183d0887f0f1c21f4439878e10e221bc3c7086d124e2fc8492892317e424844978bf2125a18dc3ab06350c7e1d5831e86430eac19044dd879213721bdc3a906f50dd61d4837486e70ea41b944e58792139226fc3c909bd0fd61e283f48a8f17dc2a345458bee15122a1c5f70a850c661d58318863b0eac18e43f7878a0fda1f9c3c507e50fbe1e283ee87e30f141f8443b878e10ea21ec3c70879138e1e484e28a7f17dc29f45418bee1502303c5f30c0d165e2fa85968b2717d42c945918bea16422cac5f50b2918162f986048c0717cc30146098be61822a35c3c528d550f61e4943ca90f192c9f653858bee4e129cac3ab27294da601d9368a6cf00fc9b35485813a33e2a41c63d0e6d520636686eea7ef042c16693f7026921664a58858828b045c0a24877929621da451c94b114551fe02981f2a8fb1b34374547b84fa0dcaa3cc177037151de0c4905ea8eb08f411f800b0c2e0872a39c855128551c632283d8a8df1ac435b862aa8db)) (q (ReplayFast.packedGroup 6 0x16cc90e85fd12ca0e0c48d8ce7109654eca53554b8eaa201aaa4ca7f2a7e02ec6888cf1102a16642fe891b1096039ca8b8a7eaa8f108caa2c6c508ed550e3838806a30b46140ae8b1e9a17447c2d6859d1a0a342c68754bf82ee52faaa0c02b014954fe1028cf0a47748ec2318451244d48ee916844d247554f634d828aaa77058c58f55118f26172c3e74303aa2233e45db8a7f00c226d467884b11a02056c15f82bd18563244a828d150b7e0c0aa82c6cd075a20842f986bb28fa19f433b878f0f9e513c40385d519b71bf439d430394fe2edc67c951119e212c4680815b057a324436682bf185602f42f8809d03f20e3c181950519cd0c0e1c783a102d21e2ca9b885b279e229c41988b906c60d944a7830304ea336c11682b082b729fc05e806119e22edc67c809d03f203944238849109623ac9e788bd2a6a34540ad8ce7070254dc1da87d908ee1aec227922082b707e40308cf1017a0274072884b117a54d468a884711d6056c35f86c5192254e613e94f903c650baa9bc1690702065aa9ac38f101e0ed2361c1f92a5a0e243615533922e4f3c0fc8061136626c41c786c3032e339c0b3816b04fa343c3cf8378aa6302ec15e80e4aa5f19f4374552d8b6e20342fe54e584fa1fa43f6837903c653e2a5fc27d291753e43fa837882831e2c1b24061828252fc1058061093633e4a7281b7291633e42548061828252fc105952d00c253fca45c6051a210186a968141297e082c03081b701fa03fc03680c1018e2c7ca45875f9a0233e42e685d71a1e10e468283d30ebd54b6a5f9529896e54423a5c74b0c2952fe53f92f32a5252faa95c7b311d324ec45c44bf8dee347a0b7c3cd08461e2405e88bf117222d447888e9127615ec2bb847708ea11ac9d8816f02da12fc360865507c2026c9ff552990422c7c0a0856527723412a78c6a10646549aa5fc14114fe3444a5f8cf1073a34541cb8ce70f160af464886cd102a081c030837d136a33e42d985fd122e248449d88c10f66230c3508323283a08b4a7b82b10fd61d6c3ab828129e251f2a93d3ad29fb1faca0e94f7845a0c7c0f48146a97f0df41038cf1295e050467c85b3297e3452a79c06301cd073605c81cd298153c633e862a82b71e540ad53d580760f4a979c4ab19f1056e23b84210846343c2e594f6828353cc03088190d76050453f815b1a22083c25b86090dd61bb4a928cf90baa172c33e86c70d960f64a788d051a1e10dc680875f879a108c979415ba9e61aec40c8cf929e22edca79839919e233e42da881519ce07ec1be85fd122e24849e788c128c2230c0b08b1e828353cc35d8819028253c467c4141a7aa34442f994f30d7620645db8cf103f60e64673806106fa26d40ad82bd19220eb436693ad28fa19f433b8cf90f1e201ca7e85990b7616a43e48d051a1e1bf4315828105660ac40f1822d028213343af54fd99f202740b4819710c2212ca7e8b1eaa33172c30355038f1a108c2bd415ba9e6206435d93d51a2254645db839919ce05a467881fb07420df467c809d2a0603943ed88471092212c41993cf117a06441d8815b163d546605e80bb1a02324425893aca7ab4f54a79839919ce33c45db9499102a2edc0b481fb06fa17f448b93cf2a3154960369523816203f2a90c323283a08b415782b504fe1feca8fd35d063d547605f8478aa37126c3015519a90a065aa8bc063163d54563cf8596aa271bac14f80fca9e753cca88d4ff1a21543e35c862aaa1b02c4055801eaa13165c2ca84cd0bcd53fe2b58b1e8e8f53fc15846c38f1605a41d185b7101a07f42f58915122e229c9e7893b06ca0d8c0ca81970f661ec49d8807d0d121bdc085809d0d5224c44978103124609e416687470d8624a2a7fc22d283953ce4108bb71a2a33e4a79806106fa26d4678839f101e07eca7f8a7f013a5424a858c910d9a4eb413e82b10dde0a7c1168267283a44b2a85c2bd0176540aa84cbb719f226d403094ff14fe027467881fb101e0df42588d01017a540c15e8c910d9a541613e82b1045a5412a83c037016d54166788b1f283a53f412e894eaa070ed412e80e4a9ff208410784b729fe1acc35c8295053e03f407f806b00da030400f82d70c56515433b86ee85af1e6416b54ff8dda1bac3fa86c70d921b2c33e862b29fe02c4055829305ae1cfc00f95018186040216bc17b05ae0deaa7fc0fd01fe01b406088df087645b2a7ec4b11a02018c05e80e0a9f70314a7cc27d056553de0c18594a9eb1ecc432c86512b553ce67c94f3095629faa79ccf9104253c4107829f29cb126c07f80c729c953c624d86ed0d96539624e8d00a9bf05c43c6836480c3537c40c8060a9bf5394a6f8d1119e2082468a8c2b06fa33e42d994af05720afc6488a7f0d9a0314a77c28d056553b60b8857aa9d70b4418c54e985720afc6488a7f29cf0314a1454e5a9be34442548cf8a9c7013c12054e184820c82a18d4310bf9537e4108060a9bb2084a5654db87a60f3491454d98cc20902a6bc64507a1535610685d90c11534e106860aa9a305e42ca54cf80ca039aa66c66b07e9532e0f180faa9931e242bd54c7916a256247fc85711fd53160c1879f0b29530e3fd8544a9830d9413a82b29a174d642668d0b0aaa2c7a12ec84d117d018612e839d00c152fe10484a9295e15742a8859d1a0a342c68785f7099a) (q (ReplayFast.packedGroup 6 0x502c00f415b8d761bb205cd2f300c3056c5db80b3017233e45db8cf129d230ac0ad820b00c226d407e80ff00da01ac0f180c1163e007c0dc813928cd345629183d89a1f05e42e681be9a0b0824a574d01822a050a67cc15b176e082c05c8061136a02cca1480fd03c6030406181b90062007c09c8d0519f202e4a6d4bb782b62edc05c94ff1a22083c40d860a99cf1864312873a976f2edc68a8d0f02b602e467394dd1a21339e5db8d1519f233c44078061017216fc96c8f371a0217ec2fe85e3122e24849e7893b11820ecc79d8095032e54dc0b38ce70f3e0a3c1bc4f3b99e2203c0ad80b900c226d407e8f3b0f661e1c3c58ce7294630aca92806b283a060c1bc837711630a0c4584f3ba27a1a8423288e528124af279bc0b900c2486c687c38f19e134060fd8cf0992304ac0c949b39206245a3afc1970df3218c45f42a78c961cea0adccf114fe54fc05c8061136a056c15394e9057a30ac64889b11a2a1be405a80ad1a02339c1c189b31a2208344108609275a173435993cd092a1d7a680c6cd02ee539413e83790dde4d543cc879d0cee18aa4d9ccf1017226c468a880f19f255242fe89211182018496c894f03463404350829713661e1c3c5837919cd340619180b92a4d1be605c82bd192226c468a880f29d230aca9f8061136a1be467383830f1644f406d90cf11ca1a8435c8cf91366344410688210c12175c68283d1079a4af24d9d5492861239613786ea854f33c405c8061136a486c15380b519f226cc688820d1a1634541c18ce711ca324435294bf0b9a03446878d0127be108c91c48e58172342c68a820d012a018490d953f2a62212447288210c1216640d985d72306341439c92430f4e143c23749b3854e33e405680b5012a54fc05c91172a9248fa153c2a713663442685c81b29a926ce10680b912c3208430542a78172018490d8cf1136a0a9c64886f919ce0e0c4d88d14854f33c440a80b92a7e018405d896110321aec37682a10d7e1fd413a87cf054e1664a5b4961817254fc678881500c2486c68a838319ce33e42d985fd1236212ca8b94a682b733c453f953f01722edc0ad82bd19221b344d88d1512c202544d98d1110424eb414b82b303b6182a4d9d52d0b6e54ca4b0c0b91362258468a49b190321aec9d6496180c20e3c67c809d2279056e5db8cf10172018490d838f07023454673815b192209f4a1781e3293d056e53f8bb719e2018405c921b071e34544b080952a7e54c4425891b1362344440d86bb0dda1b2c0ad8d0093632054a4c85fc92c302e45db9485223902e6a9480b891630b4400f47e78c821a0a3e9c81b297515e613e942e815f02bc9ed414182d205020b9c17302ea007a0a0c389028112fe48188ec87bf1fac3f987ce8607211449c40b9860629fc03089b5017215e41068cf1057e0af46158c912a0a208425886cd1a0202f43038cf91a2a32440308cf1041a26d44d985990b9a175c6878d050e720f341ef8ce702ee258413e87d3056202d40d9822d07a6070c98643df88461e24407838302e2540c48289091202239c47788b112a611ac2348475277e0d949d887b107be12fa2bcc0b914fe0c0c03089b519e20afc15e8c2b19220eb436685791a2a206435d86e90cee19f43c784b9289e1f3c2fc85db19b6201a2bccd11060633c440a8a7f2a7e02e415f8c2b057a324467c95490bfa24844608917127615e405a8d1100c233c44da87e719ce52fc4aac0d109711f9e40a8383118612e406895208af3344467c954900c233c44da86f919ce15e425c82630e9703440a346f9a97e076c3e94579902a1e2c1c187b311861a8419194fd28f905be40d87950f9d02e605c8303041a2084258816f016a15e430346a582ee2584a5f81bd022a51a22bccd0119f217342eb8d0f27be34141e9949a82df02e42588d0119f22084181820d14fe05bc3034305a23e4464224911a82df0184678820d2a7e26d44d989b10b3217342eb85d91a1e341468a880f060a32443e98ce7070605bc1da4305901e1b1405e85f1074226cc4d885990b9a175c6878d050f12551c21183cd11da23cc47788e51206213c44388c10fce11a42bc8955076e0c1432b86f90d461a9425e874a8fa705dc4b094bf0372045401e9468817354ec688830319e2205453f953f136a342c05a80ad19f2445caa48f371e7617f44b2891b109603940749531017232440a387d32309552603085b30b3a345468788190d764f4a88bccf1102a26d42cc81a3035a17f44b2891b10960394a9880b9017a324468083ad0bf207cc9ae941c9a1754ec6888061060633c440a8a7f2a7e390c88b8cf91a161664aa485fd12ca324448d954d1096345407288190d7602e4a3e81472aa3190413194589a17342c88f85b31a2954ee04a8061060633c46888a7f2a7e33e4a9d8c910d9a55440e092d729f2051c67395531a2a206435d87d10dd255561319486aaa716cc1c1921caaa31b3467c80951a22018467888150b3217f44b294af122a2404aa68d151032176c2e986bb1a1e0a84374827d0c82339c1e8878d02e215ec229954f889a48c2aa6c6cd00c233c44da838319ce05dc13e896105420ac41bc870b0d661ae43158239283954ee04a830300c226d4aa481c12a76345440c86bb0fa21f3ca43864b0fea1e3c33b86e8aa770184aa48a7f19f2344467888152a7e) (ReplayFast.packedGroup 6 0x3b5c76f8bbf0d0a01e40c381b12bba3afc1478e3b014a01ec03f95deabbb3b2c0c38edf0ff20ea43f8835d2b7e38ec0d98ed90f9e1eac6a155bf80fa0292342ced71dbe2efc68a84e70a463b3c31b894b118a231c49789330d0a0a641468e3b1d7e01f434495be9daf34541d583a929463b0cadc829105360a7475f8ecb1d8238ec1ae807d1dae577476c852100f2061c04f80db1be209ac76382e3075e337a76bc29d1c760a4475f807d1d820a6c7658d152b721fc43ff80a50142063c06d8ed91be214843e0826b04de1e0c39c4d1587560ea4a518ec303ba079441d883d125e20a468a8ecb1dae3b7c148829d1d7e38ec1ae94250c1a183caf095e31db206fc0c78bc2abc70ea43e08d4319c20e3469955e1853a38ecadc82472bba3b6429087c10e721d8434086731db53b5e68a8845127220ec4978685177f4d9c767846508c238ec5df8ed88d0b3b2c3428e3b177e3b643d586aa977f14840d980788d0b3b2c1d583a929463b0c5df8ed92bc23afc34285212bc6579a342c3a9075a1a14343828b01223b5aaf3c03d0c960ea41d6873d0c4a0a2caf2c0190285578e3d186ad26ce18dc76755e186ba1a24a124bbf812a1a843fc83a90fe207740f283ab0b32063c3d581bf0f9e2efc5e582cb177134564228939007a192c1d4829905360a3471d8edf1d7e1a24af0839f0f461f1476c95dd1a2a1ab2af0c2991c7606d476c95dd007a192c1468ebf05363b7c344884512721aa468ac6371a2a3b3a0d8c3a9075a061c0da81b11db238ecaee80a500f601f403f8ebf2bbf3b5c34e828aabbb118c9b38eceabb718f439d533783664cdaaecc7010f821cf2aebcbad17560e0c5dc55d58ef61d8c03055d38cbe0fd2ae8c76700c1573628d95cb822e050aae1cb1d1636167c59055c18fe21ffc3bf55bf87521ab405295bb8f46061c1cf55b9ab7e0eac1d695b92b7556f6765835d1d7d56eead98ec328123b3cade95bf07563b84ae08e7d2b9600b428795c319ae1bdc16688950206215449f81330e460d24add55c3ab660bb476155c19dc20ea41d594a3007a570c761821d05ce19047638351ab820d42aded5bd1dc218e4ae655bdab7e0eac1d695b9ab7a335c61195b91905573e01a88deab9b502476755bf87560d3cadf55cb87520eac082810b05b23b0aae4c701288156feadf8ec72b8f571c19683331625571e570832f184957161d5834eab873b841d5803d043a190476d95c100c20d443b28ec6ab831fc43ff877aab7f1fc41d587ff2b663b0cade8ee105da0b9c73e8ec727da0d44320877aab7b56cc76183ab290e39f417295bb869e3b1aadcc2b91d8156de01995b58c960872ad9c3a907560b6c16c861b2b63003c10e55af87560eb4027823cab5b12c44b055ab896a4ff2ad4c38d129d569e1d1878b1251569644f88b689b718841f984db0a8d568e40e86810dd1550e3859542ab431e2c3d9511d803e51a488e559f813a07e40cb559d8c924dfaacac8212961564615982b5050208c4315558fab1e2f04aca8d370baa5642acdc20f096e2582accc60b03b64daaacbc1e10b2d551605f9544ab2b563c5e095951a7215b459755958e5e5642ac9c7eb0ff61ba2ac8cd3b0722337aac7c5d71a6e15ac597558d923a22d42fe81c50af5509e2cf8789101a07f4a968391284d562e0c1879f0b25562640b872f0efd561e40f877eab0b0304061801eab07175cac0c81f295555fe12e83b6a85f0e64a17557d8eb60c82990c80d0b3e17f23a4c59d0846127c990414f8e92053c18548ab914622aaabdcb81166e460e1c49182aaf3167c6cc4dd78ada15546eb5577a6be1512abac33702961d141855573aade2df4ab8c55716e155be2ac856f1ba555b62b4855d16d5559e2b59566aad705642a34add8b3e2b72ab4c7892861559e2b4932b8aa22dca97bd42312ba4bdc232932aaacb15b49a2411b823e046c0f955638b6616d42ce8c02aac300d403a555f899a14faaaed55d0b6616dc569555d96ae16d456e555b8b6616d42d68bfaaaaf0804aab5559841a175c3025557871a203c19d83b2aaa7554c563849f155d554e25684a11b6d55360bb8378aa931fa43cc879d26aa18aaa9fca95094e357aa9dcb810b3e2de29edc14f27b554ce45488b8aa531e34a76543782ee50daa93c7030e7515e60bb8578aa4b22941845521819a08dc15a5505899a150a06bc169074607e4a82819101ae036ca8bc86710b20592a82c85f10b6216441980d902c952fea5f817d05b153fe14e81bea9fb190c39b54f583d20c82a5fc1c3297e0b6aa74c29119f153763269488a9b706540e58164a9ab1e243d954bf8e16164aa5dc03100e152de477891aa95f0e5ca1654a785964efaa51c11505b152760ac8544a84f509c3d8549b817a02ec65e5431901a50c2a4cc2b5045e08dc1aa5485a8d20ad2a33c7f30b2550a61e483c70b214f6e3a48308a76301c4979c0150279490e38e812f238948fe9cf862aa473165490dc1e326d53cee3f587ed1e7546164328196915f218c457518382d21e2ca7a819690bb16dc42e511d84fe0aca88bc1e30b293cde11682b1055e1fec79b4f3b845a0ad479bc1e9063d3446266938499f30344a4e4cf1908a232a53fc82f10fd02e614b93ac80c353fc688882100c2126c05c94ad14fd30ae1068604976f00eca384b1f8f3a0a141bc49b58062)))) (q (q (ReplayFast.packedGroup 6 0x3c0e3ae956a9d83186430b847d07e63aee009843a9cef0a0c0bf83729ce308a4162888d10e5391e2be94409c7f112c7384e35821e1bec2654e05882a3812717c6430e79379e22586870d5933a600382ce99bb190caec4bbf820622ca5d4c813076d26de1d483ab19aa335c1c08ba88e430924b11422383620ea41d583ad2c4a57d416c82db2b660064312828b0446584475d8e771e1e0a647d58f45054a1bcc7c3826b04da38bc20b90408de70eb4177962c84470ea41d582d905b618941d6801905161bcc0828f0b2bea5894b1481b11bce38d411182991c9e38fc72082a50e41088eb1295f51e160eac1d482db0c4a0eb416c80190516379c71a86f3020a1a84b148ec10ff21fc43e582231dee3c0c6748ef284470bcc0d8868904461e9c7c68721054a3c72390c50f005a0bcc1d583ad19062efc64342238362084c1d583ad192633cc66e89b704460cc4491893f0e4138d635081b10ff21fc41d68e351d020a643e58e931d0a0bc47cd4de7ab663c2c350962510061fc46f386851d1d379e1d483ab05b20b6c31283ad00320a2c08295b31e161a84afa96291d8206c43fc87f11bce393c77b82990f963e347238f209f371e9c1528c929bcf1a840d887f90fe20eb46f382990f96411c7988f9b1e06391e15282f50f4e324a6f3cde71c8d411e35087f90fe21f2c6748f6d04d609b470284171f4133a6287802d07520bd43d3939319d233cc4a183812c013c2eafa90472c4a58acb188eb51ce258cc7c182f303620ea41d583ad05b61894b0782991e163e9cb178f40ac6756cc135826d1c52105c81d5631ac4a0a74b188e472b66379e135826d1bce105c7355631853638d417982911c7e06c41d68e4b1c8258be152962d875e321ab14d6290c7218d4b15ce4f053a3f4ab14c3a90756584431b8a71208f39dc14e90469dc300bc7705627801e006405b46a9879e4e5c354539389f61bd49c9561185925842b12c3a90756528ab11c2a5075e0b02161c2a50585583e1d483ad2c1d58863448966ac3f15d42165379814a16ac9bc561d82c204caa0fd41f004e008c727541f9c1600ac6f34937926e210cb064e118e0250d20d8c1b107560eb4a0f8e10ac17058c03455bd80fa01fc77b960b1f6956be1d583ad283f098ca194e11ac0e38440d84feb8d16507ca064e11ab7a56bc7f58e111fd656bcade961c9c230ff420b8e109fd73f34ade8feb2b5e0ffc711561d9f5e102c70555af84c256ba433c8a310cd571e0da813e9847571c611561b8eca0182b0cc7830e6d585e3128736ac2b036c411883b013d584e005801502850d461d58350ac230ea41d58fd914e23d4ab07c0870515583603e80a0ac170ea41d696098d3a024414556078c9a57e2b02c68912455596afe8d912aca2d3ab01c56d1b21580642a8134abff097c9f655fd8a624d142a9855b16a557ee30f843aabf3010446f52ffa8e64bfaafbc56d1b9d57d61d483ab14e157ce41688d0abe32de42ce8b7cabdf2de4af6c5551bb157ae2ad856d157d57a65608a2b0aaa2b1aaf3c7832839578e2f880bf03a9578650c8331143957763fc81e50a2e14742c955bd87560eb4adcc66b00b6091299cc69127993b860388edf802602da76dc47d26ed3b5e2be93cc9d9f01441fa4ecb81021a2c2164ec78ec6141c3914ec38c92147499c4ec187520eac75fc1210e1a0b8271dc63f2b9d37c625a8100977f0cc4197813328e61c8a0d8c7f107561ffcadc81b11d823b3c5df8e3b004637c4135826f1d8e39f63c19350977f3b0476781b1000256e41d483ab053a0a3c14c8edf1d7e3b2c3448ed71cfa528c76182e32bba0d747638bbf04f609b44978edb12623b6631786a89d9f06c4adc8ed904de37c401380231d9e4da471d4ed990061fc476c86e9036256e414e8e3b0536008c7658df1075e09ac7634ed98752200c3f883ab19be1ba476c8ee129463b0a770c291053656f25d5c8030fe21ba20d8c8030fe206c476c86e91d8206c473e8bab1d963b5cadc826d04de3b1c6f883af1a2b05745894bab83620a645d58e3b1d823b64adc88030fe2345406d8ee11be1345676c95b910061fc468a8ee184de1ba268aced91a2a3b1c73e81ef03ba37c407c815d142d3456adc88030fe21a125d5ced91cfa56e440187f11a2a0ea41d582e505e62eaa76cc29b0d760a7471d8e7d075207740f28ecb03720624aeb8ed787520eac17a82e917573b847618a718e060b6a0d8c3a90756528c76181b11dc229c476c8edf1dae0a6c75f8ecb05d60d7466f8bab071e1aec6744ed994e206c477083ab0752528c76187f90fe21a8476c8ecb0f960bac3d38cf31772577e1c08ce89db306c477086350d4229c41d583a929463b0cadc87f90fe20e7c3d187c904363b5c14c8ebf1d8238ec344807d1db21ab44988937125e210c13c80a1057a036c6f88ceb04d60b9c7634ed988ca52247674a7183623b841d583a929463b0cadc81ef03ba0eb476b8ebf1db23b7c14d829d1d963b04175835d19be32141d782bd1d8e29c413580f89db30eac1d494a31d8606c476b8ebf030e3b8434495dd053206d471d8ed900fa119c4b38303014957763508ee10ff20ea43f88ecb0f960bac3d3835d19d13b5e77095b90ff2200c3f88291051a3b0476f87cb1d960bac3d38cf3075e3456763868584da1ba20d8c3ab0752528c76183ad1a2a) (q (ReplayFast.packedGroup 6 0x3d96216807f26f13ace2f985f70bea403c81b902b1fae11342ba8d8f1b2e15545a84e2784d652e256bd5bf19e2252a3d7c5f50bf24f7a270c7c10bc50f5e1eb87af1fa10f5e1eb8ad709c2148c759815f1c4e1924ae74e6f9d8617cc0ef81e70bea4d9cb2043d795ae1ebc7e883d726ce3aca1ebcad70f5e3f4432484e102be0f5c7134bb78f8a177256bd5f715ae3f44b298fa520123d9481f4ad7abee17cc2fa85f915ae406c7f78e6f27be40245db903f089e40ccb33966b1c4e409e07984b8976f17e4afb85f51fde39bc9ef90090c8a2edcae78e272cda59ac8194fef89c23fbc804845308a240fc81995e70c8a3accae7815f1c4d3fbe2fa85f92b8658ec21b903f0c32119cae790332cd6389a56bd5f71fde39bc223845f15ad3fbeafb84e10fde17dc3fe85f50bf24f7c8048445088640fc8198bb70a2259ac3bd95ed204e389c21196191fde14ccb28856d1b5d59b627095ed02be15d47599045204d59ae270851f02be3acaafbd60309c217cc2fb95f6ac071fbc2f985f70ffa1dec9a24ad795ae4022afbc55b2c0557b627087ef0be617dc3fe85f50ef657dcaf68dd0abef17cc2fb85f50ab657dab34c05127e5599e3fb87ef0be617d42ee85df036e1f2ab2cc687089e15d421356198bee17e4b1b47af8f5e0fec7f755fd8f8217cc2fa85210bb9579e3229488a87b11341e747c78be6077c0f385f50bbe1f1c0dc50458a3258fa099c13311953e063d1873696b717d42fc80910d3a10fa2f0c7c50bc12c6e38182de95af58ec81f47af8bee17e420a83f100a2389a270cb5b0be613842a88b5289c317d43d785f309c21e8c2ee8ad72c76402458d851d1fa23d96226829d1cdd2cce2a88b1c96372d6c3f785f30ffa17e45994ad7a07e3e94b038fd089c317cc2fc8b1b207e3e0480d84e11f4a3f44b2c84b889c3138458d8b5b0fee1fbc2f98b5715ae1f2c39795fc95af1ebc5ab8b5b0f8a2b5a270cb1b0f5e2d6c2fb85f52bce2d445a684bd204e50f4270963f0e023d94759904505da2c52af3c5f30bea17742ef903f0fee1fbc7d28fd12b8640242298e6f036e3b0c3e555c38bea17e421c8437001a18641ec4fa5aca6112c8044f8190021fbc24d86e68fb31f642fe4b1b8bea17e4b1d900916362dec5b1842316ad2c6eb1d90090f5e1f045ad87ef0be61ff42fc8b1b16671dec599842316be154c5b04b338be617d45bb8b5b0fde1ff43bd95e696372d6c56bc7ef0be61ff43bd95fc8f5f17cc2fa903315ae3e0440087ef0f5e2b5635086e88f5f40cc2f985f515ae2b747d295c3072e0df458d871115aa0c8c3d7961916ed1ebe407859f11862ccc45c878b12761ebaae1c5f30bea2d142cf8b429f4b40cc2f985f515ae2b743fb81df03ce3e940df87ab207e570c14b8387071a0de4597566391d21eba7c0cb7b1f022dfaae1c5f30bea570a56bc7f70fde2b5cb31829b0f91598eb318eb315ae40cc0ef81e70f8640fc14c8e6f0376062c2338ad2accb17dc2fa93eaacc72b5456b966300f21fdc0f687ef0ffa0a6ca0d87c9022a192c39795ff2cb9598e1ce8ad6a9ff118c1e74ad78fee1fbc0ef81e70f9e53fc56b55e78aa62de256bcad70fee1fbc3e68ad516b607b42fb87fd0bf201e4397851b204e14cc7f7946b2bce0454b2ec32106a5579e2fc85f7027a002c1f84ad79f4a40cc2f981df03ce17d475981bd031a2b64af38ad6a8e751cc39255e78b3a2b4a56acad516372c6cb2e9044963740cc2f98b1b2bce2dfcb0cc5a716a5579e2cf8f818b3a2d5a58dd0330be617d45bb8b7b0b662d4256acad516352b7656e8f8116ee16dc5bd4f818b4216ac5bf4b1ba06617cc2fa8b1d1636167458a4ad595aa07b43f787fd0c963e0418e87032c313e067c087ef0ffa579a56ad0332cc63e04b328fa50be617d414c8e6f2cce3acc0c58ad915ae166c56a872f15b60cf4568566783da1fbc3fe941b0f06045418e941caccb0bbc1718eb32c8a3d92b31c7f70fde077c0f3839d037e0a743e756518bee17d42f98dcf0bf236b46c893df2ca159862fb85f51b1e167c6ca565f863e0b6ab2ec7f70fde1c44b2dc7c905361f32b2cd6552caf07c40ef86452b9e4dfc07c565590021fbc37456538bea17e49ef963b1cde119481f4b6f873a1f3a5adc8010fde1ba42fc85f716b617d45b7963b169e59462119008ac9f23a43d8564d8be617dc2ab85690ade2dc2b1ad6351cdd592e1528228ac93045c27256478c8e4fb2b1fc5f70bea58fab22c1152835590e380943cac8306e42ef563f822e137a9f5c3c927d558f632394b8ac7717d42fc96398d2210da3e3c5f30bea1f1c2ee563780a20fc2b1ac5f70bf20ff472b841707e201446f556338f3e060c1bc5631871e0e24597523b8d0e1aa631b86a8860b48ec18254cd80b6533256ecad715ba2b62b17c81d0f051e1640c8784a997075ca6555ebabd657a2b16c04904511c8e3b38722ac571a0c3658778ac5319847cd561f80fe1144b0f562391520d8ab08c65f07e5214647a8850abe757cc262560f897616642c7857508a2361ab00c691087557665a6856d1b1156ce34e843caad7036c9c3c07f08a60282823c5dd02f2179a820c5dd0bce3eae0bc8596885701fc343842a90ab0bd49c98189128621549c34f9b861a090a413c871104d10ae229842a9e1f0c3416e4f0b8d0e4ffa099c8570265) (ReplayFast.packedGroup 6 0x2f143278ed504c252e4783861b09920bcc17a82ed1cd20d9c7594f0784c256da1b3c80103e23b547c9830d05ba0b6c00a83670566091277fc66f07c53ace2fb85f91d653ab612f94089d530bfc1868f5902160b32737ced504ca013c7cd4bc58ca619445e28e6f09912f165e286491d5a1944329864f0082087412f8ea91da92f162098bc49df704941f14eb98366177a756c66f1d5a0f8a759cf5928d63b12756c6510ca639a40b087fd0cde1fbc3c187690be62df42fb932a9d5317dc2fc83ee9d4717dc2fc8e1528d637ca737c7110fde1ff433795d49cd317dc2fc8f7528d63b22732c265287d377610a82a51121130e322937e87c7130c1f1829d1bba0f8c0d985f30bea177c6ee83e30a421fbc0d987f70be617d414c87cb0bc50f8e6ee83e31c725954b1a95e71ca538d610a862f2c0938b616e837a9bbb59541f18ddd053a38e26eece351bba38b271ac29d2c6a4d9c7294ddd85361fdc3f787cd1c6a37742fa829d2c6a394c7268e7b208a1ea473285751b3537766ee8e35853a39a26eece2d089237749b38dd09bbb38b4224829b07ae1fdc3f787fd0bea1f3414e8e531c9a39ec82287a91cca1dec2ba87631bb938b6b1d829d1cb9374614e8e5287c70f8cb1d96548987130c1eb4daf8a26590a6c9c7a50e3d347e1528d1e95ab0a947384927803204f243ec1150279109632683d087c70f8c21283d715aa21f401e84131fae147c1e9487d87c61094af383d71b2618c426080950fee07c40f38bb31f723f147928bc5077e1bd401e829b0c8e3e44148809306f23bec10a868b1fd6249c1ae887d1eae224408a934105b20a9410e82331da533c61e78cf10149364e1f1842515aa364c5d995e72bfa3f726c9c4c107ae1fbc3fe8f432056412c01e85210bc2521c7d483d31fae105c716826b1f0a1e0c27583af0ed2359256ac8010fde2b523e3c653008a094411445e1836a17cc2fa85210bc1130628a963e884b0f8c751842509823a6c1fe83d6898302541eb87ef0ffa2edc75e8d9308a63ae43e3877b0ec6144426085331d512ede2f985f50a3a2edc7374d9387ae1fbc2f985f70ffa3af43bd87632689109621296071d35109674f83d70bee17e420b83f100a237ba1f1c09503be079c1f184251d5a3a8c0dd84511d7a0f5c3f785f30ffa1dec3b18d9317a72f942d08d9c8987107c2038def2c323a7a212c3e3084a2f4c26184512c05364e2fa8d98898710941f184c317a6114482283d70ec617cc2fa902d0aea365c2fb85f50aa6363a5e9c3d7083e101c70c96191fbd2f162fb85f90ca61944769946b1f65130e21283e307ae1fbc2fb87fd0bf21dec5d98fb91fba1d8c5e285751f8a101c2618fb30c420fba5e2c5f30bee17d4af78dd09767104c1eb49db8062099443cc04f00e913262fb85f91dca51ac7fb44c38bee17d4b24442587ae107c21244c18bee17d42fc8dd11b5e108c6c944259c4258642038fe887c70f5c264887926ce2f145d98fc9089a00ac1eb86332c86408c03f83bf0bee17d42fc8bd31b0a361c6bc89db079e13042618425118a208c491804307c63fba5e9d64309d6408a5d9cbc50fee2f4c3198e3509fa2eca291c5f30bea16942914bb388a2590c04a8f5f176640aa71ac4f12c1d2f4e2289643012a1fdc2f981df03ce17d47e285752c1e365c2d785b11b362f841ce81be978b590c04a8fff20063ee423184f1178a403c5d9c5f303be079c2fa8d871b12167c2d08d8d17662f725e2d6431ffe400c7dc84f108c61fdc3f785f30bea1a846c38d890b3e16846c68b6f17b92ece3e181be90f3590c04a81df03ce17d47568ea303763aa42ba887909d22fd243ccea31d5a590c754857508a21fdcb0785f30bea148e2d88d9689930f5c27384c91d5a3a8c228807f0a463ae443c85171d3618cc01594ff11962114052818f05363a5243ccead012a077c0f381bb1d5215d43fb81e70bea0a6c1488e9506f2063c5e28bd306fe2eca291c07f08a2139c1eb862f0d0e148c75485171d3600ac1e788c51196231c466884512663d92291c68708a20f5cb0f88cd12621a1c76c44c989ce0f5c291851b1fa23bfc2648eb30d1238d4804835b284a21e443f8fc51f723f24418961e9c6b1a24317807d042a146c29184e71e0e119c71a8fff1f723d6c37d802b079e231446588f5206538d67af8fc50aea587c46e882d1c6a3d5a7afc46700560f3c46288cb118e233442289331f493c1e8018fc912ba00ac91d44c987ae139c291851b1fa23bfc03e82151ebe408c8018fc907821a2c319802b089a0f3c46288cb125e23d478390091ec2043c37d84c90012248c29980431fdf193c9f98fe89ebf0f5c27385230a363f4477f807d042a079c3fb8f5f1ffe3ee4319802b08c60f3c46288cb11ea406c30990331fde3d6a819c51b1ffe0f0427385f70bf2043c26480090a66010c1f88fdea03723d449783c100fa085478390091eb6043c37d84c90012248c29980430c9e4fcc7ef4f5f8d163d7c7e285752c3e238446e8881105a38d47ab8f0720113d7e34584510c6600ac1e788c5125e2334b0f8f0720123d7c14d8f9d06ba5032804c7031e1b045416f4f0786b6509277fc7f703ce3bec77f8f051e0e18cc015844d0aea50f446288cb118e233447a8845126638d47d28eed1e1a3fbe381811505be0a6c1bc4fd1852259527d2c07f0d0e))) (q (ReplayFast.packedGroup 6 0x22faad2c6632b495c5e0fd838b07655c560948060a79707642a14bbf8b9e4f2a1cacbbf07295c4e18e831b02aa0902080c1e902015c460f480feae1f0e1406b570d899e150ab85c24504e55c2639587c8ae0f4eec9c2502b8da640aab81c1592e063c0a8a2d2d5228a4b12b82c4d32c055c0e3868320ae03133cb7fc5430a7e055c1f956fd87920f1429f56fb82b20c849c296f987921c3431556f7805e01d2b7ac05906415bce267853eade3133c9c253c3841220542d993c3067256a2b77c0d303e55bb636585fb09715a9e104838b2d4d5bae19e8af8add3158c5be56e78aca358ab72c33b00c15abe2a296af0a7d5b8e6d0871b19f55b86a8184bf2a8d5b7e2b596dd8ade377ab6dc59703c2151ab6cc5650ad615bc6e456d78e2a1c5c58b56d58f1205ac3d8886590ca0652b69c71d00c15b4638b871519155b3e49d88ecad9b1084aa256cb8ada3162b64c56916a94a962b78d9ca52b4a9494a83fd251159d63999674ad8f205410085b32786555aaa9d55315455b1665a84a1197932eeb628cb3094232eab62c4a7095a32bab61c4b90dd54f5e09493d6ad83529407056bf8032005406956bd82b20c829ebc39127ad5aee2b68a12ad7316d404e9168ad6f15a458456b58ab62942b59c84b01c15ac60eb8592a87f082ca1f56af82a6138ab56cb450ade35cab55c14b2c815a9e2da96a6ad532054b53d3c311855a962e58594ad4715a45a353b3a76622e2895d3432266449c225912aad431eac3d392b0ad3f0fec873569d8cb20f92b4dc44b12955a660ac831eac5b00540385363a6c60382900c6592c59424e8fd920107fe424ab4bd32d22ee113498a569583f60e3c4a754d582d64614a6a50ebad2a43ac1fd90e2ad2b105420492eead2710549625691825205920e2c9012a0506660cc81c50335536e24d860a923307e42db952d27ae246448b80db10b24f3ca6d568f8242149a9ebc5b72a5a4f5c0cd568d901a2172b45c3f3019a0aba8eec17b0e7d41f68ee90c3049a41f28eec257049647725b2c5570ac62d92b44d3bb06415a1e2b08d64ad0b060c1bd568380b60902abac813040255d2b3ac7f50fda59d2ab6c56b2ad94fce9f98dc8ad031fb43fd8782acff00340098074acfb013c0268320acf74d941145679a93a0d3aad2c48300b60fcaabad5752b4a0ecab3bc1e901f159d62ea87c8ace7046c27254178fda1fec3bd40a784ae505a051c47f26ed00060538001014559c60289610a3e347c41259106acdf1c5c19e9282a27744ec2259136a28b11348a2532f83ae078c07c5179a6324cbc2269178acdb082c0dc566b80a20fcab33c6f702160b3aaf7c20b01f13d6e0858f5a85c3186c30b830d1f360054170535b83c64d6a7f5c3bf1fd556463689590aa931fd4aa45499819a52629cfc629273d364e31a8d929cdf00b4737539385ea4e4a42ac63510a948ee225923aaad3167cab4550b840a542a921c5bd248521761c3885ca66b0bb499a42b7875a0adaa60c65b2bdd515e08e94c0a07f515c81f4f658b423d92a1ec02b28791e161d48784a9ff00aca7f4de78c6e379aaf1c3a72bc5551e05f9546aa0705c4a815531840a54c266ec51319b9579e0aa95e68a4716ec2914579873215e2a9ac1fb2a69343e1068d0eaa5b07f4a96495f9036257a4abc3bb12ad224610a88909187205446155c98a365722ad5c0c72b554d662fa93589dbb3acc76e5653894202f4102894f04ba0382b28c07d0d1209e2b24c57d0879571e01e95c6a93b1d74a4e56438cb61974403560f8ba2583ab20c745061158fe3208272ac770e5cb1ac27d2c65587e2e68c2aac3b021c04182b2ac3317f4a5b8478ac1f1334b0156058032003c07a81ad016d580e0bc8592abfb01641f855f783c207640dd44db802a054c26d55ef8d1a18ec31555ed8cc60fca99fc05503e52a6699f8a99154212946bf4a99895e128c54c55e784660c7aaeac0bd094e11d2ae1cb6d1b9615945bf4b6d8aba15ac5b655718416030c0f9556f84d601daa9bc653045152d613794b486a3521c9f6864106a153060f381e528d7550c16f543f8bf2031c0f94989931218aaa12c1fb040a080450853f38ec255bcab85379921a23e29a2c20904022df29a0d34108c2112c9685341a582113c95d532ba6564d046768129167d4d06097812b16254cae5688bad025a2f3a822c37f07022ed281fd34d16fa4d342a78dd2a06f0b2c17d50338d3a02442e9843ca0571b3c31550238fea4daa4b2c81512c9406e04785850879400e3f687f50f913ffe40b877a9fdf083c25b80fe9f4b059c0f194c09ecb05ac0fe81969ec307eca9b4f5f86620cbc5be4f5b8dee0b3277fc5f70bea16d42d08d8e97fb17cc2fb85f517be2ff42ce8bfe9dfb31942a98c689dab1c0c39b4ec78c96097c10e4eb3880e1322751c26b00e939a673485050a0e3f72734c4ef1cca139cb2185051f89399632684e707a11326264841f1d452f16b068efc8993586476a84c90c2e0984a5c44c98fde1ff433796691daa39947598bc51cd20f8c78384c90efa0bccb0d4ea9821a13bcb0e4e6f89f250f2732d6691daa013c0f687fd0592399418e826104853996b348ed51cca3bfc78384c905da3b5478384c90c623b5437b8ea9020624fc76343678cde193c3298651083e3a8cb34836707c52f16b348e6e86cf194c328841f1d46) (q (ReplayFast.packedGroup 6 0x17ec54a8acb2686082440a95a9117e2474aa985fc92eb5ea44ba536389465e4c03085fb0cb6128c3fa94b726c632d425686c70d964c94a8b8cd30d765b0aa3fc80310025d0ca3f8244aa2f080c40696c70b6632ac6af85fd122a23acaa38d7102f216542e89686a7af05aca8b536380c252dc25186cb012a4f5c9b155e9902a5a9a65acd59057a32d29ebc4a30cb61aecb7686eaa6c72e941018cd326c64f5a5d2cbd7057a2e92a5bc20300c217ec25187f50fda29b4af48aa3152a1b2c40a8aaf2aa65b1c56586bb073a4f4c3e78ac50b32551ca5b85fcabd3128c51e8061025217ec04a84a30fea43e454a86c70d9620540c8816702d615845628ab92bd21334b8f5363aa7e0af4b624d77a6c617f2669ccd3057a35dabdac56f14515eceb1393aaadd70d2415e96eaaf472abc24e8aa2af3f0484271579d8b961f2298fd0c707fe4a4a87cd0f9263e2a541a18a1ca63f0cec19e8a2aa1f301845398349142d332e982931f07fe43e232dc65b094619f4bce8ccb0d961fecbcf856f2f455e7ebcf978e99970af4665856f1609332e665978eaf3b1b2c3fd97b30ade5e72bd9c6cb0ff628ac4ba85590aca5154560970115715ec632d97af857a2c12665c2bd0ab2332ab4ec0492d395c760178070abc3196c33e86c70d965c72543ca872bc20d2419b8a82950f2a54515832f150d5eb6406961895031c5c38d8aba947f28fc1c6838f146528fe51f838b15015eae15e82052f022b3c1c78b0caf53275c15e89a68c13075c30457a79dbe0fcabd2c981057a25e202ec3e900b95e8e4c094550ac6155c59f97a1ae022d02582c6cb0ff625e4a2a85630aae2c0cb808b04af3f1b2c3fd855919960af44eb8d6b0aca5154b808d6499971b2c3fd89a7199651542b2970119895e764b594552f37158c2ab8a232e0228922a6ca8f0a9a2a42bcad79514555e665a29797857a2c22bcac56914515e4ebc78a2aaf23333c15e8d72af1f2d1cbc6c2bd16155e2ebc582bd174e323abc5ca7d071628eabc4c52b0a5e13342f1577bae5e333c2aa8ccaae5f15b42ad8cc8ae4f1fecb96831d2ef65152b84c3530ff65dc49ae82d32ebd3b7e0058edea9871fd43f69708a6872b1c56585b71479411638094068947566c25190452ace02cc105806b0d9657b403687fb0436530c0f081530a7e5bf49a194550286135cb3681bb2db70e742ee53438ff614fcb7e97268947566c2514dc98fea1fecb6d44a3a08a372425152958cfa1ae43754dc98d961b1c364821b04d65c74ab344a3a83a41146e484a300d61b2caf6978916122b644c68b5f16a61274b9793430dd61ae4ae7835325294d0e4c6972f0d962d7c5a9849d168a204c35f80f30db609ac10d8b1d2b9e5c5c89888bf11e25474aa283fd08424d0c893572f80d61b2c03687fb0dba19f4a2a956709b65434b9757899b9215a4251c6cb16fa2b6c5b08b5509462d1c40a96a700c137262b790452f1201ac36595ed0ff6086ca2a95672de63722bc4c56b141539c60248e7096df1fd43f685d916dd4ace1418092a2634acc8988465251d5e1e2ab8b40a3bb05fc8ee57858b922d0abc1c26b04c20c7abc0c81307655dfe5ea8d37071235d2822d0450db65df614e80fcaef7007416f5779889a46da26ac5970b2a13542f3577781860172ba1c0572e855dd610481fd04062b42b2ec2672cb95dcebb98413083e4322bb9d2c3082a434a6e0c3911aed2d965b285590ade15946e04b6596ca2dac2a58b72aee31a5c145576f85321f3abb6c20b016603e2bb5d49d2acd5da629585deaecf198c1f7567783b259dabb0c013001608cc9ae805ca4a30ba492b5191a50646441769250ae6f2c4c568839116914116acd9761015602c405990452e6d4a969528b52ae6f1bac33e87fb05325d9436386c90d961fd43fd83c507de18acb7f84cf0e02135ca2785df2b8655b4b6c9736a08b5d8436e959b0d961b1c05580b10d921fec8229765aaee559ab96d5e7273d48feaf3923eaaef5bf4abb5045878a0fbc9af972c99cb273424e89ca85ab18ac16a950c97970dfc1c5838d179504060ec8100978f41146a58bc707223392bb0c7fb2ec203e40f486cb0d925d1c2a280fd096e559abb1cb4503ee2f52bb0c0fd0dba12dc36386c90d961fec0ec972d2ae71514ab3d5672ae55d7e1a9825f06414fce81f956d27e55cce3819732ae5b1fecaf683ef00b6150c139821b2e5a0d4abaec38b2e2e5d6e37c819aaeb31544500575785420ddc14557558b7e16ac6cb566f871a59ba0c8c1fb07165c5c37c8190aea70e2c1c68c088ebf07ec1c5875f2e2d5d465cb838f19252e9e1c5838d174d5d0e40187f510021fb4ba1574f86f60e7aba0c69508755c2eba0970aae9b1c0ca03574b810a020c0f9574980160034069574780aa0fcaba2cc7d0aa231caba1d43b04895d0632d866504e55cfe36584b8ae7b154c4c4573b96760f3459f5739967a127459d573780f22da456c924316395cd6293852f0e021cdab99d6f90a5537262b58dc8ae6327544e5849f13995cbe36486cb01fa59ac3fd945509b61514ac281d901fd5cb6b7c8320ae570d0c612571183b25c42b94c56515715c9e2679454ae4b159c6c457238ac62cfab90c35304e537262b28dc8ae3f4c942cb57058ba25c12b8ec7fb2bce4e540ac95ed2df2151ab8dc7c30e795c66aab954711e2) (ReplayFast.packedGroup 6 0x37435d84a3110622b44b58a2b2986158c51148ad8ade220c06e86bb094625d4b3a488389465e54155c4a30ade15ac64641958b7e4eca06ecca1032a1b2c36486c70a9a5c84bc78b01159e5e9406e839f2c62086c31582ab05421b6c5608b3d057a2cea155d72115f61e2c1d18b01017a17c44058acf0d7e1fec13a97710282004c45688a7115257b444188b7128e1d0c3a28cd315fa2d0459182ab043e5c0a669d6eb2f5503766508195159e07e4bc7972110160374365854d0436334c35086db167a0af458997372e722cec38b809d0b7e45bc8b494d52f0a1ce2669c21b032a3284bc797a50d921b1c3158cd30dd648fc1698b3d057a5e1c3fd95e102b2597291fd78f2e421b2c58086c90ff60d4ca0e97b11626129438b92a90aae5e8439c4cd38436065465097a50d921b1c3158cd305a60654650978f167a0af42ab8b4102b24e543fd975e99a71b740ca8ca1159e5e3c2a68353283a086446f8b3d057a2cec04e91310826449a59ec6c916092b3e56882bd159d2c0658082bd16792bee59782bd15f532862518195145625ac36586c90d8e1fec10d979b0c552b2e36486c70a9a1fec1508a3d0432086c141923e947b1b24363854d0542086410d82832e1218aa0cac195094632842b78a3c832b15bc0ca4ac988464572560c09d094244f20cdca97072229ca0cac19509461b2c48c891d147601840948391293607dc65a809d0b7e066c43080632d6528ee2508cb4832b128c87c84a30d96247453680bf12322a541c7880f0be225d40fb80dd0fda1fec1d988bf10c628ec24d929528aa01840948ac91582182c3018599032a07640b5854309ae2b12564c3a103ee05340ea854f02d6180c55c85c9158928ee2518919152a0e3c0fb880f076622fc47888bb10b21b2c48e8a6d017e1afc3fd847907b6018409483dd158215140a4840902c924765578cbd057a357a48cccd3159521769dd8f0281bb1b2c2518a3b01ba5e6425186cb147603742b7979081bb1fd425186cb14761afc06e881112325c8448e8b3d15a22c4c05e84a70e2e2174a969427165e24545a188eb030611dc21085532a122d0248ed6eb057a5eac5678b01117e129c48e952c92331afc25186cb147615b406ed77500c25e3c5d28cd3293604a41c8880d0b6e03746af953f2c3224641ed941d0aaa52746b540dd8b6e20341c8812906765c7c06e8918947743e49a18a93158e28a45648a7d1476509451f97810e2e04a445d889d05f94d0e87c9775268628745088a17145a2884ad488bf123a545ca9653438ada4d0c03050cd8252052c19b82cb02d25c3cb5587e12c46228232dc385070e2f622a6c7ed0a9a5b14b9482990cb61bac24d84a30a9a5b1486687f50d8e1b2c99294d116de5d0c10d96532f1e5c844059727165e2d0c57e8b3b167a2c4c3c583870b4e551c38b96cf0f615c9ebc786c92f5d5c8658682bd1691594e5168a151442287c5138a1b28ff169cb7050cd8a9a5b143f697290ade0a642a6975b2d8a2dbca3f80ad016a128c4ba935d196a334c03087f50d8e1b2c99294d1012a1fecba1972104365e0cb9383232ca6357c6b8806308464332b29c2bd2ca632f2badc4a30d961534b628b6f0fea1b1c99294d10cb61bac24d856f2e315d0e3fa828f2a995c660308aa3152a2abc5368acb2e322b12a68c5cd29a12dbe35d8b6eae531b6ca695721871a0e1c69c547fad8a196c2a6820d0fda128c401880128fe5c84b8e9729281551fe3f6854d2d8a0834364947f2e53068ca5556ed968a5b1ebcb8a28ad8b0a74b61c4a30d96196cb61536399de0af46474c8daf222b1a5d0c02f016d15362a693632d8a1aec5d08c8d2f1e2d144c094c32e4532362a68c8d194315bc5d24c8d8cb6128c76f8ee10d9657b4b1393ab0a9a15bcb634ba18cb65b1435d86eb0936153436580950d7e081415e8ba12f1e2b3c57c8b0110265bacb8b80bd117e213447880e1081211e25d0c54d057a196cb6284a32c4e4eac76f86cb1dc257b4b768c8d174a156ca4e8ba0991b0af410286bb0d8e1b2c99280950fea1fb4b6388132dd63234094971f032216640b3816b02d21f3c2ca8399194132362ad949d19195c7e094975cad8f0184094806320ea101c83556c5ad8a5b1c2518ee12e6e196c14c821b26fe5dcab62c6cb0a9a15bcb62570b9aae16fc6ba56c78d961534b628095057a204cb75856f2f562b3c57c8b0d15fe22fc2df88630ebe3d840b58afb160e0a641479632aca7018cb2956c5812a2e9465a949b2f1e334c03081f9025216fc1c8819b10c24f3c42588b92aae357c250806301c1371e2df85a90b76371a2a6d6c709463b7c32d96c50d7643e43fa87ed1dc25bb4bb78edf0d9657b435d86eb097202542cc85d50b9652742a688130ade284450b8a2702d61d7ab63c4a32d8a1aec9b18a2b12ea2b1cb3ad72929871754b3a94c328a95b1625190f90d961b1c9b180950fea4c94b6296c72e1628745088a2d143e285c4099425147e5e042df88bf0ebe218c0b3816b0336289c09785950b92288ab85c4a3012a15bcb6356ed86a65c2ab63ca3d154628ac54a8acb00c207dc09483910b7e5d6caab56c595265e2c5148a3b14fa2b2455094252aae04a42df975aad4f08040fb8a34ad0f12b42538caf057a353aaa9ccad190e0e1c64d5517893e287a9b1c56926c552de49d87aca687))))) (q (q (q (ReplayFast.packedGroup 6 0x593caab56898d3210dab43c72f2d07176c3e856758fea1fa4374565d8fea1fa4af086e8aca75c1c9ca563182b252749c294272d1158ae3f487f30ef5588e3fa87e90dd9586633d86750f1d22164788884abc319dc33e878e9d673acc1eb556d903e182a09bc681026320743774003826e000c098553f821a042c932516d878a45b2a96cb87189e0e2461c4bc7978e5dfa9c9c635272521560148854828b06cc0a2551d83fe5a9aa8bc7552e1954263c996a4a98f0cdcb55549b8eba5c0aa3fc7552de551b6362951c89b71d5426d54658f2e5c12a1bc75d2d31509e335968287370e6ca1b46a5872e1a9290ac5f92c55483690a920b07fa4832a11c4832bd945b6331862a86db45b41b6845708be11148a450cfa19e509ca118d58a84f0d1c1a58b3aa25b509c896845708be449a896d12d08ca4a22a13d2a7252211648994bd397a63662a11c34516a94c7607986eaa30f003c00a8074a2cb15b4b9e48779a72140c282918684b7096c43b88ba86db0db4223845925f50db68a9844122c906160c292eb080e4c020c2c41307f64c72046c08d06da04740c253d380a257b2986c3fb0826103498e51c3a61a519428284eb23854f1632295cea76707842c9534d8b824d0e48688c6a5ef16a42da8dc2a5531b7407e528b8db603f291fc34716f948d606280f8a333159c5a946658cca08fa580cb011ae546062888424a2df153c6384251a132485412891ca98632ba4621832f186145a690a920b082e4262888d05520ae0ff482e50ffa8da5802867cae918b20d2462150a3a326468427b91989ebf19941204e719ce2143c27c92aa9ce34a4c27d928a9a9b3534834907109ee41e26a6cd4d0a1e13e487f4d4da1ca13ec86e4d39a466141c8c04145806e14540a24d2f8dea1c92669ccd30836103484e4cd3a1461054914441d883a428c920841724511076669840f083a4272669d0a7082248ba666d7450aae15a46384cb5996a32ee2b4856b15e932d6579856f18f9328665090d32192103c8674ca19942107420b92bc99434b0c20892da99231c34bcf4c8da41648341ff90989813302491b83fb245d3026203841324492e965d290a7082a48ba5d2c41f0826427257dcba515f648bc1fc9236974b48a491a83fd248128f651e8ba4979316846c34b6f96de36725d2d7752ec52dbeb928b5296871fec33196ff2ecd256e7af895b06922caa582d56d2db25ba45b44b019ad2156c5a24afb8806103c9124acb83ee324207dc1d903d203ea560cac108aa110c95d4ac1a5a211049604a3daeea08040fd8ad8947709f40bb839706f121963c5816910ca1eca516c3c900220f0c00e8a1b827a149a387c1170e1d25d6a9693c502812576a8285e292b73d7c69744d582fa13524a3c6591ce1247648e8383071e2f2248ecc09070235320cac38d032a5c5a441c6431da9153665a8aa289470e749e9449d8d2a11fc21b41cbac82072c1b142ab8b9e1f2206ec6cb01ba0aac5b7849d09465c84bc78b011016153435086db18565564b0f8599128e2b04b6b8afb070e1edc4ac895b116a23044418b3b2a062d0a441c2052dd656a22a6c49d01ba128cbd286cb16025e3c1558b6f2e42251c4418afd16765ce42a68afb070e1e2c5d28b430b4e551cb67942a9107128c24e978f0d920af410d8b048947037415587ed2e52220c2b784a29233508c97b895d08ce118c97d454d8a9a0372251c2ab093a03745b786cb0946246448e8a3b196a32ac4ba8d39174a51fc6b84975893a037465a84a312ea15361cb854d15965072441c56f0556037424e82bd16de1b2c25186bf12322474a4d8a3b196a0184aab88bf11e211dc5d284231999127606e82ab16de1b2c2518883143e28b450e8a21093a1a8436d8c2b2c3e16645138b071582286a24ec4a311061b2c5108a2b12d6037450e82ab16de28b450f90f9147a12745d2965291071fb406e84a311062a541558b6f152e2a344b786cb0d921b1c3fd8a730e2e155c10c821b1522237c31593b909b62a3c39c8143025a0f348dc48838ade220a5d2c7ed167928f606e82ab16de128c3fa8177072e28f42a6821b06ee29d476a966e967b1734a55454d855603742a6820d0d961fd40bb83972a9a28f40dc821b26ee0f54895488381ba0aac5b786cb09461fd448c888312392c1e40783832a06531cad0488394da080487c80612f4656a4b8c88bf29a223c4b6642ab81ba1b2c36486c70fea5b0c35d86b911060aacb90978f16025e944058b0715fa2d1459d862b040e5a1c2d985fd122a23acaa39545168610847d584d309ae4d3459f4b07960202f4bc7880b2f4a1fd435f82bd040a2c2465d8aff0c5616cc2fe891511d611dc2108423160e3eac26984d7269a2c0a567c3871a652b0606e87f5115b0e5c148954c81bb153406e86bb115a2b0459e978f159e5e944a394c300f2086c6468afb043205a41ec8ba516764cacb9d809d22192e96b7582bd174a2bfc2dd8b02991b22b459e97a501ba1aec36486c715822b3ca61821b0c56251cbc787f50fda0e64565944f0f9e5074381859906ee059cb918ba5857a204c57f809d0ebd2cf62b780dd0d761b1c2a68219158222b436584a312ea2e9403094c3025201e410d83d9196a0274889910d08c2112c888910f0b9610da560c8ad05565e3c560856916892b0615e96b6928f2be415e8b12915b) (q (ReplayFast.packedGroup 6 0x1d544b0936b1a5b10c4315496183c6122c2cb44358be217b42f589611b6234b4bed84349a5b17ac4b085ed0be21b2c6d844358bd625842f6849b086a17bc6e785f11b624f2c1f38d2d140e4de49b597d50a861fac3aa8d5cafab17b42f58a070bde373c2f88db107ce17a40f5853d27ea54aa9e5c5410a7e07a43fd84969a5b5e5c4b085ed0bd6376c9e58d2d1bb21c5c686556d8bda17aca95cdd90ade2dda696c5eb12c217b42f78dcf086a4de43a885431a5a049429585eb0bda126c6cb937f2b9e12ac07d8ac29a5b4de420d8d2d07aa573c6f64d2d8bd625842f6840d083610d42f78dcf0ea22ddc2a18157270a34b4a84852b1c1a00c403a82711ade0cbc7b953cb8bda17acbf0496192c22af641085ed0bde126ca568abc97db55b43a893ca92c3126c21a8bed0a8607644b04d8faa560eca5f6cd8f09361fac3fd87510c0652b4a69860b0b32076cbea936b17d95f5621a849b0fd6182c0ec8541078a1d643aa87fb26f2357631586910dd92fb62f885ed039e07243ed8d5d17da2aac6be8b5d1b6636d41a4838f2e0b567cb79c6f907654f1e5a884ab144d36666cc84ab1589363e24d84352f2e4ff440d94ad0c1607646c793c70a860f143fd87550eb25bca6e2c56f1b895bcea3786ec9b1f17b42f78abd957a12ac6c753fd90365c129e3c5f10bda4f1c0ec81db0a8a51cc3fd84971b4a36cc2b38b5ca78f55b430587eb0fda206c2a296f327f910d621a8821278d542620c97d4a78f10d4a84849b07924de42f685e90bde52b430581dd2fc61b2c382936b092e5fac25593c71b1d5fae2f48705079217b42f78abd278f14dc1f393c7100d5f96b0c8806afc717c42f68d7d09562aaabeac40d1f9d542624d81db12c14ff62f885ed2a12369221ac5f10bda17ac6d897db2fc617b42f585ef1b9e4ff429b85f11b620f9c1f483c926f25e5c24d936b1b2e12ac56197d50c561a4421a97e51b86134400f840d2fce4dfcbf4d5cf01f95f9e7ea841b08be38340178e50afcb139c1e6944107a2141c74c57d58bda17ac6cb85ef1b9e17a426787092fca370c1e88dd9079a2074bea57e58bda17ac2f78dcf099e158c6e157e38bda17ac2f78dcf0be236c41e493792056133cbf0cdc32fbf15945bb53fd8bd617b42f88db109364ff42f585ed0be25f6c6d857dda6d65f6e0638ac30956365abecc1e90a8d445e24884930fea445a90dc58f0b221fd490d57d7a6f20f42a8ac1832a295f566f18806afa74dac0638abf09563642bdec5ef0bd617c43658dac8c13206c30455098be217b4bde46098b961824a8457d1888a3f527fec45509ee1164220850f2002396c75081451ff95f3e6e48490af9b1e5c3cd862aaf971b2c9b557c9903a217c37757c79fda0fe47e757c58be217bc2f58d911b5a12acad58abeaf8712ac5594de58bd2197c3338de5100d5f066489394af7f1fec24485469b0719743aa862a9b03360c38a8d80af7b36cc38a8db4af77141c27694891d4d5ee601c821caf6f13fc7e357b18852062c46e890f0b8514a61ea8528af5f207c30157ab8a0e3aaabd4c6910c5510be2f885ed01021a2c2174ea380663a8abc8c4272f225e6abd2c81d2e055e8e40f9702a6f319349bc44298be217b421457a18a2a391abcdc5ed0bd65e6abcfc5ed0bde1bd42625379881a190420c8fce8b8317b42f786f509e617049bc84c48b8317b42f587a509e61702a3dc089003d252e2f685ef09ee1bd4a3d894aaf371e942e0547ba8f61312bccce3126db00d49b644278be217b43438426885301fc2145797af2e10347ed5797af2e106c7185797883238ec82157958316170abc9c5ed0bde04342635791919a242abc7c1d90a815e2e4108602af0f19141ea5785853a39e2166c6fb05995e0e1bf8a6084ef0d741528276885b1a1c21646a78f4e18d435342a9817e0aa2bbfd4b92edf185ca7156a984125aa2bb1c7270e5a40aabafc3ab0ea6201a185c7410ff60c2c10f82b4aa1f1acca87575d8d9a04daad9c0912b655d6e25a80c5028e4cf602d975a90bf19ec33a862a848b4cf412241d180c607fc094809d0332217c4308859109605940e880e0aeb719ac1f950e987f643a2ba2c7590a895d0e30f86190d055cf6aa182da915f0fec84f414182d20504457959e93735cf44fd8a0f0e3626e2b9ed6d313f21c5c4d556d38e2a5b4ab94d3772e5210ea382c7090e0a201ab9dc755100e1c242a357399b1a33d438b8d8aae5303241595727ac22197cba3805b028d5c963308242ae471bfc37e8806ae43535c1e8863f28f95c66325873ca99f0afc10284a5299d5c3e19282cb118654cc1b05497903a4eb27f7c0bf292d02e6a598821096e02e47f7570d8e9e1d3431557098d9a1aecad1570785223cdaabfc2052afd58c63ae9630ae0b175430157038ea21deab79c1e9092d4e0e9c39383085555feabf80e6add712c436588210ddd3ffe3978ffeadd310cc24c56d98a725b5e02c83f4a8e71d442a2491f8c72247c37b947295af119456b4fef818a3fbab67c61f0c4a138c00a83f2ad9b0fbcbb3931f8cce201a94dd31f25355b16a6682b50dae5d9ab61c81f0c0d5ade00f9469009e0ad269ac387071a34d2442c20507690aa63629545110a0aa2b59c70109b95aae2a589f884bb0814070825d07655a9e3109746ad4b01440395699807e0f4ab27c38d101e) (ReplayFast.packedGroup 6 0x17a42f5853d03c607bc246848b2e465c143f987590b2613347fe8d888a7b10c4223843509362d8c37386ff078e10d429e862a8dcf17a421a8447156a126c5b18431078e289c24785eb157a18ac32486e71d4e362255ec5e9086a111c55a849b16c634a255ac7010b2607840f297bf2e451b9e22384350bd213342c981e103ca5efcb9184d7088e126c5b18431078e18aa223ca27091e10d42f685e90bde17ac24d8dcf13fe36fc22386e71baa1cac3c98733205648e4218862b156a125c3338de5100e103caee8de2956b17ac2f78a2713fe123c6df84350dce3754399872b0bda373c24d84470f2640ac91c848b2f891b9e223848f144e17ac2f78dbf0bda373c21a849b156a2ffc4ff86cb0dce51940bc8abd0f461cdc33a86ee957b5f3431584310b292ad63d18447144e17ac2f78187157a2ad41cf85ef0bd63e7c2df8d90956b17ac2f78435144e17b46e787a30d96061c55a849b0dce111c4ff94c5276e10c4b868736888f123c51385eb0bde36fc2f68dcf0b9e17446ea8bff088e2af61c88d08888f10d4513848f0bd617bc6df85ed1b9e173c2e886cb156a2ffc6c88dd50a3a166438887e1039e07243ed849b0f622564431959f032e2afc22c845f088e56ac9ec8fd51f6e197c6944ab58bde17ac5ff8dd50bda373c2f486fd2e4634249db8391073e3782513d51b144e2ad42e48abc956b289c24785ef09362ad4a568ab2956b17bc2478a271b0a0354be14a278936182c0ed8b6303ba289ca8d848f086a17a42558ab5158a35744ee95090d9618f45f84ac5aa36289c55a84ab091e17b46c34ab581aa10d42f6849b0a2617245f693c70ade3662513d51b086a17b424d8ab50a2617245f694ad158a15bc5134ab5891e10d42f685e90936182ca5681d903b6077455a853d1b013ade21a8eb708be115c71b8ec31d31536e0c1879f06ed124e19d971e891f123c27384351aba5f84be49508891f123c24994db0bda17acbed54db8926076ca6d448f892607bc2f48435091e5c8c24d97052f2e12441e393792b2d3ff61e3843509363ff4acb57978fe614dc4b0570583de07a42f4849b100e5c141e283e7086a126cbe686e78c8618f437357058a8e1624248544192624e6a247c49303d21fec24785449ffb34a43248ea79d4e3f1c22b90349d4f115422d8fd49b7719243154b638da60f9c24b4403af8e103c2018fb0892710d42f685eb0936124c5b187fb1b761c042a181d90c165f7a6ddc7fb2dfa10d4325902a96c7124c21a85e909364dac24b8ab107ce10d42738d5d16c61a8424d937c9abb19241e84b63878e10d45b184e71faa14142758eb7288240a2694c3c716c7190cbd44ab1ae461c045b1449389264de424d849707ce4dac21883c7086a17a4558862b17e22d8e37e81eb0a852ac61e387010c5514f632484d78c7a5422249d379086a126c24987010ff65bf48154441886a190c3248ab1201a11047ea44938ff64f2c2a18489204510d624d979726f210d429e97ab1d4e182c0ec81db16c634a46ae936b09261fec36986cf078a150c26b862a9a532d8c29e849b1d4e182c0ee81db03b210d430185c9295a5eac9bc85e91b0212ac4ee8d289b0325c4694d7d117e21fec81584d70a852fc6be6880726d61d546964b638a7a10d424d8ea70c061724a5685f116c62a9c2558d7896c714f424d8ea70c16076421a86030b961664a6994ad2f565e5c2f88ffd293a51cc5578d8117e236ec2b38b6297e317c40e781c90fb61c546af8bf116c234a41c7832f2e093ff6bcb9379086a14f424d8ea70c06172ca5697ab0be20f14bdd8ffd09562aba7fec53d09363a9c30581dd086a180c2e497ab26f217a43a88bed2f4a15fc1e8938b1ff95eee30581dd0c06172c2f885e91b021d445f6857f09ae51544034ffdaf2e4de421a853d09363a9c3018ffd0afa5eecbde4ab1888a115c7db4aaf95621c5455757d18c420f9cacb57ab8a7a208424d853d0be217bca5697ab155212ac6bd57ab8a7a10d424d86030b9252b42f797ab2f863612bd5c53d0936182c0ed84350c0617249bc979707a25ef4be54ffd9ffa5f447db4ea7904214f26aed7bd09ce0f6401f84ff2f5615f428384ed1d4d05f60be801e96bf14fc3a88d5d16bd5f4e27f97aaaf7b140c27f84ed1f8e15f47e14927801a249a6aec5671b6d14f69bc853d2fc2573c200841b1c2514f629e841926f2197c6ae453d8a7a4de41f9966b2f79565e8158491092e10c40f497450c5514f629e84352b2e13349bc97d307a25f86200840d1f615f4eacb853d086a13349bc83d12b2e0f9c29e8537086a13341e49379081a1b2c6f185e9160a2074be68806af93197c76797b4ab2f14f41e4849b2f8a5f4c30f86210da65f2229ec4350bde17ac24d853d13fe565c21897c509125f4c31097c9af92559abe9d37907ea3b3cbdec00b11be5ed620d840d1c19565e29e84350936565c2cb81e32f7a4daaacbc49b0bde17ac29e87f52fa5408e0f081e92046165a29ec43509364f2c29e87fb0fea1224acb85428a7b126c9e583e7078a10d49bc97cd08324de429e8d5daa12573c20d8e248a7b126c9e58d5d0a7a10d40f4936b0866054c1f483c5003e4de42f481eb100e17ac24d97e126fe573c07d881d254a12acbda8ac6afc320742f586df254a5f5620697e69abb126c9e583e7078a10d49bc85430fe6))) (q (ReplayFast.packedGroup 6 0x378e19e83491629378622e845b22a50b3608782cc9ba71a4421e4bed85722fb26ddc6810dd536063f985469adf115c6b74d71a93a509ca1b4c95875a2084366880685f70cf41c6871705f530ae340881d069a1e0a5ccc753063920c631f9492904f05cc0dc47c7a8aa1ba21a8c4b1185509de4138228814306c41d483ab075a3c841a88ef71b02028472782231ea609dc3e38e0b04960a647c6835d192a303c180826d1ee109de13b8baa8f8f1f1c05082231ea6393c79083511b023bdc1d483ad053209bc7c6835d181d1f1e79081b1049a1f1a050cf2103622e641a88ef704ee3f4c7908d812ca221ec44580a11c16036c16240a186a23bdc13b8fd31e423604b28887b10e206c49008faf10623ed4050845f1f7611f440187f12ce21ba2050c8311f6a0d4477b82771fa63c846c09651125e24c434488031db23f340508d711b3311f4b3840a186a23bdc13b8fd31e423604b28887f108656f404a8e0b283e036c050483186a23bdc13b8fd31e423604b28892f126221fc4188843012a1a24229842b1db211c47e696711c16507cab54b998496093470587c7a96a3f321a8c28f1c9e3c841a880db0f8e382a42ac029031202921a8c3ad075258247da82771fa60a3c72784530d0e0a347c688551ea61f1ca0f8351270e3f64422893927f521561d483ab1d7e57d4b128fc11fb2215474b47c784ee200c3f894b50dd10d461d683a92c123ed413b8fd3051e393c22995bd077e06c41098e0b283e01149c3883b119a208c216810f021615cc7e095c91d2d09de6cc837d1e4207740f283ad05220a7477b8d811c9e09dc7a995f52c4a3f6474b81b905ea06245cb42779c9e0df40d883a903ba07941d583ad06ba09dc64a887b060221c47b887c706a23a5c0dc818917311f1e0d8826b04da382c3e38fcc9b5b11f49c896009b330a6c7c64d8183620a9477b4d718cbe09bc3208683103a1bb26b7c3cb12c6116422a91749a5b00cc13780749a534c74b8e4bf1840208145144bed865a08848e54b638d121ab2562cbdd1b1a16dc6c44abd860656fa4b0d6071f9225845d94ab5842a01f44114961ac0e3f24a5a89611c41289e2fb85f9086925862fb85f9082e0ffc1eb84351fd125662f985f9204d253640087ef26e21ba244cc10d09f61bd4265403b807602da431d67b04f10be6307892f04f1072e19582cb0f161c5c0e5889905f1072e44f88a703951f96a1380d126791bf60bc820d0b9a06f2373c7510a7d1b5639887290c5518161d686d5100d14f610580b3037d111ea2a86ee886b197c1f741cf888e10d40e784d78a3a35720e7c49b2f16073a0bec18102f91236017947a839f111cbeb85eb039e17c49bc85ef1b5a17b46d884350936133428e8a992b9e4dfc07d94cb28ce5412245c6250e79111e0e797b52a1259c4bf04403a30a1ec20e7d3790936100c3f5848b2dfa1234be881cf0fda1fa421a84d7099a34b422344d7903a206439a448b88062064201848b039e207439b84348917122c24684350bde17ac32486431b223a9c26b85210ba2342475b8bff02522dc226bc48b0bde17ac2018dbf103a40fa246c40310421232247d39519224e12246c5eb0bda12342478b770bd617b41a18d0c891f123429e848f080617b40e485eb1032376c26b8d6e8a7b10d438887e50fb610643b544d7929a2304ad48d0c891f10d43258435039e100c40d848d0ec21cda246c40309ae123c24644d7880617b42f5881d1bb1123e2f6881f1ae25b945bc448d8916100c3f887ed0fd210d42f685e90bd637649c0877508323dfa245c821080511064749780839f100c41085eb039e17b424d84030fda10d438085ef1b9e18946cb84ab1586031c9b593cd0fd6126cb888542839f10d438084030fd21fac2f785eb039e562c2c9960303ae0784220848b091a150c6df8bff0b76408427784eb1d564d9c7e3448d8916100c3f484350e02073c2c981e10fd617bc2f585431b21122e201849b0fd210d438081cf0b26075c30244418936181421a872b0bde17aca8b8dd51b222ffc68485bf07220e7c7cf41cf8936100c3f487ed086a1c0422384330c5217ac2cc87bf0882172428e85d10e52073ca8b935f254a1fc43f487eb0bd25f549c59508839f1f840e781c90bde17ac6ea8d9117fe34246e9839128562564431819708b2117c7c7829b1fa9111e248896126d5110620184351aba1efc3f887ed0fd217a439c93812a11100e21a849b091e289c22384030e021bf4220848b2046150a245c4350bda17ac6e187292ad9110621a84030e02111c2f4849b156212249e54403a6f2126c2238403091617a4220448b87920f1c1e297ce888340acbe895972f9a18ac218936b03de5e5c40344038806111c513848f086a17b42f5849b140e370c28993cb07ce4de4815937d1a525f72201c447086a17a424d844108060f9c2448ab11a524df2201c447086a126c20187012795100e24d85ed144e17ac2458a07088e123c6e184032056125c0f48441086a4f2cba285171a523a9c6cb4403886a192431e84028883289c24585ed091e17ac6e1843508821ca4a954441944e122c22085eb0bda281c815848c888317b42f584411b2d12362f5848b144e17b424d97dc8917111c21a849b0916486c88b83c90e0214dc1f3848d2e0a4daa246c4350d9e45b46dd84d68917111c513848f086a) (q (ReplayFast.packedGroup 6 0x11942339267098a2cb62e680788bbf581c23291cf098a117c93180a11eae119c933845324c21a842ef85730afa160c93286dd165a4e043bc926d24a61bd42768cdb26ee12e48f994b32b46481412482a5182d336e238847d24be196402485332be60f92596c4c516092496232845f2c0e498c229926126ee12e48f980d5240a0a9456d887b11160b1412387e68bbf119422f960724c61b94596960708ca114c93095b323e61a242339267098a177c0da85dd08be498c24e821301423d5c72392650782336c40387bb2d1249b4238847d0c6a1bd492f86590092249429988cf07c9336e26286a10fe61f2c31e8cda965b119c232960724ce13142ef81b50bba1a8440b8b2d0fe61db43e54b2d88ca581c229926108ce499c7ab80a1098a117c93185dd078e2cb2723c7051c8d1e5e232960724d213143cb4f3b8b065a223cbc2630cc2119422f960724c602847ab846724ce114c930864128b21b9436e87970d321a74baf8d1f848650cc02982b28f2f1b743728661078e5c343158b2d100e1e5c49e84b10bb91316232845f2c0e498c233926708a6498427385210a2a49b493286350dea3cec8578d9924be14cc90284c51f76473a262c6590782114c232960724c2131423893771a3e47ca7ddc031009e09a403a44c588a61194b0392610cb201241f288d511a222044168adb098a47cc7dac5732b653ebeb03846508a6498422f926301423d5c9bb893d23e6481413786830dca1b74403975f0ef21d44a4a9253239e0ac412482a518313cee232960708ce499c28a92650a4249b437a84e708be498c22992610812497c76d847d0cbe47ccb08933d07de004c8e78531087215cc26288fd178348144408ada96f33b0423e88df00160034afd83f296e711f41f94b618e0215f42714b37845a0ad2433c14b10ce531a0cbc1690712065a24bc6cb07d2125a42ec85d27292cb640b86dd2fc9122e30c848a95b70a94b284955abae2f2c32d8bc08e8f1424a7f46a58afa57220a0c5f72a9503a6030814115ea03a44d8849b10321aeca3e86cd168e0d6415f8339145602e4a3194b3096a2df4330828116aa5ca434195e90c7e2b6c059912a86c3188430d8682828303a440c86bb0d9a0eb44c7965d06c22df42f98c950282076c06486a52e461d54a2185d516c91a964d884b10d76597440c947d0cee3f34140869f2a3210e20a0c0e910321aeca3e89b106c22df4258972716c2263c36685f30282597464a867d075a0ad4a7c9591045a099c59b95430eaa2cb40308b7305960f7492a43618d9a17ec1b082b5056653e413a8b3700c23ebc5a3436181d226c406285fb12a9050635d814105023ed4a0e414186463cdca0e40e98d9a2e040748b7d168e0d8451582bf15ea1a9456d85b7071e05040688b61094e3f043a396a8828316dc36682b329f209d459b814116a91a965a3836114560afc57a80e90d4a0d8451580e916fa03445b084a7168e4d145c084b91e751a9636682b5056653e413a8b371f5e01821b0c0e916fa2d542548b8101d22df47dd8b470d4a4d1440685fd2d52245448b88a712761b3406282b304ea53ec59b878b06c21ec417380608d4b1b341c194fb166d12fea8b8b04830712d49bb40e98d4a060c59b86a1017228ac366882128fa2d1c15f8af501d2098c15840e997022d1c1c18b5504ea12fc5c08adb01d20502352c0b914562e045a3880f040a0afc57a8b550d4a3f2456d80e9071e512ca6a957b2c6a2de27e6c62b2a1e54ba7e4c4bf168d1a965a3882117021a9425fc20d097d1a961be8b5514562d1c1028b81101e1b3456d944b01d255eca6a827d29f22de4158806103c61e7c9db821f045a4d441bd8741165a3e3416486a49f8309d413e8975166d3ebe5be821f045a3ebc5964fbb8b662d527dac6cd075a2064b2e86e9100e19dc33e87570c553ebe165837f268a20549a7970f07661f74352c8bb11460c1a0c1c6a503062bd2352cb47057e5284515418384fa1a844c7821b03062e043ca8399285e53940f187cb281e56420c1c219131e3ebc2cc8fb516fa060c5bc85ab15b6083435241838432086c13e81830f3e562c1bd81210e1a51a4ac84fb58f4616dca9d963b15b53ebe0308b47071a09f43508b470d9a0ac41168263283a1baca3e849b10425aa45be44bf904252ac9dc95ad2b362d542cc85cd16d62d8451584a116f202f421182050f123ebc5b984bd07ba15dc25f84749f5f2de43c48fb5116e3eba7dac42311d62404aa3847508ee540c2bb8b0b07b61afc59b84bb29f207a42a04faf80c23e34ad4938506465f027c6c061283a56a279dcb5516c23cec5be8f719042534a79dc5b3101a17f448a8917120224ec5a385b30bf60afc15e8af516161b347b88f8d06fa5aa4a0e83231e6e3cec14a86ec9f1b4a544c78f8d166e540c5bc85d116093e363668a3b29ca09f4aa487990dde19849ab4f718d9a263c7b88b3729f20e5c0ed92d7016a1a927b8c80d07065aa4a7895a09ea714bcb24852a838f05643ae9395064208b41ac40e9970216fc56d40e381c6071c07449b38b3a108c4d94f2186b20c7a4d9c5fd136615ea77bc7dd06c53afe99e949c9d6f185c310873c83970e1c0e54ea78ea61e0a74bc57f09b939c66ac8e4f8ade2cea710ce712145382e30f862505be5c4a6f2d7392da65b8a4c1c983003d378e6f196e516a9) (ReplayFast.packedGroup 6 0x26e435d89fa93730e0c4dc4b0784120e0cab449e1865205e44f981771386078c0b393c713ee273c4f080b312e1278640a82090f1a27844f584a7136627724f0c3c5078e1b2c24c43518d4227ec4ee85a7160e0d444f549bb8ada15544dd89f90ea227c24ddc5552dfa27c24d5c0d126750ca619489aa93730f0c1e3859f22824b04968844d13b90ca600e801128f60ca44fd89b9071a273a4dcc6290c3a0ca439e9429137627dc10696c3137227824ddc32913f650a44f983c3078e167c14e92e326822772194d42913e618a400e801128f226ec16e839b13860b2c4c38143065206f410689cf13ee0dfc4619533277d51ee0a181c0a8f30f141e48f0313e200740088987028606f4106855513ed519e30b86210cea1f1aa2fc38f12a92f2e4aa8bcb2bbd512e2de8be2969315ac5a45443985215ac570542b8a5e2c12a0fc0610ade15a458e495d92ba179a349c6430d254f6e23e96009c8f391c65182bb15194f6638284e2a39f473c52553cb8dda1bbc32f945ea78f2084a555379872e51e29b7c4b50dd54ace0bf92b2a69f40ec2328e6a8b5b16742da85ad17e94d1606384b501fd499e2b58afea0171194226900aa4cb16dc0fe94309d9f199c3a88ecea4c3104c050525facfe10ea92ac0512ac1490e6288c5b184e490c5c452538b6616b4636452d8b1214b291cc6cb27a5486e02894a8a40b0144b7b51f386760ca4617468d8d1a1a3c40351cf98860af460951cbae965bba8c6cc2514860af46055185983e15b456f475d8eba5bea89ec65b2b1d1b46b5a8a128d271b4431586930565071e9c296f9038d35b66ba8b490aaa35b2560cac125b24af4231913ca2eb1d4cac4516d8ea6445e40b8782a04f1d2cba09026a15f1864b0b50a38ce640fe0909384a04f4ddc158502389a2054c49250218e4e1cb4315501b96920e1c5974ffd8e964dda69dc3911a753fa662b96cb15d13f661cf82a09fa746e427f91b29f9b1f14b8c4fc984d656da7e0c457088a4be27ddc81d088d3ebe7d782bb05722a3a7d7cca5057e2992760c5e70bc615f429544d589aa178a18bc625062d391e15f82b914c534e6b5d8a5499d31b3406e4cdb8fd61fec3774bf386ba33a413d4bc1903e1d443c14b61806601c2559c0c70d9612d49b549258ea2150a455d5ad0962076c9b5869126f920a636a97028f2f2064a3e46738eba5af2262c2850f3a0dea18bc28126ad0b0e1c382cb294e22ac9ed408bac0e11942299261058602448f9808b0ce642bc18b91cf008a131234ec51316c119ceb03846508a64984161809123e659fc9c8824701aa481413091cf098f2b6c15282c590f6222c16244c5898a4812161d60708ca0c5c8e7808b08be498c2299261240a0b0c85780450816131492f8edb23e50b0eb038465240a0c5c8e7845324c2119c93385df0116117c931879704d6494c11391f30d3a4ddc80d8481098d089e12686530c5e2b6c152887b10e220a444582270ce60cc4161479781160c5c01980752c0e119490291cf08a6498423392670bbe010c02584c523e61a743cb9376898b093456d82a510f621c4a9b43178116114c232960724c2117c93188d324be102c857810584c200cc43c408bac0e1194229926108be498c04591cf08ce499c93484c5020a198413183170026024412086dd05650c5e23296070116473c229926108be498c469925f062e013c5e045df8d32160c21e431788ca581c93484c50116473c229926108be498c469826308ce499c082866101423d5c04a82410486177c2be85830b0a0c5c78189250dba19043bc9458924b0f1c0508f57124a03dc0f9803326b9249607c96770c022e64ab348d388fa4cf2415c67b2e19177ead98cf908710c5e232960708a64984233926708be498c93484c50116473c082866101423d5c2c1831708fe1b94baf87e6862f16142c1866126ee5d0425c82b30dca18041228807062e07ca082d18d03d2014c24088d52c2215f492f9265020a12e42e485cd0a8214cc2778bf3013a2aca082c0530cc2031413182408117581c23284c5231a00a422f926308ce499c229926104260414045848111aa10ec9bb857d0c3e47cca9f92652e8e01f41e0925f009220bc43f8fba820b1194b03821f0bbe04148f9845324c2119c933869d2b66160c3cbd01b098f4dbcb04828d06ed0416232845f2c0e498c22992610bbe11fc23884c724be012432c83bd042613148c6802924d202847ab846724ce01f4372920515b621fc469882f07ca0414a9f85310afa1c1427245df88ca581c263925f2c0e1194229926126ee47cc03e8049077a084c262918d005249a422f926301423d5c23392670dba481456d82a510fe21ec41788712a7e48042be8247049210dcb4492530ef25d0a263c2132c0e1194262918d005249a422f926301423d5c233926708a6498476d8ec108fa197c1f7961123e624f429880430026016403e84392e8215cc2be85852a7e49940f983c10c0220bc415892510fe20b49c08adb1a72131a262c4652c0e49a422f926308a649843cb85df19b6131492f847d2c22004c21c48d58116120421c44c5ac0e11942ef91cf08ce1194b03926708be498c0508f5708a6498426285ff19b6127472392650a6656cc8f988d5086e187c30c8faf1783102485748d580921964232960708e20f945e088d49f772b6c9024cdbac0e)))) (q (q (ReplayFast.packedGroup 6 0x11b63a9831a88d3043c167c35d059e224ca0643b99122112c497944086db517c5e54351803a004409e432984c6090a0fec52b0f8a149a0e2c7531855065e3f987e90efd02e63f987ca8137270c0cb89d908e6270c05c819713b2124404d89cc817302e40cb89d90d7611a205cc19713b2006c00880b7073a1aec05c89cf0bb61f4439781c513c2275205cc19713b2061c1ce80b909ce0ca20cbc9c3032e264c0fe85d708d907f60cb93c71325065e0cb81fd2b3625ba0fec3c9078e065c1a88491139a0db4a8a89c100e6268c05f86a1139616fc0fc809d09420ee442d886111d6212c473946d01c20ffc237419786a21a844e585bf078a0f1c1e489d5032e20340fe95ab12de027425691830bfa270448b9515279e2b221a8c3c506a211c4ad5819793aa07f440689cb0b7e01cc4d183c707922734b9885fd122a245c47593cf1276551caa289d32a2a27040cb8453137111c61a889d503fa20344e585bf030e1e8c00d83c300220f1c1e4896f016e12b448c85fd0bc6245ca8a93cf077227021b6c9d3139616fc03989a308e2108c9f7890511de3394aa343519396061c00d83c300220f1c1a8836d096f566c05b435180e6268c24889cd017e272c2df818700360f0c00883c5078e0f2424d84b712de02dc0fc809d12320d4421189d32a2a17244e089cf07720f344309147109610240704491878a0f1c36584b1092111ce40d820f0c0e1754236c9cf0aca260205cc5d9138501ce03980b9138511a61e183c71232272a1f0c5f113090e8e2b5898482db18a430e83c307921cdc29240998aaa25da039c6cd0dae27344b78629003a187400883c70792272c03989d501322704a8a89d3084605b41a8809d1326083451d839702ee09f49bc87f306e60ac4aff821d29ee0b720b6c6d7139a01cc4ea8099138205b44e583c9078e54544e9842300360f0c00883c5016e53e42eb8a3b03d2273c3f9854713a212f41e692f486a30f0c1e283c722ae0fec8a4416d93960f241e3951513a6108c4b784a102da07141a8915c838b006c00893c7016d05b604a809d13260834a57409980e6275436b89cd013205b44ec896f1396128430481c5132620841ce93b909e90d461e183c5078e24648ab91490dc20ff48b141c5939625bc00b801b078600441e283c7030e027405b89190dc226040388063222105b604c807313aa25bc36b89cd1396006c00883c70f164f1c4c980b703f202742df83890772458442d8423114e3e94a1489d2813301cc4ea896f0dae27344e5809b13b2265c04c409b92de272c00d83c300220f1c2ec85cb0baa264c05b89d3139e027421183cd229102662cc83a30dae273405e85f1078a0f1c1e4878b0132264c0b483890772216c45389011066540c0a489d31f4a165c3f9854713a205344c040998b320e8c36b89cd094202f42f883c5079227ec4e984232a0605c4482890910d223bc0a484750a820f82039c96f0dae27344e584a10c5218741e183c5078e0f2410383510b3202644e995151382026c0b689d9101a1e2c2fe8917279e24ec0e2847300e6275c1dc89930ba2273c39a87150f5a112c97843b9813a065a039c09b0dae27340e284730bf625bc4e584a1002e00441e283b90d0212e44d0807300ca439a1dcc6d7139a0d442cc896f13961284103816d13b220342fe891712760f241e3809913a654541dc89c0838b0d442cc896f0dae27344e584a1040e05b44ec880d0bfa24541e483c70132274ca8a89c1017a17c4bd695a7038a0f861ee89d0877320741dc86a128f90ee63c587b3070e26a20e2c7412df905b61e483c70132274ca8a89c10bea0d442cc896f0dae27344e584a1075a20649ac87930b9e264c40389cf013a05a40b689d710224cc4095898082db1d442a489d0813702644e983510b3225bc10386d7139a272c25080bd003600441e383c90fb2026c23581c5101a05b20e2c96f0dae27344e584a106a2166405e82070fb2026c23585fd1aee245447583ff2ba905b64ec93590b9e02dc4e784eb22bd026e36b89cd12de02f44e584a1040e0d442cc87d90132274c2fd83c3078e025404e89930ba2273c04d86a10e91026e1e6846881330d442cc896f040e1b5c4e689cb094202f44b483b90846071435087d908da11a404c809b0d76276440693210f12245448b89b311d6240449d816d2baa11dc2bb87ad0caa1b0437a863910d60f8441747d991c6239c475891b0fb211da0e2c6d7139617ec1e183c7038a1d2625c836c838b25bc10385fb0dae27344e584a10036004405b81c509724eb21a8c5fb0dae273425c8350838b167436b89cd10121fa42fe8a3b122a07144e0435192de272c250801b00220f1c3a489d306a2264c05b96b89593274c4d483911ec918264e5896f003600441e38d0b0c12264c05b89d3013a2b224fdc5cd06a1270e4ea89c313c315a44eb49c38aa225b44e849b9871256824cbc1ff13011b5e36b83c5078e034424c450b83c207640de432989ea142c194496d8ea25bf2285c55d0aca263227ac329003a005c1e180112b2a4f1c4b6807112ee04fc031850b09ea437c27c907289eb13d427890688a170f0c1e4907121f6142c86e435182f250a2194c997065205dc0bc89c313e627844fd89b913ee273c35d835093f70f0c1e3891913b926e64f0832902f227cc0bb89c307860f1c4ee8919139e) (q (ReplayFast.packedGroup 6 0xc2c2a8801706a22024185401b874627b200bc0172b36006c23884728037006c00885d7016d11ce1a8896b061511c61a8830b0a96566c4108491002e025400d8011016e061c2eb89fb29a6218446089710936026c21180bd07ba08144338475082a5b02234c5572d550d461a8818710ca1762201d20b241e112c90b43518bb2005c00d8011096d0c2e04d80170c521874313862313120c2c0d98351080615944f844038b321744a2889ad0e2211ca1a8c8910617100c5018351061627fa1a8c9990c4e188c30e86291312080400b80950b3220541a844039332189c311861d0c5226241008017012a16644078351892626b2185c017003600443e984b681331bec23440178c5218743138623061611c48b28351002e0c2c2fd8403093e155404c896912f6176c38a89091321127e30e8471061618a43a4440388e20c2c24f97590c52007416e861d002208741a8834d22ea061c238835106160074a0d94510e221544314861d0c4e188c4d684031311127e0c3847106a2005c185801d093e13d4a0d94510e221cbc2998555135a100e5018391080514ce00e8187283618a430e86270c460f141e4898912f6151c47782e524b614cc92c44f5861611c4bac449f88e20c2cbac849f08e20d4400b830b0c1213d45018555132113d6185801708e219541c884f48cab26b42aa897a8c13205c397945d0f2a0a443e54547830e0074a0d897b28a20e44397899089eb1874008821d078613d4135826d2ee5127e185818708e20d44314801d0c3a189c311849f28365144388872f0a8e15444c4454788e20c2c2aa89ad138a280c1c2840289eb0f0c1e286d724f1127e2388017140201844e483850e2a27a2238c30b0ad625b44c78017078a0f2478196fd0a8207843f9865506a20c2c2fd8629003a0b744bd837712fe0b2c0e586091322176c4bb435186160d4447383318ac20cc21a8c30b12da17ec314861d0c4e188c449886913e1005e18580170a8e239a00bc47112da004414d830b003a005c00d835128a21c4439784f50aaa127c4c144f586fa1664314861d0c4e188c4d689891406100c4cc85d108e6026a238c62906a251443e29406861713d4238830b13c51b5e20983fb082a4b34a5a90ca86171b5c27a8471061627fc24f829b12361c5236bc4f508e20c2c4ff801d07860f242ed89e3093e1f04a0d852a861713d423883c5078e0f2478196fd0a8225b432a87f30ff607840f48a0b131a0cdc2cb8499140e27b44f1830b084628342ed899d131a007400883c7135e04f4094835323290c2e3d184f508e20f14b7e87fb078e0f242a081e9093227b43f981e10b2e281c4b68a0b1e06139c314801d0c3a278c2f18423030e0c2c4d782dd0e6e1c5c93744718dae17242ea85d70b3218a400e861d0c4e188c008813d28a21c44a03896d1312280c4fe89ad08e2026a27ac9810dae13d22a3c629003a0f0c1e495c71f9a470a27ac6290c3a189c31184f512da25bc4f844f589ea158c2a38a00930327dc44989ff12da282c2b3898c92f3155c5054973901e55fa490c41925d924561ee946c8fb301cc4bc449f87860f141e487d9093e219c229892122991f661e283c9122a1f6422691710a66456a4b5c54b13b92486299914690cf0f0c1e283c70792219a24fc4650896127a48ac3c3078a0f24985853325dd23064f585d7132921864cd85d710c11b5e1e283c70922566c48285d70b921b5c2ac8977131626144b583dd084602748ab46d7803a005c00d80110ab2260a24fc3c5078e0f248ab853322bd0f864dd89f68663157c4c7430b878a5bf43fd83c7079215040f4849903c21fcc2cb8655074a05243a0896d0b321b5c4c68977130e263c4c5898507c220442ed849f084626443c4958d114a24b4362897900e60cc418546d7878a0f242a081e12dfa1fcc32a896d059218a430e83c30dae15b44ce89f70bb61cdc4d7852b059606d41bb89c68daf0f14b7e87fb078e0f242a081e9093207843f9859712da3c0c4fc8a0b133e28244f782030bb61b5c24f8423141e245449088eb118255144d38f8d00e517664b685d90ad615bc505486592da151c432856f12ee175c4c3486593f2175c4cf454792da151a201c203101a16641e383c902525b544fe9515138a277c0b4878b2d1a219422f840292df15944c448918c52187431386230bb61f4c4484969803a005c00d801113c615544c1491b941a26bc484c38d0135026604c899c920b15642a5898690c3152c4f947d9878a0f1c1e493270a664c6a38ac7150fb2113443048ef878a0f248d28533234d224e44989f711cf26ec4c348938a92153c4c6489193e227fc434c5611311219e97a853325d121861e183c507924afc29992b8901315644c647d9878a0f2489c8533227d1eb62a886290c3a1d2631386230ad6262238ac3c5078e0f249648533259d1b5e2b082031376176c4f48a0f093e4c82304c599030e1822360c42327dd19561e283c912da3c0c4be856f137d18262ec83c5079215040f483c72dfa1fec24c81e10fe6165c781856d133a26f44f18a0713da07dc0b583a5298e17b443388a5017a02fc45a8973134a540ca7d89c68bb325b44c785691319151e2b28563131d13d64fc856f130d12f63c4880f0f6112b62e8839e88e718a430e86270c4626244fe8a0308e31e24b274351836a0d42237c1e7100d) (ReplayFast.packedGroup 6 0x114422188010fde1ba46e885f30bf2130c50d8e6095633efc2618e60945b31fc38b8c7c8fb31f6430f86251369286eb2b84b8941b3f14b328f568fb31fbc3ec8a0b141a283c80784491fad283e230844f1f71283630c862526d21f1a505ca0b1cea11448074a0b88ce113c72e47d98c3217d42fc93df08724e3c3ec8fd708ce394a3ecc46108c639d2291c5f30bea148c5fb8be30b463002291c5f30bea148c3ec8d8891c73bfc5fe457b8e9e1d343fd89b52b450f4e1e983d100164e8a235c16b084611ac47188eb120211dc3ef857a8a5b160c2964447a52a265c22386ed0cee26d20adc81902b528262ae856516a501be006806e940f00bca004493901e16fc04e8492940716ccb544a01857a0afc60e49ffa84e52724efc64113bd1c9637b86350f4e1a24392893f125e040c5f949fd8c7a1ddc76a49fb88ce48c24fcc7510efd27de40f959893e713342a048fb9d96233447d49f18c865c6a4f7c63d0e7927b602c933e93d74ce421e86990f9d27a610f943b0cc23aca4f1c0cf003d278605a80ad13152696ac48fff0e5e1de44d29002892b509c24a933c93bf09b49f642c5858a5942265c10d0995277637489d98ff61fb43be42e184be0b8410e49d78f2218aa4eac5c90c0e0764a824519873a070201fc03f022e14640a149d38cc218f43b993812e461a6c31549d18e06192c58d82db001e08b410e46638cc64c7a43ac65900920a941f28875240100460088fba8d27004434949cf802240824e6c01128cd272e008948490570044415431780220c5a414c01110511b5600886d4891b004424649c980225f324e3c0111b051f1e00887c682fb00440be48278022209a223c011088d271600896b693870044b2e40af802202ba0b9c01102e5270600895e0937f0044b0c49bd80225c324ddc0112a3d26e6008976290bf004442f49b58022543a4d7c011298522c600888b0935b00448ee49a980225d8216ac01105a9269e008902a934b0044a6049a3802244724d0c0112b09267e0089590933b00444da499b802254324ccc01128dd265e0089454932b00449ab499380224e924c8c01127e91e3e008878e931f00449ae498d80224d6a4c5c01126bd1cfe008873e803f004400f462b802218aa474c38f2d2a23a430e4627917622dc45188a70c4d2626384857f09c9261e00893810d361b524b3c61312cd26163a8962e93071fd4377446f83ca11ba433c61b10cd1b062d386c093030e64a9c497f893635ba4bec5f715610aae3c982aa906702f4a6747558eaa20ca4bdc7091d2d125e067849692f31b3459b47478c721d1a104c20917e125de130977e92e317cc64a496f839e3a924b6c1cf1e5d25ae0e78fbc92d3073c70d492b839e406248dc1cf202d245e0e78f5c9213073c7804905839e397a477c1cf2039239e0e78ff89183073c80a48a5839e407a449c1cf1fc122460089468832b203c0ca4869870a4332433c6212e6521962d596d48927080424948618eae5cb2419c6212e01204610a8fea90131d5c9cf47d98b764bda32dc37f0cb51ede19795748f6b1d447ff47ad903654423a4c82127711c560e78f988a6b113c86f447b8be223acad388330a6a11ea37dc44d005656fa36bc7e9295519563c585a7084653b2314c599278d189e77b83088c4708342eb81ba8c3b1edc3ea87b4818f031c6f84609808e19641258ad48bb31474a3845578db61b8cb914547a8b63bf2277c74f0cd912de27784b7081a5a7a299c38d17cd13d600887990f3a217a277c4b721ae100486d44b78812106c20a92ea893f1b2c0984491ab1e44f4239c38919e511c62cb85910f26179a234c469071a0e2c5fd44699a0e0e3c5d843e1a236489c232923c879350941d843c780221ca43989590878b102c94243c3903a51f21d2d0bb07fa430a1d1c3ff082e4a5a1cdc753063d0cc68bc916725fa114c8aa416da6824b54962844925c5052636586e8827f33a4374409b91ea24fc6974073841602cc91a401d867e0d2c030401b843e3fba00bd4b7122d004600e83c300220f2400b809b00e6239c2938125027a0f2400b83c3013604fc03988e70a4e25b400d816c80e7026c09f896d0661006e09f896d078a0f2478180170c5200741e1801102860b74292839b0e22507404d83c5079204fc2a081d9002e5bf43f586070ff60f1c0f4849900361fcc2c781490e8225b478183a3131e26fc50480611392080c0b882cb0612229445095e31136269c81b837f00e50e8e04d83c5079204fc2a081d9002e5bf43f586070ff60f1c0f48499003617c43f9858f02921d04781856d102225f44c5897b12fe0e943c682cb2c822284451889b125640dc362837f0fb1026e1e283c9027e15040ec80172dfa1fac303814912da3c0c00e83c30022263450589bd0ace0cdc1f085250a4e1c44092934b0746283409e89af0736271c16596411142226c81b837f01350e8e00b83c9078604fc1e2854103b25bf43f58607131a25b4505856707c21494314861d1f010c2e8e091b309de4c1a09fc0170c52187431386230f5a0c2c4c489ff027e1f4cac0816d1402159c4f8413f802e00741e180110792286c3d6830b1332189c311861d0c52262400b801d078600441e489f1027e04ac8e091b306a313a48d8430b802e0c2c51689048617005c18589790fa605b4234430b802e5604404401786a2))) (q (ReplayFast.packedGroup 6 0x3c4c7ee86171cf63d244bb807d077600b4b348ee51fee0a94126804904ed28a608781ed14520f5c53f841f0826383a53fc0bf176e2582514c2ed059238cc514824704be3b947a482991cf6036c146829b1e26131c5074a2983da0f5c1768a25a812286620b8fdc83db0bb4164880103e252d4320826d051a502410e82b3001617a451d80bf12c207b43fe87c50eee1cdc1aa862129c117865148a250aa628aa087c1630bc2043c748891f87c620040f881df296a09b41468def0532247c1598e831c723a2407c82a50496036c520410f842e058c05f896109823bec29e8f790782043ca5a829b0f1a380c14c828d1f0a3b247248ef11e360114011807d14fe2b6a471c00b25e51f664ef8f8a8bc3058c7b78e9513be0f8a0b1c0bf12c2238c3ec94b502c637ec2f08f170e061f3474482ef1e3e1f14b8c851d100b105479247cd807a148468045e182c6238c05f896105ca0b8c74485e11e3d058e0ef83230fb252d40f881ed0ffa2a1c56a8bcb01f2201418e87cd1bde38e4558816301b60c9450c47cd83da0c8c3fe831d0fb252d417287cd1bfa036c0ae8a19064a2872402c8e30fb2190440288010fee07c43f78bd313d2098c10e800b001e0904a7c8b1a97a7238c38187d903da0c8c32087fd063e4d4416e800f0d0208725e5c8e30fb2190419187f703da079c3fe803905320a3c10e8e9506f2098c172831f14e23d4256aca8711c61f6432094b506461fdc0f681e70ffa0df417782e3075e3a343818ab100720a3c10e837904c6597a558cdef03be07c42f985f71c7203e406d8a931522155450e4a8783be238c3ec94b5017e25840f885f30bee00f42908d01150e0b8c1d78dfd156203e472280db151e2a4c2a48a90956302fc4b085210be617d475c4a87aaaa02fc4b0852106461ff40f6831f0bc2521ca5a85f30bea3ae470481df03e203e472680db0d022a1a51dce331fba0ffc7fb48e383da0c8c3fe88e3043e0c7c3f7877f26a1238e3ec80bf12c2238c17982e705e2247c3c68ec51d9a04540da941a923f190440081f11cfe3a541318661051a0874159800b0481238e3ec8641100207c4772878d04c6198475e821d05de002c7d694ef04811f6675983230ffa07b410f831f0fde39f23e6cf51053239123c6c64104c64fb2362c6c5005a009c6f746c59d36009470745e98bee17e42f443298cc20ca22f4c65f07ed16ae018813c8a8f10241fd8e0e8a7b277c77d45239c120ffc7c9447b880e17dc2fc8fb3083e58dc707444385da247a1dccfdd1e92404c78982a507710d961f8866c839b18cc01683ce82674e34016813282e317cc2fb93f30eee05c474881631bdd05c60af81611c0505362f985f70a8e31aa05fc599088602fc0a681710fee17cc2fb8ab1159105360a6839d02e3110c05f85f50fb105360a685990fee1fbc29181cd0b55053622185f30bea05345e980bf0aa6238a0a6c0bf088617d41ce96610aa62b5205fc4430be633dc6ab853d1a7e05340b885e9017e36720b8c5f30f9905365e585f30886355c67b853d1a7e0dfc0a685f51b2e16640ef81e70bf206fc7ce93df147502fe5e585f30bea110c6cb853d1a7e05c46ab83a1029a33dc2fc8d7f0bee364440081f1073a367c4078365056632cc05f86c50f1a15d423d8bf08f1b17cc40081f1056632cc79a8f0505720a9462b86811d650d962f9839d1b3e0dfc2fa8d9702e21e3413a8365114e2fc65a988b72aad2f2e22185f30a7a34fc6ab8cf70b321fdc3f785230b562f8c0fd85e91b3a1cbc5e587c88bd30dfc1d085f70be636443a1833d10265e042f488b697970a6c2f984431aae33dc29e8d3f06fe05342fa8d970b321fdc3f785f91f3a1f3c2ba8bc9ac723e5229ec5f30886355c0a68cf70bea365c0f3853d0b562f8c1cc942f07162d6c7ce8a3b8aea3e5229ec5f3088628ec6598d57029a17d46cb859903be079c2fc83970a7a06fc55093df057a2f2479a4a3b8fee079c51d827d285e16aa0a6c5f30886355c2f984432cca2fc469f8cf70bee36441d08bcb06fe05346ce8743102617a445b83b30f9b08045a945e98be617d46cb81710f1a17e46bf81f10bd2229c49483650d8a09d4a4f8cb2829b599422185f317e234fc67b85990fee1fbc2fb85f5029a367c5fe87cd12265aca5fec5f3088633dcb328bf11a7e05346cf85990fee1fbc1ce8523039b1cbcb2d414d86fe0e842f985f51b2e05c43c685f91afe17dc6c888010bd22d4c0a682012aae22fc45b81d52bc6229c0e68cb297e31fdc0f3837707320e5c2d54bcb888607b42f987fd06460c74691832519ed2f262ba8f2a966f378c6ac8b3b068633aa56ad5791b41167e62d859f18a92b269f38b4f0ac23612558c9132ac916ae22185f30bea286c6cf8d970b562f8a50dc59b17ce167c5f04a0f9ece0bb482547d9acc215542d0cb570b3e2d422cdc5a10b6e366a291c4430bea148c22ec45d0b622f2222ecbe10b362f72221c8010fde1174374845d10021fbc37784430bf217d43ec84370be6283c50d8fb8941f110c2fc85f50fb210dc22e83d70be6118c72e84b901e6105c70c4a0b808a011c264445d888617e42fa87d9086e11749b48a0f1f72403c22a86e11ff511765058e5d0dc211747fd44438bf217d43ec843708861144227844915922ac43708a0b26d23f5a558c8010fde2ac43764ac98892) (q (ReplayFast.packedGroup 6 0x103400483fb00122ecc08785f92ce23f8c05f80090bf2043cb38814d1cae00ac2f984b901aa1b847f9846512ae48ec4658fdf108a2d6c5e2414d92b2043a05fc009079602fc4b0814d09d605c2027c04f04d2536201ac22105510026004810f006a38ec4a64009821e00242fb85f92c6e3ecc0f685510ad62c620b8cdaf1fc9053605f89611cd205347ee8ebd09d61304816414d9cd202fc4b0850309da3a6c2608fc4821f59343fe814d0fde043c3bf800900c1043e0f381df07ae192c0f88171007a043a0f8c0090be617dc58b8b1d0a922c62087c3d9021d079e05f89610a3a043a0efc0bf12c2077c28e81e683bf104c212847a829b05341368bb32c0e0534400826d0fde21ac0a68f251c1e07c4136800903be17d42fc80f91ca6595406d963914f629dc7dc842314e9085e37a8e3483db00242f985f70bf233fc1ee8d08829b5024087c54705c1002610b8009029a07b413694088013043c0048217100207c413594b5051a389c76e82b32edd07b60878217001220040f8814d051a09b432082b3043a002ca6c8df3082a3b4a0a6c217021e07b43f787fd07ae1dec76e84c904be0d5418683b8821f002440087ef029a043c6fd94b505361ba2087c14d042e00241be853d123e084c0128045100a07b47a485f50bee043c78b93eb1e6a1bd410b800906fa14f448f810d0782502414c829b051a09b47218f431dd20f5c03e862f0d120d9c9ff414d843e07c440082b5042e00243f7814d09ae085c29e824b00120df448f815f150e0ef410b853d03da0024087828d04da2bb456f852b054a5994776414d8bb20ef42ec821f03e2200415a81ed0012085c3f785f30bee1ff41f185e904d652d414683d70ef6053412682a5183e30742a98c188bd3085c29e81ed021e02fc4b085f30bee17d46fe93eb2ed1176610b800910021fbc26b43e39002085c00487ef07c6135ea04829b0d090f8e00480bf12c206dc10b853d03da043c3f785f70ffa17d41f18deb1cf6391413594b527d60f5c3bd852b0ec6093463543e380120f8c146814d842e14f40f6810f0fde17dc3fe85f51dda37d49f5826b296a14ac1eb877b049a05321f1c21700120df429e891f0052061c0f6810f07c614ac25d9665141a2b5c14d8a0e87c702fc4b085f30bea5b6a1dec2170a7a07b408785f70bea0ef47b593eb28990ef610b800906fa14f448f810f09f6143c50643b9821e102c6fe42e183ce0f5c5138e15082a3eca0f6c0bf12c2135c10b85f30bee079c1eb87772acd079e209847a82c7099cb144009821e02fc4b0800902c636bcb328f6a82c7002410b810f017e25840b18f6b1f92192c6fe81e707ae105c5db8f5683cf085c087826d281208747ab800b0bd20ffc7ac41638012085c29e87f703ce17d42fc81ed0f5e0de40b194b504da1904a04821d0d8a002c006800f007217a416f8b1b1fee189475e902d1cf63c4c7198fdd077a011c21f810d03122ad4809883b0df5058e3fb81e70f5e0de40f68009017e25842fa85f907ae0f8c1708095005206241dc816300820a84b1c85d920261f64719416387c600a40c481630773085c29e826b1f925024b1e8f131fba513456b904a85c31fdc0f387af06f2002410b85f910da09ac7e48033281252e4b1e8e7b05c218b430c904b1dba4c941dc486d8fee079c3d78379001202fc4b08163008221b476185d9054121b640087ef1cf621ae14e86e882c70f5c0b18a191c65058e10b80bf12c220043f787030c962c6c16d800f02c608723d7c7af1fa11f660c4802900fe40b408683c1042e282c512825f1dca3d2410996148f5f002410b94b504da1904a04821d001617a451d82170a471ddc1ac41ed8012085c05f89610be617dc7d681ed051e3934291877704da27f4a0487c11f223ea423295648a473f440f6c0091f5a192c3818217017e258440087f70fde079c1bc8b1b05b6003c10e826d02c70d34a0387c10dd100260b183e305ea148c726828f1dea08542fa85f7042e14f40f693eb02c60f8c17a85231c9a3e7408686f507820f5c31883670fb221b44358e09004a282c00480810f5e3e52435c21702c60f8c17a83d704d65024a5c8f910c2e0ff4b348f928a4717d42fb82170a7a07b49f5816307c60bd47ce84fb021a1bd41e083d70c620d9c01485231dea085403e87d9124621ac462882f1416382413594092c7a3e444ab8fa88fb317d42fc86890d162f247d445238bea17dc10b853d03da4fac0b183e300520bd47ce810d0dea0f041eb863106ce2d6c7ca807f0a463e44a048ead052209ac76e8fa91c12084c0228f0a8a4717d42fb82170a7a07b49f5816307c60bd45ad8f951f3a0f5c3188e6f089a231c49985231c1209acb1e939d1f51148e0b1841707ad07b60878f5105ea3a320b1c641042e09b410e800b0bd252d4a04816305ea148c7c841638c82085c136821d001617a4a5a853d281237bc74d83ff1d3d043e0b180bf12c217cc2fb810f05d60ba43ec81ed1d221484a4383e30d024fca3eccebd0fb23bea0f6ca7f07c5043e0b1810f05da07b47b78fad1f92382453f8a87883e0f5a53fc77704ef09b41ac41ed83da085e10b827707ad28a6005821c84ef058ca5a8e03144e10247ba42178cde1fbc2f985f70ffa1e0cab341ed821e07b41eb836705da042c10b880103e228a41358fc9051a5024a5c82990566) (ReplayFast.packedGroup 6 0x6c44f44f65a84e197cb7a83f49ebb1b546ae49ff93fe19ca2c3c2d3069d05ce0df81c1006205ca0c0c6210302161c00f817b28053d6e0f08093131d3d662ce85b5171d10062d98400830306040bf87a09eaf566c2f14f53ae8e05340d080f89ea3207466d80110c861df27a4c41f213d30ce622832f186516b663a8af70aaa31fa2d2c52f0a5606942c085e288bb11746cb8d890b4a2f8a22ec5ad08b9248663b85a917211cd63428734880316fc5c84185830a4c3420089209e6b1becba2862a803b007479a833906822d1a79acf3500c13d0e3ac866c9d2b054c74a4f3586960d1c5894f2f875207ca795c9cf0f950fdea1b831f137601640448ab307ed3c961dc811b0a553c7eaec8d8a9e3759fcbb24f179056217c342877e9e27559c73d86829e1748fc5a24f058c961dea646d433191900d621180349e033bf489d4c8d9dfe323277bc81d0ef61ffc40e877b2f4a3bda77fc9d713da15440578aef065a2ca277ec45325bd3bee96290d5082e4b9a154c42305513bde3f9862c9d7f3afc3394ef5aace5dac99e86729de32b84573833d15e93bb690f909b082e48621b4c3691c113ba64c4852a9dcb20643e5464d8c9a4dfa76ec6b10d6e1e3c7014ed3ab2658ba6dbc9cf282d35266ec8db71a925b846674ecd83962caa765cb571662072c5924ec996aa15ac6ce4ec5807a591409c89a12bdd09a6134931c9d875c2c5ea4ebdacee09cc75cd33d2ae53ace685831c9d5b07a49bd82b49d4b2bcc2a88aee9d3f018c52b4e9ba9ea051a74bcd0b064104ce28781329d2b13442a04b0996125cbc6674d778a8e5bda1bdc37b0f3235da748c63d0d0a1cda746cd2f23893a2604484989d071a14362852a9cff1c045124e7da07e4e5273dc65f2e8937461d4836707ae374273ac7ff03d61512737c69f138d39a673490e3081a43da734c41508364c0a730ce612172103485f4e61882a106c9444e5f81120c6c729c7f31ca5397694890c507fe4a6272bc9bd0ef502be2a88b40815302a40574e538d3e342a726d4372acd26b64d6898b03e539263cf96849c8b20643744e438c86155c39e4e398d0a53f271ac6c5286938ce67787171ae5386e1a6976a93bb20744ee4e1983ba07bc07c49838fd2260a70ac685280d383e4f48244836b030401e81b51342045c40089189c1303d407681f29c07342c1b34dfd80a6090a4e2c013138937ee5648d889beb205c2fb4df3875a0d9c15a8d0b0cd2090a6f8c6cd075a20744de83669bdf2bdc2b58c7e9bd73d4c5824de393d2090a235c5a908d51a3e3478dd18f3218aa6b0c52527e5271600589c4828305043ac862a8b6f16dc5d74d1d9ac2358c2aa8b3e866f347419b8d729b5f33b46838d03140633d2101c2031439360e2d7943093b3273c4ec4d778f3a18aa6b7d779237d353688691130896443a697c5050a0e14049894d2b8cc60fca685c75b0eae18aa2f0d5eb0bc133fe34c836699cb018458b856d1a0533263b7877506cd325620f840720ad2ad68a18ab5226d31964e087ce866f0cdc5a24c2ba16e49e41ff927a97fb414489383ff22512fc685b841524f12fb65e992c3080e4ae25e9c3fb08264b325e5c98b2bf92f264d68378978b4cbcb364bb793b2568a18ac21f0362176418a868d0c552ece8688d4d15892d6e40b87ca95f7090c0b9898f03e5271600a89c4817f09a405f41bd83c6076c0de4ad7835a068c0f94ad5822a286255ac41720a52ac64de84c08f7b1ef43424a93801e2862548d6810ddd288eb1787810c8626f250bc7a50f56488a508ca231522285c0978a10952304ac0968a329447288c53c812914712a1ea10960c94ef1e3c3e4443f939210fa535c2850d3d28ee3f587fb0dd9281e15d82bf190d084e1098a06944f29ac15c8a92944b1d44b7f41df8daa077a50dc2bd183128662ec82dc941f15646ea443f8d3210fa12dc25b076d28364e4859494170aec15f8ca6940f1a1c1df86350dea4e849ce44f5875213d41b349ed968a2cac5798bed1611275e2ac856b199234ac6388bed1ad1274e9dd94c527d526960bd801e883b2bec9e9841c933b267437593691c7603f24cec4c30c8a5fa24c9c4b526f926362e8898c93232074340947c85130a240bf948a930f1724a8287eb0c0d258640d951892b30d9c0049422929b015c02981f28e1b04843868f0e924755f40a884e4923f0bb47ad48798a424cda436c0310779201e4c5813b2bed20160fd833b2d21200621d84390d32164a3fec1f302e60ef2004c00913d91fde0048a068fdf00244e946638012198a3ecc00913ad1ebe00489a48aaf00242ab47918012261a3c2c0092e791de600491ca8d1b0024346470580124f62302c0090c091bee004973a8de30024a3546c580121c12342c0092e4518b600496cc848b002412245f9801250022fbc0092ebd17d600495708be70024b2145e980121e122ecc0092a85046e004811a8a9300244ce45478012502a29ec0090f21135e0048992899300243bc44c18012264223dc00927010f8e004938a87af00249de43bd80121bc21dcc00926e50d9e004880683e700240f942e183f60e04b79946083e30ae415d8a9083db0024382967283cf079c0f68c690aaa31920f6c56122dd079e5768aef0a922bca0efc9bd0efd05c6004819d0de1053600489ed07e5043eab18a1a817f00bc43c40098012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43049568417251934c614e81b486ef0a640dac5b1294202a45a2932f01fa12d46989675036a0a841bb9607050a4ddc4e69475066a09448958fe8939b564c40e89cd0efa363e36a8d3b8e065c620dacd31168a4cbc2d894a101520a34a3a81b5066a2f1a0dad593103a27343be83d70daa06d2698cb4501fa4cbc2d883a90d724a2c371829b05222a4c1b940358bc634c469d810f006a3b0a69dd0c12426095c9564a93952608720bfc01902fe38b2681c81d0ef927c63598a228b6302a415485b10166340c19a839f051e5024a5989f09a6349fc9048257216d340e2d88cd1853a4c722d8c2a901520cd45a280fd2cee12d42d8959328123344150937722560cd45f88d0304a24d4cab94d03977a309c1c68c5a99a32d1405482a9066a0e7c0399475178f094465a49f1a8ea27c22d8cb4501fa1b8c94586b90d66126cb3b8e1901520aa419a829b27da2f142d84b45855258f4ac9803316892ef66268c2f1872313c0e58c24974742e423290c493e309444f8927f216e105c93c4251a0fa09422d8ccb50b624d4c37ccf352acd16c637c8bc701f616c25a2c07500a23c6a37cd1d52412093493f42a981520aa47694587ab261e0a154c6b30152288a110c5bb0b7e372a01ac035071e34c463f8db919a2367c6ed822105720aa201acbe3177a2e445f78ba3033200d460044db8b0e0dd2245c38d037d0b8616c84db05b5031e25a80c6837f203c6c7419997460ae45c840a99a7602a2091c81305c1030637c8198815302a4136834e8153048c1a7959b015203040598353103a15ec3bd81bf0916568c4e6959d0d8e1b546dd8bc72ee5122e14e80c0837f09c407984c3026e48e40c240c182460d3cacd80a906a620742bd877b1fba0304ad189cd2c0e1b1c36a8d03168a570c1c697728183048c1a9881d069e15ec3bd8fdd01824cbc70c80fd2b3602a472182912c0e5dcc5e3963306e6178c0e196450a4d03069978e1901fa082cb3681bf00e65db49a585210182122c72196752ead3d76b6e8b7e81ff5c4466d80ff0a8613444d0412385320d4c7ee80fd096a4cbc1a7959b0152207414d95932b4627343bd86c71eba1b54091839f0bce06d49bb8fea836b5054b8c412381fa12d4b3b932f2b365db410c971913421c043818123036a3f9256ec39f276e2b727f1c80f2cc6253a56ecd691fee2b742ac8dd51fc6364256ecb7f15ba23a24c6c3972eda1e844c685d102764d825a2d6e71689340e58e85651a053fee62b8c7f17223fec625500f90161c5c3b5500398d20ae46614ffb871e05b27fccc2918fe0e445c84d69968a15646b44ff795b215645ff4ff38ab236427f7d59310193fae48c8fe5941236227f1c5bf11d13f8639989969fbf1aec4d640a9815234ee35d834f06a626b63408db688e711cc66f491d9b5e11a4676465b80da0ea495989ac8c13196c69d45fd9316150a054c0a906a516c62b58569123a2d1a054c0a9069e17ec06a881d0d0215ec3bd85b1016602ac2fe82712b46264ca3e89cd0d8e1b542f385af0c1236ee147940f2e3118262fd977104be5c643808a25168618241b697370ac234722fec29d0b630d3c340881d015215ec3bd85fb0bfa36ecad189cd2cea0a8436380a31eba1b54135821b0e7a4cbcb3b8701124a165c2ee85b11f7917f61a78681103a02a42bd877b0d723f7407e8e19265e59dc945849b0aae332439e87871fbe3f842fe892503860a441b945fd869e5dd43508681103a15ec2fe877a9fc3082c5e2852128593f7e7ee928b069e1a0440e80a90af61dec70c8cc90f0e1ae407e85570e7a59dc99786b30f4254147ef97750d0220742bd877b01fa126c35085fd8e2203ec00b85fc9fbf082c2e881be823f02c4055898b1c125ddc2a0811f13353ea64c99369016202ccab38b051f5203b436e83bd1d225e227d4c10114763ea42a24b6da67a5d92138c271263902a614c834f04da02a41a9455d8ad65a8a054cfdd069e0c8c2bd881d0ef602a414d95a3139a1b1c36a855c815320742bd877b01fa12d424d8e1906fa5aa414d95a3139a1b1c36a85af16da082c0548a031f7917f62b585fc8abb15ac2ae8b3e9fbb09ac1a74fd7937e1ddca274fd18d7636de40c89cd0dd21b1c6db491d923a5aa27e6cbe51b425a346a04fc59f7e4164225905e9f7f119422690f08c13487496590d123c218248fc45af8bf6556c2d74ee99dd214ba4f8c36d2a5916c615080a3123116be56285af0b622f9a1b2c6b30d7226f440e83670ef61a144f889b50f4254141b2480d9e0a08722fec55116e9005e40680170bf93ef62a8856b169d03ee2b5955c818f207455995ab0d96264c06386910dde4d540ee86750ee20f8c07d967f139210f27ddc751222d3ee64e083669f6708b4a314bb790322eacac989cd176e14f44e74fada67a197ca1b83ee9f535844b389500928f0a944a34fa586925b920a0c14106cd3e764df84c89f3320744e64edd8756206476e86ec9f2b20643e74f93937a395c3dc83669f23023c21c4f8d929a09027c5d77d0dd53d4e1b586f0985730ac3d3929a81533d4c2a281e92cee055c05440c7a68a56ac90280c69f0b1a14aed4f818fea1f3a7bcd663076924de49b939a9cdf1fcc7374f75a1a6101c86540fb93921a64315843d279a1c2400980fb124a0fd27b7c703132d3dae89a846725613d9e10f823f13d3) (ReplayFast.packedGroup 6 0x7840ec81e902a25c4404993450dc61b6cb1c83670f3e1bc20fec6b90d66013c37097111a160c7a0c1c6b90d6603f4b3b928b1a161b8c759831f046a0c520b9c035030602c4055817301e609a451d89ba82e7060c01a81fd0d0205ca0fec0b10156263c1d586eb04e6564c7048233063a04744cd4173806a060c05880ab131e19dc0b984b52b5628ec1fb95e7063a533481f899a830700d40e28183006a3eccab38977286d060e01a967703061a045cc89d72b461b1c4e6418381fa12d4b3b818304e6564c75c418381fa12d40b9c0351f5a5daa08fc399277607f207bc3431ac902a619e833b16d501ae19e832b1a3100d601a806b02e620644a380f70152060c0b9803500d61aec170829904e62704a2788190f9e0a3c33b963f1326251c36e811f07de25f431595db0d3e173c9ef411faace02ac05895770ffe047a170c03500d61aec40c8993267a060c05580b1128e098cac9976481ef040407b418380d61aec0548035128e05cc07e967705c2098c054803502e601ac4a386bb01fa59dca0e82e113821b7433e8e191032091c06a82192c0e060cbbb9567160a050474a801f050e0cd42568bfd1746119419bc4092509060e01a806b0d7605cc054960701fa251cb3b941d05c21b7470c881913820d9c33b932f132610d41f98537002a17d4a0d8b05066e149c3e282a1030612b6952856b2d910b8640c86e92b2609ccad2957282e700d403586bb1032251c054941d02e61ba4b038ce9247248320c0d2a725121184951406b80d60b849b480b1015602cc4a380a90a720604256941d0b4a1b9407a93691f52028420a8dfe8b4b262c51d85fd12ba2c14a8b84d1280e27b229cc29d05c112b64a3956685c3251c0548035283a01ac0c0960701fa1b84b3b867d0cee559c582941f2a2e18ac2568183050a0b82256c03500d619dc33e80a9030259dc4a38b052ace545c315941f283a4aa407e86e51c323854b0386e1265e0a84256912b0d3e4a942b5879d036912b6b0386e5096a24f41b383370a8227cc0e188d52eda03ba19bd6110a6e17d4471852a830301ac0b9c26f006903de07b956681ff1b142a140f7960a545c223406b928e00d405480ff26de564c03580ab01624c745b6827280d703fcac9803526de251c054806b1d7903be146974e80d703fc3759593006a251c036806b296609fcbad976480d7581c01a8261128e02a407f936f175659d4375849b00d601b407b80ef283a564c12380d52ace507c0b982a126ee060c0c042e1a54a15ac0dacecb16a905ce5829567283a0df414681b5066a5d9429f955f099e501c0bf81730b320b849528f6b0f4a3d72170d41d0ad616642d091311ed61d8caf84173a83e507417092a51a9215bc0b942e1ad522d242b58b471646072c59741b5960a559cb35861f0c42501c0da81e10ffa16920dac1f3179614e4049817f0a4a12b421b4181a54a15ac764865b1d9503fe07f8291296503fe14e80350152251c07f827301fa3864b3b928b2b721b8c35c86b30df105ce5be8b351d9a2dfa07fc03501fe03bc07b86e30db612d44ec829b0522098401a89470152507435c95cf0d66559ca0f81731e8651fc4da417380da01acb3586210eb253f417087f9030214bc0b9886c83031fe40c081f3179606d404942e186ce2f247c38f6d05c20bac7a5420b92b60cda07fc03500da1ae4ae789d92e22336c4a395672a2e150c07f950529fa134410585e313db506c29749d9928e2c124ebc6810d762eda4a3c0a9006a1a042bd962e866b477c8fb9299128e485a0f3c221180e16e45fb403593ae0cd401a89d90cea19ec558803513b219ec6d78b45006a275c4ec94330cf619d405492a91c3227b40f3853c968b00d4a5a89d98d76206405486e90d8e1b244ec49d7968a32344eb80b101561904341865f0cba5d92558c3ad0d9a3b0c5584c8d93ae02c45a2867b043927b655889cf2b81275e5a28f17191a581c5a286751e2e386401a92a90cf62ac4761943309821d440548cd1015200d435d8f1701fa2d1470c92a9137e19d433d8ab11d8620644c984c10ea250cc23d944f06fa1f242cc849b225608749f6800d08720aac2be91c31a3a5aa44eb89ec9e2f52d45a2c0350d762064a3e86e90cca564c0549117168a2f1a0ddc44b253900d601a81bb1e2702c4a084effa55e4a3422b92a29c5b04740f94e059c0a0282710c1b1049e09246fb4daf816208721bbc1b11e32092c6ff41bb806a0ddc0dd8c8dacee19047894a9396a62cc45ab897515a5131686092130496476a0f3c7511dfd06ee1bb80fd015206ec01a92a90dca386478b8ec3286619ec25a9677043a002cb0894731dfd06ee01a80a906ee03f437092a90dca386478b8ec3286606ec15096071c5906eeb03837d015200d41bb80fd0dc24aa43728e191e2e3b0ca19867b0cea12d424d9677265e08749f68a93001600342629611073e51cc10581bb19a244ac21f843908f617442be95c303ce38846d78d1d191a4f0c8014ec3850252ca716c69b03060d9c3a88cd0986730cc5764db9a70e0c0c9ce4cd193ae3342698cb3b065a2c92668cb4f0aa227b2593cf4108ca39022d8c345065a2c9a1bbd4b500690aa640e877e830744b40c1912a836b160cb1c4035815216c4a5081b5016633441bb82a91a621bac9b7849b051e581cb1993df066a178c01a8ffb021e)) (q (ReplayFast.packedGroup 6 0x1e1c24d804f00da1deca39871101f606fc055804f006a1d4c40e877b0e2201cc3508011018e59dc5cc832300da040424d84b50db617dc3c38321267a030c11c947315ba03ee51e86a104ce03ec00b8d6d0b5a15ac4b282b906962be2133ca3d01f650c4b548d6c837f05541b4836b071a0e3c5da4155ac0e5dca061c101006a02ac3a9881d00e6013c0614101818e013c7c540c7806a02ac3a9801100da59f4a5440c3875626d42ab877a80e7013c01a80ab0ea6004440e806d28fa1ba4364971300e605540a88ea3133659da039c7532e260c847af800b1d8e1dea027c03500da01cc370804f02aa0404b7b9710809f01cc370977d0156207401a83ab00e61b6433a89b50d8a1d4c1f1867b002201b45cc80c7127a0c8499e947313921ddc19187870dc22674350967d2dee276c0278e83238652cca7385e7052a28f4ae18d1d08d22b0422e81be80e700d4039815502a2266c01a807302aa34b4b3b407380da3c4c055881d132600d43a9801106424cf45cc94730cf619d406186dd0bee27246e88777064624f424d806d0756099c9978073073e3d5c15082752822581c9f693b5001e246426f92431526470c0338335176501ce03985f529b1099eb3e8ea283fb36242b58b4c818700d403683ab018607840ec81011aee5c42061c0ab006a1d4c008806d292e0c84058d4d900165042055c011006a0b8401a80c3002201b4055829704cd02ae0618035016202ac0fe4267a96627fcab341fd802201b451d83590333263c18e40c5833205ca061c011006a0b8403680c3002200d4b888cdb04cd030e06280fd096a030a062c0c5096a59c4bb58034818b0314169806d006a539c1ac81fc818b0b4c35c86b32e22004401a80c5009e3a5a062c2d30dbe01b436c93cb0d721acc35d97111c7600d41d5952128c6031411c8df30c561bfc38489c90df6178c6b042d380da00d4b8880111476099e1ac831c802300d416a801104ce01b440e875307ee0b4c78287c687ef1d4c1fb800f10190fde3a98b1b0ef5099e1fb803505aa1d4c40e806d07561b7427a826687ef004403686eb282252d4a9143659b822f5a1a5cba70572259216ac0c300da56ac01a801126de12d451d8ab306960d94a138cf904fe3b0c02d88310cbe0fdc4cd82d5022a18f46f543f7818612d4008936f296a03f21b2c65f063e50dc0aa83f486970c341878f208303060422a845b252109a60098240818700d406182691c99099e378800f2821004614e86b3006a0eac00884b50d96099c40e85d910be1bba133c06d002256ac25a80fd24aa0144b888ab30d7200d43598d0b0d760d64441831f284e19ac67c827f136a20240188dea802300d435980110696288c133434b8d721acc68583ab0db21b7c37085d92e2226d4330831e84e308e40a3426780221ae401a86b31a1601b4a5c967704d20c7a0cccf0b068a0d2c6b94173989631f41a48af280231ae401a86b31a160eac061801110be1c2c1f14011802200d4061881d061a518c19186b90d66342c35d86a100da0eac0b980fd265e4a2c24d85d90bee1e1c133836f2c6650249f6966d147a3d5c3bd871106ca09c408781992ee509c651e82710332005c5a489650ad60ae45864199974a0da40cc836b99de0e445ea4199871e06621b4cc071aea0e2c6894365aee63fe41b2810f002d0d966278c7b18b62e54631881502d626ca19ac91d08d20a4e6b38391179d09c6868921d04ae4b82133d5b105bd05ce03694b8802300d4061881d061e0c3435d83ab00224a2c2fb836b1ea600541b240118186207403680350756461c00886db1ea617da008c0c3103a1ae400886ef0e06505a061c35900db01b40b980c3053a09b49b740c3806a01b41a68ef500da099c0618035069a0eac1888271052619dc33e87d913821c0ca274293843614e2138c26700da09b401a806d02e602c4059887d069a02ac4c783ab0dd63824b03974d2856179c2f185810a55099e14e8172818700d4036817301660d3414f8271018612d4559936f132604044ce8a3b04ce206419089fd27523b04a1540c380da00d41a68ef505260e6440c80c300da05cc14f803507560c3c19a8e090dba515a149c03502e601b406180b3069a0e7c77a83ab061e0da2061c06d02e60a7c138803507564a540808a3b2a2619dc1338321052614f476e96f905aa2d0c06189a8852705cc01a806d053e09c40808a3b2a26099c19086772c464a5414980b101660d341cf82d305a2265c315899b13421a7c4d493df086a5414582417382e609ac0364343a70a559a0b9c1730d7600d4036834d075603f494586e31c720d0c18883672c0e0a6c1fb8b048b4b5804b1c801927110fdeb3b932f1d8a14bc295966d024225744c4434381fa00d4036834d05c312d477a417380da09ac0b99593006a01b41a6932f2cee0b84b03821b07ee0a3429c8ed5160a3b14297966d068514e6b3a8819289e1f1c395952687ef05cc01a806d069a0b8410d96072cee564c15083351daa2c14762852f0a564eec1cb834392ba559a19ac03500da0d349b7881907321ba49dd8b432ed50cae7198d7485c305cc9b7803500da0d3477a41838ab637520b9c26d00db00d40b986b30d7201b405880ab10c226d46858235137501b601a8173030609840364269a67a5daa036c6b90d66060c685806d07560c7c18d89bb0522) (q (ReplayFast.packedGroup 6 0x1b442e48437138e1dd634c8add0eea251c5974b19864e208430586830cbe1974a2c9743096200444ea8e7b0a7e10dc0ec81e90c0e257c0a385130a2a1b444e3912b05321dd472e8c2b128e2bda4e3cb0d166a2c3a368c26715b9182e32083271042182c0ee96230be61a0a07fce7b0c56271c07f412399ea2f745a68d8b1aa234f4094812289bb1b1426e46998da2295a2cdc6cd0b350cfe2c0949e8673342c199c287016d0c9e5998f9916821a64599881d16321b7419981970efe17dc3a88989064e0cfa199c69906662624a21943706710cce5998b190dba1db422186990cf63e6440e83690f221dcca0893d103be003c7058332849f093c12482532101093e84e824f23992c66599867b103a28ec376937d0efe2c64bb39409096d1a665998f990d322d065a286dd16822c725a2c67b1f322074a4b8a3b0dda50ccb898f6f0efd2c7640e81970efe17dc4158b1d047d2d0636e821f0362004440e876d0fde1a1422189ed10be258c67c84b88d33502434c4b199f322074376937d1cfe265a34ccb33103a1a644c487510efe398436e897d10be0c5c56e94111646002c58c83378eea0cdc85c4b198022584423e912b04cd1a665998f99103a2c3ca089409001600845868e610dba1a643bf875107ea1dd234cc3690cf620743b9847b09ce077c34c923b16312cd62258b1896670074a4686410d06197c32e941100420034a049743160a32d4ab384e7161e2c34aaf923b087a2c62597cae7057a2b7a595d437147612dc18f865f2dad2ca662682bd183d0a1e04482870d3d131623084c4964700e4a084b1d850227b258cd20f23b2092c85e44cf899e14aa587d0c523be092c90b4b0da41642e412591d695f335c45604ae587de5b3c5124ac186662b02571c0610abe159c58e4acf959e484a56ed099082a482a567c5cd27bd2b262e4940295830ce46114ab38a5614e4b5f81ec95631a6c3d049efa67a27ba549c41f21ad2a1e00884b8947b207433d867510561dfc3c8c7910ee527ee06794d893df50dc1f795fd0cce0c7a4f6c6611a3d2626752856b0ab231c24bfd71328651abea4e86ae8307060c6ef4947a7e242e2164c2c927290ce64a3898886670ce41998b13065a2c3a199c3450666335a4b1d4d9002a382a357d3530d5e51ca3b9c7730eda130434289ee8cd34e149a9853f0a8219a43574775882a0fec85d423d9ae208f4a13823f02ae5d1219fc33f16662c6219fc55906663362193c33f064e2ca42a88b2a8abb046416f44698aba5ab222fcacf1ab50d461bf838d1a850a4e234829319d90c2e8e0830b0a020d420c0c7750d0a27b207dc0fb03010e1e69b83871ae904be4b1897f1bc24c4422f914e825b04bc0968ad28a6714cc6758baf071e33ea4f6c7a1199114ce2998d5b07222f32299c38b0a6527a65a08553168d11560f08454834b06bc0d281f2835746646ce417d82fa165a0d0c1ab034207ca4edd17f24460bb49014119823238b24ecc9c906cd2736364866c93670ee40a149a1903e206c39c499d903e3a9a4cdc5650a962bba4c9c359069e207c4c6c7530ef5223644682c092b7256c579498995c60c94573495d8ffe1fc43be495b959a2b84572968d15ed251e19f91f290db35346b7845308ca46b216dc86d05b5247634a843685b72c541a28cea823b047408c8f2f05b522ae34a843c906320c488c89fb245920c6418846108c64482418d24908ca447a384d51d10610f8638483e086730cfc19c83271645220e40b877c90db0cfc19c8b3a8d2b1a5467f475bae821d6a433c689150d007600e8ef11f4a5cac62648658bee378a418c12910c920562ed852489231dd4248480d901a4a3c1fd9296901b101c2099284901311f4afd966a8ffb39d40a0479f8756380a32dd0270cb51c26384954f22411d6e49e83668e13112c3844759ae8210ec21c879b19911c96a1a91c28e13114c88c45818502160237dc56f15d11be67de8ff316a51a4e50481fc8cb756cca6d960882a7151429f81530d3916c661985b11a360ccc59f4035806a30c22fac8171f2516b60ee81b88b3754844d144f5847213d22c0c2390c5514f668589ba8a7314bc29585c909c913d6156869289bf37ec5648d910a9e2d4a25acbaf19c233ec1c484b4861b0c342ec82d2896b2ebc67b926519f512463b7868d0da9116e15f82bb08b511764dd87570eb626d4ac9445b9956329c2ad8afc88ab07640dc4443903a13d21fbc2eb0e490f8e2da859a862f186418b42e18d8e0b821bbc50f08850dae312886686d338841bb428981920a221a5c15129d50cd610f89e885c3208445542d598862ba419d8c2685a71ae44da89970cd908862d7822117ed099e72391ce837f4e5411c96f881f713f407d41819a5e3f4a080c1811dfd03ee2818e8c818f0db4248895480e73ebc03940c38a5614bc2e884e48157004403b4073988a293c15e8c1680db00bc03780b68023566c008404f9392179201ad3af1a610046055804f0d7636dc055806d0cf600446d780ab0cf619d402780350ea60eac95484c0802302ac01a8753002259f4696404f80e60a74055881d006a01cc08086db0bee031c359804f0ea60eac99780c30c4203ec0df80c701f601cc35c806d27da2f120dfc98d1c861dea07dc03501561d4c00880c72cee0c840618239020212d499e8b990646207403986db0bee) (ReplayFast.packedGroup 6 0xfc430f8eba8247048c82e841320a9048e20a841f22a1047e063833e81df031c51e40dd878a0e8c1d240c78666208406386d90c7603743408677023e1acc4da941d0f3e342c385831a81bb031c36c811f01de1acc41580dc823f16c406340cf886a0fd400980cf1ba64daa077c333018e1b643708821279612da063cadd018d03763408ac1075611b41cd815115c9031e08f80c703ba5072063c0dd023e0ccc0bf84b1018e19f433b8123049e44ac3009377127a0a845b2943701de258421c8013168103be19b83f30026005421d84390c4a16142e682dd01dd048e08f833301ba05fc06383390dba20841988b650fa627041cc8287274e1664091834b8aca158c5aa4339818e0ccc08f80dd02fe1b744108b6506622704772828792fa576a0bfc821002244b49d6817f04ce2aca06ec33310420044320829900720a3c06e80c70cee507459584b10dba0ce45a484c5295617349ef8e5281bb0a3c01c8641023e0ccc41080c701ba0a1c5b286dd096219dc4108b45041a02b4a5581a30b9a4f7c4cd8e6f029a55da143c33310420a6414780c701ba1b7425880390c82047c5b2882117e20a1c3e983318e723794863841525250a1e0088edf016e14ccb0889c1050e1ff206ed3d101ba1bb218cc01104cd0776a1b8b6482ff1bb49d680dd81ba2aca08fc33310424ee40bf80c7283a0ccc0ee895f166a076418c9645023d07761998b33096205fc063941d13de50dc1d582190cee19f459b8b470dba208474881dd073e37441a58757283614e20eed0eb05424ddc198876700c20bc417982e71dfa21b443e912282ff2d1c599833309620774127912b0b92175c2ea9377086e5a2421c82a10c4a0064a41941b073e05fca1b853883bb0ccc41093b906662ccc25880c70cee19f45b689c71042181c0ee8755066e0fcc47185272e6a14dc3ec4b6d8dba12c441086010b9217542998bf1051a0e7c19b83a91ba210d40a68f911cdd2d1e59986dd066612c44108011168e031c33e867705320864147941d06722d242eb80ad098a263c729831927ba4eec4004b498756589c05b86f11cbd2d1e599833310424ee45a2c4b100223b7c5a0d611066d2cd641085d518c92cce063833310421bb49d680dd19a50fe61fc906a965f204ca854b1dac120a8258cd3cd03752c3e625838d18fd2c36b5092b70f524aba57cc80f1ef12ac61b78ab095cb207422186f082af488c91087a5243901760ab805c95bb1a04063436987f243b219cc01106d237443f983388107020c7444a2b88ca28aa564d08d054a425a32dc0910cb528fe0d9950680bb033c02e419b947e066c51a4ab3a41642642089210947b09cc06346538b66005a109c65304250f1694783c5217128ae01586a8944b1a243544a1b895612a452a49ed83d23d6a3dec7bd0f72198c4cc424f849e27b42318465255d27b68998461225d1dd63368dd0864f0bac17a918883771dd419384610375276609c819d0012007a4cdc0a11f06112c7bb4775a5224abc224929e86d337443f9954c86670ccc3ba89f1103a1a0436c863b0cea1acc4da882b03be1dfc3b9897d06d226223bad567286e50743ba8273178d1dd619985b18dc23982199c011018e09cc3409567286e11a4a0e8333051a4f4456e87750b6215a4b6347758ade15ac56382bd199d16c6bc68a2a8667031c13986812ace50dca0e8219160a19dcb1f801115ba33a43ba881913821f3c77285db0b621cac19982a1289244ac2564775818e09cc3409567286e5074a0f846917e20e34b6f8b7f0ad22e02057cd690ad602ba3b6cb7516fe154c5c046d1969651b457f455f9e3e2dbc2b0855f16a90fa61f4801e818f1b4406395932c5e0072368c0c7067d16c639587330c55131605a80ad13750cfe19f928f083e42e219fc413082a430a193d28d089e4a1a127d291251a119c89340c78eea131433a867b049e087c0d88b450dba2c743b984c5064e2084127821f03622d1436e8675163a1a1442f87ef13da1db4221867b018e181c4b181db067d0b865978a12849f276417083270da2131450d95870ea616c401a83cd049e266a50dc2e10da2131433a867b15820eac2368703132e1dca4ecc6d1286e2b02170c3270da2131441082e10c0e07641cd8ac085c30c9c41084c50cf619d4368801103be0c5c57c86250b92031cae086c70dda180417093ed1565031e19385d5098a19ec33a882103be1b1c9dc876d0886031c1cf8e050f22251e59182a08da31b443bac4c50cf657e2368c4c50cea19ec19388210eea087c5a281b10dba2c743b687ef0d0a110c4f686d1067e07a44e88b988eeb131473086dd0da20eb49e8831714791b4600886d10eea0c9c73084b1098a251c4e3c435066d251e25886dd0cea19ec41080110ea22894ac3870110be271c57289471392181c0ee847a938f1d44a3996af03d627624a3c3f315ca002c009857d0b9a02dc8954775864e20849dc8e610962131433a80110da20cdc1f783f30ea227540098edf087244aa262d6070989197650d8c46898b0074262460b92be2b22262c641064e182c1b097430dba208434184c516ca197c32e8e7b2d5e14fc3fe81d90afe181a262c3270c161b74ba183610d06516432e87750cbe12c40088b1909891dd641093d10c0a0ad413e81db0c0e257c2e487a0898b4fb436889470eea2c342628b0e928f)))) (q (q (ReplayFast.packedGroup 6 0x14c452888210dd21b2436384bb14ae20a45278565142512ee41086e90d7e0044ac9967512e229043758a4b096229342988a511756158c52c84bb14a627542a544bb90160e9c2f8849b0846169caa3878911da23c449689030e8a53243608577148a059c51784bb1e0608344ac4563802226bc2a5c563149d14c62988011103a1ba43638f992b26152c3bd86d5149d14c600885310d31292600883af14912dce32f8b7282b71b2c0ad4d718b9213344ea86070fe65ac25cec26304de031a5b7c2ed2ccd034e02580d293c72e7451b82bd179914e6741853886e7278c5b783728a8b0f9c2a24d6f88261054874439b873601ca6b6c9ab0932078c0ed81e91b02383a68fc40d1391064e0fc809d0325029e0538d1e9803300412b824d20fd2236b4990d490e7592c152888d10e535a64c783529ac3362c2b78b4c9a9b2c14bc4956697eb169c6e38bf49847308c2038f48968f14bc56b898b168d01060209370942f1ea450b924e956349243d3924a84274b8497291e125c64b4410992dc90c71764558836680930a9402488628f971fb43fa87ca9a97198c1fa4cd99f8a33622c6c499011e16342374d498d121ab269bc05b003d16362c6843c9a6b03345994d31a20a09348464d2f87ee42c2696d10905ea41da677ccef236d347e9269105049647ba68ec3ff237533be17a93188d5b18d4356939727192ed645795d3174916de2db8bb519dd16de67d85b719ed346e2c28f90878b0f1422992f89a273c048a24cff99fe45448bb846122e533fe67f931508c64cca67fc46708ca4c3a677cbb90b6a344a611d0a7081248da2e3c18b0b8d08267ba841f08124b32101c2090405281e5038c2289cb17440e0445f83da5afc272435186a2117a2c5c58b087133968ff807d22a52df65be8257049a422229ad0e30a6a436266cd0e321b2114c82a4bf1803213442fe4207845a1d2a101c207040528665f88a1899af20042c844f18a1213c492342b1a93e37f415847358c861cd2659ce4906224eda568d42515a12f266ab8aa1057a32ca53acbc914e92c2615e8b0899570aec6554cd1857a2d22653c037028532260ff80e0961f2c3c6144401880232245ca4c01a1a6092c8f143e387c6043c5f18c070b4e30024d2c3731cee269264fc1f114cd303615e8c0c976b16cc2df8bb48cdb0d9c33689c8992333acb548cf6991316d463f4c338272135a503ca072319308e5218a730572296a5e4cceb057a322227bd24509ee492a3ccc9bd1a050b461688c2282e307940b846459dbe2f221f1c3e30c891b4e3f48c32881b1b4c20644db8f32136a646c2991b75318e7a886ea82e3075c0b849eb811227aa0dfc1bf286d30ce3fa8f529863205c7954c2b8ac2284a5bdc13b0272007a4f6c9ed06392b8e5718ce489af087c0d884d6848725341214b0b8b3a2dea173ccfb19d60e0c67042d985ce464208cc11905b11916baa8b0a86cb0d9403041758c8a0f54562409382ea024a613d61d056606f405b4c23a58e007a1a1c34306a5268e11789a2982f003c609cf0f0c423e6a601c5d72ed52ff6007962c97e30ea416c4bd784fe0aba5eac05128452f2e13580aa9793589c2464bc787ce1be25dbc26501552ece028971c9623206ca5846739e1a19ca4cac0d12b7122be4ca8415115d265684e84092449034667c8b10819b5b1406680d107e10b5e4ca82d7055d2e061b6977296fb440412591ec96232c4499e86172d1527660d389d89617367c2d48dda96132c24bbd856916152dbe0f1849896db3ff4b04489183c20cfa157c891055d2dae1268257211d2d96588942696932e0c04e8c12968f3c940614b45801a08725a0cb93013a295a15ad3e505692ce608b941a966b207c72b44f3a45648cc279922c966733e4ad989aa924718849f589229657257c5b24b21815a02d400f4b17a756044ebd9811102263822589cc8b06fe327a588ccf9267a2654b5382ae95bb097c9f14ac58bb61462559d0af1d2e0d4a51ec1e303b606e2387c2b1132a0abc3fd87f511220454387487d91220aca190c93d0286263c08a8320902b4eec804881510f9278eb198e7708792556a0794fc835306a44aa8413083e436a4aac1a92602105487a4609861e0c44436846f03e50d96ba9836488e7406c1bf838d16710db6239895506da1822239c36d08e625524e3c3ab0ce6526c24185d8934f032c4f1499b99d62f341c28d329243269c206441b9eb2248220cd0ff2c7110361f38f4285bb0b742a141a98836103420c90e0833f06a40cf81f292bf19cc1f79384927b0034af2486d83e60dc42ae47fd931e0c823ecc18922e51d5e00a8f9a8eab4344960841725c116f63aa85bd0b76316a3aacb950b722e222d1c5b90b76168c60146f19a6a359c1bf8d46870f0e1c1c6837f1a9511b63f5846c8b632c4459083831625165e0bc859084430884562446d8fe61fec0a043ef992258cc9dd42dd8fe61fec3ff8140823b047416e43c5889a119499643a5958e027460243a3802205260a486ea87370f34133433f9392165a0a4c14909710ce62d7944b1b3d0cce06d92068663036c9c1431b801a0864ba1843c85cf0c6c17982e723150c6e8d582e524b90a1e3c787ca823f00240f9814d0196007a035cd5900d633aa077c1150de1031e06380ef0d66288c0638273003a047a0eecb6b167e0cf458b417f87de) (q (ReplayFast.packedGroup 6 0x18ee1ae8c848bb7200c3f8886b13be176c9b481b1043e17f605580c68bb74da45ce45d3961a4a0c93e87a5250116b60088a068b3f004453e459d805633c2161cd8d1b0e34f469082c31b0914a6102894e8a4b149463f85a718ad14962ce859e89f74c2c98c84fb236d07ae16e81eb028104762ec811c80870014021827905460902280d4090c8252d412944df8fd60c4450c437f9336137c5e1837f175d137e1c0838b19c1134e604966b1749133e0c2966b0351033e24780ce898714a4292448fac0e2e72236c46d0a7d033eb0386e10022123c00886e12c0e033c03b8cd2819f486c067448f80ee12da1efc3ad12b20334362866885f31d741a740cf8cbe1b8436f86d90c7600445ce868305f2031c4ac93ed0eee26d41ef865f0a56133c26980ce87bf0e6c03980a10d8a470a17cc63b05222d92160c15913290a9e280818d0005094ea2c80c6811703cc5d9404180820a6c14c828d24ee449490391f501161a2412990b50046036cb06883b108a24bc49c8adb2ca23b648e982a309a249d2020d25d0986495c020912500720a741479277240e47d41d782a724ea52d43208b2304c6474c15282c1190e0bbc17c918f24da522493987d10f5632b217cc041224a0a9c93a8b23240e0a3c8fa826323a60a9432094b524ba130c92b83af053a49dc01c82c1190e0bbc8c783df19450b0685a84c324ae481c1d7870f231e0bbc68a42a78082449414e84c324ae19bc92e828f0072564cb3a944f1a060dd41b680ad03325072020c041216a094ea5a92752c0e0a9a020d25d0986495c020808b24ee0a4490391f501b6094c1d7807d05820be48e98263091e49d2199d4cd272a265217cc3af04a6011439082a510e60be444442c18c8e130c92b93ed231e0bbc6124041a4ba130c92b8041052249dc90380db04a60b04936841724ea0ccc8e9826314910cce020829124ee0b04261805f043e031a160d20701b6008c26192572812107c93a826323a60b0441b883f270e196c93742c1808a094c06d80232c15010604a82c124da010415042c1a3ea008c199960d107a222c92e84c324ae105c93a920704a60ebc39082c123a60a8c268c26301611316b0380c689872f2c85a84c324ea09b4a04841524d9130e5e590b5091f105cb03926c87bf3da4045845708c24494938869924e50c9e136941085b315f4ad942a7882649b20b8c8e30096002c0b881a70a8d093e127910708264392127c415083e4c5a0eec1dd07220e3c61241dd970a0e345c341758282352a07bcb6b23e102e605c80f70d7605d40ad839d0fa6077405a80ad049e3eec15385db16090a9e1ef95770bfa0a9c26c84d10abe339c58c42a7803e34dc02880c6849f093c3e9839d0d760f7c2ed93f30e9e1ffc3f581dd02ea056c4eb947d0fed093e0ad87d3222e559a0eec0b901ee1aec0ba815b073a1f4c0ee83df049e4d1c0e09117054e146c2a19564854f4fcc2a1803d2b95077607b86bb02ea056c1ce87d30bb6077488b87510986137a0eec0b90f7e174c2ed80f70d7605d43e993f30abe44b4895849d12fa0a9a05cc0f70d7605d40ad839d0fa65a0c3e893c90172220c9f98ae30abe077426180b5015a06cc2fe81c305b10c0e03f8de70606550216cc2d9064e49448d0431fa86e509c42e41dd891e4fca07bc0f7283a275c56040f78d7605d41ce80f70bb65a0c39983df0e5e0074af381dd046a1e3c3e7831f016a02b461981992d1e007a18fc39d0d76176c1ef8175158a4d1c09d831d05a220520eec4c5268e0c7a07bc15b22da1f4c58240a983ba16b405480f68b5b01841a48cec898744ac81982a0897324bc459417582ea130cace84b88987130c562842489874d9c25cc39d2d061092143c8170cf219fc143417582ea535a1e8c30119a902e63f580b883cb0dfca5341bd83ca16b20bac4c302e9056e35d8819073a056c632867d0bb60f445ce415b938206f4a48815a837b2c8c562415b82b652d40de415b80221f4c0ad84b9136202c20dec39d018e3f5c1b095db02b61aec1ce80110fa612e4b118ee482b727041ce81bd0bb652443208b9d02b65ee451e4531a1c6092c8f4415b873a270436581bd0bb652440ad85310c821aec40c84a30d065d0c32f849920664f3415045318c821aec40c95a3137e3f5c5ad8531297256bc0634519953612bc6c441bd8d961aec40c84a3073a1f443e785190c7a1e3c4f5865f037a12624e0c9c126ce36024e0c6bb073a3b944e094129b03504c5cec26d17391fde00881ad03463e343fb80c69aef01dc063472d8e5a1c9c3e34d75937e59d269cc0631495199633294330dd126a66a88d3d06fe33d22fcc35313520d6227bc02f01e617e2279d343079d13c627984f109ed30ae42f962a97571e0458246098c0214ba08ec60902391d5e30d86170eae3c3a5a1c7812c3529363e0873493ab070cac594be842f0f0410b49598e965c9a496c4b126f919ceb788672920743ac66c8409082a4ba4229914691db208430348298e922a1a3d9c4b127f11e263808b428d8302ac07e469983662c5a16dd153082a417a16ac2db05a909ee344827a8cb3402c71f8e588aef2cec2ac8d52809319640244563901e1eca2a5c7ed1f0114c636e847b1f0912ee00884bb0a62295a25dc011097634e2298c011097629542988a51103a3e6437486c7105230ac52744bb8022) (ReplayFast.packedGroup 6 0x9b45c182bf173504660d78397034a0c3c08c40f9851a52d4854810b064e00341368b2309be2b248138c8b172e17440d788d501f2281a32bd4b5082a42a41368b2305b6042c4ef90d514fe4424696850f09be13e45c2801114660afc5d64531802228ca27ccbc5147a051c50344df85b6042c1938021001652d4194816305fe08a4859436f89be2c6c4fe836f1f2913de27384f90e761c0487e44e381b6092c5c28bc514850d863e2836085b7277c13682da8973061c1bf410b84da277c08582dba81246dca5a841520ed04ce0328067143d042e1938021001609b459194090c8252d425c84f705da138c298828d008a417c854810b21d62d9456490eb0ad6256432f83f30b16323a085d0e305da042c09990eb1cd22dcc7df404582be4cd417f9725082a0b6c91891ff19ca036c0224531ad2651dc86a44f784da52d4a048a7f2212105498c43618eee190413683610e6d137e26f870313fa1efc3dd899706cd12e61368b23281252d425c84e383120b6a25cc26d281252d4446826d281252d425c90b3082a49aa25cc26d296a5714193800f0016502436984df21d639a4372942306cd01a60348045082a48c2034c41523fd01160af841523d214c402282a500d220d4497886f04f2183cb2542fd8f4e0bf216ccce500fe0b6497d444581b6027a1fcccf926490f16044847d016e2a1c37e8438877f11f4992439584da1f9a17ec35d05f90e4e0d680890afa3b5c27188d50c4a2d1a17ec39516dd0b3e06d8db884f709ec0c6818b228509ee3ec92e084531bdc9fb422589ce25ec8e141c3995a313c15d8a9682270fdc16792fa821b051c1334109819e04c2083c10708223472083c3f920dd037e37b8bf281b304a41c582fc8133271403a40818366044c43c406f80de09ea012c025078a113c2259607261d00961e28453088a112cb0391512602009434c91b4804b0f14225845322a21114980829925861a84008828f23fa009494782ef0102192c06c87a301be49a404c93090e02144c39e40df8c965d3438789bd2c5d0366947828f23fa48bc1d780d906b60d749348b1b2c4e02e467940d9a81a12e41c94081878a112c2299151088a4c0414c92c30022009494782ef262e4a3c3c095d080df0d6c9dd402581420094870826b00de2e840d181ad09ed0096191828f23fa020410a80391f9e3f2c1df802502be043476395b523ce091c022922f1bba0a9443f887b107220bc4388069020e04240858229044a036406f81d50cae5492086d2c3051e47f498b82cf24d248bc08693090e1a070c8f382ff008a092c6ee82a526ca0892167c2f502161bdc167410d821a0bd497f9392878b1fc48b186a12c0e0f123fbc5ff0f7e179a3f8c7f12c0e4be42309329200a105402590ee8fe31fc499180f321de581c20a92f88a2314449ea47f1ac0e3f023efc0cf14451ef6b128ad48d33176c34c4791801e2fc22a2c7f90a891c2640d87de8b17208449644df8ff6137a065c0cb2dd1023e047858a8da71fe436943119daa2aca186c31106190e461c887088ee718f43b9465392c650ca2fdc03713b11516385886c888f176c58b435190321ef2101c63d0f21043e3f98681002217ec10187f90fd21a343bd86ff0c8618ac35087110f0e111c543849b0ca62f1c08742e786a20b9a087c7f30fd21a043bd86ff0ff21a34321862b0fe61a043f4877b002217ec10187110f461fe43fa87870c2e187c75b86ef2b46126c35080170ca616647de8a872abe151423695c9021e2784afb44ef8dfe1a043fc87e90fe6264434686430c5608c427747df8f265e723e7c48f027d1bbe37780cf0dd911de40c83a288471b2c5434193817a05ac211819310b623ac48084770fbe25123c7ca870dd51d760088a9883ef07dc0fc81fb143907760ee8c4f185a0e2c5ca47338a86150433383f28e4b139c392472196c209ca387d4192d021a7a271ced70afa189446a84e32c0a046a382c0f300951b7e23e966a8cff581c33f46d988ca18dc49b467f8cfe41e420a91b88cff52d48e3867f082646e233fc67f0436573a33fd4b5238e486c8de83fd26da46e233cc40d2f462a1a277c6c909de0d4a2e9c6910afa592424e80190dc61c122d8cdc91f5612643f997d8827f208409f45a187ce1b9a2bacd1f028111ce23985b0809b505c098404bae3a3b84025804d15ad015e10f81b11dbe014c02b8ad6883b1bbc365841c8a9332dc15e8d5a89af4e5418a9436890f07a418e8dfc84875364063415782ae285c55841bb8b4216cc5854199815a249a080c10102e3190424797b882035ecc05681a7033a06ec08a829d0bb600dcac98199020202aca0497b9018e185c1214101822a00dc0dd97b3015a0a74ac981992cea1bac24380b9034e06740d982990bb650740b884d71866045c1dc84250e72580c08085d311aa37946cd92a1256215d495541718bb609cc0b88d28890f06ec14e881d0b0e00dc340941083770a744ef95930dd6045401b97b3015a06ec61987fd06a60d3cac1973f2b4506ee0d3819d053a277cac996750dd6176c01b8ca71366584c08881bb103a0f0c1b384870ef106ee1a9835904be0c8208ac1bb022a176ca0d819d034e02b426b8549098906ee14e89df2cea04541478299006e506c68081b32a9a402416f93bb0c36130a080c1bb020212044004669860226da32dc95d2839))) (q (ReplayFast.packedGroup 6 0x7dc10b8c010216088c82e9075053a521c05380f7051e04546979094844707bc126904d034a418210bc1ef042e093414c904c842f0a6482e410b83ee07bc123810b042e417414e8039014e56d407b828f0f4e352484a421783ee07bc319824d039a4134463829d12660a3c053939b20f5042e0fb81ef048e085c126904d053a00e414797b9014e56d483d86190896118407b86890d4e420c5be87a702160224b249086842f07dc0f782472116417414e8039014e56d4012846101ee0a3cbdc808916fa1e9c17a90950c32409c15293cd1926173c64541f780fe07bc123911504ae092c14e80390532478c8f7821d2b6a0a3c30c861b01ee47243d383f70d124744208811523d645ec356802508c24c949e68b7d090258cc2ae960505bd07be12381bda8122e920d8c283003d04be118868e8207097c3ab821c81fb48a40f79289025e0a3c146914b257a0ebc0d890db01fa036c081926305c629ca081d487007a192c3818f0d02064d2a097d289290e091c8fd81bd257a0a6414d914b260607dc86d93e901b6131c16291e505461e34980840b25d6016c33595b9042e1c0c78687cd06b604bc4334217a72a0fd20fbc26f1e0e4c0411391e4837b521c01e864b06fa07bc0de87031e1a4d2c0818b9d19b61bac63189970bd22552081c8b10466040a0f7c9df1f9206a20ded26306fa4a241d782e3173a260c375829106ea47ec1ae8cde83630a444729486834b0044080417b82f610241fd90c882f74ae420a90ca82bb5ee430b861907f2090208cd6072346046420991a882330464a5a90668233581c20a91a2821b09f416b4103850a0a0c29e40a584fa0a241bc817b0432007c11782ae812f025c41140a183ee5474568407fac0e498405081b107520eb403f80a502063cf4086934f1cd6118c226902f200a58247848647054a046471380111c46036c52d978314bd04660d882a507520eb47be83af2aa61f0410b410d82063cf405281b107520eb404a85db051e088c7578f091ec60a942714103814a06c41d483ab0206043404a85db051e088c7428ee71e2a09e4174835d07a23c62086c10300fe02845938e4108b20b62081c07f034a02841d483ad0206033c58e86588207029404a85db051e088c13c8103050e0d82081c2790bb602cc0d882871d023bac77782e90cd102960d281b107560eb478e8fa1014a02542ed828f04463a4c7798f4d04f20a941728f6c814b06947d0807f0142392c23284591f4e1b847cb407f8142069408c807f014a3c241478e6b075a0ea4b0490051f420a4481d81030f4612e41814103834a046403f80a507520b9c7d040a5814a0a3c11481b1043e07bc247810c814b3bcc052822905420d84b1284f6814b0ea404a822306c202cc1bf407f8232069479e8ee7075a0ea4b048f271e3a02840d8815d0bb63904015807f037a061c052883b108a040c46689392c4a09e41488f151e323d0418082e30d0e10b49fd82cd0ae63d14ae48f30837b3c741d4837e82bb3c741d4837f051e06f208cc1a50752057416d836f1e3a04647a0436f86de0b6c0ae83a909f6046481d44fb83620a9413c84f71d6a1bcc7c144f78752046614e811886df05740d28fa1019e3e9a16dc5db034a58941b784f71f423d3413c822905b63db227bc1b1034a0dbc15296250bb609d41d483ad0542033c7b1835d19390dbeb1281b107520eac79e8f1d1e2a09e41ae8f1906020b8c66a415d84ea0694350815d0bb60a820aec6a104ea06940d883a9075a057413c8f3d1f423abc152836f012a088c2718f6282bb1a8413a81a503620eac1d6815d054a0dbc04a8223050e3a4c7b68f4d05cb0c041728c82850f06c415283a9075a0a1c7478f4b09c70ba431d428783620eac1d683af0de6325c1808e8a82bb1a840d283a907563cf47428f1d1e3252d42718df71e2a0574560941d14e20a1c23944e39e3a06c41d483ab06ba0c0468b436f834a0a821b0c2791dd63bbc16dc1b107560eb41248301173a30bc6068a4485b31b8479641a5834a06c410f8279296a031a13cc26d2b8908a6a5a8e18842f0eac32d8f7c834b02840d2802b012a3cf40d883a905360a349a7903b1e1218dc56d887f125e210c49895bf2b762d8a0d2c2991cd5058e344850f0d5104661be81bd06fd042e49a8941126218c437a82170ce21c7a07cc66112fd027eada800f163501a620f90e2808b52d4136832728122c8c005800f00420b6c07c90e322a6027c146923119ca036c022926b182601a2022c26d281203e453f9319164652d4871809f064e008414682db0016011204fc26d28122c8c07c9153014252d487182db02160c9c00789df0c824b1404f81c102c6046491880db06de49ac174853082c74c4496293190fa233bc3d48bb8823309b44a3409f84da148c07c826d28124b145919153296a438c16d810b064e008400589df263233bc91880db09c647a4194816305fe49ac48f8229112a13ec42182d9013d03e6a5a826d1646105482f82db02160c9c010800b0c8242a432b828d212e01f407c877709ee0d8488184632b7e167441d860d125e09e415194d9159103e6a5a826d1646105482f8657051a425c03e90a91c520b6c0858327001e003400591090c72143c2ce94051f7e116488190f701f20bb48598c131592409c08c848100225d2208cc119034a137e0088a30834b) (q (ReplayFast.packedGroup 6 0x1f74183821f27a103a61c2814b01b22cecbc080e8855f0b2c450889f115222dc1b187d507662cea0a5c2cb070a05a4094814b12a2189c1579641061235643eb9716855f0b2c1c288a111360bda087c6bb01b226440f740d7870a0d6c1cf8d5b021e36841448d27064a0b2c5ab812902960464a5180111e9e035c552428983de03641a6875329ed043e6ad81fb06b60e7c1c281ef01b21d84409833d076622ec45182891a4e08b45ab810f0252156c08c86731b290a263b0835b05fe0b2ca6381b4850f348c5508be31b3a21a469f40a58f2a0292142c28501b207bc05c8287091e109459b87391bca4ad49498417218d0a1e03f89910d025d742bd8e431a050a160f780d9050a2644bae958329d22a1a142c749095906d60da8b1484f334cc5e68d5712ea356a115caa304563672133c13f0f1d09760f7848f2c0e0a6cbb9425180322f5a123c9a3139508eea4080cf275908a61ac80c683df08a40f7801104760afc727423b8ade287a114c6fb03df03640f782290d9a091c11d952104a25844574949d0ab2314a11dc07f0476091c621880f0022292c10281ef045219d433d881d01b21b34158827504060a0413e882b1be230ec4e4838318aa537c45388b707660c8c3bf4247847607bc11480110cea19ec06c86cd048e2a34407825d05622a1413a828104fa0cb46f88a8b13920e0c54f94df114e22dc1d98201143d097600881ef0452091c06c86cd2a420944b08949d143e156454e424783de08a415f824701b21b34a9082512c2252742bb42518cf619d440e86cd0bee272467c874b16660f7c2c04247857e036436681ef045219d4158827d1a6619ec1408df110be1c2c03280ab006a3464675834f059642b211dc0110476356c55282bf18b508ee11481ef01b21b3433d8675137e37c46fa8281056108ae5f28d411b42279c4f28fcd0d8507be0f7822998b2004455182bf1ab107be0ea801101b207bc5258c5b0d9a04c41e1849b0d421ae43598df10f0e310c102822904562a1c62b8cf90e960a5413f829704fa30ec1c18b071b06315462884e5139208ec5bd422b80fe08a406c86cd07862074ac180a70d0a38ba114c1ef18b6036436681310936310c525820507861acc35c8df10f0e1a8440e8b89071e499410b8c568447390c0534217937a2cd43c1871106463f8a0fbcfe30e22029a0f7c07f01b20f0c366881d000207bc1a78239136a1a1405341ef93e20f0a0eac13502ff206435d86e882cf34d454341358d9a0362096cb550ad22d4a087c18700f204b46f2810e825b061c09a8b4d025a2c5209ac129025633d2087c7390cfd0366008810f01b22cea087c011021e03662b780d8822b1aecac980f681b303642a6410f95fe0af450f40f780fe1aec40c8fb90dd1036618c80f7002229d42bd810f13c6045415e838b1fbe287c552833b101e555c45d889d026a2a6c38e80d8826b04a4340881d002207143bd8a850e221ca439890370722265c54593b7153d0456008810f13c62a340fc80f701760c642bd8a750d0220741d381151aae5bac59d8d4f0252018c2f885650ab258bc0e28d511aa60c8c68c8d7102964f5c6aa410f821e2cec00881350ad62f220b2c6cb2b4504d6087958302162cea087c011063203dc15e810f1542560c50f85651535043e0088a1f00fe00447ef8aa50af61a0440e85550ac22a7454d97030e521cc44cb87c7021e0d9a08ac56b1675042e2b28d5081ef328c18c857b0d02042c07b83232c5d042e0088a630936129409b86cb195d03de0088a63040a1a041d080f717925bac7ef8aff195e152403185f1017a203c0e28c9914ea052cad4838d117622fc12e885903aa159404a880502ca059c65889e3024a188a07bc0f7057a499a07bc0110ad6287a053c6b90d6620740678e56813f11f40bf4007aea2321a002c59507c5000612380ab03de0454085802b03ee085c000824d000a0a6c0538465144a0a3483d400583de00041268115042e07dc085802b048e300400280a712ae1194515923b118a231c5128613210623d4499907b27321aac07b87ab290e56d45be9061001e1a748438fb50995001603f81ef00020954128824d022a18cc10b81f70216025412386472c8e0a4410e94450d6641ec006840f00fa42142ce86e30db61134231908316fa4f6c6e985df0cda1e7c4de83548003085c0fb810b012a04540f782472116088c60080011a62591c148907528a64f4484a82a5000e0bd417480f7000a42c2003c4f9172d0016323821d001a1acc0088291013e58cc21e8267089a43ba000cc01211600ac04a824712ae119446288cb10de215c422822901ee521cada907528a6003c42a8001000a001c15d813514560ba430790b104560bfc9a4422992ae231c49984652731088e0f78217211607dc08581150536029c4ab88c5125e2b6c1469094842f105408a41f7822a07bc123821704ae092c28281f722f5085e08a81ef042e088c28290748447091c0fb4217822a07bc123824d0a0a41840fbd4870a0603da085c11503de091c08581f7042e0934111904d0a1e00e4ada80f6842f07dc08a810b03de091c82e80392b6a03dc0d2850f20e907de08a810b03de091c88a8257049600e4ada80f7034a143c8bd411583de091c08a8257049650248f3411583de091c08a824d2812420208ac24728124382085c1ef048e) (ReplayFast.packedGroup 6 0x7fc05c83b1117e21340bb8063052a4f840718cb9196202745cf820d2b590a560088a65095632c20bbc363160502e61d5837d19162c4c1c5838d173e331c0bb86bb0f2a02e458f8b5b18621b2414a440f8e9a0aa21fcc6b70d620b321fbcce90ddd0f8e25886cb10421bba1efc66f00010f462cc8b10877b0cec67a43b992320102161c2c319e90ece2328040875b15ac58143ab998a15bc58143638ad6330a040c16906c501fe03f8080875301fc382439380fe0e4a1d3c07f0ba50e7603f8574872301fca1f438580fe26ca025c07f009505d603f817486ff01fc526437b80fe11b21bac07f1a95047603f811c86df01fc29c436780fe35b21b0c07f10c50d7e03f845e86bb01fc39a435180fe17ea0cfc07f033d0d2603f8ae481df01fc07740ff80fe03fa196c07f09b90c9603f8350863301fc56b411f80fe047a186c07f0ee50c2603f8e34840701fc101430380fe22aa180c07f1e49068603f81a085ff01fc3ad42f780fe1a52174c07f12390b9e03f875885cb01fc43242e380fe3e7216dc07f06190b6603f849085af01fc721414180fe0502166c07f0be90b1603f8e82855f01fc71c429780fe34aa14ac07f19910a2603f894c850f01fc57d41ed80fe07b20a6c07f0299002603f8008850b01fc3f7427980fe198a133c07f0f5d097603f855684a301fc3c2424580fe1de2121c07f0d1908be03f86c4845701fc342422380fe18b210bc07f0489084e03f85f2840f01fc90a41f780fe176208dc07f023507ce03f854683df01fc26441e580fe13020eac07f08f506d603f83bc830301fc1dc415180fe0d9a0a5c07f03e504d6a8284cd276504bea0894090016090a074c6eb0d02525c33d8675103a4df437680e90d8e57e434086750cf617f409782f9086904be05584b681d302aca1382410016237c25b40998066026206cc1ff29e5035e9b1859e808303a473880410d0207ba020c0e903de04bc6ac80d9132201fc074812f1ab22cec1448d1903de33ac09a81d51ab6001406c80d7103a5d746998785059615ac6ab95831aa2390c38e8040825f03a4727410f801a006412340e981b203a40f7812f021e08b49e882070522099a087c07f01b207bc097822d12f207a418b86cd01d219dc33e8e970c56043c2ec412f81b21b34002812f050a271400881ef043201c2097c0e906a504565998a86821b003412840e9821a0c8c07481ef01b20044b8480d705ce230c08a8201129e04bc6cf4115943e14a45ab410d83de033406c40e980fe07bc06c810d00221b3440e89910af65c2406b8a1f06ce1a845ab82e7040a03a2086c07f0296043408a81ef01b25d741118990829701fc0a5810d022a22e449d800503de0364ac186cd103a5d744c8857b01ae0d9c35082e7150e1e1c2b18cf90e96166413f8295052e08bc5bd81c08297043408a812f0ad6367a097c0052b0615946c64115916e229c00280d90fa60e742bc86bb102e128cb4381151a7e33dc0f28d96822b04542b08d86822b22dc4538561135234f4a538cf4821b0a240028b25021a349c3e9839d0d76348cb4385611a41043603f87a303de036410086cd103a26442bd80d706ce1a8417380e98f0e07da035c3492f01001600881ef01b21b34035810d025e052c2cc8115040e08b40748979062e4f445b681e303d203240c081b50d720544b3a8004836b01fc2cc8d0b1d2e4eec66b83e31042218a0c0c07f0cee19f43728a0d1a16218c74b41518cfa1ae409f4115829604bc24d810d06fe01ac06c86cd03de123c08a81b5030208ac0a885b6830303640f786cd0432091c00a848f0425052e097849b021a0dfc03580d90d9a07bc2478219022a091c00a814b0302084e09f807104b906060da8b3706fe324411581518ada0a1a0a5c0d903de1b3410c82470032123c08a839f04360dfc1168151062e4f441488b6d08ba0c4474b813f2cea13549dd8212825f036436686ef104201ac256410d80d6043406c86cd0dde043e41084ac821b07bc06c827d19f22a1c41080a101ef123ca3e40a18d661ae4366827d29f24f440f182310c563744383837a80d701fc0f780d901ae0dfc2bd86cd103a0d9c3c389910d661ae4350975d09365c2434080a100d633ac67d82170969033603f857b0d02264440e86cd0efa1a144da823105224f42035c0d903de035cb84857b0d02207403580cd0f0501ae0358be681af01fc06b40cd80fe03640f789910d661ae42bd86cd103a0d9c340975d0512033467c80d1150e13bc59a40cd80fe03640f79709064614cc050857b0d9a20741b3878713221acc35c86a12eba126c144827501ee1c443428e4309de06047f1899f019a09e40ed81e9130d03de06c81ef014e2642052c25f04360864086406b83de0364097806b07320292035c12f021e2cdc03581ef01b20dfc6998d4103f6204cbc088bb12921b3435d811501ee270c33787410ed61c4438d8569274e34f42ea8d3e825f043c03585331a86368406c827d1ab607bc9e8821f045a349c3db8b56821f01fc03581ef01b2043c6a180d784fa1b3440e89910af64f441b386b9025d01ae06b806b021e052c157856f1a490abe0f780e901b1052e0f780d9164a03a611683170d9a045407b867d1a1501ae17f810f02960abc074832500d50abe0fd8b3a81d305a41c2814b055e0b2c06c80e9116e229c1af836304ea))))) (q (q (q (ReplayFast.packedGroup 6 0x11fc240842b2f3e23e4486845f1f8e23dc46785ef0bd6161421981af0b9e085c6df41af9f865e7c47c890d08be3f1c2f785eb035e17441448d9117fe02740088abe85133ec47e1979f11ee233c10bcf032f1e12b4768828902960ca44c58fcf0066102c70641af9f865e7c47b88cf1f6212b4768882d0dea0f0431a85ef0bd636242f389f51b7e372c78187a70d463e3c30a828d035e193c159821685d301d423d842b011e3f0cbcf88f9121a117c7e384c71f6e0ba4215808f098e3edc2f885ed0bde0c046de8da508fa2d9c3738dc4860311ec2158075011e3f0cbcf84c71f6e235447c890d08be3f1c300852b0bae0c04a0d42e98be217242e681ed09622fa404e8011154d07b62f885ef1b0a35e423e86e71ac1023e2638fb7085611ec00180750bde023c7e387a508ce5e6c48789352c423be40f695b30e1236342668d9483db17ac2608d88811f131c7db808f150e11f47d8840708123f3ca5a8e0c811f131c7db857d093a23542ff860103da12c404782e90a76052a263c47b08a6581c1fe44c18bda17bc2f58d91099a365a215c07509ce124421585032fa65a647e3442b89ce11ec03a84c10a06131ca6e811708563edcbd08625127a5922215c4e70be21a1c229842b119a24c4ae393fb1f1d131e27385030a0e109474c44c19cca140c1f744bd88ca252a25cc0411e6512d62f785eb1b2112b62f885ef2d39128e22984651f6d124627f807488f7000c23d96071fa911ee00180750c72140c20980ef207a4034236c3fb1fe2366420a8e2a88bf119cbcd44358be217b42f78d7b1afa13346bc442d9df210bc7db43fd80823c8a1d3c04112d90d9e2f685eb08a25e52198c5ed0bd6385c70f84512f6106262f685eb0e8e118c284934c8007581c00183310006104c4b540ef889a10a446b943c800706241b386e1085a0104226800301bf104c8034003885a0a6c37080ef01be000c2098fa281bf104c7bf400387fa01d406f8367085a18e437082f1086a000c812979f0dea23d449f872280070bc41d3851500063ac221ac41308590ff62168367031201d414d8041089a118c37080ef1f3e40c47bd9001075e1d9434883fd1fce11f432387990be2357a216c29b00ea03bc7b98f8f05e21b845a18fce874b0fec7f343678dc20a741958e5081df062414e86b9008203bc1b386e1074a394473684171c4e37a21d2c3a51f9e389c1ffc41f1c190e96020839d88c60e1e209903086cf241448d846312d503be077896b08260cc6067892a81df0a740778e510dc20a74195c4131cd90bae0a0839d0b0627242bf836681df062406f86b90d661b6c37086e305d6010435d83230d4201d4077844d01b6027419583311c4e385a195c59900ea1f842f681c90bde17ac1c383a51bb6373c245970306550e9603a85f10bda5bac59a8db50e2e36ca1c3c5f1070e5bac2e485cd17d10e1e2cc80110fc207242f583871b96122c6b1438780ea17bc2f585d1180e2ffc38b970307490bae00885f10bde17ac1758387156e2afc55684cd02820e742c189c906cf19ac1b3438780225bac2e48aa685d700442f885ed0bd62b0cb758aaa81df004437186e10db61ae42f68fcf05363e3c1488e271df2383406d840b1f6203441c382eb05ea3d5474c87bd15ba03bc6598ed1054a29a21c3c0110bda17ac53c859f0b9229ea06fc29b00ea0a740c4850312d6037c00886e10d661aec35c83ff1ca2139c2f885eb1f1e0a447138e0d01b610b42ee8a7d2c660e1a216c0112dd62cd455740df80ea140c7b983ff01be0fbe2768fc281bf0a4477c84e705363e3c178896b074e3edc217868b11c2220444b80df07de3d521ffc0750a065eda0c4c96d2c0e3c8c37084131e7d000e3b385ef0bd606240b0857111fe000a198c6910be217bc2f586b90dc21b6c3718331028234242588cfc866317b42f58f3b0b065bac6864249903e27e205fca0118960aec6544075817e4124bc2842d0492404405f9049114a581c7ed8463207201d47fa93db08fa004c15bca871e7617fc14b4075ac0e3f6c03a83ff1c61092622f844d085901d61248051114a2f5405f90490be2191c0198331296a389c03a8f472022410c7c482610d22027c76d847d0dbe3b8c15b8f110cf20a943b48cbc849302fc8248ff50c8e389c7c481051e8e02fc82485f10bde3b8c124887505223c42198c0bf20923d1c9e28fdb00821134bc240bf817e22942f88435296a38c42368fdb26d22de473c901100460cc47a3446d886a52d420a8e30886b410c21a841f1c6110d6821936d08263f6a05fcff5017e410c1fe840b2f323f6a05fcff50be217bc32084351cf24dfc7a38fdb07fe38c405f8e27051e3b8c7c48f11049221d221acff5086a38c41ff845e886b38ec21a445fac0e3f6a213c44b084d10d67ed8465085b01047a3431d8fe6151418e43679e060d9a085cb3b0bd6355c2f78d530bda35544108d7102150eb6012969687571bc46768ce30706341a1b1c8210dd10cee0208ba483ff35bc0ff4295920605da0ffc1ff0812101c87041ff95264bb20bbc041115d038e16b8e56817302e41d58fd10756004440e8ca5017229945818cc7075a330c6588c8b2aae0e3424988b9173e156449d820d197e5e8cb618b3d0e22166425e8cc0817302e41d580110d0201ca05ccb030172329419d8c8a817332940088a651606) (q (ReplayFast.packedGroup 6 0x354a238ed1095a027c7d84121875e0b1a08dc0230889044e12b82551c1a389c7b940f5921e107c70684e71f8e25ac2f685eb080e3ec404f8fb708a2170c0c7829b1f1d027e348847d0dbe027c54384370cce35c4078c7e90269015e350805681db000c20f8e0d1f9225ac20f8e0d080e3ec45ea866f0006015c19286e301d9015e013809100ae3f1a076c35d1d9e1e0a048c96b01223f543708fcf07fe02447ea896b000603b43708fcf0dc61b6c3e084071f62486c157826b283103b64b586e11f9e1b8c001825d080e3ec413c89b481d718f437281d504261a0a051c47d00a20ada048c96b004e03ac00886a1000617ac0768e0d00663f24a238f731da203c47e780f51e46089c77c809126ee028c22e84b12b46082a07ad5b7000503c65ce95b681db000c325896b083e3f3c5ce86dd01da10247d840ed88fa197c79d81d50d0503ae25183fc811f361c2b28b50810f37642b38b7680f72fac6bd809d155101d6228842880df00f429086010709015e7ea846707f9011e9b38fb0807f4d9c00140278006009c71b818926ce3942013c0271ca2104c736802702363942013c03f09ce241400185f10a3a145c3248e671cc65e4c47c88db004e396cb2c8e732b9e37a420f86e11cd9009e0018649120a2de4ae78026807f00fc728832b296a00fc0758e50807f357400140279bd2102472a4003ac0e01d402b8003004e5eda001c003004f105403d400380de015c01f800300ea17b42f58e511faa3f1c3d2808f1f6e0224013890b008d009e01f8e5100ea000c7ea80571f8e023c7db80890f4a01bc2f685eb004e011e2e28187007202da013c03f1ca201bc4888943020201d4412802700063f5402b8fc7011e3edc3d2807b0be217b42f58e99008e3ec423e852f1b4e36943848daa808f17c42f7804708160f947e7864f0c2230dc6c982f30ec20e547b9407b80de015c013803f000601d42f685eb00f639447ea8fc71c1a1e94043808f1f6e022440486451f62061c2e2890b104a12b4a238ed0811f113cbc8408780f6015c090407b80ea140c043806f00ae01ec70f808f02023aaa047c00300ae40d4013802d01e240040448809074901ee0018075011e00b403d8e2b082652d481e408f80de021c209808f296a04046f6408f82023ac2043c07500de015c013803f000639cc7338de908c21424bcd890b104a23342138e5b288e38f42568e5508263664736406f80ae01bc043808f004e000c089408f807e023c6f4406f80de009c01f805f082a394474c80f501da00dcbb681b482435edc03a407b8c7201ea089c0f31bf2026c020407b88c213ccbcd406f824a015c013803f000617c42f580fb0a5e01bc0af807b1b12021c209809b01e652d4736409b9c3e11847154087804e00fc72880f31c1901ee10784b32d8615bc6d4406f8be217ac5b484b316b1015e01380750bda17bc2f581af03e6026c0908e990a0e015c0798e0d02be01bc5b48b77099a2dc2037c5f10bda12cc5ae85c916b1015e03a81f302423a64283809b00ae000c7ea81af00720a3c14c80b71df23e3c03d8089010e044c4708f55110201ba043c089010e10b2090c09b028a06ba04dc1af03e6026c74c8699004d026e03a81f307de3f0cbcf88f5127e000c7ea93931f1e0a640d7405783e601d40018fd50c6a06bc2f681b3036e3a647c785070f4e0bd402b8fc30136226202bc1f300ea06bc0db8f8f03663a640018fd505ea061c1478ef905fa3d5405a80ad0166068c0d68027072604847db801f085e015c00488d91da23ec446784ac842f10541fd8e251c2611f432f8d1b029907ce0f98027042e105470b84131c4a0fec709847d16e6346c54386010011085e20a80031c56112c0208df883e7009c1d481af807e39440c4c4131cda046e20a94b51bd103c621388d72d3503ae20a8de8811f52d4195402780ea009c283808f12dd009e013803f120a000c477807501d625ac07888c12f3e23d449f93d50a3e06244b740f1804e00fc48280eb0a2225aa075c0eb082a25a2075c03f120a00e40138075000623bc31a85ed011e25bc0d788c101d6061c0d681a3036e07cc38a87a706ee245c090801f091a021c4738909089623ea075c3a70896239c044864501d603c4055811b0e7d06bebcf88f5127e06269c982990e29023e01f81a51209009e03a800311de18d401f890512361244047896b08c21704bcd88c11216243c46688c9084e0f3c9c688e7004e25bc04489690202045c39f80aa811f00fc3268904807f023c03a800311de06bc460821712361e940c4896b04c600fc4b742638f4a119c2f5850d0b8e243c49a96211212098c17a828d0e29098e28687a508ce17ac2e3890f126a24444a18967186d085e0478075000623bc10b896b082624ac11fc415296a25a210bc1af230223020d7c1af2c0e25aa0d7c02b0979023e03a847b011e00ac232894b097201d423d842b011e00ac31a8465079e2324487845f035e01d423d842b011e18d423280ef042e010479442178bda17ac2be84350962365a0d7c413206252d420a8e1e811f581c263842b00ea11ec31a85ed0bde17ac7db808f1f860f0437a979f11fa23dc4168881119e0ba4543847d1f6212b476881af2b6628146e78ef91e061a24b2886150546193c328823f04c63f3a0d7c4c71f6e0ba403a847b011e3f0c543847d1f62) (ReplayFast.packedGroup 6 0x9e01383fb00ad009e03d8075010201bc300803100ae009c209821701463a747f68505011e17242be86e103da11947f8408f80ae01ec03a808100de1804209821701463fb4013809108ca033c7f8408180f600c403a80570102104c1fd84151d623a746cc8dec8103009c02b808f08ca01bc03a84b1010200c402b83cb0be235e421a8526811f015c04780ed070e01bc03a86e32956020402b80270bda17bc231818b17ba2f840788bde811f01ec03a8057019e11b2040c031011e015a03dc03100ae01ec040808f8a0a13f47554081804e01ec047808108522374487803100ae027c20a80cb296a37b2040c07b011e00c402b80270bda17ac8008ea10102062c2e1890f1192073420a9007019752d4198409f80ae009c0778633006240c41b38eb080f701bc04f85c90062015c013807b089a010406585051d0d032e0138057089a01bc03a85f1019501ee037809f0b9201d402b80270be2020403d900d08ca032e2588d7880f701d403d8056813f009c02b80df012301bc03a85f10bda12c46be40818062015c2828ea080df015c2f685eb00de032c2f685eb00de370c2f685eb00de015c0138d9708c6027c0488080813f01d42f685eb0be201bc6d8847d0bde373c02b8003074a144c373956c812301bc04f80030bda17ac6cb84e1011d02062f685eb0be201bc06a8db080df17c42f5806f1afe17bc6c8810b0122166404f807500061c443f087db022603d424181212a2a4e1469f8d230236173c6cf83890f62254c4538081059633da08dc00300ea027c04885ef0bd601bc6c880f50be235fc2418121022636242f387f708e21e4c08d846e8243144c2bf85370fee054207ac5f10bd601bc6bf8091013e01d400180f50a2615fc6c485e70fee04844dc81aa824317ac2f78d9102a2046e3a881aa81eb044c2f885eb00de35fc2f78d911b9212640f4947301e9044e2f5806f0be235fc2f78d91012201d42be847d0dce4a9207ac5eb254901be0858091013e01d402b8027000617bc2f5844d08ca02740088113157e03d403740df88ca113480680cf01bd042e048809f00ea015c00185f10bde17ac5f18bff17de2b641e68bf70a2615bc60287310dce24942d0847d112103d636586430dc61b8435982ea8123027c03a8057004e17ac08580f501222f8a085c075004e004402b85eb15420246231809108261b8481840f5804e0274020810b004e027407a41138be217ac5f78d7f013a2ab2085c18b1e7103d602080311d0d027e0898031039e17b40e481d30fb617ac04f81c12bee0df407a80911b2e01040bc839116a62a8408583b5117e213406c40f580ea00c404f800303821f0c08986cb04ba1b8c321805707961acc4da83971c5e1cdc3a781510f42149c2608589011d027e001809f0f82044c07a85dd0a2617ac2f685ef1b9e000c321807504ba1acc4da83e706f503d6001809f00ea17443e082d6813f044c2f580d50ba23f9403a8057013e009a06ac07500ae009c2f685eb1b2e027e226846500df403423e83fb1fe100c603a806f150e03d403780310236023c001802700ae1134232900d0f82411c2f380d5013e190c66e833f07ce16c208dc06f0bd63f9407ac0d500de00c400185ef0bd6148428d808f0b1e16443f981e12a0a364206ac06f0062000c2f685eb01aa14840478d9681ab17b42f5806f1b86015c065c3cd1b2d01be03a84b10062000c0378521011e17c42f780cb01e235ea065c031000601bc290808f0be217b46be408f80ae009c2268463200101be018807500ae009c037844d08ca403403dc4130dc2401a037c06f165a00c403c86d729a101be2f6808e806300c403d806f0006021e4d094ab00f100c603780d5012217c42f58d7f00ea11f423f806f01aa024425a807b00ae0f2c00180872b921624065855f0ea20754abb803103fd021e03a847d00de035404884b500f617b42f5853f0dce15043f981e10b26021c6e140f19ae21fac078407b80de035404885ef0bd603d46c8882100f503d603780d5012201d42f885ed01ea12c44108d711af903d6001851b00de0354048807500ae0f2c2f885ed0bd635fc6cb847f08fa032c21889f306f63a54403863d0b5607fa06ac06f00ea000c32186910dc6035428d80cf01ea0b741bd81d908fa181c54340f580ae009c2f785eb00f60e746c8407b802201d401385f10bde12c4a55807a81ab000c03a86910dc6190c06a8701287257242c489970281035603a86e300ae01d4001806f01ea11fc06a809f0d22190c08d87b90281046e03a82d7000503d620c82d681ab12c403a406f80ea01bc25880030a42015c04f807500de11f423f80030d4a148402b802702a61b9c3f587f306fe0354232855e81ab01d423f8057000617b42f5902901da18f427581eb0862370a037c0030d4a148406a80f500de17ac2f88b5f1b4d01be00185210d4a03d403a80d50a8207a403740f581ea044e543807481eb01d4004cd1b1e7618042ff8009052d03b602b84132079035602b85f10bde368c1e68d7a813f17bc2f58d91079a36fa048c057004e1194231903480eb01d4495823f00ad01d62098057ac0e015c7e780911f8e25ac01383fd08ce1b847ea405781223f1c4b58027000603b402b8fd50c8603d4420888f11a2237403a8fb71e460a6c1488f8f1df2044c0c7807d023638347138f730242))) (q (ReplayFast.packedGroup 6 0x66054811f064601bcb3a941d003e006442e83970506553200cc01f015a0064191806f2b2602c408f80d3283a579c00890f9043209cc05481250102508c4f788d301e60a340d89607166e344c66c806308e5007e191806f0162047c054941d2b26579c10c8e7d003d034e0379593023e02c400893910646086413089bb283902a608f80b1064601bc008813b026a02a4ac9813f18460514a238720815304d403796eb1042049408f80b106460a7435c86b30db602a4139829105360864a0e8d0f1a161e7c11a9689062a27b2054c1250db61acc35c832301620044037829d026a5bac1068821023e02049c893c5283a0abcb838d0b2bce1e7c06994bb063a0784afb8623044a02a20a2d5e7283904d608f9566824b047c09a81252acd04eea66807a826b02c403780eb023e2084aac83f729ae1072092c0b100de03ac4c188ad023e0c8cb29941c823f047c092862506461f7a092c11f0646049430f87de824b26d408fc06f06463b4a058c32300de020400e881d0162564c7cc89dd28fa1ba456086c71b1e5c4a058c01d064600c2037c48f003a04d433d881d023e123c05583232c0e031c3308081024a1d4c09d85f7139202c411b814504fe01bc1b080b517320a3422a41458ea619ec330848f0566121cad8834881631d4c330848f048203e402980b0827719ec191848f0156581c06386cd14523d7a09ac67b091e02ac1919607018e02040ec81db024a2e6405889970e06103a058c7530cf62074330848f0bee27241b082b3016104962478ac0823f047c0928323103a123c0559607018e198456096130ea60904366830d0efd0496191848f0156581c063813b02722b043a9867b103a198424781df0b360f5c329411f891e0072089c48f002218fc6bb40eb891e1baa05fcad30ade02fc2b58ad2817f2f940208be315a6004451b806301d62f9c0898bdb094a02f405f848f17122f3440783452afd02fe0088a3702262f6c2528ad300c602f40758be7179a2b4c020880f2afe0c8c05f411395a6207c25895ad0d9607640ed97cb2dd619ec2ac8bdf0ea20bdc07f40eb903e044cbc5811f091e033c33a867b137e1b740758a76823f2b4c2b2855917ba1ed45ef411395a617542b28bdc817f0cbc4ce8bba80ff529448a4075817e289c52a406d8b6631da013c07500da123c0138011150e044c03f94172b3a07fa089c04b2b023b8203fc06d053a568a03ac06d053a0592036c29d103a2c8c37486c72b263e64013801100ea01b43bd86d527aa07fa03ac0b5103a2c8c14e8fee80bb54f41b08e9a80b312644d589fa80a31d4c7b3403f84be509a013c011004e5ecc01f80270cea069c0ce8075029a12140c08b20807f20740088027007e0a743bd807f2f6656040a4403f8e9e049403a8ede804f0a747cc803f0022009cac184b12f4d009e14e8f99007e20740088423150e0524ad184850cf64da40a280510eee0b8c0f7852f0a562724b6c802680a32074063811300b61fcc172403f807e005414e80512846568a028c29d002a2074a118b230dd100fe0b8881d007e508c435403fa7aa004440e829d00b20154028805b1dbe068418c800b018e52ac02e811f1c221dbc09a85972b6a031c3bb803f06460a740e28c8d0616056a08fc81d0846568c1a7898d0b36047a02ec05b00a201720adc2c3075605b20a9d5ed2c221ba20a2c02f2d4904d617b83be80d301a420a8413220901a60349314824b1fcc3a88374824332548ac840920b9047e3a984430cea123cb188f6507ea00541a4411b8cea19ec40e85f713921d4c0f2848f0d360d8442f822f270a3d94a6682b4822719ec247881d018e1dfc1428b648217199c1f68791003d03d64cc87c881e7269c24c809307d103be20f8cd880f7123c008807b0e4103b618b853c81bf0d2c6b040d582a2272418140cba60a4bc420290e48147177426c9040813f35cc15e8ac681372ca415f8caa80bb01745434091866a0902047cb0113d215542b68d6a8007000c49440879f922e92040c6bb02b600443e98819029101ee028827280df0ab414340659aea17da02bc519095212ac55b404d8e660fc201fc29d103a1cb201bc81d0ede090c3bb86430e4e265c16640318d661f7a016c0cf0099009e18c85e2800700c402b806500de00b40138003007209b4ada402d80f600dc02b80310a0a00b40138299007e38046fc8e0702c20bbc1d78b3f01023874bc988511d51020602b80370062141400185ed0bd6144c70f82a7031a214c48685c3019e026a03dc06500ae00c4037c4151c49015ea5a805712560196209803080af009c045803100ae009c449803f1c2603cc2098fed008f09bc03b403f882a00c602b8027000600c4ace8fb08063009c018896b007e022c706403f8062107c7e780271e4600dc0af803f01a20a7400885f10bd65bb45ce858b05c20194510403f851e009a01bc027000601bc01b959d1d3100de0378037004e069c01f8002806f01bc0138199000600dc01fd36712d6111c0134037808e009c01b80030be217ac0d983512b9a0e1401f8fc312d63f1c24284e9010e369a023c057008e000a037c057004e01bc74e8081176601bc03d408180de25bc01380f300f710546f6407580b2005401b819d034e047a037c1a5004d015e1fd80570062101c7e74057a96a00c41fd84091c1900c6001864926fe) (q (ReplayFast.packedGroup 6 0xe3c02780c0819b3164626801114ae32ec63e80cd025a318407085990baa172c6358c79032604ac57a40e1989a04b4630801114ae03340c38b410d7632ec63e882101c251f460f9531108e23ac48a954718e631e46b8804f003a0d6403c813e81c305140088a57189a04b463080bd040a03340c38b410d7632ec63e8af500ee3a7c2ac80e118e621249e7816b0dba581c0739729130214d462083cd1ec231ac2d480f118f1039e6268205183e026c07390a5089242720b5c6bb189a004452b8205136243cc87b8c1f0136113c073412d8022295c0668187168232ec63e8821096226c460f953110924f3c3018cbb18fa16642ea85cb18d631e40b58acb15e9033635d801114ae32ec63e84a10b16318203fc7cb0e563f8202fcc81189a2e4c020801114ae124c030404f95ea5c545c940358b462fd45fd4029974a0f4c611401b80362d4c0148b3b0022287c02084af006a013c9e08965117e3ef4349859911e25e943a887311ffe05f4aae81bb099a557c2cb85a107b61084aea8b4a809f00d400d8b5300520c8c4c28fbc806b04b400dc02900365bac5a5401bac0e004450f84a5017a2cec00d8b551026010401a805f166e55fa01ac0290675006eb038011143e00d42588b4b0936006c0148b3b162a013c02f833a809f02f4102804127c225cc4258b57117a1f4c1d8838b017d00d601481ae803700a401a807f06462f045a796071676069c0668b4b07ba004450f84a500822bfc368804f11e6017c443801b018d069e0149607104206b203fc4b10362046a027c011143e126c258890700fe2d2a01ac0290646267401a4029891e0b540d381b3009e560c0db80bf091e004409980770cea19ec5748b3b143e01040148b1507160f2445f884d116a20cc5a586cb096227dc10384432f5e10842c18b310b3254a45a841b7891e004409980770ea61dc401a8029ac0e00a20d3cb3b16a6071409681a7036d05f60dd817d2ab907160088a1f00821b2c36e8b4b094e059a0dbc011143e12bc33a867b103a01040f2815108862d5c4e48b3103760e0c682404f969a28240d98b4d2922123c008813300ee010402787d3036e0b5401441b78eee42aa027c1b30cea19ec4109491091e00440998ae90cde287c59d820500822d5c40781b7076e096c45f821f109a17f44198b4b0962081cbd794d3009d06de24782d483672cec24790cf0022287c102804116aa2ea445f884d15d220cc5a580cf0b1506c606781afac0e20740d6c041083906ae19c8220834f1d4437c41a396461baa004c47d00122a1a0d0c1a10b7e16ec6b341a197b216e45e7419d83f60814519415b82b6031a0ccc6970d3607ba0c7c1ef0d9657b20c6c8d303fd062e23f80d482931d3c33a89cc823f2074b75814880871b3436486cb04d25d02014c02920a2031c330848f00223b7c04c82408053031c85c848f2132062c01486e10082116485f4029a122085433090b900560eec8628ba30c6e047c9cd8689144a1b643c6893120ca24bc0218028831742641488ba30081062636686cb2d7d00c6247803083030e34030417d9392583a0bdccd9083e0eb20bcc041243d05b631e80fe82cf059ca5a960719a5059e9209607082648a20b2c6410cbe03fa0b0c48f02b70264a6c414d85825332078c5c901e104ce0998d3915d1051630f861901fd01be0378cca8277084c07f4127902e0aaa04bcb750aa22dfa014c029024e025a026c485009904c60be8fab1dbd01b62928c5500da31ea092d25318fe16e4634411b90421eca08ac32106a503fe247868281c701741ac40998d9a123c04c864100ba581c12940c98082426202ec6cd103a00c424786750cf6017406481df01c61d4c2fb844305521a6ca4f93d113a2121a064c0310d9a07bc3b8844305c601740679497004e123c40e80c91fb21a6c42f940928260b12064c0310d9a07bc02e80cf292e560c064869b19f220a2064c0310cea19ec36681ef13923ab40679497103a03fc0b3405d80620494247834f024a00c433a867b0d9a07bc4e4877108861ddc1718ead019e525c247881d019209fc08d805d0d5e0ab4196813100f2067ca5581148263123ca4880ab23860eac146817a819300c42478125015619d433d86cd03de033ca4b8027293e4f4467c8b65019210fca048294824b00c433d80cf103a1b34071875300ca17dc15486ff0e79038e018867b0cea123c36682b10406065c1408df080632074366947d01c62074a3e8031024a2074a3e82d9014d04963668131103a51f430b861f0e9e181472b87df0276049454386010c16028413e834f04724f4209dc81d28fa187c30b8e570fbe1b340988125150e23b40ed83c704e20d3a092c6210e9633e427a8231069d038e35980b1816204c440e86b901c5039e05d80e7294a551208fcabd2735034e09d80d3233e047c09240d381a6049620a906481a7034c8858125232e0ea409f40d388ca034a09fd17d2c0e04fc885919b2326118c020413f853a466c3269193233e11840694125824a04eeb039192826b115c0204125a2fa0494885804108ae0a748cf412588b2034a08fd4b5278a464c209919c821b043481340f3adf23aca069c04122f9032e04e8040818316fc060953481630fe46db40a983c61632037c0cb08220da200cc125023e02c419180a900321b8c35c86db283a007ea1b823509ad) (ReplayFast.packedGroup 6 0x44054859900be00d40d096eb01820af405c80a1073e03661359772818305444ea879f27121694b1383048153015c24d86e300c21aec149802905ae019c19186a101b2030433f80e7013a037c99580f50172065405440e797f62f3c30e82050881037e149809d165e4caa06cc0290d76019c3508bf91aca37340fc809d101e460ca858d45014202e2060c0290d76019c38b8d6717f6204c04e950b01ea02e4054c1690142351a030c6bb052600a4008806706461a840308ced1a0e29e45d88813033a16fc04e950b11d2460cb6880a119c5015e05480c129ae019c247805710420fdc20e40c180ce123ca6b86bb026e127c149818527a60a6c65040a980ce123ca6b80a9026e127c36484ce8153535c35d80670152030441083f710ed03062f380fa80af1aec02f85e70022015c149829b25b102a635d873880f3188411a80c080cf0a6c06780a900ce1aec0b784b100f24cf45db80d903ba082206cc16f0022019c25880a900f22edc1ac805d053a1aec99e80df0336308c09082bb01b2032c5cd40dfa8125dca054c16f00021aec008807903ba01dc0aa407980ce12c441487d305ae264a033d4090d72004403c821d001a2a1c1488cf927da0a6c03b8423019e0d3c033803f00d6039c05440678d72004403c821d001a1acc033843d0dc6108c1a7879f1a16002c543829127da0a6c14e8077019e000406f84db1ba203044c440df8dc62a1c35986bb0f42500c09289c707e9019e03c86e30d7200443598423069e1e7c685821d001e00349f6829b053a01dc35d80cf00ce0c8c9db93890152000474b845501bd02a637186b90d66108c3cf8d0b150e0a4467c829b053a00fc18980a9024a12042ef814b03820842092c6bb093228f45c040df92b615ac0924079819e05ba033c75d09361b2c0848358806f01e450880d28053004454d8029091e00dc02b84a52dd635e201bcd5100360ef40088a9b1aa2006c020856f1b16018c014848f03fa5bac6bc80bd0ab225cc6c28d8d17825e9401b89ac805331440148067003500a60fe80df18a202ac00d802900222a6a014c0411aa20d1484c81731af2129405e816712e636340c9802882e712c436581090b1505be0b796070dd61ae4359898302e6509c9a994cd0cd637c40e341738156031c37586b90d66260c0b9881d093e09e417c822282e702ac114416fac0e06120a8c29b13b5049ea139353299a06fc9c2412598ae30a45c88ff914aa2bcc00181d0820720741d140f590260cf43af402d84ee1ddc01680e881db0c9c006800b091e2c8c0729409296a09dc06782a103320a2c06286dd0d9657b425b40e580ba09da062c7710885021e0679607010d01b679b827f01d900d66e3803480d7040c0058c1680bf16bc0f381aa8007017c040805f0b32000c9e381248007017c062806d00061e1cb0789888007031403585b3161e017c008806d1896203c1d08a55040a05f407a817302de221445f88b7109a000c3a0812715f205440728c1c82a31c4440e94650d9a05443cd8c2a824f203c2d9812682e701ac06280110b6601b40be80f5161e312c40783a114aa08140278173129e22dc00187450e8630d46888c7082fb004450d40f58fc6031403585b3161e30a402f801100da312c52a820501ea013c5168173129e3f8c45d86a11292403c33796752c1e333207ac5b314aa05bc07a412788ce542c093416f80ba01d207acc4b101e221445f884d01ea049e02e8c1c81eb312c072c90700c62bca062c62900bd01ae02f8def2b06013c2b78af680bf039402f840100d62e542d380c5171d01ae072805f0b7e16a40358c7a81cb017c2de8b8b0b7e31b2035c05f080201ac062cacd0ae615640c0406b80be10042df8af70ae615640be405f8b3206240c885bb00d6106c63480e514aa02745798c4b0f261aec0938f95009e03141cc8c29102630fc094805e81cb1e4c07286bd0d6a32d448989bd053e02ac9978bbf04cd03960938cb480d70f442cc81910b7616a403580e5188a03c45738559188d039603580e5149e0274255881b12c2180c57681d703b612c4031948f18ba10849bb80bd1912211c4759545293e02e2072c1fb00d6206c07880f514262bbc255809d12c2180c0eb81db0962523c575842126ee02f41ee847511e6213c072949f05c103d60358793103625840eb8bbf02de1cbc07a826682df15bc027406b98ce294c255809d27fa12c45298af100c6317c05e8559191231bc42588bd189205bc035804f0e5e0924bd281938dba0b8a0b7c37d070230f435d816e832306445668565171506460c8804f0ade2b320c8c18917221664b6181d90e5e2b342ac8b8d2f461d44a8b89bf04cd06262da856b159906065c680f1171d05f663d80f118e903d63a780f4816702cc080416b853a009c37541458ed2013a09fc79d14d5049e397812680d70804035412d80220622095d4bd184d039e9ba837281c308bc1af40d9857e3342066ca0b193d030630b892081771acc35c94b50f31017e0b48190809f313465d8c7d0022295c0278b930fa6320402f8c1f013606040088a57017632ec63e87d31902203c57a8205076a22fc42680c109360362060ccbb1ee231f202fccbb18fa013c5c98af518b20044410801901563a7c3a48c6b2e420f341ac90b8809f31340c380cd19023164027805f15e9013e00881871682)))) (q (q (ReplayFast.packedGroup 6 0x449708089147e00e41e58011078a2fb203bc29d25cd01be0028ed2808b001423b403f8e96011a019c01100ee123c0228005002201dc2479593272200cc01f810500f65d92023c75d150e002a022c03f000a040a01fc011008e025cb038821000a02ac24795930dd258bc5ea8ce91811002e04b800501d6002a010c039064d002e0d194b5013a0284a5a8095000a021c022960713be0c9c01f800b00421194b1180ed051a01bc0c7816480df00fc037810702c6424a053d4b50143123c097409d81ca026204aca7f0132123cadb812e810f021ca5a8094810f021c20a905a812f00143754095a2d6104c0434093800a03aa043d607229501f64cb86ee803f118c05f4005800a007cb0384b72c0e007c37081fe800b007c00293c500fa1b8440686db0dc60414049800500221ae43598033010e5072049c01f000a052405d822b1369021e9c8853c80fb4f1400f80cf030901e62478272803f001403c807b019e007c66d86b30d72001414894cd0cd605344ca80f30a85007e03c80050d721b6c371807b299a007c148899480f302ac35986b9000a049c262406581120192036c219043608b40364029906200a2038c437087218645a2406b801207fa033c76d1bae060a030d60702ed015eb0390b8807f015c01f80610cbe190402e80fe8093486c035403f80c2015c0b394b521b6019c944826d13be00fc02491af23ca057c1258ae080cf015c03094b50646019c035d427018d019e24780618022059c0b780eb000a4a24033829d05220a6c8a591fb257a0ebc0308a73190e036c15290db12ee4792033c16f01d6015c14880d080cb02cca83406185e20bbc98280fd235d015e03092eb0812015a030c4b704de061202bc0ab21b5012653f930513be46bc591914b000a4c0c17682f524c64af4035828d23f64794344807d04ea02540b386c101b6092c02482a525d6034452040238c5e008c1674055970e0aec51a404d8ea650ca01ac04d006a26c4268404d809a00d4016404d819e00d440c86ed14761b1c364804d0efe588c089813a809b273c0b64035802e00d42478500806b09dc00bc6e10dba2064247806500ba0b8ca5a8015a8661312003c7f509123aec14b4005800a019c247960704d607fa002c0070d7200140408067091e005c14e881d1dee005414b86ff130620a439e401785220d4c003933d000a019c14e829b043200541f983f10c42428c4af8ebf0e920b7c1688034800f001435986b900ce123c3658017016600f400a804d0dc6097c148800708fa12140ba80930fe62dec0588114800f019c12f80170d720f5424796eb1c36001a00bc29d00ce086402686e30d960a6c02b86b900221acc00a81750f0e00140e085990936019c24796eb01020c8c35088df104e07d40388061069a017405880a72b721c4416c840d015e2ed402a848b002e035a030c00505361ae446f804d0dc61b2c033848f2dd602041578353160a1394162852b136a097c206892280af015c35980050d96013437186b900ce123c00680b5038228f424c8dd30bbe13943cf80b106a5015e0088067091e1ae446f829d002a01c40ff4055812e15ac507404d809a015c02a89b500ce1b2c084848f2dd6056425f405780ce1b2c084848f2dd6559a02ac067009a1b2c084848f2dd601e4ab3404d8d9604241a940159796002c35c88df002a019c24781fe802b005400586b911be2f2c033848f06a6029c0d4800501020b5c41483eb05b10056033800517961acc00586b911be0d34119829105360134009898f1d2e0204188805700aa00545954057800a004c9ed8dd32c02587c24b9566802b00541b589b507da030a02ac055002a004c0058143033e130c4e9810b2df1013600a800b0bf24b5c51e8c030285001e033848f06a615ec05382d304ba0612002c06704be0014008803d000e08440da804d027a04b40848a87090a019c2bd881d0d72123c3ba80a0809b001c002803d027a045c1a14035950e1d741fb8166800f019c35c86b3000a00f424796eb104200441ea93b111c604f4088811705ba0fc40ff4005ac0e019c135800500ce123c0d44005806a1aec0088067091e1b8c36d80611796013414e857b069a029c11582d92c0e097c148829b04320b4c0508057000a5dcc091819b013a001c04382bd2e6e15645e8902307da4d244d24087974e2e6a02bc04d010e029a026c0610db61b8c01a86bb0d720044033848f009a0abc02b83532dd63afcb0397350c1214ac2e480e08143019c24786bb073e0db4b0380d880c31acc35c806700ba01341a98d0b045a3a6a026c6db0dc6019c24781f7136a018405094990462051c12893bb03d2013416d406186a6581c35c80110d661b6c371879f03ee1aec02b803500ce0abc24796eb05b6018407887a106e20d6c68587910da60d844da83ed0b4a0c3c3278609023a0914ba480712ee60d940cd824f174a048c06580db000e0bd4389871920c620448364007800e0af45d6406187e20054b03836e80af581c37186bb0db60abc6a6403580ae00d435d82d70db61b8ca6b86b30d720044033848f238608bc4da80fb0bca15fc0a082790e4a2ff40ff403580ae1b6c3598067091e02c401480570dc6126c35d801106461a840308035157628e45478ab91502065201ac05709361b8c03086bb052600a416b86db29ae1acc35c8067091e) (q (ReplayFast.packedGroup 6 0x21c0ff800701dd012624780890d925bac2694025891e01ec3c480488023581c24780870676123c04b808700d20014012801100d633fa008c0970532004401c810503fd01a6043848f000a581c03440638132000202bc05700c6001486240638796031c064844b217a115c85f805d91a60cda02ad60702b5013e367869e805313c401440179042005a024c0050121008e2298022800f1fb4003403d800a1e5a01bc0050f9d00d600286e8802f001407b4015800a59d2009c28f02b9003e0c582fe80170eac7764009ac0e22ba001c0ed011a052a000c00100060aec004400380060026005804f0ade0402001c0010572002c054856f015d0006001800b001e001400080bb002e030c1a380cf014e0024065808102fe01fc01b4009871a59bcadb80088003000400585690135000600782bf15fa004ca138001001e002c04d855b293a0332009c00f057e0124000800b0136156c0668359286d000603a88210026003c000800b06ae029a009c0050cc9003e005800f230a3072007c0e1000600142c58c15017a208408a8041002602043d68035001e2d2460d89af020611aa009c00301c2304400a80ab15be018c03b838d1815000e2d6800b0006004c0408397007a0ae415d810701b602a40e580b12c62000c01e82b900160aec05480fb0ab6012201ec013072e0204001803d0026000c1cb805500ea020400580cb01d602ec2a981cb019a58c406b40558102002c410803d017602fc2b393b9017100f60058359057e026c0838c9b0092072c64b855b063e0332009c0030026002c1ac803d047a015201ec00b08b5004e001800b002600f405d834100ba032c40580c32e2e22ec4518949002e01cc06b8745201e09341ef814f047a0332039c00b01760d0406580c310165c5c45d8017113a02fc094855b05f60b24066405d8006002c1cc805d06b2002c05d831f0182156c05f405d81760d0406188132e2e22ec451839901d60d5406b874505960c1c10f8055814e000201ec003057202bc0058003057215bc0544035800a00d472240138006137c15c8054800700f40078081072e000a007cb83170e0af406f4003801604041ac801500261e2c005804f0e2e0104001964f177a0c7c2ad800e807b002c027803d00ea15b4080403d8016013c00b8187000a162c080801d0252156c069800f007a2ce449388e313161cca00bc00b06b100566278c21057a02ca009cc39181e0af406c400f8cba039a005c05d0026002c36e8095103a00540f7940913be0c9c00780171dd20c248e18072802f004c00580150dba1dc4193800f069227fc1a740158dba0254a5a881d032e0052005c81d000a1ba4a0b800b000a0f0c00b81008017001440e86e90d8e3e6436a89cf1a76207404e80051f32207437486c70daa005c25d800b07860d3c03989ff0a9e311a00bc005002e0f0c00094271f32538ca0481fe809302bc15d8afc802f017400b80a6802b17dc00a401780261b7440e805d14fe07bc062940913be0c9c007834f2c623ba418491c301f1004e00280e88017207415e8013022a002a009c05d057a004c0508c1480270af4002810b002e30842c58075296a19ecb0380410d96126c7cc881d022e280c191815b018e0124009943300b21d4c06a40a1857a04646108117017a126c102811b296a028436e867b040a0af40028f99064607bc062894f1392303c45f8c1b116a1954020411b8232308440e8005013a1ba419186bf129e22fc478847907b60f74b3c8c188233001401a8db6822f16b41c5838d170602046104115800a126c25293ad26fa3052004c07704ae0022089c00d064d044601c80b680cb05ac3e740118022019202ac01100a900ee008803a806f004401b410b8022047a084c011026101d60088074813f004404f41078022070a082c0110789040e008839a819b0044066410180220b8207fc011026501ce008807281fb00442f040fb802207c207cc0111f5d03d60088ede81e300449c840b7802202da076c011042103ae0088a5e81cf004452840e18022290206fc011145d036e0088a8881b3004452340d780222972067c01114b5032e0088a6e8187004453040c18022299a05fc011142902ee0088a6c8167004452c40b180222a0a057c011143902a60088a94813b00142c34091903a1f1a025c011009502260028362810f0044ab7803280f70014ad1407780f601dc1e5977280f7581c8644077891e502459190c920a6001403b90d4809b013407c40778766426a028c81d000a58bca0c947d00a101160b88097008a01dc00280270102004476f807b2dee17549ea881928fa59d4048822880f701dc02285d527aa02040088edf000a046c40c8fdf0f9e054c60440778102001414c854b00223b7c722807b00ee001414c87d11f2a18f44df959d2dee094a03dc00505321f442a58a7f1c8901de00282990a96123c722401f800a564a004c1790012581c961808908ca01ec8a14009ac0e4b0c044817900ee450c00f844d25a600245f6401fa5c2581c96180870232450c13d81c1003d021e04e808725cd027604e97872ee50276008808725ce04048a19607258602240bc8bd3089a36b49694087802204048a19607010e4b0a044d607243e4b6c961809d01124b9a04ed21f25b604d49614089853a450c22c8040810f11940bc407ba43e010403b8461004a) (ReplayFast.packedGroup 5 0x460439607018e01747304003810e000c01080970006009c005c00706b1000e0018027103a2a44001802700164da4063400b903a001c11d80510cf650cc02687530efe1c0c03e4003ac0e031caa8960700162e94003801f002a031c00081ff12e24d4ca66805b01a21f9468893950f22056459080028017109400880c7001603d40b08ba4802300640058057160a001400c92172416001c1f180ff08061184567400b800e0004366961d0222001c05a80010d9a0a3c0d2829927a20acc43e812b00a6011400380131646005404480a327e5001e00b800b0066001c00c8093004e00440228739043600e41ec848f000a2eac0329168802f001c14c8087000e00e4147809300224f540138045091e005405b8017010a00dc1bc805f0bce0db43aa400b800e0a3c14c848f002a00e400580b7010a0de4022836d000e0044212826b0532123cbb9400b8046123c00a800705320a3caa68093004e00440228739084a09ac00281a500ca21dc00540238126001c00880271609004600381a50022008c00380930096022c0788027008a123c00f8005004a3024ace803b0532055c9e38066804700440178093000e009c011402f800e123c00f8093004b00bc078808b2aed0046b038010804700dcab34011891e00445d24017800e0a6401c828f008a123c00a80b7010a0de41b68eec8023123c0ff8093000e009c0118017053201142428025016a02b40088d6906310046285825f002100960498007004e123c6748035008a00e414c80b7258e2e02011c093002e001c0138ce9006e01142478015000a01e41478039043633e4011847d2b7219ac199804f0c565d34b7c88610a5e042405685e28047001c01c848f01ba020c00c80b6802f024c0038027006e011a008c21b062214ba003c007007e00c401280a5091e007c12f814727a208643668247051a078c0ed8049007a005c1b68077021e581c0088005204e2ad477d841700464aea024c1b906a604e4190403f800e00c4036941d002e01e4012960701260014020805d2255009600b96070049005e00380170066099401f4007ac0e001c0438025891e2e92003d607010e001c2478093000a07fc0128ce9009201a403c95b9046a086cb298159270a03cc469813e80d30c8c0038025091e0124b0380870126126c0088353270a01ac039859900ea1454234941f083e104c12790690ec60bd4b54806880eb00940038b0480e7021cb03848f000e07fc0498005077211f4543809280d7123c1a9938519d205fc8224025810e123cb0381ff00f6505c365864b004901a604f8cce8093023c58480fc800f581c24780890d8e004400280490082))) (q (ReplayFast.packedGroup 3 0x2404380052c0e3362005c009000e002c24a80872c0e12da005c08709890026006800b010e001c04c8001001e509c004400f810e002c262400d8016021cb0380c7031a06a2005c0110d960034005881d006900360018007000a29fc01686e52c0e003c1ca832713be0394109800d063614b400085df0b1200a2007c02d0dca19d43b8867b0226003a008c0070026010c0088015006a20741ac4015800e004c00880e309a1004e003801100e2004c006843b0f365d041ac834f103a07bc173898c802700440039411021a00040de8e270c32497a008d6070022021c00380c70086004c04c80a68027001c01a881d0039) (q (ReplayFast.packedGroup 2 0x159491d400b80160024043800d098a001c00780470846581c020801100b22e92008c00d0022021cb03833a8023021c262805b000e0152007c00b0962021c00684c5267a0182006c009001a000c002960722550036007866f00de001c006800f04b20512007c0092c0e000c0038005075a018c1f0400d8006) (ReplayFast.packedGroup 1 0x87001a002c0048003000e0014a0483e1000203940bd400d803601040048003000e001407f90a92142413cb03909d0056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38962 : (runProg 6 (evenMask 217) (s38962,get4 s38962 0) p38962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h36 h44 h76 h82 h86 h88 h90 h96 h100 h102 h108 h120
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s38962 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3260 127),Z6615,(R u1 Z4 1)⟩,⟨(R u15 Z764 15),Z4688,Z7454,(R u15 Z764 15)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5183,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2495,Z5983,Z2495,Z2495⟩⟩,⟨⟨(R u1 Z213 1),Z3525,Z6769,(R u1 Z213 1)⟩,⟨(R u86 Z1053 86),(R Z4825 u90 90),Z7641,(R u86 Z1053 86)⟩,⟨Z2007,Z5312,Z2007,Z2007⟩,⟨(R u120 Z2691 120),Z6110,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R Z404 u88 88),Z3733,Z6878,(R Z404 u88 88)⟩,⟨Z1343,(R Z4958 u76 76),Z7751,Z1343⟩,⟨(R u44 Z2149 44),(R Z5564 u90 90),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u113 Z2946 113),Z6323,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4080 u76 76) u96 96),(R Z7085 u88 88),(R u79 Z659 79)⟩,⟨Z1503,(R Z5056 u76 76),Z1503,Z1503⟩,⟨Z2328,(R Z5794 u102 102),Z2328,Z2328⟩,⟨(R Z3121 u108 108),Z6484,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨Z35,(R u127 (R u120 Z3298 120) 127),Z6659,Z35⟩,⟨Z922,(R Z4743 u76 76),(R Z7520 u88 88),Z922⟩,⟨Z1871,Z5221,Z1871,Z1871⟩,⟨(R u113 Z2531 113),Z6016,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3574,(R Z6798 u88 88),(R Z270 u22 22)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z4872 u102 102),Z7666,(R (R u86 Z1126 86) u88 88)⟩,⟨Z2034,Z5449,Z2034,Z2034⟩,⟨Z2753,Z6139,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z452 65),Z3764,(R Z6957 u88 88),(R u65 Z452 65)⟩,⟨Z1393,(R (R Z4978 u76 76) u90 90),Z7799,Z1393⟩,⟨Z2181,(R Z5618 u102 102),Z2181,Z2181⟩,⟨Z2987,(R Z6362 u88 88),Z2987,Z2987⟩⟩,⟨⟨Z705,(R Z4212 u96 96),Z7117,Z705⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5096,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2352,(R Z5816 u102 102),Z2352,Z2352⟩,⟨Z3175,Z6522,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3376,Z6706,(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z966 u81 81),Z4769,(R Z7549 u88 88),(R Z966 u81 81)⟩,⟨Z1925,Z5256,Z1925,Z1925⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6046 u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3619,Z6825,(R u79 Z328 79)⟩,⟨(R Z1203 u22 22),Z4892,Z7693,(R Z1203 u22 22)⟩,⟨Z2095,Z5489,Z2095,Z2095⟩,⟨(R u63 Z2820 63),(R Z6238 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3847,Z6988,(R (R Z508 u76 76) u90 90)⟩,⟨Z1409,(R (R Z5006 u76 76) u96 96),Z1409,Z1409⟩,⟨(R Z2237 u108 108),(R Z5678 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3018,(R Z6394 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z722,(R Z4472 u96 96),Z7159,Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5127 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2369,Z5841,Z2369,Z2369⟩,⟨Z3220,Z6546,Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z158,Z3455,Z6732,Z158⟩,⟨(R u82 Z999 82),(R Z4802 u96 96),Z7589,(R u82 Z999 82)⟩,⟨Z1941,Z5290,Z1941,Z1941⟩,⟨(R u113 Z2624 113),Z6076,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z375,Z3670,Z6845,Z375⟩,⟨(R Z1287 u81 81),(R (R Z4923 u76 76) u90 90),Z7727,(R Z1287 u81 81)⟩,⟨Z2133,(R (R Z5523 u90 90) u102 102),Z2133,Z2133⟩,⟨(R u120 Z2897 120),Z6290,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u44 Z581 44),Z3882,Z7012,(R u44 Z581 44)⟩,⟨Z1469,(R Z5034 u76 76),Z1469,Z1469⟩,⟨(R u44 Z2255 44),(R Z5732 u96 96),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3071,Z6436,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z747 79),(R Z4604 u102 102),Z7349,(R u79 Z747 79)⟩,⟨(R u36 Z1772 36),(R Z5160 u102 102),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2397,Z5911,Z2397,Z2397⟩,⟨(R u63 Z3239 63),Z6575,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3264,Z6620,(R u1 Z18 1)⟩,⟨(R u15 Z768 15),Z4704,(R Z7501 u88 88),(R u15 Z768 15)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5192,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2504,Z5988,Z2504,Z2504⟩⟩,⟨⟨(R u65 Z227 65),Z3545,Z6775,(R u65 Z227 65)⟩,⟨Z1063,(R Z4838 u96 96),Z7645,Z1063⟩,⟨Z2015,(R (R Z5422 u90 90) u102 102),Z2015,Z2015⟩,⟨(R u49 Z2707 49),(R Z6116 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3741,Z6883,(R u1 Z411 1)⟩,⟨Z1364,(R Z4962 u76 76),Z7756,Z1364⟩,⟨Z2153,(R Z5573 u90 90),Z2153,Z2153⟩,⟨(R u113 Z2955 113),Z6338,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z688,(R Z4100 u76 76),Z7095,Z688⟩,⟨Z1510,(R Z5064 u102 102),Z1510,Z1510⟩,⟨Z2338,(R Z5798 u102 102),Z2338,Z2338⟩,⟨(R u63 Z3127 63),Z6491,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3320,Z6667,(R u1 Z40 1)⟩,⟨Z940,(R Z4747 u76 76),(R Z7524 u88 88),Z940⟩,⟨Z1893,(R Z5231 u90 90),Z1893,Z1893⟩,⟨(R u113 Z2537 113),Z6022,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z275,Z3591,(R Z6804 u88 88),Z275⟩,⟨Z1154,Z4877,Z7672,Z1154⟩,⟨(R u36 Z2041 36),(R Z5460 u96 96),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z2776 u22 22) u56 56),Z6148,(R (R Z2776 u22 22) u56 56),(R (R Z2776 u22 22) u56 56)⟩⟩,⟨⟨Z471,Z3771,Z6973,Z471⟩,⟨Z1397,(R Z4985 u76 76),Z7812,Z1397⟩,⟨(R Z2185 u108 108),Z5630,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2994,(R Z6371 u88 88),Z2994,Z2994⟩⟩,⟨⟨Z710,(R (R Z4380 u90 90) u96 96),Z7125,Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5102 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2357,Z5821,Z2357,Z2357⟩,⟨Z3196,Z6528,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3393,Z6711,(R u1 Z104 1)⟩,⟨Z975,(R Z4773 u96 96),(R Z7562 u88 88),Z975⟩,⟨Z1929,(R Z5263 u96 96),Z1929,Z1929⟩,⟨(R u113 Z2575 113),Z6056,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3637,Z6829,(R u79 Z340 79)⟩,⟨Z1235,Z4900,Z7697,Z1235⟩,⟨Z2107,Z5495,Z2107,Z2107⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6248,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨Z512,Z3860,Z6993,Z512⟩,⟨Z1413,(R (R Z5011 u76 76) u96 96),Z1413,Z1413⟩,⟨(R u44 Z2243 44),Z5703,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3037 63),(R Z6400 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4508,Z7304,(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5136,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2375,Z5848,Z2375,Z2375⟩,⟨Z3224,Z6556,Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z162,Z3463,Z6738,Z162⟩,⟨Z1006,Z4808,Z7594,Z1006⟩,⟨Z1945,Z5294,Z1945,Z1945⟩,⟨(R u113 Z2635 113),Z6088,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z379,Z3677,Z6853,Z379⟩,⟨Z1294,(R (R Z4928 u76 76) u102 102),Z7733,Z1294⟩,⟨(R u44 Z2137 44),(R Z5531 u90 90),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u120 (R Z2907 u88 88) 120),(R Z6296 u88 88),(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨(R u15 Z621 15),(R Z3930 u96 96),Z7018,(R u15 Z621 15)⟩,⟨Z1479,(R Z5038 u76 76),Z1479,Z1479⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z5739 u96 96),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u44 Z3091 44),Z6446,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4616 u102 102),Z7360,(R u79 Z751 79)⟩,⟨Z1809,Z5165,Z1809,Z1809⟩,⟨Z2401,Z5955,Z2401,Z2401⟩,⟨(R u127 Z3248 127),Z6588,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3270 63),Z6627,(R u65 Z23 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4733 u76 76),(R Z7505 u88 88),(R (R Z810 u76 76) u96 96)⟩,⟨(R u36 Z1831 36),(R Z5211 u96 96),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2515 49),Z5994,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3553,Z6781,(R u65 Z239 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z4853 u96 96),Z7650,(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2024,(R Z5429 u90 90),Z2024,Z2024⟩,⟨(R u113 Z2732 113),Z6124,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3747,Z6897,(R u65 Z434 65)⟩,⟨Z1371,(R (R Z4967 u76 76) u90 90),Z7764,Z1371⟩,⟨Z2167,(R Z5582 u90 90),Z2167,Z2167⟩,⟨Z2965,Z6347,Z2965,Z2965⟩⟩,⟨⟨Z692,(R Z4120 u76 76),Z7107,Z692⟩,⟨Z1519,Z5069,Z1519,Z1519⟩,⟨Z2343,(R Z5803 u102 102),Z2343,Z2343⟩,⟨(R u127 Z3152 127),Z6496,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3326,Z6691,(R u65 Z63 65)⟩,⟨Z950,Z4753,(R Z7529 u88 88),Z950⟩,⟨Z1911,(R Z5238 u102 102),Z1911,Z1911⟩,⟨(R u49 Z2543 49),Z6027,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3596,Z6815,(R u86 Z285 86)⟩,⟨(R Z1177 u88 88),Z4882,Z7684,(R Z1177 u88 88)⟩,⟨(R u120 Z2064 120),(R Z5474 u102 102),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u120 Z2781 120),Z6159,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z482,Z3810,Z6979,Z482⟩,⟨Z1401,(R (R Z4993 u76 76) u102 102),Z7828,Z1401⟩,⟨Z2189,Z5649,Z2189,Z2189⟩,⟨Z3005,(R Z6378 u88 88),Z3005,Z3005⟩⟩,⟨⟨Z714,(R Z4413 u90 90),Z7131,Z714⟩,⟨Z1627,(R Z5108 u90 90),Z1627,Z1627⟩,⟨Z2361,Z5828,Z2361,Z2361⟩,⟨Z3200,Z6535,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3412,Z6719,(R u65 Z118 65)⟩,⟨Z980,Z4778,Z7567,Z980⟩,⟨Z1933,(R Z5278 u102 102),Z1933,Z1933⟩,⟨(R u49 Z2597 49),Z6063,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3647,Z6835,(R u79 Z346 79)⟩,⟨Z1273,(R (R Z4910 u76 76) u96 96),Z7708,Z1273⟩,⟨Z2113,Z5505,Z2113,Z2113⟩,⟨(R u127 Z2847 127),Z6255,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z550 79),Z3868,Z6998,(R u79 Z550 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5024 u76 76) u102 102),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u44 (R u36 Z2247 36) 44),(R (R Z5718 u96 96) u102 102),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3050 127),Z6408,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4532 u96 96),Z7329,(R u15 Z735 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5142 u96 96),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2381,Z5855,Z2381,Z2381⟩,⟨Z3228,Z6560,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3500,Z6742,(R (R Z189 u76 76) u100 100)⟩,⟨Z1016,(R Z4814 u90 90),Z7617,Z1016⟩,⟨Z1977,Z5299,Z1977,Z1977⟩,⟨Z2656,Z6094,Z2656,Z2656⟩⟩,⟨⟨Z390,Z3686,Z6861,Z390⟩,⟨Z1301,(R Z4932 u76 76),Z7740,Z1301⟩,⟨Z2141,(R (R Z5540 u90 90) u96 96),Z2141,Z2141⟩,⟨(R u120 (R Z2911 u88 88) 120),Z6304,(R u120 (R Z2911 u88 88) 120),(R u120 (R Z2911 u88 88) 120)⟩⟩,⟨⟨(R u15 Z634 15),Z4024,Z7025,(R u15 Z634 15)⟩,⟨Z1492,(R Z5043 u76 76),Z1492,Z1492⟩,⟨(R u44 Z2265 44),(R Z5745 u96 96),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3106,Z6454,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z755 79),Z4652,Z7396,(R u79 Z755 79)⟩,⟨(R Z1813 u100 100),Z5170,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5966,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),Z6595,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 (R u120 Z3292 120) 127),Z6643,(R u65 Z28 65)⟩,⟨(R u86 (R u82 Z902 82) 86),(R Z4738 u76 76),(R Z7512 u88 88),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5216,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u113 Z2526 113),Z6000,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z251,Z3563,(R Z6794 u88 88),Z251⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z4868 u102 102),Z7658,(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2029,(R Z5434 u102 102),Z2029,Z2029⟩,⟨(R u113 Z2743 113),Z6131,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3760,(R Z6949 u88 88),(R u65 Z446 65)⟩,⟨Z1388,(R (R Z4973 u76 76) u90 90),Z7768,Z1388⟩,⟨Z2171,(R (R Z5599 u96 96) u102 102),Z2171,Z2171⟩,⟨Z2980,(R Z6354 u88 88),Z2980,Z2980⟩⟩,⟨⟨Z696,Z4168,Z7112,Z696⟩,⟨(R u86 Z1535 86),Z5090,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2348,(R Z5809 u102 102),Z2348,Z2348⟩,⟨(R u127 Z3163 127),Z6507,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3357,Z6699,(R u82 (R u65 Z67 65) 82)⟩,⟨Z961,Z4761,(R Z7539 u88 88),Z961⟩,⟨(R Z1919 u102 102),(R Z5247 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2549 49),Z6032,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z300,Z3615,Z6819,Z300⟩,⟨Z1187,Z4887,Z7688,Z1187⟩,⟨(R (R Z2078 u100 100) u102 102),Z5481,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u120 (R u86 Z2792 86) 120),Z6164,(R u120 (R u86 Z2792 86) 120),(R u120 (R u86 Z2792 86) 120)⟩⟩,⟨⟨Z492,Z3817,Z6983,Z492⟩,⟨Z1405,(R Z5001 u76 76),Z1405,Z1405⟩,⟨Z2230,(R Z5661 u96 96),Z2230,Z2230⟩,⟨(R Z3014 u90 90),(R Z6387 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z718,(R Z4420 u90 90),Z7136,Z718⟩,⟨Z1659,(R Z5114 u90 90),Z1659,Z1659⟩,⟨Z2365,Z5834,Z2365,Z2365⟩,⟨Z3208,Z6540,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3434,Z6723,(R u65 Z129 65)⟩,⟨Z990,Z4783,Z7579,Z990⟩,⟨Z1937,(R Z5283 u102 102),Z1937,Z1937⟩,⟨(R u49 Z2610 49),Z6070,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z359,Z3663,Z6840,Z359⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z4917 u76 76),Z7714,(R (R Z1282 u81 81) u90 90)⟩,⟨Z2122,(R Z5515 u90 90),Z2122,Z2122⟩,⟨(R u120 Z2886 120),Z6278,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u79 Z557 79),Z3878,Z7006,(R u79 Z557 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5029 u76 76),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u44 (R u36 Z2251 36) 44),(R (R Z5723 u96 96) u102 102),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3061 127),Z6416,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4552 u96 96),Z7335,(R u79 Z743 79)⟩,⟨(R Z1763 u102 102),(R Z5147 u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2390,Z5864,Z2390,Z2390⟩,⟨(R u63 Z3234 63),Z6566,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3517,Z6747,(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1046 u22 22),(R Z4819 u90 90),Z7633,(R Z1046 u22 22)⟩,⟨Z2002,Z5305,Z2002,Z2002⟩,⟨Z2682,Z6099,Z2682,Z2682⟩⟩,⟨⟨(R Z400 u88 88),Z3701,Z6868,(R Z400 u88 88)⟩,⟨(R Z1310 u18 18),(R (R Z4952 u76 76) u90 90),Z7745,(R Z1310 u18 18)⟩,⟨Z2145,(R (R Z5557 u90 90) u102 102),Z2145,Z2145⟩,⟨(R u49 Z2926 49),Z6311,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4064 u76 76),Z7036,(R u79 Z648 79)⟩,⟨Z1497,(R Z5049 u76 76),Z1497,Z1497⟩,⟨Z2318,(R Z5789 u102 102),Z2318,Z2318⟩,⟨Z3115,Z6472,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z760 15),Z4668,Z7440,(R u15 Z760 15)⟩,⟨(R u36 Z1819 36),Z5176,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5975 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),Z6603,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3261 127),Z6616,(R u1 Z5 1)⟩,⟨(R u15 Z765 15),Z4692,(R Z7490 u88 88),(R u15 Z765 15)⟩,⟨(R u36 Z1824 36),Z5186,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2501 u108 108),Z5984,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3540,Z6771,(R u65 Z221 65)⟩,⟨(R u86 Z1057 86),(R Z4827 u96 96),Z7642,(R u86 Z1057 86)⟩,⟨Z2009,(R Z5418 u90 90),Z2009,Z2009⟩,⟨(R Z2697 u100 100),Z6112,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R Z405 u88 88),Z3735,Z6879,(R Z405 u88 88)⟩,⟨Z1344,(R Z4959 u76 76),Z7752,Z1344⟩,⟨(R u44 Z2150 44),(R Z5568 u90 90),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2947 113),Z6326,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4088 u76 76) u102 102),(R Z7088 u88 88),(R u79 Z660 79)⟩,⟨Z1504,Z5058,Z1504,Z1504⟩,⟨Z2329,(R Z5795 u102 102),Z2329,Z2329⟩,⟨(R Z3122 u108 108),Z6486,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,Z6660,(R u1 Z36 1)⟩,⟨Z935,(R Z4744 u76 76),(R Z7521 u88 88),Z935⟩,⟨Z1873,(R Z5222 u90 90),Z1873,Z1873⟩,⟨(R u113 Z2532 113),Z6018,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3575,(R Z6799 u88 88),(R Z271 u22 22)⟩,⟨Z1129,(R Z4874 u102 102),Z7669,Z1129⟩,⟨(R u36 Z2035 36),(R (R Z5455 u96 96) u102 102),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2761,Z6140,Z2761,Z2761⟩⟩,⟨⟨Z455,Z3765,Z6960,Z455⟩,⟨Z1394,(R (R Z4980 u76 76) u96 96),Z7800,Z1394⟩,⟨Z2182,(R Z5621 u102 102),Z2182,Z2182⟩,⟨Z2989,(R Z6363 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z706,(R Z4328 u96 96),Z7118,Z706⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5098,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2353,Z5817,Z2353,Z2353⟩,⟨Z3177,Z6523,Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z88,Z3378,Z6707,Z88⟩,⟨(R Z967 u81 81),(R Z4770 u90 90),(R Z7551 u88 88),(R Z967 u81 81)⟩,⟨Z1926,(R (R Z5259 u96 96) u102 102),Z1926,Z1926⟩,⟨(R u113 Z2572 113),(R Z6048 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3620,Z6826,(R u79 Z331 79)⟩,⟨(R (R Z1204 u22 22) u56 56),Z4894,Z7694,(R (R Z1204 u22 22) u56 56)⟩,⟨Z2096,Z5490,Z2096,Z2096⟩,⟨(R u63 Z2824 63),Z6242,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3848,Z6989,(R (R Z509 u76 76) u90 90)⟩,⟨Z1410,(R (R Z5007 u76 76) u96 96),Z1410,Z1410⟩,⟨(R Z2238 u108 108),(R Z5679 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3024 63),(R Z6396 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z723,Z4488,Z7162,Z723⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5129 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2370,Z5843,Z2370,Z2370⟩,⟨Z3221,Z6547,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3456,Z6733,(R u36 Z159 36)⟩,⟨(R u82 Z1000 82),(R Z4804 u102 102),Z7590,(R u82 Z1000 82)⟩,⟨Z1942,Z5291,Z1942,Z1942⟩,⟨(R u113 Z2632 113),Z6079,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z376,Z3671,Z6846,Z376⟩,⟨Z1289,(R Z4924 u76 76),Z7728,Z1289⟩,⟨Z2134,(R Z5525 u90 90),Z2134,Z2134⟩,⟨(R u120 Z2899 120),Z6291,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u44 Z585 44),Z3883,Z7013,(R u44 Z585 44)⟩,⟨Z1470,(R Z5035 u76 76),Z1470,Z1470⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z5734 u96 96),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u44 Z3085 44),Z6438,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4608 u102 102),Z7350,(R u79 Z748 79)⟩,⟨Z1783,(R Z5161 u102 102),Z1783,Z1783⟩,⟨(R Z2398 u102 102),Z5915,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3241 63),Z6576,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3265 63),Z6622,(R u65 Z19 65)⟩,⟨(R u79 Z786 79),Z4716,(R Z7502 u88 88),(R u79 Z786 79)⟩,⟨(R u36 Z1828 36),(R Z5208 u90 90),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2505 u108 108),Z5990,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3546,Z6776,(R u65 Z233 65)⟩,⟨(R Z1075 u81 81),(R Z4840 u102 102),Z7646,(R Z1075 u81 81)⟩,⟨Z2016,(R Z5424 u90 90),Z2016,Z2016⟩,⟨(R u49 Z2719 49),Z6118,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3742,Z6889,(R u1 Z414 1)⟩,⟨Z1366,(R Z4964 u76 76),Z7757,Z1366⟩,⟨Z2154,(R Z5575 u90 90),Z2154,Z2154⟩,⟨(R u113 Z2956 113),Z6342,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z689,(R Z4104 u76 76),Z7096,Z689⟩,⟨Z1512,Z5066,Z1512,Z1512⟩,⟨Z2339,(R Z5800 u102 102),Z2339,Z2339⟩,⟨(R u63 Z3128 63),Z6492,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3323,Z6668,(R u1 Z42 1)⟩,⟨Z943,(R Z4749 u76 76),(R Z7525 u88 88),Z943⟩,⟨Z1894,(R Z5233 u90 90),Z1894,Z1894⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6023,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3593,(R Z6805 u88 88),(R u86 Z276 86)⟩,⟨Z1155,Z4878,Z7677,Z1155⟩,⟨(R u36 Z2043 36),(R Z5462 u96 96),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R (R Z2777 u22 22) u56 56),Z6155,(R (R Z2777 u22 22) u56 56),(R (R Z2777 u22 22) u56 56)⟩⟩,⟨⟨Z472,Z3773,Z6974,Z472⟩,⟨Z1398,(R Z4987 u76 76),Z7813,Z1398⟩,⟨(R Z2186 u108 108),Z5639,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2997,(R Z6372 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z711,(R Z4396 u90 90),Z7127,Z711⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5103 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2358,Z5822,Z2358,Z2358⟩,⟨Z3197,Z6530,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3395,Z6712,(R u65 Z115 65)⟩,⟨Z976,(R Z4775 u102 102),(R Z7563 u88 88),Z976⟩,⟨Z1930,(R Z5264 u96 96),Z1930,Z1930⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6058,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3641,Z6830,(R u79 Z341 79)⟩,⟨Z1236,Z4903,Z7701,Z1236⟩,⟨Z2108,Z5497,Z2108,Z2108⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6250,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u15 Z518 15),Z3861,Z6994,(R u15 Z518 15)⟩,⟨Z1414,(R (R Z5021 u76 76) u102 102),Z1414,Z1414⟩,⟨(R u44 (R u36 Z2244 36) 44),Z5704,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3042,Z6402,Z3042,Z3042⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4520 u96 96) u102 102),(R Z7308 u88 88),(R u15 Z731 15)⟩,⟨Z1712,Z5137,Z1712,Z1712⟩,⟨Z2377,Z5849,Z2377,Z2377⟩,⟨Z3225,Z6557,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z173,Z3465,Z6739,Z173⟩,⟨(R u82 Z1010 82),Z4809,Z7595,(R u82 Z1010 82)⟩,⟨Z1946,Z5296,Z1946,Z1946⟩,⟨(R u113 Z2636 113),Z6090,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z380,Z3680,Z6854,Z380⟩,⟨Z1295,(R Z4929 u76 76),Z7734,Z1295⟩,⟨(R u44 Z2138 44),(R (R (R Z5533 u90 90) u96 96) u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u120 (R Z2908 u88 88) 120),Z6298,(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩⟩,⟨⟨(R u15 Z622 15),(R Z3976 u76 76),Z7019,(R u15 Z622 15)⟩,⟨Z1480,(R Z5040 u76 76),Z1480,Z1480⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z5741 u96 96),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3093,Z6448,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z752 79),Z4624,Z7380,(R u79 Z752 79)⟩,⟨Z1810,Z5166,Z1810,Z1810⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5956,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),Z6590,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3271 63),Z6628,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4734 u76 76),(R Z7508 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5213 u102 102),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u49 Z2518 49),Z5995,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z244,Z3557,Z6786,Z244⟩,⟨(R u86 Z1110 86),(R Z4855 u96 96),Z7651,(R u86 Z1110 86)⟩,⟨Z2025,(R Z5430 u90 90),Z2025,Z2025⟩,⟨(R u113 Z2733 113),Z6126,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3756,Z6899,(R u65 Z437 65)⟩,⟨Z1375,(R (R (R Z4968 u76 76) u90 90) u96 96),Z7765,Z1375⟩,⟨Z2168,(R Z5583 u90 90),Z2168,Z2168⟩,⟨Z2969,Z6348,Z2969,Z2969⟩⟩,⟨⟨Z693,(R Z4148 u96 96),Z7108,Z693⟩,⟨(R Z1522 u22 22),Z5071,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2344,(R Z5805 u102 102),Z2344,Z2344⟩,⟨(R u127 Z3153 127),Z6500,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3327,Z6692,(R u82 (R u65 Z64 65) 82)⟩,⟨Z951,(R Z4754 u90 90),(R Z7530 u88 88),Z951⟩,⟨Z1912,Z5240,Z1912,Z1912⟩,⟨(R u49 Z2544 49),Z6028,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3598,Z6816,(R u86 Z287 86)⟩,⟨(R Z1179 u88 88),Z4883,Z7685,(R Z1179 u88 88)⟩,⟨Z2065,(R Z5477 u102 102),Z2065,Z2065⟩,⟨(R u120 (R u86 Z2783 86) 120),Z6160,(R u120 (R u86 Z2783 86) 120),(R u120 (R u86 Z2783 86) 120)⟩⟩,⟨⟨Z483,Z3813,Z6980,Z483⟩,⟨Z1402,(R Z4997 u76 76),Z7849,Z1402⟩,⟨(R u44 Z2191 44),(R (R Z5654 u96 96) u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3008,(R Z6379 u88 88),Z3008,Z3008⟩⟩,⟨⟨Z715,(R Z4415 u90 90),Z7133,Z715⟩,⟨Z1629,(R Z5110 u90 90),Z1629,Z1629⟩,⟨Z2362,Z5830,Z2362,Z2362⟩,⟨Z3201,Z6536,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3415,Z6720,(R u65 Z126 65)⟩,⟨Z987,Z4779,Z7568,Z987⟩,⟨Z1934,(R Z5279 u102 102),Z1934,Z1934⟩,⟨(R u49 Z2598 49),Z6064,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z349,Z3649,Z6836,Z349⟩,⟨Z1274,(R (R Z4912 u76 76) u102 102),Z7709,Z1274⟩,⟨Z2115,Z5508,Z2115,Z2115⟩,⟨(R u127 Z2849 127),Z6256,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z551 79),Z3873,Z6999,(R u79 Z551 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5025 u76 76) u102 102),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u44 Z2248 44),(R (R Z5719 u96 96) u102 102),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3051 127),Z6410,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4536 u96 96),Z7331,(R u15 Z739 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5143 u96 96),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2384,Z5858,Z2384,Z2384⟩,⟨Z3229,Z6562,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3501,Z6744,(R Z190 u100 100)⟩,⟨(R Z1021 u88 88),(R (R Z4815 u90 90) u96 96),Z7629,(R Z1021 u88 88)⟩,⟨Z1989,Z5301,Z1989,Z1989⟩,⟨(R Z2669 u56 56),Z6095,(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨Z392,Z3688,Z6865,Z392⟩,⟨Z1304,(R Z4933 u76 76),Z7741,Z1304⟩,⟨Z2142,(R (R Z5541 u90 90) u96 96),Z2142,Z2142⟩,⟨Z2912,Z6306,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z645 79),Z4036,Z7031,(R u79 Z645 79)⟩,⟨Z1494,(R Z5045 u76 76),Z1494,Z1494⟩,⟨Z2295,(R Z5748 u96 96),Z2295,Z2295⟩,⟨Z3108,Z6455,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z757 79),Z4656,Z7413,(R u79 Z757 79)⟩,⟨(R Z1814 u100 100),Z5172,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5968,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),Z6596,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u127 Z3293 127),Z6644,(R u65 Z30 65)⟩,⟨(R u86 (R u82 Z903 82) 86),(R Z4739 u76 76),(R Z7515 u88 88),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5217,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u113 Z2527 113),Z6003,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z260,Z3564,(R Z6795 u88 88),Z260⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z4869 u102 102),Z7659,(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2030,(R Z5443 u96 96),Z2030,Z2030⟩,⟨(R u113 Z2744 113),Z6132,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3761,(R Z6951 u88 88),(R u65 Z447 65)⟩,⟨Z1389,(R (R Z4974 u76 76) u90 90),Z7774,Z1389⟩,⟨Z2172,(R Z5601 u96 96),Z2172,Z2172⟩,⟨Z2981,(R Z6356 u88 88),Z2981,Z2981⟩⟩,⟨⟨Z697,Z4172,Z7114,Z697⟩,⟨Z1536,(R Z5091 u96 96),Z1536,Z1536⟩,⟨Z2349,(R Z5810 u102 102),Z2349,Z2349⟩,⟨(R u127 Z3164 127),Z6510,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3372,Z6702,(R u65 Z68 65)⟩,⟨Z962,Z4764,(R Z7542 u88 88),Z962⟩,⟨(R Z1920 u102 102),(R Z5249 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2568 113),Z6038,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3616,Z6820,(R u15 Z308 15)⟩,⟨Z1188,Z4888,Z7689,Z1188⟩,⟨Z2083,Z5484,Z2083,Z2083⟩,⟨(R u120 (R u86 Z2794 86) 120),Z6166,(R u120 (R u86 Z2794 86) 120),(R u120 (R u86 Z2794 86) 120)⟩⟩,⟨⟨Z503,Z3823,Z6984,Z503⟩,⟨Z1406,(R (R (R Z5003 u76 76) u96 96) u102 102),Z1406,Z1406⟩,⟨Z2231,(R Z5662 u96 96),Z2231,Z2231⟩,⟨(R Z3015 u90 90),(R Z6388 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z719,Z4444,Z7138,Z719⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5118 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2366,Z5837,Z2366,Z2366⟩,⟨Z3209,Z6542,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3451,Z6724,(R u65 Z130 65)⟩,⟨Z995,(R Z4799 u90 90),Z7582,Z995⟩,⟨Z1938,(R Z5284 u102 102),Z1938,Z1938⟩,⟨(R u113 Z2621 113),Z6071,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z365,Z3665,Z6841,Z365⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z4919 u76 76),Z7715,(R (R Z1283 u81 81) u90 90)⟩,⟨Z2125,(R Z5519 u90 90),Z2125,Z2125⟩,⟨(R u120 Z2888 120),Z6282,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z568,Z3879,Z7007,Z568⟩,⟨Z1447,(R Z5030 u76 76),Z1447,Z1447⟩,⟨(R u44 Z2252 44),(R (R Z5724 u96 96) u102 102),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3062 127),Z6420,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4593 u102 102),Z7339,(R u79 Z744 79)⟩,⟨Z1765,(R Z5157 u102 102),Z1765,Z1765⟩,⟨Z2393,Z5865,Z2393,Z2393⟩,⟨(R u63 Z3235 63),Z6567,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z194,Z3519,Z6764,Z194⟩,⟨(R Z1048 u22 22),(R Z4821 u90 90),Z7634,(R Z1048 u22 22)⟩,⟨Z2003,Z5306,Z2003,Z2003⟩,⟨(R u120 Z2684 120),Z6100,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z401,Z3703,Z6870,Z401⟩,⟨Z1311,(R Z4954 u76 76),Z7746,Z1311⟩,⟨Z2146,(R (R Z5558 u90 90) u102 102),Z2146,Z2146⟩,⟨(R u49 Z2932 49),Z6312,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4068 u76 76) u90 90),Z7065,(R u79 Z656 79)⟩,⟨Z1499,(R Z5050 u76 76),Z1499,Z1499⟩,⟨Z2319,(R Z5790 u102 102),Z2319,Z2319⟩,⟨(R Z3118 u108 108),Z6479,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z761 15),Z4672,Z7446,(R u15 Z761 15)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5177,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2454,(R Z5976 u88 88),Z2454,Z2454⟩,⟨(R u127 Z3257 127),Z6604,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3262 127),Z6618,(R u1 Z8 1)⟩,⟨(R u15 Z766 15),Z4693,(R Z7491 u88 88),(R u15 Z766 15)⟩,⟨(R u36 Z1825 36),Z5188,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2502 u108 108),Z5986,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u65 Z225 65),Z3542,Z6772,(R u65 Z225 65)⟩,⟨(R u86 Z1058 86),(R Z4829 u102 102),Z7643,(R u86 Z1058 86)⟩,⟨Z2010,(R Z5419 u90 90),Z2010,Z2010⟩,⟨Z2700,(R Z6114 u88 88),Z2700,Z2700⟩⟩,⟨⟨Z406,Z3738,Z6881,Z406⟩,⟨Z1350,(R Z4960 u76 76),Z7753,Z1350⟩,⟨(R u44 Z2151 44),(R Z5570 u90 90),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2952 113),Z6328,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z669,(R Z4092 u76 76),(R Z7091 u88 88),Z669⟩,⟨Z1506,(R Z5059 u90 90),Z1506,Z1506⟩,⟨Z2330,(R Z5796 u102 102),Z2330,Z2330⟩,⟨(R Z3123 u108 108),Z6488,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3318,Z6663,(R u1 Z37 1)⟩,⟨Z938,(R Z4745 u76 76),(R Z7522 u88 88),Z938⟩,⟨Z1885,(R (R Z5224 u90 90) u96 96),Z1885,Z1885⟩,⟨(R u113 Z2534 113),Z6019,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3578,(R Z6802 u88 88),(R Z272 u22 22)⟩,⟨Z1130,(R Z4875 u102 102),Z7670,Z1130⟩,⟨(R u36 Z2037 36),(R Z5457 u96 96),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2770,Z6143,Z2770,Z2770⟩⟩,⟨⟨Z459,Z3767,Z6970,Z459⟩,⟨Z1395,(R (R Z4982 u76 76) u102 102),Z7801,Z1395⟩,⟨(R Z2183 u108 108),(R Z5623 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2990,(R Z6364 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z707,Z4356,Z7119,Z707⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5100,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2355,Z5818,Z2355,Z2355⟩,⟨Z3194,Z6524,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3380,Z6708,(R u1 Z91 1)⟩,⟨(R Z969 u81 81),Z4771,(R Z7553 u88 88),(R Z969 u81 81)⟩,⟨Z1927,(R Z5261 u96 96),Z1927,Z1927⟩,⟨(R u113 Z2573 113),Z6052,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3632,Z6827,(R u79 Z334 79)⟩,⟨(R (R Z1205 u22 22) u56 56),Z4896,Z7695,(R (R Z1205 u22 22) u56 56)⟩,⟨Z2104,Z5492,Z2104,Z2104⟩,⟨(R u63 Z2826 63),Z6244,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z510 u90 90),Z3854,Z6990,(R Z510 u90 90)⟩,⟨Z1411,(R (R Z5008 u76 76) u96 96),Z1411,Z1411⟩,⟨(R Z2240 u108 108),Z5691,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3025 63),(R Z6398 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4492,Z7169,(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5133,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2371,Z5845,Z2371,Z2371⟩,⟨Z3222,Z6548,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3458,Z6736,(R u36 Z160 36)⟩,⟨Z1004,Z4806,Z7591,Z1004⟩,⟨Z1943,Z5292,Z1943,Z1943⟩,⟨(R u113 Z2633 113),Z6080,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z377,Z3672,Z6847,Z377⟩,⟨Z1291,(R Z4925 u76 76),Z7729,Z1291⟩,⟨Z2135,(R Z5528 u90 90),Z2135,Z2135⟩,⟨(R u120 Z2902 120),Z6292,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z586,Z3884,Z7014,Z586⟩,⟨Z1471,(R Z5036 u76 76),Z1471,Z1471⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z5736 u96 96),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3086,Z6440,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z749 79),(R Z4613 u102 102),Z7355,(R u79 Z749 79)⟩,⟨Z1791,(R Z5163 u102 102),Z1791,Z1791⟩,⟨(R Z2399 u102 102),Z5943,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3242 63),Z6580,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3267 63),Z6623,(R u65 Z20 65)⟩,⟨(R u79 Z788 79),Z4720,(R Z7503 u88 88),(R u79 Z788 79)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5209,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u49 Z2510 49),Z5991,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3547,Z6777,(R u65 Z237 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z4850 u96 96) u102 102),Z7648,(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2019,(R Z5425 u90 90),Z2019,Z2019⟩,⟨(R u113 Z2727 113),Z6120,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3745,Z6891,(R u1 Z415 1)⟩,⟨Z1369,(R Z4965 u76 76),Z7758,Z1369⟩,⟨Z2155,(R Z5577 u90 90),Z2155,Z2155⟩,⟨(R u113 Z2958 113),Z6344,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z690,(R Z4108 u76 76),Z7097,Z690⟩,⟨Z1513,Z5067,Z1513,Z1513⟩,⟨Z2341,(R Z5801 u102 102),Z2341,Z2341⟩,⟨(R u63 Z3140 63),Z6494,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3324,Z6672,(R u1 Z44 1)⟩,⟨Z948,(R Z4750 u76 76),(R Z7527 u88 88),Z948⟩,⟨Z1896,(R Z5234 u90 90),Z1896,Z1896⟩,⟨Z2541,Z6024,Z2541,Z2541⟩⟩,⟨⟨(R u86 Z281 86),Z3594,Z6806,(R u86 Z281 86)⟩,⟨Z1167,Z4879,Z7682,Z1167⟩,⟨Z2045,(R Z5463 u96 96),Z2045,Z2045⟩,⟨(R Z2778 u22 22),Z6156,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z475,Z3774,Z6975,Z475⟩,⟨Z1399,(R Z4989 u76 76),Z7815,Z1399⟩,⟨Z2187,Z5643,Z2187,Z2187⟩,⟨Z3002,(R Z6374 u88 88),Z3002,Z3002⟩⟩,⟨⟨Z712,(R Z4400 u90 90),Z7129,Z712⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5104 u90 90) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2359,Z5824,Z2359,Z2359⟩,⟨Z3198,Z6532,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3397,Z6715,(R u65 Z116 65)⟩,⟨Z977,Z4776,(R Z7564 u88 88),Z977⟩,⟨Z1931,(R Z5266 u96 96),Z1931,Z1931⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6060,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3642,Z6831,(R u79 Z343 79)⟩,⟨Z1259,(R Z4904 u76 76),Z7702,Z1259⟩,⟨Z2110,Z5501,Z2110,Z2110⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6252,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u15 Z519 15),Z3864,Z6995,(R u15 Z519 15)⟩,⟨Z1429,(R (R Z5022 u76 76) u102 102),Z1429,Z1429⟩,⟨(R u44 Z2245 44),Z5707,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3045 127),Z6406,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4524 u96 96),(R Z7310 u88 88),(R u15 Z732 15)⟩,⟨(R u36 Z1723 36),(R (R Z5139 u96 96) u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2378,Z5852,Z2378,Z2378⟩,⟨Z3226,Z6558,Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z179,Z3467,Z6740,Z179⟩,⟨(R u82 Z1011 82),Z4811,Z7596,(R u82 Z1011 82)⟩,⟨Z1948,Z5297,Z1948,Z1948⟩,⟨Z2645,Z6091,Z2645,Z2645⟩⟩,⟨⟨Z383,Z3682,Z6855,Z383⟩,⟨Z1298,(R Z4930 u76 76),Z7738,Z1298⟩,⟨(R u44 Z2139 44),(R (R Z5535 u90 90) u96 96),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u120 (R Z2909 u88 88) 120),Z6300,(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨(R u15 Z631 15),Z3980,Z7020,(R u15 Z631 15)⟩,⟨Z1490,(R Z5041 u76 76),Z1490,Z1490⟩,⟨(R u44 Z2261 44),(R Z5742 u96 96),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3099,Z6450,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z753 79),Z4636,Z7392,(R u79 Z753 79)⟩,⟨Z1811,Z5167,Z1811,Z1811⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5959,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),Z6591,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3274 63),Z6631,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4736 u76 76),(R Z7509 u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5214,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u49 Z2524 49),Z5996,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z247,Z3560,Z6790,Z247⟩,⟨(R u86 Z1111 86),(R Z4857 u96 96),Z7653,(R u86 Z1111 86)⟩,⟨Z2027,Z5431,Z2027,Z2027⟩,⟨(R u113 Z2738 113),Z6128,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3758,Z6929,(R u65 Z440 65)⟩,⟨Z1382,(R (R (R Z4970 u76 76) u90 90) u102 102),Z7766,Z1382⟩,⟨Z2169,(R Z5586 u90 90),Z2169,Z2169⟩,⟨Z2977,(R Z6350 u88 88),Z2977,Z2977⟩⟩,⟨⟨Z694,Z4160,Z7110,Z694⟩,⟨(R Z1525 u22 22),Z5072,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2345,(R Z5806 u102 102),Z2345,Z2345⟩,⟨(R u127 Z3154 127),Z6504,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3351,Z6695,(R u65 Z65 65)⟩,⟨Z952,(R Z4757 u96 96),(R Z7532 u88 88),Z952⟩,⟨Z1913,Z5243,Z1913,Z1913⟩,⟨(R u49 Z2546 49),Z6030,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3613,Z6817,(R u86 Z290 86)⟩,⟨(R Z1180 u88 88),Z4884,Z7686,(R Z1180 u88 88)⟩,⟨(R u120 Z2066 120),(R Z5479 u102 102),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u86 Z2788 86),Z6162,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z484,Z3814,Z6981,Z484⟩,⟨Z1403,(R Z4998 u76 76),Z1403,Z1403⟩,⟨Z2209,(R Z5656 u96 96),Z2209,Z2209⟩,⟨Z3012,(R Z6380 u88 88),Z3012,Z3012⟩⟩,⟨⟨Z716,(R Z4416 u90 90),Z7134,Z716⟩,⟨Z1630,(R Z5111 u90 90),Z1630,Z1630⟩,⟨Z2363,Z5831,Z2363,Z2363⟩,⟨Z3202,Z6538,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3418,Z6721,(R u65 Z127 65)⟩,⟨Z988,Z4780,Z7569,Z988⟩,⟨Z1935,(R Z5280 u102 102),Z1935,Z1935⟩,⟨(R u49 Z2606 49),Z6067,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨Z353,Z3651,Z6837,Z353⟩,⟨Z1277,(R Z4914 u76 76),Z7710,Z1277⟩,⟨Z2116,(R Z5509 u90 90),Z2116,Z2116⟩,⟨(R u127 Z2850 127),Z6260,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z555 79),Z3874,Z7000,(R u79 Z555 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5027 u76 76) u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u44 Z2249 44),(R (R Z5720 u96 96) u102 102),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3056 127),Z6411,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4540 u96 96),Z7332,(R u15 Z741 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5144 u96 96),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2386,Z5859,Z2386,Z2386⟩,⟨(R u63 Z3232 63),Z6563,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3505,Z6745,(R (R Z191 u76 76) u100 100)⟩,⟨Z1023,(R (R Z4817 u90 90) u102 102),Z7631,Z1023⟩,⟨Z1999,Z5302,Z1999,Z1999⟩,⟨(R u120 Z2678 120),Z6096,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z394,Z3697,Z6866,Z394⟩,⟨Z1307,(R Z4935 u76 76),Z7742,Z1307⟩,⟨Z2143,(R (R Z5552 u90 90) u102 102),Z2143,Z2143⟩,⟨(R u49 Z2920 49),Z6308,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z646 79),Z4044,Z7032,(R u79 Z646 79)⟩,⟨Z1495,(R Z5046 u76 76),Z1495,Z1495⟩,⟨Z2300,(R Z5749 u96 96),Z2300,Z2300⟩,⟨Z3110,Z6460,Z3110,Z3110⟩⟩,⟨⟨Z758,Z4657,Z7422,Z758⟩,⟨(R Z1815 u100 100),Z5173,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5972,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),Z6599,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u127 (R u120 Z3295 120) 127),Z6647,(R u65 Z32 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z4740 u76 76) u96 96),(R Z7518 u88 88),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u36 Z1837 36),Z5218,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2528 113),Z6007,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z262,Z3566,(R Z6796 u88 88),Z262⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z4870 u102 102),Z7663,(R u86 (R u82 Z1121 82) 86)⟩,⟨(R u36 Z2031 36),(R Z5445 u102 102),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u113 Z2745 113),Z6135,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3762,(R Z6952 u88 88),(R u65 Z449 65)⟩,⟨Z1390,(R (R Z4975 u76 76) u90 90),Z7779,Z1390⟩,⟨Z2179,(R Z5604 u96 96),Z2179,Z2179⟩,⟨Z2984,(R Z6358 u88 88),Z2984,Z2984⟩⟩,⟨⟨Z702,Z4176,Z7115,Z702⟩,⟨(R u86 Z1546 86),(R Z5093 u102 102),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2350,(R Z5812 u102 102),Z2350,Z2350⟩,⟨(R u127 Z3165 127),Z6512,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3373,Z6703,(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z964 u81 81),Z4766,(R Z7544 u88 88),(R Z964 u81 81)⟩,⟨(R Z1922 u102 102),Z5253,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2569 113),Z6039,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3617,Z6821,(R u15 Z309 15)⟩,⟨Z1190,Z4889,Z7690,Z1190⟩,⟨Z2084,Z5486,Z2084,Z2084⟩,⟨(R u86 Z2797 86),Z6168,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3830,Z6985,(R (R Z506 u76 76) u90 90)⟩,⟨Z1407,(R (R Z5004 u76 76) u96 96),Z1407,Z1407⟩,⟨Z2235,(R Z5673 u102 102),Z2235,Z2235⟩,⟨(R Z3016 u90 90),(R Z6390 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z720,Z4456,Z7144,Z720⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5123,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2367,Z5838,Z2367,Z2367⟩,⟨Z3214,Z6543,Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z139,Z3452,Z6728,Z139⟩,⟨(R Z996 u18 18),Z4800,Z7587,(R Z996 u18 18)⟩,⟨Z1939,Z5285,Z1939,Z1939⟩,⟨(R u113 Z2622 113),Z6072,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z369,Z3666,Z6842,Z369⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z4920 u76 76),Z7719,(R (R Z1285 u81 81) u90 90)⟩,⟨Z2130,(R Z5520 u90 90),Z2130,Z2130⟩,⟨(R u120 Z2891 120),Z6284,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z579,Z3880,Z7009,Z579⟩,⟨Z1452,(R Z5031 u76 76),Z1452,Z1452⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z5727 u96 96),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3063 127),Z6423,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4596 u102 102),Z7340,(R u79 Z745 79)⟩,⟨(R u36 Z1770 36),(R Z5158 u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2395 u102 102),Z5868,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3237 63),Z6568,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3521,Z6767,(R u1 Z200 1)⟩,⟨(R u86 Z1051 86),(R Z4822 u90 90),Z7639,(R u86 Z1051 86)⟩,⟨Z2004,Z5308,Z2004,Z2004⟩,⟨(R u120 Z2686 120),Z6106,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R Z402 u88 88),Z3706,Z6872,(R Z402 u88 88)⟩,⟨(R Z1314 u18 18),(R (R Z4955 u76 76) u96 96),Z7747,(R Z1314 u18 18)⟩,⟨(R u44 Z2147 44),(R Z5560 u90 90),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u113 Z2940 113),Z6316,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4072 u76 76),(R Z7083 u88 88),(R u79 Z657 79)⟩,⟨Z1500,(R Z5052 u76 76),Z1500,Z1500⟩,⟨Z2326,(R Z5791 u102 102),Z2326,Z2326⟩,⟨Z3119,Z6482,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z762 15),Z4676,Z7450,(R u15 Z762 15)⟩,⟨(R u36 Z1821 36),Z5178,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2478,Z5980,Z2478,Z2478⟩,⟨(R u127 Z3258 127),Z6607,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3263 127),Z6619,(R u1 Z12 1)⟩,⟨(R u15 Z767 15),Z4696,(R Z7500 u88 88),(R u15 Z767 15)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5189,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R Z2503 u108 108),Z5987,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3543,Z6773,(R u65 Z226 65)⟩,⟨(R u86 Z1059 86),Z4836,Z7644,(R u86 Z1059 86)⟩,⟨Z2013,(R (R Z5420 u90 90) u96 96),Z2013,Z2013⟩,⟨(R u49 Z2706 49),(R Z6115 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3739,Z6882,(R u1 Z408 1)⟩,⟨Z1363,(R Z4961 u76 76),Z7755,Z1363⟩,⟨(R u44 Z2152 44),(R Z5571 u90 90),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2953 113),Z6336,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z671,(R Z4096 u76 76),(R Z7094 u88 88),Z671⟩,⟨Z1507,(R Z5062 u96 96),Z1507,Z1507⟩,⟨Z2331,(R Z5797 u102 102),Z2331,Z2331⟩,⟨Z3124,Z6490,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3319,Z6664,(R u1 Z39 1)⟩,⟨Z939,(R Z4746 u76 76),(R Z7523 u88 88),Z939⟩,⟨Z1892,(R (R Z5226 u90 90) u102 102),Z1892,Z1892⟩,⟨(R u113 Z2535 113),Z6020,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3589,(R Z6803 u88 88),(R Z273 u22 22)⟩,⟨Z1153,Z4876,Z7671,Z1153⟩,⟨Z2039,(R Z5458 u96 96),Z2039,Z2039⟩,⟨(R (R Z2775 u22 22) u56 56),Z6147,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩⟩,⟨⟨Z466,Z3769,Z6972,Z466⟩,⟨Z1396,(R Z4984 u76 76),Z7806,Z1396⟩,⟨(R Z2184 u108 108),(R Z5624 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2992,(R Z6370 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z708,Z4364,Z7122,Z708⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5101,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2356,Z5819,Z2356,Z2356⟩,⟨Z3195,Z6526,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3392,Z6710,(R u1 Z92 1)⟩,⟨Z970,Z4772,(R Z7556 u88 88),Z970⟩,⟨Z1928,(R Z5262 u96 96),Z1928,Z1928⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6054,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3635,Z6828,(R u79 Z335 79)⟩,⟨(R (R Z1208 u22 22) u56 56),Z4899,Z7696,(R (R Z1208 u22 22) u56 56)⟩,⟨Z2105,Z5493,Z2105,Z2105⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6246,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3855,Z6992,(R (R Z511 u76 76) u90 90)⟩,⟨Z1412,(R (R Z5010 u76 76) u96 96),Z1412,Z1412⟩,⟨Z2241,Z5692,Z2241,Z2241⟩,⟨(R u63 Z3036 63),(R Z6399 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4500,Z7171,(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5134,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2374,Z5846,Z2374,Z2374⟩,⟨Z3223,Z6555,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3460,Z6737,(R u36 Z161 36)⟩,⟨Z1005,Z4807,Z7593,Z1005⟩,⟨Z1944,Z5293,Z1944,Z1944⟩,⟨(R u113 Z2634 113),Z6087,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z378,Z3675,Z6849,Z378⟩,⟨Z1292,(R (R Z4926 u76 76) u96 96),Z7730,Z1292⟩,⟨Z2136,(R Z5530 u90 90),Z2136,Z2136⟩,⟨(R u120 Z2906 120),(R Z6294 u88 88),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z618,Z3885,Z7015,Z618⟩,⟨Z1478,(R Z5037 u76 76),Z1478,Z1478⟩,⟨(R u44 Z2258 44),(R Z5737 u96 96),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u44 Z3087 44),Z6444,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4615 u102 102),Z7359,(R u79 Z750 79)⟩,⟨Z1808,(R Z5164 u102 102),Z1808,Z1808⟩,⟨(R Z2400 u102 102),Z5954,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3247 63),Z6587,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3268 63),Z6624,(R u65 Z21 65)⟩,⟨(R u79 Z793 79),Z4732,(R Z7504 u88 88),(R u79 Z793 79)⟩,⟨(R u36 Z1830 36),Z5210,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2514 49),Z5992,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3548,Z6778,(R u65 Z238 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z4852 u96 96),Z7649,(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2022,(R Z5427 u90 90),Z2022,Z2022⟩,⟨(R u113 Z2731 113),Z6122,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3746,Z6893,(R u1 Z426 1)⟩,⟨Z1370,(R (R Z4966 u76 76) u90 90),Z7763,Z1370⟩,⟨Z2156,(R Z5579 u90 90),Z2156,Z2156⟩,⟨Z2961,Z6346,Z2961,Z2961⟩⟩,⟨⟨Z691,(R Z4116 u76 76),Z7106,Z691⟩,⟨Z1516,Z5068,Z1516,Z1516⟩,⟨Z2342,(R Z5802 u102 102),Z2342,Z2342⟩,⟨(R u127 Z3151 127),Z6495,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3325,Z6690,(R u65 Z62 65)⟩,⟨Z949,Z4751,(R Z7528 u88 88),Z949⟩,⟨Z1897,(R Z5236 u96 96),Z1897,Z1897⟩,⟨(R u49 Z2542 49),Z6026,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z284,Z3595,Z6808,Z284⟩,⟨(R Z1176 u88 88),Z4881,Z7683,(R Z1176 u88 88)⟩,⟨(R u36 Z2048 36),(R Z5473 u102 102),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R Z2779 u22 22) u56 56),Z6158,(R (R Z2779 u22 22) u56 56),(R (R Z2779 u22 22) u56 56)⟩⟩,⟨⟨Z478,Z3794,Z6978,Z478⟩,⟨Z1400,(R (R Z4991 u76 76) u96 96),Z7817,Z1400⟩,⟨(R Z2188 u108 108),Z5648,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3003,(R Z6375 u88 88),Z3003,Z3003⟩⟩,⟨⟨Z713,(R Z4408 u90 90),Z7130,Z713⟩,⟨Z1617,(R (R Z5106 u90 90) u102 102),Z1617,Z1617⟩,⟨Z2360,Z5826,Z2360,Z2360⟩,⟨Z3199,Z6534,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3399,(R Z6717 u88 88),(R u65 Z117 65)⟩,⟨Z978,Z4777,(R Z7566 u88 88),Z978⟩,⟨Z1932,(R Z5267 u96 96),Z1932,Z1932⟩,⟨Z2594,Z6062,Z2594,Z2594⟩⟩,⟨⟨(R u79 Z344 79),Z3644,Z6832,(R u79 Z344 79)⟩,⟨Z1260,(R Z4906 u76 76),Z7706,Z1260⟩,⟨Z2112,Z5504,Z2112,Z2112⟩,⟨(R u127 Z2846 127),Z6254,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3866,Z6997,(R u15 Z531 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5023 u76 76) u102 102),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u44 Z2246 44),(R (R Z5717 u96 96) u102 102),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3049 127),Z6407,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4528 u96 96),Z7322,(R u15 Z734 15)⟩,⟨Z1737,(R Z5141 u96 96),Z1737,Z1737⟩,⟨Z2380,Z5853,Z2380,Z2380⟩,⟨Z3227,Z6559,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3498,Z6741,(R Z188 u76 76)⟩,⟨(R u82 Z1012 82),Z4812,Z7611,(R u82 Z1012 82)⟩,⟨Z1950,Z5298,Z1950,Z1950⟩,⟨Z2647,Z6092,Z2647,Z2647⟩⟩,⟨⟨Z386,Z3684,Z6860,Z386⟩,⟨Z1300,(R Z4931 u76 76),Z7739,Z1300⟩,⟨(R u44 Z2140 44),(R (R Z5538 u90 90) u96 96),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u120 (R Z2910 u88 88) 120),Z6302,(R u120 (R Z2910 u88 88) 120),(R u120 (R Z2910 u88 88) 120)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4008 u96 96),Z7021,(R u15 Z633 15)⟩,⟨Z1491,(R Z5042 u76 76),Z1491,Z1491⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z5743 u96 96),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3101,Z6452,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z754 79),Z4644,Z7395,(R u79 Z754 79)⟩,⟨(R Z1812 u100 100),Z5168,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5960,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),Z6592,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3291 127),Z6639,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4737 u76 76) u90 90),(R Z7510 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1834 36),Z5215,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2525 113),Z5999,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z249,Z3561,Z6791,Z249⟩,⟨(R u86 Z1112 86),(R Z4858 u96 96),Z7657,(R u86 Z1112 86)⟩,⟨Z2028,(R Z5432 u96 96),Z2028,Z2028⟩,⟨(R u113 Z2739 113),Z6130,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3759,(R Z6948 u88 88),(R u65 Z441 65)⟩,⟨Z1387,(R (R Z4972 u76 76) u90 90),Z7767,Z1387⟩,⟨Z2170,(R Z5589 u102 102),Z2170,Z2170⟩,⟨Z2978,(R Z6352 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z695,Z4164,Z7111,Z695⟩,⟨(R u86 Z1534 86),(R Z5088 u90 90),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2347,(R Z5807 u102 102),Z2347,Z2347⟩,⟨(R u127 Z3162 127),Z6506,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3353,Z6696,(R u65 Z66 65)⟩,⟨Z960,(R Z4759 u102 102),(R Z7536 u88 88),Z960⟩,⟨(R Z1918 u102 102),Z5245,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2547 49),Z6031,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3614,Z6818,(R Z295 u102 102)⟩,⟨Z1181,Z4885,Z7687,Z1181⟩,⟨(R u120 Z2076 120),(R Z5480 u102 102),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2790 120),Z6163,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z485,Z3816,Z6982,Z485⟩,⟨Z1404,(R Z5000 u76 76),Z1404,Z1404⟩,⟨Z2229,(R Z5659 u96 96),Z2229,Z2229⟩,⟨(R Z3013 u90 90),(R Z6386 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z717,(R Z4419 u90 90),Z7135,Z717⟩,⟨Z1631,(R Z5113 u90 90),Z1631,Z1631⟩,⟨Z2364,Z5833,Z2364,Z2364⟩,⟨Z3203,Z6539,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3420,Z6722,(R u65 Z128 65)⟩,⟨Z989,Z4782,Z7577,Z989⟩,⟨Z1936,(R Z5281 u102 102),Z1936,Z1936⟩,⟨(R u49 Z2609 49),Z6068,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z356,Z3661,Z6839,Z356⟩,⟨Z1280,(R Z4916 u76 76),Z7711,Z1280⟩,⟨Z2121,(R (R Z5510 u90 90) u96 96),Z2121,Z2121⟩,⟨(R u127 Z2852 127),Z6262,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z556 79),Z3875,Z7001,(R u79 Z556 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5028 u76 76) u102 102),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u44 (R u36 Z2250 36) 44),(R (R Z5721 u96 96) u102 102),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u127 Z3057 127),Z6412,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4548 u96 96),Z7333,(R u79 Z742 79)⟩,⟨(R Z1762 u100 100),(R Z5146 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2387,Z5862,Z2387,Z2387⟩,⟨(R u63 Z3233 63),Z6564,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3510,Z6746,(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1044 u22 22),(R Z4818 u90 90),Z7632,(R Z1044 u22 22)⟩,⟨Z2001,Z5303,Z2001,Z2001⟩,⟨(R u120 Z2680 120),Z6098,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z397,Z3699,Z6867,Z397⟩,⟨(R Z1309 u18 18),(R Z4936 u76 76),Z7744,(R Z1309 u18 18)⟩,⟨Z2144,(R (R Z5555 u90 90) u102 102),Z2144,Z2144⟩,⟨(R u49 Z2921 49),Z6310,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4052 u76 76),Z7034,(R u79 Z647 79)⟩,⟨Z1496,(R Z5047 u76 76),Z1496,Z1496⟩,⟨Z2316,(R Z5752 u96 96),Z2316,Z2316⟩,⟨Z3112,Z6462,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z759 15),Z4660,Z7432,(R u15 Z759 15)⟩,⟨Z1817,Z5174,Z1817,Z1817⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5974 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),Z6600,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u127 Z3296 127),Z6651,(R (R u65 Z34 65) u81 81)⟩,⟨Z917,(R (R Z4742 u76 76) u102 102),(R Z7519 u88 88),Z917⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5220,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u113 Z2530 113),Z6015,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3572,(R Z6797 u88 88),(R Z268 u22 22)⟩,⟨(R u86 Z1122 86),(R Z4871 u102 102),Z7665,(R u86 Z1122 86)⟩,⟨Z2032,Z5447,Z2032,Z2032⟩,⟨Z2750,Z6136,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z450 65),Z3763,(R Z6955 u88 88),(R u65 Z450 65)⟩,⟨Z1392,(R (R Z4977 u76 76) u90 90),Z7781,Z1392⟩,⟨Z2180,(R Z5606 u96 96),Z2180,Z2180⟩,⟨Z2986,(R Z6360 u88 88),Z2986,Z2986⟩⟩,⟨⟨Z704,Z4184,Z7116,Z704⟩,⟨(R (R Z1549 u90 90) u96 96),Z5095,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2351,(R Z5813 u102 102),Z2351,Z2351⟩,⟨(R u127 Z3166 127),Z6519,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3375,Z6704,(R u65 Z70 65)⟩,⟨(R Z965 u81 81),Z4767,(R Z7548 u88 88),(R Z965 u81 81)⟩,⟨Z1923,Z5254,Z1923,Z1923⟩,⟨(R u113 Z2570 113),Z6042,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3618,Z6822,(R u15 Z320 15)⟩,⟨Z1199,Z4890,Z7691,Z1199⟩,⟨Z2089,Z5488,Z2089,Z2089⟩,⟨Z2806,Z6234,Z2806,Z2806⟩⟩,⟨⟨(R Z507 u76 76),Z3842,Z6986,(R Z507 u76 76)⟩,⟨Z1408,(R (R Z5005 u76 76) u96 96),Z1408,Z1408⟩,⟨(R Z2236 u108 108),(R Z5676 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3017 u90 90),(R Z6391 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z721,Z4464,Z7150,Z721⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5126,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2368,Z5839,Z2368,Z2368⟩,⟨Z3215,Z6544,Z3215,Z3215⟩⟩⟩,⟨⟨⟨Z141,Z3454,Z6729,Z141⟩,⟨(R u82 Z998 82),Z4801,Z7588,(R u82 Z998 82)⟩,⟨Z1940,Z5287,Z1940,Z1940⟩,⟨(R u113 Z2623 113),Z6075,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z370,Z3668,Z6844,Z370⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z4922 u76 76),Z7722,(R (R Z1286 u81 81) u90 90)⟩,⟨Z2131,(R (R Z5521 u90 90) u96 96),Z2131,Z2131⟩,⟨(R u120 Z2896 120),Z6286,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u44 Z580 44),Z3881,Z7010,(R u44 Z580 44)⟩,⟨Z1468,(R Z5032 u76 76),Z1468,Z1468⟩,⟨(R u44 Z2254 44),(R Z5730 u96 96),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3068,Z6428,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z746 79),(R Z4600 u102 102),Z7341,(R u79 Z746 79)⟩,⟨(R u36 Z1771 36),(R Z5159 u102 102),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2396 u102 102),Z5871,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3238 63),Z6572,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3524,Z6768,(R u1 Z201 1)⟩,⟨(R u86 Z1052 86),(R Z4824 u90 90),Z7640,(R u86 Z1052 86)⟩,⟨Z2006,Z5309,Z2006,Z2006⟩,⟨Z2688,Z6108,Z2688,Z2688⟩⟩,⟨⟨(R Z403 u88 88),Z3732,Z6873,(R Z403 u88 88)⟩,⟨Z1341,(R (R Z4957 u76 76) u102 102),Z7750,Z1341⟩,⟨(R u44 Z2148 44),(R Z5562 u90 90),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u113 Z2943 113),Z6320,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4076 u76 76),(R Z7084 u88 88),(R u79 Z658 79)⟩,⟨Z1501,(R Z5053 u76 76),Z1501,Z1501⟩,⟨Z2327,(R Z5792 u102 102),Z2327,Z2327⟩,⟨(R Z3120 u108 108),Z6483,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z763 15),Z4680,Z7451,(R u15 Z763 15)⟩,⟨(R u36 Z1822 36),Z5179,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2494,Z5982,Z2494,Z2494⟩,⟨(R u127 Z3259 127),Z6608,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38962 ok38962)
