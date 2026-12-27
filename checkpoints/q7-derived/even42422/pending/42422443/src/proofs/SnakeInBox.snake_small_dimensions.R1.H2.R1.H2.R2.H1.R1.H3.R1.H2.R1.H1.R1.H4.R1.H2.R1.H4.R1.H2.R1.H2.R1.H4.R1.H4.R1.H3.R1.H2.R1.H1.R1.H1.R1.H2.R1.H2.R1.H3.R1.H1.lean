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
private def s38584 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 1098993770148298834) (lf 57349)) (node (lf 100616656707719) (lf 8855446057362144362542) (lf 100616656707719) (lf 100616656707719)) (node (lf 133605092925651) (lf 860290894061338662) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584211023) (lf 1098953083654111240) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033517067) (lf 3342691) (lf 5033517067) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 136355548954736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 122609640030256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664576213) (lf 8560036929110215540756) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 936836693155233932) (lf 116557896908816) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 103916399648939) (lf 9150666047623862812768) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 891816086688284732) (lf 1826911) (lf 1826911)) (node (lf 68727329235005) (lf 882806693175001126) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537050976269) (lf 8265123215508996046876) (lf 33537050976269) (lf 33537050976269)) (node (lf 58829979639883) (lf 1004410478438940684) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781959) (lf 1099000918584492112) (lf 16577781959) (lf 16577781959)) (node (lf 1157563659344281824) (lf 891820483057057840) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 7748569363040101335100) (lf 1409359877)) (node (lf 11342766217) (lf 8855401025763917086774) (lf 11342766217) (lf 11342766217)) (node (lf 7852433491) (lf 1062940778773078054) (lf 7852433491) (lf 7852433491)) (node (lf 70926084186217) (lf 9002857859474782650376) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1206980094170578948) (lf 3457393) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 7718002739) (lf 119861129461846) (lf 7718002739) (lf 7718002739)) (node (lf 50033349713947) (lf 882810542271004722) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130803) (lf 1044916484390125588) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161240211) (lf 8855401004873196158992) (lf 14161240211) (lf 14161240211)) (node (lf 8389107771) (lf 860285394489851912) (lf 8389107771) (lf 8389107771)) (node (lf 1013431976714698912) (lf 891820484734795844) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 139104664527069) (lf 8707908129171172032550) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506840682637) (lf 8855274917277769089064) (lf 121506840682637) (lf 121506840682637)) (node (lf 44535523139599) (lf 1098983321835044876) (lf 44535523139599) (lf 44535523139599)) (node (lf 136904835915945) (lf 1062977062656868447) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195149) (lf 945870276460675120) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1543577607) (lf 3178833) (lf 8707809066472044118084) (lf 1543577607)) (node (lf 12550791339) (lf 9150666026733141884986) (lf 12550791339) (lf 12550791339)) (node (lf 64327672045589) (lf 891806191083634730) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153054011731837160) (lf 7674512144379207122956) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5301723143) (lf 3539325) (lf 5301723143) (lf 5301723143)) (node (lf 7852236821) (lf 8043735292514105196622) (lf 7852236821) (lf 7852236821)) (node (lf 53332555817045) (lf 1099000916571226162) (lf 53332555817045) (lf 53332555817045)) (node (lf 141303956283625) (lf 8560136008302017871892) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 188423) (lf 100066027552796) (lf 188423) (lf 188423)) (node (lf 175930450870320) (lf 1004418174752014344) (lf 175930450870320) (lf 175930450870320)) (node (lf 1990891) (lf 1062972120760156228) (lf 1990891) (lf 1990891)) (node (lf 14093889000144529899614) (lf 7674692304856976687146) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1319067) (lf 8265105207707556298792) (lf 1319067) (lf 1319067)) (node (lf 8781650092566125265038) (lf 860290892853379092) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8255266891) (lf 6936642379230459625480) (lf 8255266891) (lf 8255266891)) (node (lf 3359007) (lf 936849889508851762) (lf 3359007) (lf 3359007)))) (node (node (node (lf 22541129293831) (lf 3490139) (lf 22541129293831) (lf 22541129293831)) (node (lf 1941693) (lf 119860995244116) (lf 1941693) (lf 1941693)) (node (lf 9003002017000365523092) (lf 12819300400) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880275) (lf 8707664920497642422284) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175837705) (lf 6715398548333900709904) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653869361651925158) (lf 8265123246295321624660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890978005) (lf 122609640865874) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599019) (lf 765703199339659302) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 136349911810076) (lf 1269787) (lf 1269787)) (node (lf 47834057990151) (lf 860278797688422412) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443547845) (lf 945866978798223434) (lf 16443547845) (lf 16443547845)) (node (lf 9445859000902036996286) (lf 111063023042608) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 15100813469) (lf 116559910174766) (lf 15100813469) (lf 15100813469)) (node (lf 123159329751184) (lf 1044940126843371540) (lf 123159329751184) (lf 123159329751184)) (node (lf 13429788193594314408036) (lf 9002758780282980319240) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359023) (lf 1044938479991849020) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 1062977067757174888) (lf 155655)) (node (lf 127005875364007) (lf 102266795671606) (lf 127005875364007) (lf 127005875364007)) (node (lf 133604958691475) (lf 1004410480183771174) (lf 133604958691475) (lf 133604958691475)) (node (lf 16175194347) (lf 846777894142705672) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624254603) (lf 3260777) (lf 13624254603) (lf 13624254603)) (node (lf 3288719377) (lf 117661569302606) (lf 3288719377) (lf 3288719377)) (node (lf 794711) (lf 127556167467056) (lf 794711) (lf 794711)) (node (lf 139104664461525) (lf 6936741465019331723284) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1543675923) (lf 136349106503696) (lf 1543675923) (lf 1543675923)) (node (lf 138001260109995) (lf 630578720997998600) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 936852082962071612) (lf 778319) (lf 778319)) (node (lf 114852675792889672658288700) (lf 1044936279760633894) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10478020865789331144716) (lf 9298167905236374257692) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1486246157188947978) (lf 1004413776973873164) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 1908841) (lf 1062964968028889170) (lf 1908841) (lf 1908841)) (node (lf 3219847) (lf 990899676335603760) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 8117513251714218213436) (lf 4630683653)) (node (lf 128104447402121) (lf 123157785346106) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132995624981) (lf 105014769352746) (lf 51132995624981) (lf 51132995624981)) (node (lf 62129454063665) (lf 8707745983091911983112) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10537246859) (lf 3178869) (lf 10537246859) (lf 10537246859)) (node (lf 102816619585683) (lf 138552827412566) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139091) (lf 1004411580500721714) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577880279) (lf 7674647256766074994708) (lf 16577880279) (lf 16577880279))) (node (node (lf 237589) (lf 9298239956233342550032) (lf 237589) (lf 237589)) (node (lf 8389107741) (lf 122607895642120) (lf 8389107741) (lf 8389107741)) (node (lf 843877) (lf 1004413780731969604) (lf 843877) (lf 843877)) (node (lf 9445872513900345131228) (lf 846770192460939306) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121508719730829) (lf 117659019165736) (lf 121508719730829) (lf 121508719730829)) (node (lf 100949364644900102929432590) (lf 747678908379611156) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905372803241) (lf 1099008064269221996) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375377) (lf 1098992666072973360) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597689991) (lf 3293521) (lf 9003002015344788996178) (lf 9597689991)) (node (lf 15772115115) (lf 1753174) (lf 15772115115) (lf 15772115115)) (node (lf 121510330785941) (lf 1004418177033715754) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153054011597586640) (lf 828753600296828940) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 11745239183) (lf 3473791) (lf 11745239183) (lf 11745239183)) (node (lf 169332575797268) (lf 8043744299713359953998) (lf 169332575797268) (lf 169332575797268)) (node (lf 51133398294557) (lf 107764488331332) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153058410315284712) (lf 7748515297854340235284) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5838921751) (lf 8043618171436002656284) (lf 5838921751) (lf 5838921751)) (node (lf 1613893) (lf 1044940126038065160) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 909835982755938374) (lf 7852597349) (lf 7852597349)) (node (lf 2105567) (lf 7748542331546732412970) (lf 2105567) (lf 2105567))) (node (node (lf 1826977) (lf 102266258800686) (lf 1826977) (lf 1826977)) (node (lf 53331750412305) (lf 882786897200971796) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906726091) (lf 8707529810309797806088) (lf 15906726091) (lf 15906726091)) (node (lf 3490079) (lf 7674728338052042227762) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92918464454789) (lf 3293533) (lf 92918464454789) (lf 92918464454789)) (node (lf 1433647) (lf 138552693194836) (lf 1433647) (lf 1433647)) (node (lf 7986667591) (lf 122608163455024) (lf 7986667591) (lf 7986667591)) (node (lf 16309182643) (lf 7674692288364302270476) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389090457605750796) (lf 7895990169053459496976) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 136901614297257) (lf 9150593983432754987092) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733455517) (lf 127556168122472) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846315707) (lf 846767993437683750) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 117658213859356) (lf 10537361555) (lf 10537361555)) (node (lf 1468229559387742214) (lf 1004396184787566604) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7449944167) (lf 1044946177043005514) (lf 7449944167) (lf 7449944167)) (node (lf 1056893) (lf 127555697705008) (lf 1056893) (lf 1056893))) (node (node (lf 1876137) (lf 131953073193006) (lf 1876137) (lf 1876137)) (node (lf 131956429430928) (lf 1062930883168428052) (lf 131956429430928) (lf 131956429430928)) (node (lf 1639378441600868452) (lf 8707628889501600137224) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3522863) (lf 936856486981271620) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 8117450201319434911804) (lf 1138821)) (node (lf 1035927981128999046) (lf 131953610063926) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1089990970954121427) (lf 1004417077253636134) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16040943823) (lf 990893082218823688) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624369291) (lf 3244397) (lf 13624369291) (lf 13624369291)) (node (lf 7583703081) (lf 136353267253326) (lf 7583703081) (lf 7583703081)) (node (lf 991317) (lf 129757338239024) (lf 991317) (lf 991317)) (node (lf 1117027414004498644) (lf 101165002260500) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5570453523) (lf 131951059927056) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150620029082) (lf 860278797419986952) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 1004423675799896124) (lf 1827023) (lf 1827023)) (node (lf 139105067245757) (lf 8117414160427787976742) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86322065875085) (lf 95668786282536) (lf 86322065875085) (lf 86322065875085)) (node (lf 128657491869899) (lf 990868890211549196) (lf 128657491869899) (lf 128657491869899)) (node (lf 66528037642281) (lf 1044956072647655516) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326211) (lf 909835981346619440) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221568645) (lf 3162443) (lf 8707908141265799938108) (lf 13221568645)) (node (lf 128105521160329) (lf 119859250413626) (lf 128105521160329) (lf 128105521160329)) (node (lf 6241820741) (lf 1004400584847409194) (lf 6241820741) (lf 6241820741)) (node (lf 132507192107241) (lf 9002956938666584981512) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537246853) (lf 3449251) (lf 10537246853) (lf 10537246853)) (node (lf 102266796662930) (lf 138553095848026) (lf 102266796662930) (lf 102266796662930)) (node (lf 138003407855819) (lf 1004418177570586674) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577650871) (lf 936849887495585812) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670533) (lf 8264898035527627112476) (lf 117108525670533) (lf 117108525670533)) (node (lf 139100906021021) (lf 882780300131205128) (lf 139100906021021) (lf 139100906021021)) (node (lf 942183) (lf 1004418178778546244) (lf 942183) (lf 942183)) (node (lf 9335178535360133824700) (lf 1062942977795948586) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8117414157133615939724) (lf 138549740404776) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 114912858300559) (lf 105013292957716) (lf 114912858300559) (lf 114912858300559)) (node (lf 1117020816129425576) (lf 6124949611188743929864) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522833) (lf 1098993765584617520) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208351879) (lf 3227987) (lf 11208351879) (lf 11208351879)) (node (lf 1053944579064422538) (lf 2031736) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 134705007206597) (lf 1044957720505810986) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986896979) (lf 846753699786522636) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745222791) (lf 6862891436130552741904) (lf 11745222791) (lf 11745222791)) (node (lf 1396180759362289686) (lf 9298122896727891165262) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 68725987057693) (lf 122608835559494) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410315186360) (lf 9002920916466635718676) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429642887) (lf 9297996768450533867548) (lf 14429642887) (lf 14429642887)) (node (lf 1459221260487139332) (lf 1062924286098661384) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 7852564549) (lf 1004423676470984774) (lf 7852564549) (lf 7852564549)) (node (lf 2056415) (lf 882803388063301680) (lf 2056415) (lf 2056415))) (node (node (lf 1826971) (lf 9297996778346138517550) (lf 1826971) (lf 1826971)) (node (lf 1513262256791076880) (lf 909808494965243924) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16846250187) (lf 828753600028393480) (lf 16846250187) (lf 16846250187)) (node (lf 3227943) (lf 9003056040948131495986) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92368171745412) (lf 3490145) (lf 92368171745412) (lf 92368171745412)) (node (lf 11142328842871013425166) (lf 136353804124246) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 65426780905495) (lf 111063492804656) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867093) (lf 9002893890470824935436) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114908697059465) (lf 100065222246416) (lf 114908697059465) (lf 114908697059465)) (node (lf 136351858475176) (lf 9150566962934502342742) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103322218653) (lf 129754720993375) (lf 139103322218653) (lf 139103322218653)) (node (lf 9298289549712696230074) (lf 990883183661023270) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627475) (lf 136349911810076) (lf 12550627475) (lf 12550627475)) (node (lf 127007486173319) (lf 1004400582834143244) (lf 127007486173319) (lf 127007486173319)) (node (lf 7986798631) (lf 1062972121162809418) (lf 7986798631) (lf 7986798631)) (node (lf 1056881) (lf 891816085010481200) (lf 1056881) (lf 1056881))) (node (node (lf 56628003282983) (lf 8855392014166615818286) (lf 56628003282983) (lf 56628003282983)) (node (lf 63228026216531) (lf 1099000914557960212) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104396091621) (lf 882780298319101960) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162419) (lf 1062957276547874884) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 7674737350748855124028) (lf 1204363)) (node (lf 57727649128487) (lf 123157516910646) (lf 57727649128487) (lf 57727649128487)) (node (lf 1089990970954113170) (lf 1004423674323501094) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16040714415) (lf 7674692286165279014920) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887580933094851559428) (lf 3285391) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466419) (lf 123159530176596) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 105015709941810) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147507) (lf 909808493555744788) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161191059) (lf 8855364976076177129488) (lf 14161191059) (lf 14161191059)) (node (lf 499771) (lf 1004396184519131144) (lf 499771) (lf 499771)) (node (lf 12987084341976450695248) (lf 1062972120223285308) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 141304224719069) (lf 8560172046994641551398) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572230797) (lf 8855220874082240544808) (lf 121506572230797) (lf 121506572230797)) (node (lf 1053962173398212746) (lf 1044957718492545036) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13282196226605860044840) (lf 1062972122370768988) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3227913) (lf 1098987168514752560) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1220741) (lf 3293515) (lf 8560226106682844512324) (lf 1220741)) (node (lf 1342104577880973322) (lf 138550948364346) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 5704818709) (lf 1004406082405629994) (lf 5704818709) (lf 5704818709)) (node (lf 132507057856721) (lf 9003074032256896827400) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3154255887) (lf 3375485) (lf 3154255887) (lf 3154255887)) (node (lf 1089973376620322962) (lf 136355548954736) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9224371956933029675162) (lf 1044957721042681906) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872528070710259515496) (lf 1098979474081218580) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 116558232961156) (lf 95667980976156) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564855) (lf 909801897895477256) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 1044942872669577284) (lf 1925349) (lf 1925349)) (node (lf 1007735) (lf 846777896424407082) (lf 1007735) (lf 1007735))) (node (node (lf 221199) (lf 7896161319033439420456) (lf 221199) (lf 221199)) (node (lf 131405532717255) (lf 1004400583371014164) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449976939) (lf 8559919828922833928200) (lf 7449976939) (lf 7449976939)) (node (lf 3440925) (lf 1062977062656868400) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13356032135) (lf 3211609) (lf 13356032135) (lf 13356032135)) (node (lf 12684976269) (lf 119860592590926) (lf 12684976269) (lf 12684976269)) (node (lf 1098999269653364932) (lf 1098971775352168490) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577896691) (lf 1044912086343614476) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 92368640737296) (lf 1187857) (lf 1187857)) (node (lf 135802102669491) (lf 8043744303011894837332) (lf 135802102669491) (lf 135802102669491)) (node (lf 105181121531399715726983196) (lf 114362028589136) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8389615707) (lf 9002956945263654748180) (lf 8389615707) (lf 8389615707))) (node (node (lf 188437) (lf 117658213859356) (lf 188437) (lf 188437)) (node (lf 15302434948) (lf 1099000913752653832) (lf 15302434948) (lf 15302434948)) (node (lf 1908965) (lf 1062958370959122502) (lf 1908965) (lf 1908965)) (node (lf 2023615) (lf 1098976173398310960) (lf 2023615) (lf 2023615))) (node (node (lf 1564815) (lf 123156980039726) (lf 1564815) (lf 1564815)) (node (lf 123709085573265) (lf 945837291984273428) (lf 123709085573265) (lf 123709085573265)) (node (lf 1941613) (lf 7748380183268449107976) (lf 1941613) (lf 1941613)) (node (lf 3195179) (lf 909830491170488380) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1006739467) (lf 3195235) (lf 1006739467) (lf 1006739467)) (node (lf 855780147877691534) (lf 136354072559706) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1108007568553951430) (lf 114355585286192) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389566549) (lf 747678905225494548) (lf 8389566549) (lf 8389566549))) (node (node (lf 114909770817673) (lf 102264245534736) (lf 114909770817673) (lf 114909770817673)) (node (lf 33539064487979) (lf 8855446081551400173658) (lf 33539064487979) (lf 33539064487979)) (node (lf 9298167940976811344028) (lf 134155385372788) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70926889558125) (lf 828760199111524390) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698373275) (lf 8855392004271011168284) (lf 14698373275) (lf 14698373275)) (node (lf 126457663250566) (lf 846753702135431180) (lf 126457663250566) (lf 126457663250566)) (node (lf 15638257863) (lf 1004423677142073424) (lf 15638257863) (lf 15638257863)) (node (lf 17249050849) (lf 990895278289027120) (lf 17249050849) (lf 17249050849))) (node (node (lf 10847144912193109417990) (lf 8855401021365870575662) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12470512451469814947858) (lf 860285396503117862) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 1135039063399416036) (lf 945830694041813000) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359031) (lf 1044949475108126800) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 1044956072177893468) (lf 90117)) (node (lf 127005875314855) (lf 9150593962542034059310) (lf 127005875314855) (lf 127005875314855)) (node (lf 118211795902611) (lf 1004406082137194534) (lf 118211795902611) (lf 118211795902611)) (node (lf 7584210991) (lf 8560090965708674318344) (lf 7584210991) (lf 7584210991))) (node (node (lf 9597722763) (lf 3178857) (lf 9597722763) (lf 9597722763)) (node (lf 3288719401) (lf 138554572243056) (lf 3288719401) (lf 3288719401)) (node (lf 8120885333) (lf 120959097602096) (lf 8120885333) (lf 8120885333)) (node (lf 139104933028069) (lf 8707610881700160389140) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 936836693155233928) (lf 117657408552976) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 103916399648923) (lf 9298240000213807661152) (lf 103916399648923) (lf 103916399648923)) (node (lf 794719) (lf 1004411581171810364) (lf 794719) (lf 794719)) (node (lf 68726792364093) (lf 891813892429758502) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237020685) (lf 9298140883638609985564) (lf 51129237020685) (lf 51129237020685)) (node (lf 1486246157188972619) (lf 891789698409218060) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16577781927) (lf 1004423677276291154) (lf 16577781927) (lf 16577781927)) (node (lf 3162371) (lf 909834881834975280) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 8560226102284798001212) (lf 4630585349)) (node (lf 15637749927) (lf 9150666024534118629430) (lf 15637749927) (lf 15637749927)) (node (lf 5704933397) (lf 1062972118746890278) (lf 5704933397) (lf 5704933397)) (node (lf 62129722695761) (lf 7674728314962298044424) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1206980094371930116) (lf 3482023) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 63225610002451) (lf 123159664394326) (lf 63225610002451) (lf 63225610002451)) (node (lf 104576584825608357357961242) (lf 882803389875388466) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130791) (lf 1062930883168043028) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161436819) (lf 8855419019271705673744) (lf 14161436819) (lf 14161436819)) (node (lf 68723570860061) (lf 1004400582565707784) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564941984) (lf 1004411581708681284) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139104664527037) (lf 9003056034351061729318) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914386137229) (lf 1376296) (lf 103914386137229) (lf 103914386137229)) (node (lf 61028197556295) (lf 1098955282677751820) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905372803301) (lf 1062977070374420584) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244301) (lf 990906273405468720) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 9002956971651933814852) (lf 2617319431)) (node (lf 11745452171) (lf 9298239979323086733370) (lf 11745452171) (lf 11745452171)) (node (lf 64327135043605) (lf 1004411579963850794) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587536) (lf 8707529812508821061644) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5301985295) (lf 3359103) (lf 5301985295) (lf 5301985295)) (node (lf 169328817618964) (lf 8265096221399022469198) (lf 169328817618964) (lf 169328817618964)) (node (lf 68725987057755) (lf 105015978426428) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956283577) (lf 8707709960891962720276) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 450583) (lf 9297978754052024352796) (lf 450583) (lf 450583)) (node (lf 21475885116) (lf 990896930509520904) (lf 21475885116) (lf 21475885116)) (node (lf 133056612319460) (lf 1098986074036666436) (lf 133056612319460) (lf 133056612319460)) (node (lf 2105595) (lf 8117414162626811232298) (lf 2105595) (lf 2105595))) (node (node (lf 1319063) (lf 9298167911833444024360) (lf 1319063) (lf 1319063)) (node (lf 8781650092016033906830) (lf 846758100181942292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7181262891) (lf 7231790284410349322248) (lf 7181262891) (lf 7181262891)) (node (lf 3408159) (lf 1098979476094484530) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2751602697) (lf 3178845) (lf 2751602697) (lf 2751602697)) (node (lf 1941645) (lf 123159530176596) (lf 1941645) (lf 1941645)) (node (lf 1098999269653250196) (lf 14966784048) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880243) (lf 9002812825677532119052) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361882121) (lf 6862972500923845558288) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925142) (lf 9150566961834990714964) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218715) (lf 120959098355804) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599003) (lf 8560054953404329705510) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959660571) (lf 138548935098396) (lf 3959660571) (lf 3959660571)) (node (lf 1468229559387799623) (lf 747674510333100044) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 2007269) (lf 1004418179181199434) (lf 2007269) (lf 2007269)) (node (lf 8658067577) (lf 114361557975088) (lf 8658067577) (lf 8658067577))) (node (node (lf 15100813457) (lf 117659421818926) (lf 15100813457) (lf 15100813457)) (node (lf 131955422773392) (lf 1044916484390510612) (lf 131955422773392) (lf 131955422773392)) (node (lf 1639371844329750628) (lf 765686706665242632) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3440943) (lf 1062952878501363772) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 1099005864776204392) (lf 155659)) (node (lf 819750800968704134) (lf 1490998) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 133605361377491) (lf 1004411579695415334) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194343) (lf 882806691161735176) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476787339) (lf 3309929) (lf 11476787339) (lf 11476787339)) (node (lf 7583703087) (lf 119860592590926) (lf 7583703087) (lf 7583703087)) (node (lf 991319) (lf 127550328922160) (lf 991319) (lf 991319)) (node (lf 9298276040563618513108) (lf 8707628896098669903892) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3422724115) (lf 116557896908816) (lf 3422724115) (lf 3422724115)) (node (lf 138001260109979) (lf 1004379691844468744) (lf 138001260109979) (lf 138001260109979)) (node (lf 1843423) (lf 1004417078730031164) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672121417788) (lf 1062950678270148646) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10478164998020038606868) (lf 9150666010240467468316) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12175328519692063694858) (lf 945860934504169484) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 66528037642343) (lf 1062972121699680338) (lf 66528037642343) (lf 66528037642343)) (node (lf 3285391) (lf 1044942872669356080) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 8560280145480326545468) (lf 9463472261)) (node (lf 12416524425) (lf 138550948364346) (lf 12416524425) (lf 12416524425)) (node (lf 64327135158341) (lf 93464864096298) (lf 64327135158341) (lf 64327135158341)) (node (lf 111225898279995991999184944) (lf 9002893888271801679880) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 86321394720901) (lf 3277173) (lf 86321394720901) (lf 86321394720901)) (node (lf 133603213631667) (lf 123159932829786) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439131) (lf 909824987639660594) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577880247) (lf 9002812830075578630164) (lf 16577880247) (lf 16577880247))) (node (node (lf 696341) (lf 6420223628153316507676) (lf 696341) (lf 696341)) (node (lf 8389107741) (lf 860290892048072712) (lf 8389107741) (lf 8389107741)) (node (lf 876645) (lf 936856481008582724) (lf 876645) (lf 876645)) (node (lf 9445872513900345131196) (lf 891806189405732906) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6936696433977169445004) (lf 123156577386536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 100949364644899552838074382) (lf 1004393986301149204) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1117024664621465828) (lf 1099008059235991647) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408145) (lf 990907372917112880) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10134560903) (lf 3342673) (lf 9003074085033454960744) (lf 10134560903)) (node (lf 15771984011) (lf 1785946) (lf 15771984011) (lf 15771984011)) (node (lf 134704470319301) (lf 990896932791222314) (lf 134704470319301) (lf 134704470319301)) (node (lf 1990771) (lf 8560036924712169029644) (lf 1990771) (lf 1990771))) (node (node (lf 13892722831) (lf 3506559) (lf 13892722831) (lf 13892722831)) (node (lf 1499191) (lf 8265105228598277226574) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 122608701341764) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445854497302812360888) (lf 8117450179329202356244) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12282159251) (lf 8264979100320919928860) (lf 12282159251) (lf 12282159251)) (node (lf 178127595274309) (lf 1044909887320743944) (lf 178127595274309) (lf 178127595274309)) (node (lf 7047258181) (lf 1004413780866187334) (lf 7047258181) (lf 7047258181)) (node (lf 2105535) (lf 9002920928561263624234) (lf 2105535) (lf 2105535))) (node (node (lf 1269911) (lf 8043618181331607306286) (lf 1269911) (lf 1269911)) (node (lf 62127843434513) (lf 1004410478975811604) (lf 62127843434513) (lf 62127843434513)) (node (lf 15906726059) (lf 9002677715489687502856) (lf 15906726059) (lf 15906726059)) (node (lf 3522847) (lf 9002893911361545863218) (lf 3522847) (lf 3522847)))) (node (node (node (lf 756683911430455428) (lf 3318163) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941189349415) (lf 119861129461846) (lf 26941189349415) (lf 26941189349415)) (node (lf 5839052823) (lf 107764957872176) (lf 5839052823) (lf 5839052823)) (node (lf 9224480056519836713138) (lf 8117414146134136815628) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389090457605750792) (lf 8855220860888101011472) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12416630952) (lf 9298167936022699835476) (lf 12416630952) (lf 12416630952)) (node (lf 139103053766813) (lf 127555697705055) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250203) (lf 882796790993518630) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 119857237147676) (lf 10537361547) (lf 10537361547)) (node (lf 12027736550504854511622) (lf 105012756086796) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7986815079) (lf 1044946171204460618) (lf 7986815079) (lf 7986815079)) (node (lf 8658034801) (lf 129754720993328) (lf 8658034801) (lf 8658034801))) (node (node (lf 15302197380) (lf 136351119769646) (lf 15302197380) (lf 15302197380)) (node (lf 1728595) (lf 1062972117538930708) (lf 1728595) (lf 1728595)) (node (lf 139104396091627) (lf 801715503818473480) (lf 139104396091627) (lf 139104396091627)) (node (lf 3211569) (lf 945863686236028996) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 8560172059089269456956) (lf 1204357)) (node (lf 1035927981531652230) (lf 116560447045686) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 981902380739747986) (lf 1004418176765280294) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16040943791) (lf 1044936277747367944) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624500363) (lf 3260781) (lf 13624500363) (lf 13624500363)) (node (lf 62125695639569) (lf 138552290541646) (lf 62125695639569) (lf 62125695639569)) (node (lf 991329) (lf 134153237332016) (lf 991329) (lf 991329)) (node (lf 1135041812513980628) (lf 846758097833033748) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10134659219) (lf 136349106503696) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 747672311309844488) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 1044940129527726140) (lf 1843297) (lf 1843297)) (node (lf 139105067180253) (lf 8560136018197622521894) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 103914386186389) (lf 95668786282536) (lf 103914386186389) (lf 103914386186389)) (node (lf 119860593516682) (lf 1004423672578670604) (lf 119860593516682) (lf 119860593516682)) (node (lf 13282196226605860044900) (lf 1044956066809110620) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3350935) (lf 936857579513495600) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3195211) (lf 9003056046445689634876) (lf 10000375941)) (node (lf 1044936279962468488) (lf 123157785346106) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7852499029) (lf 105015709876266) (lf 7852499029) (lf 7852499029)) (node (lf 132507192107217) (lf 8560280116893024223240) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 702640716170477700) (lf 3539321) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133053390700723) (lf 131956428636256) (lf 133053390700723) (lf 133053390700723)) (node (lf 138003407790235) (lf 990896933328093234) (lf 138003407790235) (lf 138003407790235)) (node (lf 2039929) (lf 945857086750343188) (lf 2039929) (lf 2039929))) (node (node (lf 85771907383428) (lf 8855193845887406506012) (lf 85771907383428) (lf 85771907383428)) (node (lf 16980091037) (lf 1004410478170505224) (lf 16980091037) (lf 16980091037)) (node (lf 942187) (lf 990899676537126980) (lf 942187) (lf 942187)) (node (lf 9445872510601273245884) (lf 1098971775351783466) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8117414155484147122316) (lf 123156577386536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 131405666967751) (lf 81370236190740) (lf 131405666967751) (lf 131405666967751)) (node (lf 1117024664621465768) (lf 630578717843881992) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3424537) (lf 1044956066809086000) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3277139) (lf 13355835527) (lf 13355835527)) (node (lf 1548459) (lf 2064508) (lf 1548459) (lf 1548459)) (node (lf 121510330671253) (lf 1062954526829281322) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986896947) (lf 882782497342357516) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706439) (lf 8855139796094808195088) (lf 13892706439) (lf 13892706439)) (node (lf 1396180759362191382) (lf 8265123242996786741326) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 68725718556701) (lf 111063493705802) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410180968632) (lf 9002947938064399990804) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14429905047) (lf 1277980) (lf 14429905047) (lf 14429905047)) (node (lf 1459221260487139332) (lf 1062972116733624328) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 15906709733) (lf 1044943978019749958) (lf 15906709733) (lf 15906709733)) (node (lf 2056383) (lf 936846584397054000) (lf 2056383) (lf 2056383))) (node (node (lf 1237135) (lf 1425454) (lf 1237135) (lf 1237135)) (node (lf 1513271052884099088) (lf 1004413777510744084) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16846250155) (lf 6936723444023752441864) (lf 16846250155) (lf 16846250155)) (node (lf 3309863) (lf 9003074055346641010738) (lf 3309863) (lf 3309863)))) (node (node (node (lf 92368641532038) (lf 3514795) (lf 92368641532038) (lf 92368641532038)) (node (lf 96218744414351) (lf 138552827412566) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116164807) (lf 111057050353712) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389599349) (lf 9002947933666353479692) (lf 8389599349) (lf 8389599349))) (node (node (lf 88520417976457) (lf 8855256889685120040976) (lf 88520417976457) (lf 88520417976457)) (node (lf 136351858475176) (lf 8855446079352376918102) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103053717661) (lf 129757338861676) (lf 139103053717661) (lf 139103053717661)) (node (lf 2072701) (lf 1044926379994775590) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 138548935098396) (lf 14698111123) (lf 14698111123)) (node (lf 127008023044231) (lf 105015709630476) (lf 127008023044231) (lf 127008023044231)) (node (lf 6912794663) (lf 1099000918181838922) (lf 6912794663) (lf 6912794663)) (node (lf 1056865) (lf 909830483788398640) (lf 1056865) (lf 1056865))) (node (node (lf 56628540203047) (lf 9150539919346505515054) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033618214931) (lf 860280998456541222) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175177957) (lf 891787497708060680) (lf 16175177957) (lf 16175177957)) (node (lf 3375413) (lf 1098986073566904388) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 80273610948740) (lf 3195205) (lf 8117459208518689669180) (lf 80273610948740)) (node (lf 57727112241161) (lf 131953610063926) (lf 57727112241161) (lf 57727112241161)) (node (lf 1744981) (lf 1044940128051331110) (lf 1744981) (lf 1744981)) (node (lf 8855513644349823500462) (lf 8117414143935113560072) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887580933094851559428) (lf 3375473) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3959873587) (lf 131955623329876) (lf 3959873587) (lf 3959873587)) (node (lf 67626206978123) (lf 122607895986226) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121147479) (lf 936830091722620948) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 9150512881256066826256) (lf 12013723795) (lf 12013723795)) (node (lf 4094124061) (lf 105012487651336) (lf 4094124061) (lf 4094124061)) (node (lf 141302345474257) (lf 1098983325056270396) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224719037) (lf 9002893904764476096550) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88521223348365) (lf 9150368779262130241576) (lf 88521223348365) (lf 88521223348365)) (node (lf 1695823) (lf 1062954524816015372) (lf 1695823) (lf 1695823)) (node (lf 13282196226605860028456) (lf 1098999268176199772) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3293449) (lf 936859778536783920) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3342667) (lf 8707800059272789360708) (lf 13221666949)) (node (lf 1342130966965370923) (lf 9298113878533520130106) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 7852433429) (lf 882810541734133802) (lf 7852433429) (lf 7852433429)) (node (lf 141303419347153) (lf 666609713886167052) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5301739535) (lf 3391869) (lf 5301739535) (lf 5301739535)) (node (lf 4094058517) (lf 138554572243056) (lf 4094058517) (lf 4094058517)) (node (lf 9224371956933029609626) (lf 1062954527366152242) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775554793) (lf 7231970434992514236436) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 954848892909928580) (lf 8855220867485170778140) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564847) (lf 1004413776705437704) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 1044957722250641476) (lf 1990885) (lf 1990885)) (node (lf 1007711) (lf 882806693443436586) (lf 1007711) (lf 1007711))) (node (node (lf 778267) (lf 8265096200508301541416) (lf 778267) (lf 778267)) (node (lf 8781650092566125297862) (lf 105015709696020) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8255283307) (lf 8707493781512778776584) (lf 8255283307) (lf 8255283307)) (node (lf 3473693) (lf 1099005860212703280) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7305658333200028598407) (lf 3227993) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15906349227) (lf 123159127523406) (lf 15906349227) (lf 15906349227)) (node (lf 990909030104334484) (lf 1099000916034355242) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846332147) (lf 1062926485121531916) (lf 16846332147) (lf 16846332147))) (node (node (lf 9346855575561) (lf 7822176171160722800656) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107859607) (lf 8265105231896812109908) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839492374438441861148) (lf 114361558098000) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8389615675) (lf 9003001981259928535060) (lf 8389615675) (lf 8389615675))) (node (node (lf 188425) (lf 119857237147676) (lf 188425) (lf 188425)) (node (lf 125358554259588) (lf 860268902083624972) (lf 125358554259588) (lf 125358554259588)) (node (lf 16443613413) (lf 1062972120894373958) (lf 16443613413) (lf 16443613413)) (node (lf 1958111) (lf 103366441533488) (lf 1958111) (lf 1958111))) (node (node (lf 1826959) (lf 131953073193006) (lf 1826959) (lf 1826959)) (node (lf 132505178595473) (lf 1004418175557320724) (lf 132505178595473) (lf 132505178595473)) (node (lf 68727060930667) (lf 8117315064743311228936) (lf 68727060930667) (lf 68727060930667)) (node (lf 3244331) (lf 936852088934760508) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1812045835) (lf 3228003) (lf 1812045835) (lf 1812045835)) (node (lf 1071961176664260774) (lf 131956428636256) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 999917328870719638) (lf 122609505796144) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 112434676557187077582389332) (lf 6936723450620822208532) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 720655664502898824) (lf 8855274904083629555728) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11585104750433446281258) (lf 9150593986731289870426) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1135030266232520860) (lf 882810542942093372) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70926889492573) (lf 8560090982201348735014) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8043618171440365453450) (lf 9150539909450900865052) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 126458200121478) (lf 1004406080392364044) (lf 126458200121478) (lf 126458200121478)) (node (lf 15638257831) (lf 1044949469739343952) (lf 15638257831) (lf 15638257831)) (node (lf 17249018097) (lf 1044938474622779440) (lf 17249018097) (lf 17249018097))) (node (node (lf 100617059377319) (lf 9150548926545760272430) (lf 100617059377319) (lf 100617059377319)) (node (lf 12470512453668838203410) (lf 1004400584578973734) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 1957999) (lf 990866690986606600) (lf 1957999) (lf 1957999)) (node (lf 3408183) (lf 1062963873617641552) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 1062970470687408220) (lf 155653)) (node (lf 127004935774343) (lf 9150666020136072118318) (lf 127004935774343) (lf 127004935774343)) (node (lf 133605361361107) (lf 882810541465698342) (lf 133605361361107) (lf 133605361361107)) (node (lf 7449960495) (lf 8707664918298619166728) (lf 7449960495) (lf 7449960495))) (node (node (lf 10403029131) (lf 3211625) (lf 10403029131) (lf 10403029131)) (node (lf 26941189333009) (lf 138555109113976) (lf 26941189333009) (lf 26941189333009)) (node (lf 712789) (lf 120952655151152) (lf 712789) (lf 712789)) (node (lf 139104933028053) (lf 9002758786880050085908) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 936836693155217544) (lf 123154966773776) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 138001394393267) (lf 9298276037806919712880) (lf 138001394393267) (lf 138001394393267)) (node (lf 778331) (lf 909830485197799484) (lf 778331) (lf 778331)) (node (lf 114852675792889672658419804) (lf 909828290939273254) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569877) (lf 8855446047466539712540) (lf 51131384569877) (lf 51131384569877)) (node (lf 1486237360290619402) (lf 1004411577950584844) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 15503777959) (lf 1044950569250971730) (lf 15503777959) (lf 15503777959)) (node (lf 3187075) (lf 936856480001851440) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 8707800054874742849596) (lf 1409392645)) (node (lf 101716168335497) (lf 1523770) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132995625029) (lf 1098983323579875366) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129722695729) (lf 7748515291257270468616) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 86321394720907) (lf 3506545) (lf 86321394720907) (lf 86321394720907)) (node (lf 63225878437907) (lf 131955757547606) (lf 63225878437907) (lf 63225878437907)) (node (lf 104576584825608357357895706) (lf 1004410480989077554) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130775) (lf 1098959680723877908) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 9150593946049359642640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499741) (lf 105015709597704) (lf 499741) (lf 499741)) (node (lf 9445746397716005126304) (lf 909834889686761540) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 139104664395965) (lf 801734195516145706) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572181645) (lf 113260972589096) (lf 121506572181645) (lf 121506572181645)) (node (lf 43435743043599) (lf 1099000914021089292) (lf 43435743043599) (lf 43435743043599)) (node (lf 132506789388457) (lf 1099005865245966440) (lf 132506789388457) (lf 132506789388457)) (node (lf 3293453) (lf 1044949469739221040) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764803079) (lf 3244369) (lf 9003002007648207601732) (lf 4764803079)) (node (lf 15772016811) (lf 1687630) (lf 15772016811) (lf 15772016811)) (node (lf 121510330785989) (lf 1004413778987139114) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153054011731837136) (lf 9002677717688710758412) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 9731956875) (lf 3383707) (lf 9731956875) (lf 9731956875)) (node (lf 169332575797298) (lf 8855392031758801862734) (lf 169332575797298) (lf 169332575797298)) (node (lf 53332555816989) (lf 122608164470844) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905641238713) (lf 9002857866071852417044) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 712727) (lf 102265050841116) (lf 712727) (lf 712727)) (node (lf 175930450870320) (lf 990866691188293640) (lf 175930450870320) (lf 175930450870320)) (node (lf 1876069) (lf 1098986069003329604) (lf 1876069) (lf 1876069)) (node (lf 2105591) (lf 7453367404769078444074) (lf 2105591) (lf 2105591))) (node (node (lf 1319055) (lf 9298239969427482083368) (lf 1319055) (lf 1319055)) (node (lf 1712209) (lf 1004406080929234964) (lf 1712209) (lf 1712209)) (node (lf 16040960235) (lf 7748299118475156291592) (lf 16040960235) (lf 16040960235)) (node (lf 3440927) (lf 7674692309255023198258) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740061023700435124228) (lf 3244381) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15906349197) (lf 131955623329876) (lf 15906349197) (lf 15906349197)) (node (lf 1761367) (lf 105015977410608) (lf 1761367) (lf 1761367)) (node (lf 16846315731) (lf 936849886958714892) (lf 16846315731) (lf 16846315731))) (node (node (lf 44533509398541) (lf 95667175669776) (lf 44533509398541) (lf 44533509398541)) (node (lf 9076653869361651826838) (lf 9298140914424935563348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890977949) (lf 120958627864668) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980598971) (lf 801731996492890150) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107144219) (lf 113260167282716) (lf 6107144219) (lf 6107144219)) (node (lf 1468220762757849094) (lf 1004393985764278284) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1876165) (lf 990902975072010314) (lf 1876165) (lf 1876165)) (node (lf 8658067569) (lf 115461069619248) (lf 8658067569) (lf 8658067569))) (node (node (lf 123156108116112) (lf 119858445107246) (lf 123156108116112) (lf 123156108116112)) (node (lf 1080987069898670224) (lf 1044957719029415956) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1639378441600868458) (lf 6936741458422261956616) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3457327) (lf 1098981675520393276) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1161938600137375748) (lf 3408193) (lf 1099008063799459948) (lf 1161938600137375748)) (node (lf 1035927981531660455) (lf 116560447045686) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 120410953375891) (lf 909832139229970470) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194319) (lf 909828288926007304) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624270987) (lf 3178861) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688721) (lf 123159127523406) (lf 62125695688721) (lf 62125695688721)) (node (lf 8120967253) (lf 129755190755376) (lf 8120967253) (lf 8120967253)) (node (lf 1135043461982863588) (lf 9002776801278559600660) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570207763) (lf 117657408552976) (lf 5570207763) (lf 5570207763)) (node (lf 7010609527555859234970) (lf 666607518017028104) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827035) (lf 1004418178241675324) (lf 1827035) (lf 1827035)) (node (lf 139105067245805) (lf 7231970444888118886438) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10478164998020038606860) (lf 9298239962830412316700) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 129207314800843) (lf 945832893937762316) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129454243881) (lf 1098993770618060882) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293443) (lf 1062957271447273520) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 8707854098070271393852) (lf 10000343173)) (node (lf 15637881001) (lf 116560715481146) (lf 15637881001) (lf 15637881001)) (node (lf 46734814781461) (lf 122606955397162) (lf 46734814781461) (lf 46734814781461)) (node (lf 111225898279995991998988336) (lf 8707773004689676255240) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 9731940485) (lf 3309941) (lf 9731940485) (lf 9731940485)) (node (lf 133602945163411) (lf 131956025983066) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003542139083) (lf 1004413779524010034) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577781975) (lf 846777894948012052) (lf 16577781975) (lf 16577781975))) (node (node (lf 5704491029) (lf 6862945485923151052828) (lf 5704491029) (lf 5704491029)) (node (lf 12685107357) (lf 1004406080123928584) (lf 12685107357) (lf 12685107357)) (node (lf 942181) (lf 945863686705791044) (lf 942181) (lf 942181)) (node (lf 9445872513900345000124) (lf 936842186350526506) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117288054694580748428) (lf 131952670539816) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 114912858300615) (lf 860280997248581652) (lf 114912858300615) (lf 114912858300615)) (node (lf 9150666052579048063144) (lf 1099008066416705644) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3457297) (lf 1044950569250865200) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3162451) (lf 11208302727) (lf 11208302727)) (node (lf 102816082649227) (lf 1835104) (lf 102816082649227) (lf 102816082649227)) (node (lf 117112149942421) (lf 1004423674591936554) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852679251) (lf 801717702841729036) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222795) (lf 3539327) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258023) (lf 8855401038958056620110) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057749) (lf 108864470450246) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410315284664) (lf 8707745989688981749780) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429642899) (lf 8855274910680699322396) (lf 14429642899) (lf 14429642899)) (node (lf 178126521409540) (lf 1044957718224109576) (lf 178126521409540) (lf 178126521409540)) (node (lf 7852630117) (lf 945864779774967878) (lf 7852630117) (lf 7852630117)) (node (lf 2056439) (lf 101167015542832) (lf 2056439) (lf 2056439))) (node (node (lf 1269903) (lf 8264979110216524578862) (lf 1269903) (lf 1269903)) (node (lf 62128917192721) (lf 891794096455729172) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040943819) (lf 6272640657369000624136) (lf 16040943819) (lf 16040943819)) (node (lf 3162407) (lf 9002947954557074407474) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79174032212100) (lf 3375457) (lf 79174032212100) (lf 79174032212100)) (node (lf 61026049810471) (lf 123159664394326) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426781003847) (lf 107758515421232) (lf 65426781003847) (lf 65426781003847)) (node (lf 2007157) (lf 8707709956493916209164) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 9150368766067990708240) (lf 79724190736521) (lf 79724190736521)) (node (lf 136351858475176) (lf 9298239993616737894484) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103322218709) (lf 127558315606120) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846250171) (lf 891803990382477350) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 123155772080156) (lf 12550643867) (lf 12550643867)) (node (lf 127008023109831) (lf 76972189679628) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 1044957722653294666) (lf 7047274567) (lf 7047274567)) (node (lf 1056889) (lf 134152767569968) (lf 1056889) (lf 1056889))) (node (node (lf 1368103) (lf 8855364992568851546158) (lf 1368103) (lf 1368103)) (node (lf 50033618231379) (lf 1098983322371915796) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175177963) (lf 101164196954120) (lf 16175177963) (lf 16175177963)) (node (lf 3244337) (lf 990899682509815876) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 8707746011679214305340) (lf 1138823)) (node (lf 1384489) (lf 117659958689846) (lf 1384489) (lf 1384489)) (node (lf 1089988771796639890) (lf 990896932522786854) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16040911055) (lf 1062950676256882696) (lf 16040911055) (lf 16040911055))) (node (node (lf 7453250302387237781643) (lf 3309933) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703057) (lf 117661971955796) (lf 7583703057) (lf 7583703057)) (node (lf 1549304248956272724) (lf 134148203995184) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1135043461982748884) (lf 882786895388868628) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10403094675) (lf 138548129792016) (lf 10403094675) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 1004393985495842824) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321745) (lf 1044957721713770556) (lf 6510321745) (lf 6510321745)) (node (lf 139105067049149) (lf 7674728331454972461094) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506572230805) (lf 7895990182247599030312) (lf 121506572230805) (lf 121506572230805)) (node (lf 128656686538890) (lf 1044940126306500620) (lf 128656686538890) (lf 128656686538890)) (node (lf 13282160193960349040680) (lf 1044957723861254236) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178761) (lf 1044943972181000240) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1155205) (lf 3244363) (lf 9003074060844199149628) (lf 1155205)) (node (lf 1400875) (lf 131953878499386) (lf 1400875) (lf 1400875)) (node (lf 6241820693) (lf 122607895920682) (lf 6241820693) (lf 6241820693)) (node (lf 132507192074449) (lf 8707908112678497615880) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 133053122240658) (lf 136354475212896) (lf 133053122240658) (lf 133053122240658)) (node (lf 9224371956933029675210) (lf 1004423675128807474) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926621122665) (lf 1044936278552674324) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 954848892909928580) (lf 6862972507520915324956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138551150198940) (lf 891787499385962504) (lf 138551150198940) (lf 138551150198940)) (node (lf 1594336947366314084) (lf 1004423676336767044) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 1056887) (lf 828760199379959850) (lf 1056887) (lf 1056887))) (node (node (lf 8117414157133615890572) (lf 131952670539816) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 114912858267791) (lf 122605479002132) (lf 114912858267791) (lf 114912858267791)) (node (lf 1117024664621449384) (lf 828739306377019400) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3375389) (lf 1062970465587003440) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3342675) (lf 11208417415) (lf 11208417415)) (node (lf 1400973) (lf 116562057658446) (lf 1400973) (lf 1400973)) (node (lf 134705007206549) (lf 1062972119015325738) (lf 134705007206549) (lf 134705007206549)) (node (lf 8255332435) (lf 936825693676109836) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892968591) (lf 6420223621556246741008) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957927) (lf 9150593980134220103758) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839492374438441861204) (lf 111063023214666) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056315) (lf 8117513229723985657876) (lf 2056315) (lf 2056315))) (node (node (lf 963870385950048390) (lf 113260167282716) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15302557893) (lf 1098983321566609416) (lf 15302557893) (lf 15302557893)) (node (lf 16443580645) (lf 1044943972181205062) (lf 16443580645) (lf 16443580645)) (node (lf 2023663) (lf 1044932977064558640) (lf 2023663) (lf 2023663))) (node (node (lf 1564823) (lf 116559910174766) (lf 1564823) (lf 1564823)) (node (lf 12396716473473078771728) (lf 936830092729516052) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 15772246187) (lf 7231871349203642138632) (lf 15772246187) (lf 15772246187)) (node (lf 3326247) (lf 882808893406216252) (lf 3326247) (lf 3326247)))) (node (node (node (lf 92368641532036) (lf 3539297) (lf 92368641532036) (lf 92368641532036)) (node (lf 131403384971431) (lf 123159932829786) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211661586583) (lf 122609103093808) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131093) (lf 8707854071681992327180) (lf 8121131093) (lf 8121131093))) (node (node (lf 114908697043081) (lf 9297978747454954586128) (lf 114908697043081) (lf 114908697043081)) (node (lf 16644513960) (lf 9150593984532266614870) (lf 16644513960) (lf 16644513960)) (node (lf 1135030266232520916) (lf 134153237889140) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 68727732084845) (lf 1062940778772693030) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550627467) (lf 8043735265026314502172) (lf 12550627467) (lf 12550627467)) (node (lf 126458200178887) (lf 122607895674892) (lf 126458200178887) (lf 126458200178887)) (node (lf 16040927463) (lf 945870277333106768) (lf 16040927463) (lf 16040927463)) (node (lf 17249050873) (lf 936852081955274800) (lf 17249050873) (lf 17249050873))) (node (node (lf 10847144907794660253702) (lf 9298113871936450363438) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12470512453668972429395) (lf 1004396186532397094) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16980517101) (lf 909801896485978120) (lf 16980517101) (lf 16980517101)) (node (lf 3391797) (lf 1098989372101787722) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1089541) (lf 3227973) (lf 7674755365147364638780) (lf 1089541)) (node (lf 57727649128457) (lf 136351656640566) (lf 57727649128457) (lf 57727649128457)) (node (lf 6241820755) (lf 1044957720237375526) (lf 6241820755) (lf 6241820755)) (node (lf 1974385) (lf 8560136001704948105224) (lf 1974385) (lf 1974385))) (node (node (lf 1206973497100812292) (lf 3408241) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3691405331) (lf 136353669906516) (lf 3691405331) (lf 3691405331)) (node (lf 51133398212635) (lf 846774592856358962) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121147447) (lf 945837291111579668) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 8265096187314162008080) (lf 14161207443) (lf 14161207443)) (node (lf 8389107771) (lf 74773166424072) (lf 8389107771) (lf 8389107771)) (node (lf 123709890896033) (lf 1099000917242314812) (lf 123709890896033) (lf 123709890896033)) (node (lf 141304224653533) (lf 9002956955159259398182) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 103914654638229) (lf 100066832859176) (lf 103914654638229) (lf 103914654638229)) (node (lf 44535523139655) (lf 1062926485121916940) (lf 44535523139655) (lf 44535523139655)) (node (lf 136905372803303) (lf 1099000919389798492) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326217) (lf 1044946171204288560) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1613957) (lf 3359055) (lf 9002947964452679057476) (lf 1613957)) (node (lf 1342130966160039946) (lf 9150566947541339553850) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 64327672045637) (lf 882798991828877354) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419314385) (lf 6936642381429482881036) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3154239499) (lf 3416479) (lf 3154239499) (lf 3154239499)) (node (lf 7852236851) (lf 138555109113976) (lf 7852236851) (lf 7852236851)) (node (lf 9224371956382669815962) (lf 1062947375842844722) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775554745) (lf 7453331363877431509012) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 116558702747780) (lf 9150368772665060474908) (lf 116558702747780) (lf 116558702747780)) (node (lf 8657543217) (lf 936823495659749384) (lf 8657543217) (lf 8657543217)) (node (lf 1925351) (lf 1062957277017636932) (lf 1925351) (lf 1925351)) (node (lf 974943) (lf 7231970447087142141994) (lf 974943) (lf 974943))) (node (node (lf 778255) (lf 8855392010868080934952) (lf 778255) (lf 778255)) (node (lf 8191291231262545068174) (lf 101165002645524) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315742795) (lf 6124985639985762959368) (lf 7315742795) (lf 7315742795)) (node (lf 3490077) (lf 1099008059235991600) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3277145) (lf 1122313) (lf 1122313)) (node (lf 15906201741) (lf 136353267253326) (lf 15906201741) (lf 15906201741)) (node (lf 1098999269653364884) (lf 105015306240048) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662547) (lf 1098955282677366796) (lf 16443662547) (lf 16443662547))) (node (node (lf 26939175854093) (lf 8855193839290336739344) (lf 26939175854093) (lf 26939175854093)) (node (lf 100617327796375) (lf 8855401042256591503444) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492372788973043740) (lf 122609506648144) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8255135803) (lf 9003056024455457079316) (lf 8255135803) (lf 8255135803))) (node (node (lf 172041) (lf 123155772080156) (lf 172041) (lf 172041)) (node (lf 125358554259588) (lf 666609717040283660) (lf 125358554259588) (lf 125358554259588)) (node (lf 15906676933) (lf 1098987168514957382) (lf 15906676933) (lf 15906676933)) (node (lf 1958079) (lf 107764488110128) (lf 1958079) (lf 1958079))) (node (node (lf 8191210140627507527822) (lf 136351119769646) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 132506252353681) (lf 990873288258060308) (lf 132506252353681) (lf 132506252353681)) (node (lf 68727060930661) (lf 8560036922513145774088) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309867) (lf 945859288189517884) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2885787659) (lf 3260771) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260750) (lf 136354475212896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108007568553951382) (lf 115461539381296) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104933028083) (lf 7231871355800711905300) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7674566190327676371080) (lf 1179664) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11585104750433446281242) (lf 9298167939321234718810) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1135028616763703452) (lf 882808887433527356) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727329366109) (lf 9002812839971183280166) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286173) (lf 9298113862040845713436) (lf 1286173) (lf 1286173)) (node (lf 1035945575865442438) (lf 882810539720867852) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040911047) (lf 1044957723055947856) (lf 16040911047) (lf 16040911047)) (node (lf 17249018081) (lf 1062952873400696880) (lf 17249018081) (lf 17249018081))) (node (node (lf 96218610196615) (lf 8855419035764380090414) (lf 96218610196615) (lf 96218610196615)) (node (lf 12470512453668972421138) (lf 105015709843494) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 7584211051) (lf 1044909887320358920) (lf 7584211051) (lf 7584211051)) (node (lf 3424567) (lf 1098992670636671056) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90119) (lf 3506491) (lf 1098999267706437724) (lf 90119)) (node (lf 100617059360903) (lf 9298239972726016966702) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410819158163) (lf 882796792805621798) (lf 120410819158163) (lf 120410819158163)) (node (lf 7449731119) (lf 9002812823478508863496) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476770955) (lf 3228009) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688745) (lf 116562057658446) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120967255) (lf 122610311200816) (lf 8120967255) (lf 8120967255)) (node (lf 136905641205973) (lf 765693303735009300) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1204243) (lf 131951059927056) (lf 1204243) (lf 1204243)) (node (lf 102816351084699) (lf 860264503768612872) (lf 102816351084699) (lf 102816351084699)) (node (lf 778327) (lf 1004413780195098684) (lf 778327) (lf 778327)) (node (lf 114852675792889672658419772) (lf 936849888703545382) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569869) (lf 9150593952646429409308) (lf 51131384569869) (lf 51131384569869)) (node (lf 1486246156383641610) (lf 909804096918732812) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 9076870068535266164902) (lf 1044957723190165586) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195139) (lf 945863679390810160) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 9002947960054632546364) (lf 4630618117)) (node (lf 128105521160359) (lf 116560715481146) (lf 128105521160359) (lf 128105521160359)) (node (lf 64327672045651) (lf 1099000915765919782) (lf 64327672045651) (lf 64327672045651)) (node (lf 62129722499121) (lf 8560172030501967134728) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9731940491) (lf 3539313) (lf 9731940491) (lf 9731940491)) (node (lf 11289920815357227327506) (lf 136353804124246) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 121510733439179) (lf 891810589130145842) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130743) (lf 6936777493816350752788) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 9150666003643397701648) (lf 1220629) (lf 1220629)) (node (lf 1024061) (lf 101164197339144) (lf 1024061) (lf 1024061)) (node (lf 1153045214564843680) (lf 909834883244310596) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 139104127525053) (lf 101166478655530) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121508719730837) (lf 116559507521576) (lf 121508719730837) (lf 121508719730837)) (node (lf 100949364644900102929465358) (lf 860278798225293332) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136904835899561) (lf 1099005860212703327) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326221) (lf 1062963868517138480) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4765048839) (lf 3260753) (lf 8707908145663846449220) (lf 4765048839)) (node (lf 12550758539) (lf 1736788) (lf 12550758539) (lf 12550758539)) (node (lf 134705007206611) (lf 936842187357421610) (lf 134705007206611) (lf 134705007206611)) (node (lf 1153054011731804368) (lf 747674507178983436) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 9731956871) (lf 3408255) (lf 9731956871) (lf 9731956871)) (node (lf 1387172460931465236) (lf 9298113889528636407886) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 68725718605909) (lf 107764958822468) (lf 68725718605909) (lf 68725718605909)) (node (lf 141303956185273) (lf 7674728321559367811092) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3691175955) (lf 102265050841116) (lf 3691175955) (lf 3691175955)) (node (lf 21475885104) (lf 1004423672310235144) (lf 21475885104) (lf 21475885104)) (node (lf 7315726437) (lf 1099000917779185732) (lf 7315726437) (lf 7315726437)) (node (lf 2105583) (lf 7674728333653995716650) (lf 2105583) (lf 2105583))) (node (node (lf 1564833) (lf 8855256906177794457646) (lf 1564833) (lf 1564833)) (node (lf 62128917192783) (lf 882810540257738772) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846266603) (lf 8559955857719852957704) (lf 16846266603) (lf 16846266603)) (node (lf 3473695) (lf 8707709977384637136946) (lf 3473695) (lf 3473695)))) (node (node (node (lf 92918464454791) (lf 3277149) (lf 92918464454791) (lf 92918464454791)) (node (lf 129754989936780) (lf 136353669906516) (lf 129754989936780) (lf 129754989936780)) (node (lf 5839151175) (lf 103360468844592) (lf 5839151175) (lf 5839151175)) (node (lf 16846315699) (lf 1044936278015803404) (lf 16846315699) (lf 16846315699))) (node (node (lf 44533509398537) (lf 7822203192758487072784) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076653868811560468630) (lf 8855446078252865290324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766869) (lf 122610311954524) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846315739) (lf 101166210220070) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 116558702215196) (lf 6107389979) (lf 6107389979)) (node (lf 1468229558850871302) (lf 860280996711710732) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1892455) (lf 1004423676739420234) (lf 1892455) (lf 1892455)) (node (lf 8658067553) (lf 120958627840048) (lf 8658067553) (lf 8658067553))) (node (node (lf 1384581) (lf 123156980039726) (lf 1384581) (lf 1384581)) (node (lf 1080987069898670224) (lf 1062954525352886292) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1639378441399517284) (lf 8560054936911655288840) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3506479) (lf 909834889216999492) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 7674728343549600366652) (lf 1106053)) (node (lf 1035923583082487942) (lf 123157516910646) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 133605092909203) (lf 1004413778718703654) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175194287) (lf 936849886690279432) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476885643) (lf 3195245) (lf 11476885643) (lf 11476885643)) (node (lf 3288670225) (lf 131955220676686) (lf 3288670225) (lf 3288670225)) (node (lf 794709) (lf 129749620613168) (lf 794709) (lf 794709)) (node (lf 1135043461982863572) (lf 801722100888240148) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 3422773267) (lf 123154966773776) (lf 3422773267) (lf 3422773267)) (node (lf 9224227824150620029098) (lf 1004384089891045384) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827031) (lf 990896933999181884) (lf 1827031) (lf 1827031)) (node (lf 139105067245789) (lf 7674692302657953431590) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10478164998020038557708) (lf 6862972514117985091624) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 129206509461643) (lf 1004418175020449804) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129454227497) (lf 1099000918718709842) (lf 62129454227497) (lf 62129454227497)) (node (lf 3318163) (lf 1098986069003108400) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122437) (lf 3342663) (lf 9003002003250161090620) (lf 1122437)) (node (lf 15637749897) (lf 117660227125306) (lf 15637749897) (lf 15637749897)) (node (lf 64327135158293) (lf 860285396771553322) (lf 64327135158293) (lf 64327135158293)) (node (lf 111225898279995991730552880) (lf 8707809033486695284744) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10537279629) (lf 3252619) (lf 10537279629) (lf 10537279629)) (node (lf 133603213598867) (lf 136354072559706) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733373595) (lf 936846585403932722) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577781943) (lf 882806691967041556) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670547) (lf 92369446043676) (lf 117108525670547) (lf 117108525670547)) (node (lf 16980091067) (lf 882810539452432392) (lf 16980091067) (lf 16980091067)) (node (lf 876647) (lf 945863680263340100) (lf 876647) (lf 876647)) (node (lf 9445872513899808129212) (lf 1044928579018031146) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8117414157133615939732) (lf 136350717116456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 131405666967755) (lf 1004396185324437524) (lf 131405666967755) (lf 131405666967755)) (node (lf 1080992019110461608) (lf 5460866824533992112136) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3490065) (lf 1062964968028782640) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355786375) (lf 3195219) (lf 13355786375) (lf 13355786375)) (node (lf 129205167022219) (lf 1966192) (lf 129205167022219) (lf 129205167022219)) (node (lf 134704470319253) (lf 1044940128319766570) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852679219) (lf 101164465389580) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706443) (lf 6420169578360718196752) (lf 13892706443) (lf 13892706443)) (node (lf 1396146124410372118) (lf 9150548944137946316878) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 53332555767837) (lf 108863999959110) (lf 53332555767837) (lf 53332555767837)) (node (lf 1121531563521933496) (lf 9002893894868871446548) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12282159239) (lf 9150422815860589019164) (lf 12282159239) (lf 12282159239)) (node (lf 178127595151364) (lf 1062954524547579912) (lf 178127595151364) (lf 178127595151364)) (node (lf 7315693637) (lf 990900776048754758) (lf 7315693637) (lf 7315693637)) (node (lf 2056431) (lf 846774590507466800) (lf 2056431) (lf 2056431))) (node (node (lf 1564827) (lf 8855274920576303972398) (lf 1564827) (lf 1564827)) (node (lf 1513271053890756686) (lf 1004411578487455764) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16040943787) (lf 747672308155727880) (lf 16040943787) (lf 16040943787)) (node (lf 3211559) (lf 8707854092572713254962) (lf 3211559) (lf 3211559)))) (node (node (node (lf 756683911430455428) (lf 3408225) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11142328842871013457934) (lf 131955757547606) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 47834326425623) (lf 122608700391472) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389566579) (lf 7674728317161321299980) (lf 8389566579) (lf 8389566579))) (node (node (lf 114908697059469) (lf 9297942718657935556624) (lf 114908697059469) (lf 114908697059469)) (node (lf 16644513974) (lf 9298276022413756923988) (lf 16644513974) (lf 16644513974)) (node (lf 123709890928797) (lf 129755191378028) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846119099) (lf 936839987327270950) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 131951865233436) (lf 14698127515) (lf 14698127515)) (node (lf 118211393151111) (lf 122604942131212) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274535) (lf 1062960569982378058) (lf 7047274535) (lf 7047274535)) (node (lf 8657969249) (lf 882808885621522480) (lf 8657969249) (lf 8657969249))) (node (node (lf 30239724216359) (lf 8265096203806836424750) (lf 30239724216359) (lf 30239724216359)) (node (lf 63228026200147) (lf 1098959680724262932) (lf 63228026200147) (lf 63228026200147)) (node (lf 16980484331) (lf 846751500763267080) (lf 16980484331) (lf 16980484331)) (node (lf 3326257) (lf 1044942878038360132) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 9002893916859104002108) (lf 1204359)) (node (lf 26940786663433) (lf 119858981978166) (lf 26940786663433) (lf 26940786663433)) (node (lf 1089990970819895442) (lf 990883183862710310) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16040911023) (lf 7231970428395444469768) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 3342701) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795094032) (lf 119860995244116) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1794139) (lf 134155384815664) (lf 1794139) (lf 1794139)) (node (lf 2023543) (lf 891794094777827348) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 7822347307946563190800) (lf 12013707411) (lf 12013707411)) (node (lf 1548349) (lf 765686709819359240) (lf 1548349) (lf 1548349)) (node (lf 8657838173) (lf 1062954528037240892) (lf 8657838173) (lf 8657838173)) (node (lf 141304224719085) (lf 7748515307749944885286) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914386186381) (lf 8264925063722461151272) (lf 103914386186381) (lf 103914386186381)) (node (lf 128657491845258) (lf 1044912086343999500) (lf 128657491845258) (lf 128657491845258)) (node (lf 13282196222757368004648) (lf 1062970465587028060) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3211529) (lf 1062958370958917680) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3260747) (lf 7674737355146901635140) (lf 13221601413)) (node (lf 58827831894059) (lf 136351925076026) (lf 58827831894059) (lf 58827831894059)) (node (lf 7852433477) (lf 860290894329774122) (lf 7852433477) (lf 7852433477)) (node (lf 141303419347177) (lf 9003056017858387312648) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1140973575) (lf 3219847) (lf 1140973575) (lf 1140973575)) (node (lf 133053390676114) (lf 138553498501216) (lf 133053390676114) (lf 133053390676114)) (node (lf 8191345281055680184474) (lf 1044940128856637490) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8121131113) (lf 1062950677062189076) (lf 8121131113) (lf 8121131113))) (node (node (lf 116558702747794) (lf 95667980976156) (lf 116558702747794) (lf 116558702747794)) (node (lf 1564859) (lf 1004411577682149384) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 1044942878508122180) (lf 1892581) (lf 1892581)) (node (lf 1056863) (lf 9002812842170206535722) (lf 1056863) (lf 1056863))) (node (node (lf 221207) (lf 138549740404776) (lf 221207) (lf 221207)) (node (lf 131405666967695) (lf 801722103908155412) (lf 131405666967695) (lf 131405666967695)) (node (lf 1925227) (lf 6936606350433440595976) (lf 1925227) (lf 1925227)) (node (lf 3391773) (lf 1098999263142838320) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3178841) (lf 13355901063) (lf 13355901063)) (node (lf 1941675) (lf 117661569302606) (lf 1941675) (lf 1941675)) (node (lf 134704470204565) (lf 1098983323848310826) (lf 134704470204565) (lf 134704470204565)) (node (lf 7718199347) (lf 990868890009862156) (lf 7718199347) (lf 7718199347))) (node (node (lf 7600842263877932630150) (lf 92368640737296) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101717107957911) (lf 9150666037728258162766) (lf 101717107957911) (lf 101717107957911)) (node (lf 12839366271999406669852) (lf 122609103994954) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389615731) (lf 8707809040083765051412) (lf 8389615731) (lf 8389615731))) (node (node (lf 1543675913) (lf 116558702215196) (lf 1543675913) (lf 1543675913)) (node (lf 14228693124) (lf 1098953083654496264) (lf 14228693124) (lf 14228693124)) (node (lf 15638241477) (lf 1044957722384859206) (lf 15638241477) (lf 15638241477)) (node (lf 2023647) (lf 1062947375842476080) (lf 2023647) (lf 2023647))) (node (node (lf 1826967) (lf 117659421818926) (lf 1826967) (lf 1826967)) (node (lf 132506252353743) (lf 1004417076045676564) (lf 132506252353743) (lf 132506252353743)) (node (lf 9224444023324234301610) (lf 7453232278088559411208) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162411) (lf 891816092660973628) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1138699) (lf 3162467) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 131956025983066) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116164759) (lf 114362027737136) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389566565) (lf 9003074034455920082956) (lf 8389566565) (lf 8389566565))) (node (node (lf 114909770817677) (lf 102264245534736) (lf 114909770817677) (lf 114909770817677)) (node (lf 1531963) (lf 9150666042126304673878) (lf 1531963) (lf 1531963)) (node (lf 1008927827197329564) (lf 134152767570015) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 68727732019293) (lf 1098969576328527910) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14698111115) (lf 8265096193911231774748) (lf 14698111115) (lf 14698111115)) (node (lf 117661570228358) (lf 860290892316508172) (lf 117661570228358) (lf 117661570228358)) (node (lf 16577798375) (lf 990906273606893648) (lf 16577798375) (lf 16577798375)) (node (lf 17249050865) (lf 945859281344233520) (lf 17249050865) (lf 17249050865))) (node (node (lf 10847144912192706764806) (lf 8265105211006091182126) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12470404365078758055954) (lf 105014500917286) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16980484325) (lf 936823494652854280) (lf 16980484325) (lf 16980484325)) (node (lf 3424565) (lf 945870283305795664) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 872488965) (lf 3260741) (lf 8117477222917199183932) (lf 872488965)) (node (lf 12416524455) (lf 138550679928886) (lf 12416524455) (lf 12416524455)) (node (lf 5704933445) (lf 1062954526560845862) (lf 5704933445) (lf 5704933445)) (node (lf 62129856946281) (lf 8707709954294892953608) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1206980094371930122) (lf 3441009) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 7717969971) (lf 138552693194836) (lf 7717969971) (lf 7717969971)) (node (lf 67626072694859) (lf 1004406082942500914) (lf 67626072694859) (lf 67626072694859)) (node (lf 7986667575) (lf 990873288056373268) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 8855391997673941401616) (lf 12013756563) (lf 12013756563)) (node (lf 4094124061) (lf 122604673695752) (lf 4094124061) (lf 4094124061)) (node (lf 1153045214564942032) (lf 891820491177246788) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224522429) (lf 8560280133385698639910) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506840682645) (lf 102265856147496) (lf 121506840682645) (lf 121506840682645)) (node (lf 61028331806795) (lf 1062972117002059788) (lf 61028331806795) (lf 61028331806795)) (node (lf 132506789404841) (lf 1062977068226936936) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178765) (lf 1098989367538040880) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3490127) (lf 8117513256112264724548) (lf 1105927)) (node (lf 1342130966965346314) (lf 9298167921729048674362) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 51132995510293) (lf 1004410480452206634) (lf 51132995510293) (lf 51132995510293)) (node (lf 9445818464107210014928) (lf 7231790286609372577804) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5301723147) (lf 3506557) (lf 5301723147) (lf 5301723147)) (node (lf 7852154901) (lf 7896161339924160348238) (lf 7852154901) (lf 7852154901)) (node (lf 1810525) (lf 1062972119552196658) (lf 1810525) (lf 1810525)) (node (lf 136905775456441) (lf 7674692292762348781588) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237015) (lf 9297942725255005323292) (lf 1237015) (lf 1237015)) (node (lf 21475328048) (lf 945830694914506760) (lf 21475328048) (lf 21475328048)) (node (lf 1990887) (lf 1062957271447494724) (lf 1990887) (lf 1990887)) (node (lf 909407) (lf 7453331375972059414570) (lf 909407) (lf 909407))) (node (node (lf 1288081172219478030) (lf 9150539916047970631720) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 8781650092566125297806) (lf 122607895740436) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315742763) (lf 666607514862911496) (lf 7315742763) (lf 7315742763)) (node (lf 3522845) (lf 846777896961278002) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1140924423) (lf 3391835) (lf 1140924423) (lf 1140924423)) (node (lf 1548429) (lf 117661971955796) (lf 1548429) (lf 1548429)) (node (lf 1098995421161226388) (lf 122607492284464) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662515) (lf 7231925394598193938444) (lf 16443662515) (lf 16443662515))) (node (node (lf 26939175854089) (lf 9297915697060171284496) (lf 26939175854089) (lf 26939175854089)) (node (lf 135801968418983) (lf 9150548947436481200212) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839492374438441811996) (lf 115461540216914) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980599027) (lf 9003074038853966594068) (lf 16980599027) (lf 16980599027))) (node (node (lf 153933104447496) (lf 131951865233436) (lf 153933104447496) (lf 153933104447496)) (node (lf 1630279) (lf 1004384090159480844) (lf 1630279) (lf 1630279)) (node (lf 1941733) (lf 1099000917913403462) (lf 1941733) (lf 1941733)) (node (lf 1827007) (lf 108863999754288) (lf 1827007) (lf 1827007))) (node (node (lf 10805813393) (lf 138550143057966) (lf 10805813393) (lf 10805813393)) (node (lf 131956429430990) (lf 1004423673115541524) (lf 131956429430990) (lf 131956429430990)) (node (lf 13429788193594314408036) (lf 8707610875103090622472) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326251) (lf 990895284463304764) (lf 3326251) (lf 3326251)))) (node (node (node (lf 5033271307) (lf 3309923) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664227982) (lf 138553498501216) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553853078) (lf 115455096930352) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905641320661) (lf 7748380189865518874644) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 936828446616682632) (lf 113259361976336) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11585104750433446215706) (lf 9298239996915272777818) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1135030266232471708) (lf 1004410481660166204) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 68727329366077) (lf 846777896155971622) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15944730714125) (lf 8265105201110486532124) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663051) (lf 882782499154460684) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 1062963868517261392) (lf 16040911015) (lf 16040911015)) (node (lf 17248952545) (lf 1098981670956531760) (lf 17248952545) (lf 17248952545))) (node (node (lf 127005338443943) (lf 9298140893534214635566) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410953392339) (lf 122607895887910) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584211047) (lf 1062924286098276360) (lf 7584211047) (lf 7584211047)) (node (lf 3522871) (lf 990907379091210322) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p38584 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eca8e1c7b50315470608c813aa37f00a41a851bd8a7e1a323fec8b10ff946ee3078640a373090418651b780c637b28dac16d035546ce105820d001e14dc0f54f1b904222b273ece7d1e3546c62ae835ca35f05dc09b42778ec209dc0ee51ad80b216141be51ab81a2033400d51a989da148a72bce9f1ef2060472b505f82ea417a78bc421087610dc7644e7f8dc613ac3964e7d9cfa39fc2218f169cfb10bc2158e7ca34f0cec064813ca34b0c6c8d1c16303154686217903ea33f154c2d847bf902e1efa4e0c6e5061d1236246848313810d6e018835aa33b15ec2d8519b8c1618242a151999c3a36e40c08dc6a32f3b3c2119042a32b3b6c822842d2091464e3a2874d0e5146460b580a903553c763bb85f50e553c6e7428f1d085a3c6a8c7cbf11b1e10b46a3518d9f1e3a942168fb0a317018c48451898baa150a188c337062101ae017804d00d5461e2df807d0a6a08f444087df90121f7a8c2cdd31b7a06046d851838232105a8c0c50d0a1e10428bfc5830afe1d828bec241061d45ee08c8414a2f31b9418850f18eee43c28bbc88b0f3721ac3cd51758af6083244dc62f0fc3226c3f04571817209c2166c5710ca60b3429a81f70f262202189c337062545ce19b86e5062545c627883e88ec71d8c3398708a2df077c057810084ff0cec13f516d8a96165a11cc07d047145ae13d91698c2e184c2a1516780fa08fa8b2c48b22c7122453e51618a960d428afc21f05c6084a8aed15d1bda038c727515d81ca039c6da515b9d2205746f65159807204ca8abc74d0e861b428aacaad1576130c5594e4b843a085c72551539bbe37fc10c8e34a2a31d94384514f9dd6086c7c5514d866e196c32f8314a117170c8459146a297009c8a15149866e196c32f830ea28f020411f51458d1e197422d51438a9e0d4a3ebc54f0b7e01f4013823f0fae0d4a410c86b104145062b2803d03d544fe2b1868ca27b14f429f86f0a0e71614839513b825a062a89cc603051a02e4137489d917622f444e51378192040289ac76906851cce05780a90e66014400d51338a9e0d3a898ce5304be3dba86ac07d21a944be2a686ff0bcd44b688487750ec144ae288850f06f944a635f86c70ec11fc6040823c820b22d43f840ff820a071407f512782ba3a52892c03903d5448e2a1867d0bf1448609184188f2f1e5c40d511f80460d3a88ec05301aa0df288dc01b20ee0ab4171511981120e4a88bc16f02d60e4a88ac50f20f2006c0b481dca227202c888c8c50fc1443e0e381d901f9443645e87b6a21718bc44d883ca2131b8436f8542a20f02241ca51058ba20e443738542a207155436285aca2031b8c275872e894b059425250ff8c060a1c31750fd81120e5a87dc6e7080a12e287cc4eb06661cc287bc503068e1464438c81310e621c287ac6dd02ce0bf2879c3370dda43c63048760a1df142c2778522a1db143419b86ef0ec143ae01d8358a1d307ac01e803908c5439e342872c836b19a409182b4836706cc0e081b4a19b14d486685e6a1cb15cc0238368a1c7023c29e825121c305c400d4797916e1e5a86fc60f0c8943760198132a1b7045c01981a3026543661f584588da71b943b046cf8da61d1436750d78dfa179a86ac01f01c60272869c7851031434629b8378a19f14d4866c88d116a21da865c5bd0bc543262df85e2a18f1bfc2f250c5869e430e2f390bf903a224645788908faf42fc3eb50c18d62054c1714831906242fe45a8818a17b18741f150bb802a004403650b981ea01b285bc5510052110c1a950b58c6e18c43b050b38cce1bbc15b50b18d62054c23e47ab81d622ec45e87aa8f8706fc42f88bd0f8542be35d86c10ec142b601b8358a157060c05150a98c1a191209ec60f04fd04de37184b880eb04f4009813680e701d400780728a4f142c29350a78af6089c852c2db0bd3015410845e58bd214ac2f24649a13a04ca321c6430e8e1922851c5bd0bcd42862ea80930729427e376830ea13b045408981dca127165c3e6d0930f99426e2ae835884fb0cec13e50558a2218641e147338322066c05481dd02264152398c7310e861cca82ac0b3003606440cd90548fab015c00d43bf8a220efa3c9c7930fa942663e9882d90d620b2844d0890fad425e3a0862f1186226e462889a904b22d441847858f0a209284ac6b70b2d424e45a8882a12322d43eb4833904e20ca7a2c003110b16fc11e48538b7e16f47a2478b8f16214a3c4c7891109423e2cb85310cf5209e3c48826a11b15941ac508b870e1e3c3ee5089916a2232843c7650c5d1f3e45b87cea10b39441308e5aa107158441c50818aae0d6241cc45706b509e619d82788f1f1e3c41c507f8f9e22dc3ec507d916a1f323edc8af0fb541ee2b785968f5b228c3d65079829a054400d5077829e052c00d50758dc605bc25c507380b20842838c801118a22e2837c11705691a56033806900351a3e34a853b0d1d41b620e84311fd540263148627201141ae08b90698cbe0ad2833c1c3039606c2832cab509122a9a7e0cfdb1f820af47fe5063838a07340d8506185aa0bba82fc74b0e86091c189505d822e006a82dc28b11c70a544715059a0b2189c3118f7aa0b33df43149030a0af293c52683cd11f9415602a81dc91db0a2c14a88eca0a700dc1ae5051806604ea827c41f08623b52826c4390699) (ReplayFast.packedGroup 6 0x4b1296cc1d305cd4b5e12b91e4a5ab15948e852d3851a18b295cd2b903154b463a686ab0d6245ec25c50f5853643d2967c11705614b360a9847e8fff0b443ff88c2a3ab1d9c8ea52cb84fe07f410382f0a59346ac13f52c78bf602d2962c0d504fd4b0e0b681aea5831a7c168486d90da146295fc06d257b005c09952bb8db61b6451e51db81d6476c0c552b98f7a201a95bc8c10e111ede26887b6a56b090c13e52b38f1221e2958c1fb04f609e43aa92b0a4c349841c452b183a60b92957c3ff2161479606a91e4a55b0d3c955c09d25531e9c41152a78f1a1f72952c59725471e2440d52a18c1e09f412e90dea53f1d4c397524d83c2493294ec6ed04920c4a933c33724cd4a6e016916b00354a660e68102a52f00c41ab52958bea1912949c11702714a460628100a51f078c3bc8526a51b14e42a08690a4ff091c93f528b868a4a260c692878f7a204a90ac77924294a163bf8526a5071ddc2fa90dea5031d3c912527f8552006a93ec5590b6149ee1108278a3ff1de48ff416982d205ac34a5279848245ca88ac0ab2229493e0b1924ea4ef05a40b5801aa49f0c8c927527582da45ca939c169025e06ba938c7450e9a1cba937c7a7112d49b63bc8522a4d71aa43b052698c0e0e9a933c6e9062249963318760a4c7181c137525382da494a930c78f0f91497e01380a0a4bb174c128525b8bf249663768312a4af1b8c271872ea4ab0ca43b48344a1ff43fc2b8821b01d5494e1209251a44a1d3c189524f8db60bfa926c77f0a49492e3b49249868a491e385924591562032921c1fb05ca074c09e5207907e21fa0dcc0cb22dd02d605a81b9240d490605087a70f9500de01b8356a4471dc491147a9a27244443d4523f89c6148a91ec069247702b407f5239a0ee0b9291bc0c307511ec61e2851e81d31ec407452358dde12f2919c64304ca03fa918c5f30a8548be05680a7003548b601980b2a4571ba40b882af062948a6301828b2445489e0649225848209f2911d205114e18b2460c7bf118148860b386dd05fd487e064916ea43b0134107521b841e0b9a8ead1d50a3148662bd820ea42f15741aa521583c213c4292521383c2149a908c16f0975483e30083a6a41b16141bd520b82f21bbc25d52098eaa11fa903c2ff046a09f2902c7710689480e3d78812a403032413e51ff89e247b28fec02f03d547ee06491e6a3f31dcc1a2887190e214628fbc8a10c5d229e40a88a6a3eb1e0c40c51f383c6148a8f8c02f232d47be0f18526a3db078429151eb805e01c28f4c0c90482479e307827ca3cb186413e51e38c0e09c28f0c5790b61463678b918ca3bf37c421b8e00a3bb155c1aa51db8f5a1eea8ecc5592339475e3c5881e89471b6425151d58e1622ac43751d390421f228dcc7df0f9546a601c91978ab207aa8becf6b1e4e3d743eb8e4ea2d7012402581dca2bf1e343e45123837e21fa3d8c7b1114d446e30683c0a1e3183431f50e7817603aa86bc0cd04f142ae307827aa11f048c33482b6a11737fc2a78df0a09b1c242a6870a8e6700cc3994277867609da466d15f041d232e19c911a9193156c89148c78a92423a462c33b22d522f678b91969177009485548b78a9a435a45ac337237122c628591a8915f008c8b048a38dc243c2439c081211521ae19d917c8fe3170c3f844a58a0a1292430c77521cd14662818518902f00a482643a78a120e9a3e2c8170f89205640b88148fff205c3ff47e9902e1fa23d8c8170f6106fe43981be8f7b21cc3de483f90e620fa404c87310c11ebe43987ae801b202400647ef90121fba3d3c8090f4d1e76404879c8f1b21ac3c6486990d621a2424c86b10911e9643587a49143228c45047e591461f923fbc8b10fed22ae45e88ba90bf22f442f4803917a200a3fac8bd0fe921f6462887c8f2323143c8483d918a20f2400c8c510011fe646287f89133226445548679132219a42ec89910b921964578864908b22bc4224835915e20d23f6c8af0fd91e8e45787a290b322dc42c4843916e210a3f5c8b70fd521de45a88768f0722d43c1484d916a21323a0c8c90e81230e46687409103231c3a0487f91961d0243ec8c30e8114d643e853490f721ec29a487990f214d243bc8770a691f2e44085348f9321fc29a41bf8f9206fa3e3c7c7037d1f163e581be8f831f140df47918f8206fa006c79100191e363c6800c8f0f1e1c00647838f0600323dbc5030a3221bc45e87b702c6062c45d86db0e1221b44628801057e0bf28e8c03b08a60d72251c50509450eae28483aa875314241d4504f8872413a8d7c50d235d270619b89c0826f143409b406b844201aa8bcc33722f1451e2e19146a39f19a489050ef83c243ba868c04f21a143ee28690fa827b0cec09e509f866e427a83ac4eb20e909ee19d827a85030cec14043c38a220f0a25ac50d09690ef628883bc877714441dd43c18a220f02170c33905c10b9619c82e485cf0ce41734315866e0c52187c337061d0c3619b830c8903143c240447f8a1e11fa23ec50f08f90b8e19c82e288f3143c23c447b8a1e11ea291c50b0a4512f628684bc8973143425c44b78a1a12da25dc50d0975148628585208a3f142c28f45258a1614928e6c563224942c628790b0a1830ce486051cb806e4202841c03b210547262aa868ca38f183c32351c58206014410747b39162)) (q (ReplayFast.packedGroup 6 0x4b4e11092d2a74714f42fc4135834e04d23f0c28d22361f842b853a18b92441a9cfc4a708214e760708064a7371504346539981c21e0c3cf8098a72f19749cac119089e10529c9c00f002e04e299ec33926794dce19b83390676082c106801726e54e4619b833906760acc158853f002e084a9c7c3370672350c4a18ca0a71b021c128538b80fa02729c4d38318c10a8e2df8337067202041a7881910ee1e0c15282a314114e1e19b833b270b17540498250a70718942ca53818aca4dc2959d2b30b2d4dfe2df8876a6fb459497ad2f515454dee2e18386a6f3087c892537791ca0a2c48853758a7a0e529b9c53f05714dc601e8358a6df0cdc19c8942a6db0da41fc882b8f1620aa57dc48915f54da69ab8596a6c3142406181bea17b0e6c06c90bca6630ce419d8c258b0a01641094c1f99d21adc67a4c1b8b9243f260ac06d181b00540594c018ada0d8a5fec4a721f92fe6027837a97ef02042e1838897e701fc0504ba78ac211448294b61866e0ce4091866905712c462e485f89073155c99d423fa66220e411f8b61003e2c441158bfc847f2fdc41c800326620cdc19c826304aa097c60f8bf3180216fc6068ba7259e2fe417c8bfd047e08b48488c1b111a4d7a41cc839174e309441c936104be0ccc5b08bf7182a307c5d393310eba07643a581c717fa08ac1168b1101f6306c32080e10c4a04a446953619072305460f9331066e0cd40be825304be2fcc5fb8b610b7e30143d3889717fa08b460d935f8a8e4d0e31285e2984b3004606c3370672303260acba7066e0ce41308c01181b0b0415d8c2517f2250e32f82b290730cdc19c92cf17f220e461293431072309419c8337259e2fe44a18839184a153460a8339066e4b3c5fc83350de6303412f8bf317ee2d842df807d0bce223444a90910f4a08f4144809c982b20e46128339066e4b3c5fc8c152687307c1308942982b0ce419b92cf17f220e46068bf302fa30942df934304be069c5b08c1500fa22dc93780a0a687250c6124c0d984a094c4a1c2bd180120e619c8337259e2fe419d8839181a250c03a817d26c24d0c5f9825516c2028403b807f26bd4d0e600817d183e1d4c19b874b05f230145b081a5182a1cbc3818a38980b01f40504943981a307c41c841b08ae30142a791431032207484888911286097c1298b6117e601f42df9342981b098c5b0825717e601f45fb8261180220e4998874b0eb2028404e818701c2305458884550e4208ac11786d10d1d20e619c8337259e2fe40e381cf107230046068c1f04ae098c5f98b6105f24da460a81b1030e251a9b4c3370e420c9c51c4c0d90721e9c44b879f2122250e6008339066e4b3c5fc894316c209545fb8bf305f216fc11d9365182a1c0c606536588aa069403a4c0d851617924a1cc0106720cdc9678bf9128630549b28bf3181a11549b4936c981b0cdc19d85b70b7a09440498c0ca6db00e42b1833706761a4c2a0825126d7006409c53698de6179c841854f18094d9e3798692a6cb0be49b1c5bf22cd250e04b85d90ea60cdc3a581c7039e0ce425f81870e0606c439789430536254241cc7a7112e00e42b1833704c2094c60f8bf30b7e4d8c19a86f31072179a9b1c261183e1e9c411833326c61a3c20d8457228630129b1c7a10f121acc9b18bfc9073153c41c8c04a6c72fdc1308c1f266208541168c1b0a8e18942cd5361866e0cec0be81a316c2028403b807d00fe2fcc9afcc0d0baa09429aec33905dd4d6e2aa8690a6b3069482853578d660bba9aac56d26a701141b453518ada45b29a7c57906f54d3632b811107f14d2e0169349889e4d1e08c8138a68b1d2c3ac86cca6870cdc2f380a126831bcc99fc17d06694cf699982eca67700c41ac53398ac20d6a99bc65d23054cd619c82eaa6671d2c3ac86c8a6630ce41758bfca65f00bc996c56303d54cae19b833905660ac429d9329802607aa969c33906760134105511b8c064b4a34fc3db22350c7636d887c82930c740a4869f05360b4489a93278ff2202a992c77b0b521902932c66724c94ad600d91ab25694c8e2b090aca64309f413f931f848a07fc2a1531d87b21d1c293528583c60f74942531b8b9617e298cc7450eaa19023eac1dd02421f5298bc1790dde12e298ac7750d0a1b32989c77d0d994c4606280c700354c3e277930d8efa47b2901d203068d4c2e0b186db05f94c261979172a60f1abc17353058ece130c28c53038d3e052416948058ffa2012440c80311014c062618aaea5ff41e423f47bb91421eea575c4cb09922baa97ec1430d3a0b4a56dc48b09222b6a97dd16514d94be636d860110f94bde0a98480a5eb124c8324121824204740ee52f3880e13ea978c03100e14bbe1ff8478a5db123c53352eb8286051450a52e983c213bc29052e7864e44d2972c33702da0772292c4e50a494b8e0b68312924b242454083cb14b9246e48d8b01124e0f2456b491b92360f341e58ad4923724941e3891aa5c3186406a83c09e373c6c33d52c182924b0296fc19d21394a96952834ea4eb0cc493a50ff82da45e22dac65f0d2116ce2d985370b691eb630180b90f6a1eec88887ad114243fa93cc16d24f1081e068820704fd037e1ff847c81bb058c06f818901ba03843dcc7c10f66057a06fc7b90f6a1ecc3c880df02bd4b762ad868ca5b7010c0fb52c58c32) (q (ReplayFast.packedGroup 6 0x142c55153ef8a1e143455084c315514fb617282b2a7d7216440d53e986661cba9f3d1f7068d220636e888121e947de8fb8810a7c7491438453c58d66142c287849325f544865cc854b22424f149f093e316ea4f9c1a8881920fa156c8e693790456095c5b78b6516162da42b7804304d607d29f3c023161608ac8e653e5911620841a553e38836107c9e98b8ea7c308548e653c5a2422e645d284370d6e4f129efc50f0a1a192c3268b8f27bb046420c4889913222229e2d3dd278a222c41088af16164f441158b74a7bb08549edc55f224944865af9121174a0b049ed512196be2e6421c91210d6600a42a5835110361e249e2821527a22c2c10e8b6ea2430d2489093db84c22dea890cb5f27b62d7c287850d05762dc432f913f0e42448422d53db8ab61a4432f82bb16e14f4e287850d27a54f6608b9158a7af19748c053d5835613da9e9c11908254f462af91fca79f069c27c4b678b2a2d9c03253cd8a1a14449e5c5c907214f26285850d0e4e13d29e3c04f06ed4f162a5850f0a224d445c291ad20f62d929e1c97d098625d29e0c6ef02f20c4a9dfc52906a149263b486d924914ef62de938d8a9e4e32906c05924194eee225835aa7731dec36846d38eee1b4a9dbd2a30b294e0e10e9382a76b011c0fa47ff8af6460a302c1f503ee181434e87fea2c701fc8b1480390060bf29d9c2f7056d4ec62bc8378a75f0fe40048368a74f0fac25f93a6a7571adc24a53a7896a4e9624c8a96a73b17241ca53958baa0e5a9c8c6230bc542f62de8387266242f42f1538781c24cc603f809ca65701ec3c152f789ea13fc0b784bc870f01fc2de8386a4ab15b40228366999b15b4666518385aa08428afc56f25b51e1e3e787869b4b0b5415a4d8d8b7a457a5f6c6b125ed2f9e29c8537075a0de45e0c01507292ec6123817506191fb60fa82970fda1f425d6c4a723052e8692a879110152e6e088865707f52e2e3908b6b8ab61a4a5b3c28d03e922ce40a88b296c31db41a34b5b875a0224253839296ab14e42a0868a969f1e4c4114b07a7222d8403b833706720cec9b9936f169e0ac4159932b0032192c2a08251160e4e1c5f68d8d18ae10b42df8cf5045608b45aa8b6b1b492c1e19b833905620acc2a0833b003209449958b4f0bb24dbc9b980770ea61d743a58b0716b62eec5d6825f045a1cac5e08bb117c2190437f826b0c4a281a583c33706720ac4159854106760064128864b26562d3c9c88b0716fa097c1608cfa960f110c583825f17152c1e03b8b7316ce08ac11685bf160e2dac5ca4b8b888601dc1608cc3186e08ac11685bf1656344c5b5c8af0ade474a5a7d36f17424dcc9ca8b6b17ce2e6c2218cef00ee0cdc19c82b32656150410a822b045a4cc45a78d9f191a4e746294b6b96c201dc12b826317162d9c2158b7326560854115822d160e2e545b5939d808622bc2b7826b103241f40fa5391a72215442a6939596fa098c69e5391866e0ce49c3854f12862e865d082631b5130560158c14a71f004c00c80b2a71b0d4c9c4d0bf0bc54e1e14c938ea6e70cdc19c92cea6630cdc19d938ca5a716fc45b516389320e22666c0451999337e05084cb2145334e03291770b2933361ce8366983f307c011801f16f9307e5978027160d24662b6859491a322543d2938a9067191c080862901ca24623ccc833070d08fe3ee87a5180908ee32e841480ef08fc19c833b047601da3cbc07d00fe30ec9c38d24854b008c1a8879700c90a8e19c833b0477088c8ba4077a70208fc99892d3274a08ec4688215043e331c5928ccd272215b40228c9905461e141b4846500ee16dc2a088770c9e195c67a8cdf272a05745dd4077a662333459280450f0a0da42328cc700460ce419d879919ea0a9403b80150f06084c088853f19be4e540858bba854b33343c283670736424419b833b04a24dcc1ca8c3310ee334c0409147054a1e0a3ccd331199a2c94022878506d2331c011866d0c9e4e245dd887726e61d2c3ac86cb08ca2c949988ccd008a331c01181c706720cec03b80150032084c29f87830222337c20a84490a46307c8b142a380461e54441879904c60a8a9c4c64f0216110c1a888190f0a21dc3c1807726e70cdc19d8251199a30cc1b385c307360e5466951b98b8646e48a34d53866e0ce447d829b11e52d2600f939c91a30ce419d91b28f3333346308b73008a4e72151ccef199a15b49c4423ba74a34dc9d38c4f2662354c9698b49008a008c0ec81c70476367c2af826104c6344c5ca8c8901f601f407082a300ca1e543cc879d0f061e8c411810701320d440be818108362f8401c813a85472e549698b4901c2344c19b81c7039e08549b98ce9196e4de417c8be103560604468423ba74a34dc9d38c4f2662354c9698b49008a008c19c833b275608ec10a820b041a4dcc00a853d0ace32dc1518d69072a0e6c1b38785275b20641a753aba74a34dc9698b492753008c3ce8823069d08ee9698b4900460d3c9988d5325a62d24022802300ca4ea45ca8c8904be344c9d38c4f0b7e206440e909111224eac146823b05f24e4465b53aba74e432462753a9a5a62d240708c88a74f4cc46a992d31692011401193871ad2095c6cf85bd069e208c40e879d112209542f18b9519120a449ce53a5a74a0ce419d821f23654e9667483390676152c8d9821f198d) (ReplayFast.packedGroup 6 0x34a421287510e92142c28685d9152e2a6426184c5153e4fa44b348378e4606c23efd3d7012e07240e8850d17be2f4c0d68bdb09321f7c20e89748fbf2f4c5ef93d717b612643a893a70a1614341adc4cf155502fe05b841b017e2f7c5e9807f06b62fac3ef844b1796152c013835310461e9c050818704c22f123efcbdf012e07240e881ad17b612643a881d10a1a098412b8bc50626061c18c89488f871e242c9435b80fe106c05b85470b7a0d6c5ed844b1796009c1a988191046207441287a711221f0a1adc5bd016e458c412888d0b7a151c9a18bb4817f106c05b8457089e02fc5f287df06b616fc41b8cdf05ee459c3eb87dd1a6234a469a878f22c520de2df854700fa113c22b841b173220dc6b18d29195a195c01383531032208c4268cec906f2d34698849922c620dc3c58b9b19492d3601383531032208c40e88250f4e22445a64b999ace34d401393bd0c4a321a3efc0b70836115c22780bf17ca01f43ef8d831ace34d42e1854b004e0d4c40c8823212221346288cdf196a044432b83f9001a21dc233803f1077159c8958d508fbf02dc20d8457089e02fc5f2807d03a21d443ef8d631a52152c01383531032208c426883b0a6633b45cc8cac99db113c6b1841b0a1e144408883f9001a119c01f83771a9520ee426909100fa314466f8cad0222195c1fc800d10ee119c01f85672256352a3efc5c319da34c424c9163107620dc3ef878b173632946288cde99db170c2a5802706a62064848882522c6314466f8cb104c2343417c914699bf197c65cc117056d314617b916697cb1d440e88c3f188a3124626854b004e12641a9881910462074412884d0f4e22445cd8b4d186231545ccc65f022e0adc1308312817f113c22b841b0a16143c286825706b62e646988d29017e34d25ccc0b70a8e452c40e88911732359c2de9343190d2e668a5881d1122208c3d38819104a009c05b8547169a02dc3ad87510e92094c3978d070c8231d4381862515752d3603f85bd0f870e2403f8cde86b7142c287850d1ae236646c580bf89322a842448aaa816f506c2b187c3016e2f940ae8ced17e62d3205bc0b7284234ec05f8b99004e0d6c20d941b089e11546c38d95069a2064411881f109a1e9c43380a109ae002c24483f68f8702dca108d3b017e2e64013835b0836506c0be812917ca113c8ac8d87022e32e41a691d7173502de1ad941b0f86365422a8be5025202da5f9c22b23f902de1ad94211a7602fc5cc8027083602dc1a688230f4e2fca3e1d4211a7602fc5cc802706b6106c05b834d10461e9c03f941b0932361c2278be50306028205bcd6d280a02fc5cc8d6d27fa314403e94211a76009c1ad841b283614046be8d9508aa2f940ac810d279a368c8a1881910461e0c3d3807d004e1f5c050809d02ce1b7425280b70f8535f605f8b9927fa314403e94211a76009c1ad841b069a208c3d38d7d17ca4fc46d1854f0b7e028426590c4a7e302fc5cc93fd18a201f4a108d3b004e143428885c9073202840088019217305f40994d7d817e2e64a108d3b004e060c6024d57980a4aa48a1439f8a1a144488c40bf86b60e7c6ca8d571afa4fc4288850d223235b427994211a76506c22a8be50052111c6c3841b0a1e140485c8aa115522a2440c84a1017d35f61ad839f1b2a506c22a8be502ba2d3422394109aaf0d6ca0d850b1aae1a148b292f49aaf0e7c9ff8d949a2b1c8427d439f86b6106ca0d850d0a2242e440c884d073e35f468a844f0066361c2338d5727ee04ca68ac4bf28420d6c287850d17ca116c8e78cb904be0aec68a4d7d873e122485c881f10ce12fc1ad841b039207440be84d709be4fcc1ad941b0a1a113c0d18d871a2a12643818d6d1836368a1cfd0b910322134412835b0836506c2868d7d089e00cc6c3839f0266068ca118c1b1ada12641fb83f5001614cc1c4439fa8360d6c2278d870836041c08b839ea847368c25f87510e92143c68a872f0e062aa285cd4211a760d6c20d834b0a9e098c6d14d7d8a1a12fca10835b08b6143ca0d865d0832005c5f2815d169a00ac85c850f0a1635f428a8a6ca8430d6ca0d845717ca05745a693d58ac24cea56dcadb0a16143c56f848915d12b6e285850f09262b6a3e2cba70a1607240e8850d21064f521add41b0f8a34ec1ad908317c90d6ea0d87c51a7615840ae835b16994c1639284f48f8b506c9eb8d87083e50821b3c0470ae60d9a1cfccb90cae0fe205fc6d90ece1224426810d02b20fe405f86510f8a21d4461839f26095086285850f283f297c2448a62a5eb142c28792f4a83b143c28684450826460400b853f2255506e9e294198e92142c28787570d924192a0bc04f2255505622593d6a827143c28893c6a823143c2888d8708ce4f1c6ab540f8e42142c286845509e950362ae91d0a817025ca04c50b0392074428684f7279206aaa03c44d27a550166c394038a1e1434288839307220064a00c54108312bb6379868c93ff0a2c4ff49f595da0a2c4fa53ff8a16143427d53fd8a1a144404985d507314fee39284f888df197c15b446d88de11b41d283a322450306286851107260e44008853906b902fe05f80c10f05491644c867a8e0f491438353f98a1e14348e753f78032005c08b912b197214f45cd8399093235b29fac2e705dd4fce12f81aea4c7030c93153f18a1e)))) (q (q (ReplayFast.packedGroup 6 0x20943d3889119020e1c1c49331014244bc25080bb23b520ce44880a10bce05f437984f88f8b15bc021821b03e91ad6285850d0a2213dc1f2817d01b2028a302c91f12460fb449045df9ab646b461145c1834e142c286845527f511ae22493d2828f4aa41a7409b817e2f4c0a3809b17ae0e745eb8097016e1d6c0ed8749039214444198bb4875321dc32b864f17b6111c5f8409b87522f2c01380b70a960d3c40e889110461e9c03f80970a161434288846b09ee13d4a04817d0de62fac04d85bd1292177a235c3a9016e01fc23586b30d6e2fc42238bdb08ce4bd2235cbcb004e02dc2a5834f10361e2441187a70fbe142c28885930c3a0f9406c809c87530ea4234c50b0a1a114498287c4875302dc3a4850b0a1e1d5c5f886c90d6e41920a3c14727022f2a1c0c7df08a22fc432686b72565051e05f8bd3028e02dc3ef854b004e0e041a7882128162fac2de87c90c9646045ed83ef07510e0605b8bcf17a6009c2a580bf0a22143c8d68bab0fbe106c1a9881b0f1211a4379838117d61c84235909517e10e0640e88910a9616f41c085de88d302fc04b850b039207442868469035613ea235c219176911a620d83a904c22faa1d4cbd3016e009c9de83818c4a2ed20a3cbcf00fe12fc04b80b70a1607240e8850d0a2211ac0be81ab062e11a45e5854b004e051c20d84f306a62aac5458ab11032208c41287a70712026c2de85c1079247520a3cbcf0392074404b846b035611a45e580b7028e2c3c02783a922562fc429b853f0e4a1a4a0a3c0270a9614442878bcf235a2eac03f87df0a02086c0218381069e2fc440c881b27ae41f441287830f122f6c0fb8389028e04442cb85950b821dac302446980fe02dc3ef850b0a1a50745ed846909ea4f243928beb17e2151c2de864d24c111a605b87490a16143c3ab850d08d111ae05b87490a16143c3ab850d08d62f2c27b846988a22fc436486b708d111ae05b807f0a1614342a58027069e206441283890b7a2fac1d48d1517e10ea605b87490eae143433686b70d9229e21c0c5490086086c00f807f069e2064411881b20fa20943ce878903ee07d41c4838500ca165c2ca869d0186180c2e080e30d6a481c1d440bf812e07240e880bf07022f7c0d6846a8fbf143c288856f0ada2eac8d68bce88d72fc405b87490a161d5c36486b708d60fce4b084c514f90e0605f941907e602fc1c087df280e02dc35b850b0a1a363c24c8aab0a1e14342438aa095b31adc67c47df816e35cc3ef86b70a2d1f7e3a487570d91145e285850f20c9127628785110ade15b460791ad1a95126e299852f275d0e9628785110ade15b460491ad1a450e061f980bf016e1d243ab86c90fbe34a46a386b7074a126c604846b0ade1adc2a483808937351c35b85490a1e14448d68d230ada11ac1c0c4991a622bbc1c0864b0a7621e43c48597042a47f2235c50b0a1e1434234cafb15e10e8e285850f0a02143428883a2874b02dc6a386b7086601fc3ab87490d92142c28785010a1a1444599801f15b230248d68d230747297453e8a7914e20e941d18517093a126c235846922452b666a386b70a92143c286856f0436010c2cb888320fa1e0c8af8adb08b2473c14e8ca48fbf1d5c05f87490d920fcc05b8ad90d6e009c2a5843106a6206c3c48ae30fbd2b6605b8ad90ade15b441b4ad9816e009c2a5843106a620646b9881b0f121e143ab87490d921f7c67c8ad915de14fc29d8be519da4de46134d6d805a089469dc04d00e133b624590e497cb143c28883751abd2b66285850f0a1a11646c7849915c2121c56c4ae3804e152c285850d0a6215bc2b6883717ca10f422c835315c62ba440f84c324892f96013850f0a224f4c20d8353103e226433d86fd0e022f948d68d0304c2356a5f2cc2304c2300a41bc50f0a22309c8d68d5e8fbf009c2a5850d0fbe35cc21883531032209441b8877155e0e06285850f0a220e0456a8489159d2bbe287850d27b920de287850d0a66192c8b193dd1b1d1f7e013854b0ea21d24285850d087a0d4c40f88990fbe11645718ae90986131433d8aef12f6192c327864d0e5a0cc465c8cb08fbf143c2868119083214ec01c81eb042a45b21f9c0bf016e143c2868d671b3a01fc2a483610fbe106c41b83f31a6a0d4c40d878917ca360c08c84190d6e45b429d821521d12f966b380bf00fe1f7c05b8d9d106e0fcc86c494981b218741f243f3816e36742a487490eae501c6c186c90d6e0d84285850f0a1a14444a484671aa246b4a098c19168e010c10d859711061e0c1f98afa9293143c553483788360d840008005004e007c69a8b47280e504c6c18d510c9a119c9b647dfa7a6360c6ce80b70e921d5c36484210d6e2a721b0c50f0a2215bc2b68c19235a354205fc0b7017e1f7c8418949106e0d8469a483b807e143c288837686c3009c05b854b27ae360c03f850f0a1a14445cc8a95152e2a1c1a983f107e60e0440c878310ee00fc1b0883a97334f5c20f8d82969b03ec1f2483792921d445cc854b17ca10c441b435b8a161434264835a906f4f5c04b8b4d106e362a5f2c425274d2e669eb80970ea2142c0e481d10a1a34c424c93a7155613342678ab112d625d619981b092934f5c04b8d631ace34a421289491ae220de28581c903a2143454b8a990986131454f883712cd25269eb8d631ace) (q (ReplayFast.packedGroup 6 0x22643c483f10dee316c8e68215254a4d442b78c43235a2fd237bc6fd0cf50fc661f80270a8e14c432592a515de085462491cd0c9a246a1b0c8950a2e02dc2a393fd06c214c43258aef15a6246c8e682150dee34c41f888830b2d1bde2988547004e4a921b0c8950a2e02dc2a387490eae1bdc36486fb0fd22b8c1b047e98b7e21ec43b8d9d103210dc8a546fb8b7e151c1d28d351a8e1bf486646f78b7e151c8e6821515da16fc03e85470a02009c5eb85690ad615bc1b0834f218a2064411881d0df61bdc84887a71122230c11e938b26861fa42b84bd78b7e151c43c8b4d8f1245b2576c3a5256521ee01385bf10f621dc86687a310323014269914a95a716fc2a38ad315b20d846c1842b0c9a474c8a54ad38b7e151c69883a515a634d244ac51711292b4e37e864d21991a662df807d004e151c28585010a1a1444862858b069e1bec37b86991032208c40e90910f4e224411e8c0527164e442f184cb09a202e430f8ad3240e49a244ac0b70d6e225256cc43d25a642fc8a548958d6602dc2a393fd112a313469a8d9d0b7e009c2b190c515b22bb244ac0b70a8e4ff448d8563239a225461f8c3508620d2c9bc822b103630b45fa8b190f122c162b79382912b158c05b86b30a8e16fc56c8aef0d221a3420d86f30bce223444a8821069634c41d283f095b3076c9fe875b04fa1d7c0eb87570a1a144429f864b0a82197c1cc8015119a2b64013858a95b3151c1d28c6f181209ac8c3458b8b7e151c1a78819103a21dc448858b0bc5246e2a38d4718b6009c1a785bf103a22449a18c968a2f4ff404b80b70eb6076c3a481c90eae15945eb86c91236316c28b8ad926f2449413e8641192e309c115862504d62d6407d80e111d5246e0608097016e1adc3ab8bd70e921b243a884530e52159405b875b0c82076c28581c90a22246c99d8b4c9237076c28581c90a22040448d8d7918f61bf43128b0497af115c0604535813602dc5f594031b1614d42a58bd71a8114d605b809b17d6500c6c593fd18aa177c2868511072216dc5eb8d41004e14d49d64be58b82099a5ebc50d0a220e4c00a83910a7a44ac6ad85390ea21d24285850f210647443948d9908ce4fbc5514afb84d61fb256dc0190275177e28785110ade15b42ef4949803204ca29ad09110ee459c32b864d05ee32fc66f8dac893b208c3d3938a87e316fc848887726c6195c32682f7194a337c6a343ef8b7e4d0a05fc1170265026e05f809b08d602dc24e802707de50346948d31074a098467f83f1083611546a385490c9a1adc12b8c3f0b8646e429a8899064219ea1f8c46b281a34c43a48757281e1b246a3842115b50fbe05b875b0e921904013801d08d62f941f78bd71a610fbe96a8547004e000c2878d2918de0e942de8625268622344128877071219341f883ef1a8e115456e46b58aca0d52302c50f0a1a181224ec0bf013611ac05b849d12921ad46b88d8b0072108457d8be59a822f5e229835695f701fc648854906a6208c40d87a70f120274147850f0a221adc8b693510ade177a35ac0bf0136503405b89490a9211ac04b875103b607445eb86b51a5234c463783a50c9a00e4130855f19fe095c04a8313187e170c8dc887b05f21f6c65287f1022e4174158826b03d6080460446b588d602dc2a48be5016e15241308257188a10dc1a98afb1046341c3d386b5013a03946854ced873a0d9a57dc0b70a920d4c41187a715f5311603f807d18892f9663a8c8100fe10ac130835318d2206441190910f4e028412b8c2d063e451a5ebc0bf0136503405b89490a9211ac5eb8d291a620e94326807f0a16143412b85f5187e13ec2e1817d24812f5e05f80b7129215245eb82570bea311403e8bce97af02fc05b89490a9201fc5eb4949813602fc05b875b0e922524320940d281e35cc6a3807f0a962f5e2fa8bcf8a16143427a84fb083605f4578c353255202824a4c49d013602fc4a48af1281e325a578c0bf013612744a48af1281e35ca578caf1281a503c6a34af180fe02dc2a5940f0d6a36041a780e525551ad605b854b00fe142c28886b507ca106c06c92ab06a51ad605b854b069e208c3d386b4929302dc6488d711b5a01fc01c8455239a0d5c6a0894916a608ac67949498a96248e07092ac893b026c05f80b70eb61d242ec8641093a248c20d845308aa35cc64b8d470c4a4ef2491c54712462bc4312803906ae25241a78c6e95e316f403f854715e2325c2e08c690bc622543d28afb864a0282578c5bd00fe151c285850d268622543d28af0924711ac04b81db0a1e07242868d6318ea35cc31291cd19ae08ac07d8b3b01c2181224ec0b70a8e02fc04d846b12462bec6b1849d18ea193401c862506ae34a421583531032207443b88910b7e179462286ff04a6341a57dc0b70a8e142c28685bd15f61e9c44b85e7225e4d0c37993cf18d12bee03f850b0a1a2bc6050817d09ed25262de807f1067142c2868823103a1e9c4194923816e02fc04d841b08a6248c2a3852f0b7a31d4694862522961adc3e1c7c31035248e05f809b08a6106c05b8547124631d469486252712452a491c749017e026c229841b0eb6176432080b708d612fc04b81db0a1607242888949277a248c311862500ba2d3463d49498a8e34c41d28c6f0c9a433c9a1492380fe151c1a793bd1032208c40e86230c4a) (ReplayFast.packedGroup 6 0x143c0e481d118320e8c613856112364eec5b281ad1826060c233895887471d243ab85890cda1adc36483a292370e7c607850f0a1a2e9c2b08c192776304c233889491871adc6134895893229aa3f4c58b0d331a6421c843b1a8d1a66211858b08364f5c21c8d308b17159420d83548a6b1624060853502ba162a2efc56120a514d6a098c0b0a6a14dc11091fc8a6b1fa42ef86990a6920de21683528fd3505c60587bf10f60afc41b47df8b12159c2b7856d0fd2162ca0b87df01811a66a0b86988fbf15bc2b687e90b16159c605822123fa21ec29d883705820afc29a87df0bbd21ee110932e8fd305743df47df8eb6076c6058d0305aa0ad41598017060209f410947bf8b1203022efc50f0a22177a3cac21f22811a666058225009a460a302c1270181177e65491ad17f5162e2878511166e46b458a45358a1e144466891ad17fd128683e8794893f09ac3f8446d884a4e921f6c2d505650ea62ae90ac867b2f4c9fe8bae8183030405b833d04c62fac3ad87510e92074412f8255178a2ed432083130c4a0e0618c8a3481830cf413180c1067a0694285850d09ee030419e84550e9206943a8850b0a1a097c39584fa867b030404d80b716be0e045cf854707da2e1419e8ba527be11b435b83a90c4a2dba236c33d174a02dc1f68b8508d62e3c3a4850f0eae1b2435b846708422b7a19ec3ed170a2dd41c08b9f08d62e3c05b875b03b61d2428781c90a0214342888563239a11542e0937904562dec5b7864104fe03ec13386250c0a4ff419e8289171227b44fc89fd0942127c23643ed96ea0e045cf846b171e02dc3ad81db0e92143c0e4850d0a2246b45b2858b0a6a2e948e6822b16de190413f80fb0c4a181414489f913e20fb44fe45358a22143c8d68b650b16151c2358b8f27be108429a88a90bbe178635b867a8bbf142c28686f30dfe13e40d38b7a8b17151c20d845308aa2e045d293df0a6a20641a545358ade151c43b83610b7a2da49fe8b88893716f443b43a98ada11ac5c7841b08ce164c4418785109a126c43b4381a24250345c043618a8e4dfa060c09b016e1d443a480c106c20e0437987290e5e158c8e6825304be2da45cf8b6f0b7e151c31285e1111e1e245ba854704be4de41158b65160a2c2a1c0c3610182026c05b875b0ea2076c3a4850b03a214341c085350d32097c12a864104fa0c4c1d4858b0ac6337c9bc85df1b32308c6488d1918aa32fc13582f91396130c4e645df83a21d4418981db0eb609f42ef8c87196a34446268c190df7189417c826b139d177e0ed875b04fa142c286870318d2300c2ef8c388d3302dc3ad81db0e92142c2868b93173e1bf43818ba516f6158c129937904fa2da43208b6f16ca177e135862513fa130c500458b9b5a36743818d1c8a6b2dd46798ce704be1c0c66243a987521bf43808b9f04be34621d4cb931b321bfc12f8d10874b0ad418a438186c2030404d80b70eb61d443a481d10c820e941d483811726366412f82550c4a3444189831914850ea63ad81db0a1a2bfc3128b9f04aa09f44ff4381874a143c28683a90c4a2e7c2ef825f04aa0e7c68c8c551ae20e048e7940715de32fc6a0864b05f2152c8dc43a98a1614348aa43a58a1a14445b78c91190e097c12a854718d230b41d2911918e90e962df90a3010222348488825228e0e2417c849918be4fe464043819ae212646c5436197be03045f5809b16be02dc3ad87510e92142c286825f0e5e2ed4320862522a9030604d80c104c62d7a060c38106c203021c0c2632242420c5c0436184c21d443a4872d06c21434131912117022dec5d294070e022e3c24c8ab086c3098c5c940c1a79a098c5c4409b81364f341b08535013602dc3a887490eae0e945f886c90d6e03045ef87290dfa2af2060cbf127fa2ebc2df87df0a8e03041d4844517b60e0410a91408753106c287850d1796117c8a591cf10320ea45dc40c1a7fa2ebc2a380c11796009c37d843706a10e9604d93fd06c22ebc05b85350a8e0e9428b8bdb0b1603045e58027083e1bec1a8458ba7fa2ebc2df807d0a8e11445e580271235145e22393d6874b0d842b1853501364ff45d780b70fbe151c1bf850f0a1a2f7c1d28bdb0cba4f5c20c844b00262f2c0138699254a08540f543a586c22f7c2b183eb074a4dc422d43a58a6a0d842b1809b27fa2ebc2df80b70fbe151c0608bcb004e21ec862864b26cd0d8605b85350a8e026c9fe850d0a22145c1b0846b112a162c61f83a51a6216fc43c9187104e09a41c98391002a14f48958d2308ce0da4872804518122ccc110820e8b1702dc04d85350a2e0d8444a846b27fa162c3df841f18911efe9fe87e918b6151c013834f103e22649fe850b0a1a1adc33d86ff0de630e40d384fa8b1702dc29a8547004e026c28b8361069e207444888230f4e20648488895097e4ff43a485010eae14342df87e90b164d8c8628c050bc621dc36482f72576058c191861f0c4215ac0c587bf11852256235854727fa14cc3258895004e0d3c40c909115a6193432b87e91982316c08b93b326c52b4e2a3802727fa312403e891ba18a1bcc5e7489588d61d440e88d310c9a195c6a38ca50b820c4c66f483381b20f923f4c09717c91bee2df807d004e20ca1f8d2a322d90d8628b80b727fa22541b08c3f004e31342a3850f0a2210c41a7881f1036))) (q (ReplayFast.packedGroup 6 0x3adc3128eb4a833101460954158cd20b9aa09c401282311f423c815106f1503e0a982e7216250363348542a81700ac0385409a1620baaa03c05705cd501632e8690a8071c9434753ff880211e29fdc40121614fde06b81dca77711fc9dd84788ceb2a1433a8a68a7e7362c531849114f94fc653f849315094fa636d82faa38b48748e251f18d1247c29a1c7470eaa4d0a9f2c4eb242122062828880a7bf115403a53dd8032005c06b53d782a60b9a4bcc129025625e29e9c07f0f0d25ee094897aa79f070425c53c99502124453253c583be2bd29e1c4ed08c54eee0a68416a76f072c17353b58286310a438c77310e2352a9d9c4e309752b762448adca75f45dc48c53ada13a055298ec1e326394ea608f81dca74f1c0c37f9006a74b1bd443e53918ae60daa9c4c17902e2105a9c1c15305c94dfe00b806ca6db15cc9da5367865244d2952c0fb254a03fa9a1c6870d91217e42f880ca66f048420b53278252057a990c1b703151ede3b387b6a6170de40688278a60b4f948b64ffb96022bde2448af69e1305c434a4e13a0123fec3128ff89ba33c2470982191ba13c2610e82171e114bf684782e6a5f704a449752f582f20c52976c059041d4b360218f22a453033491447cd8ade1f143e68594a49b1db492651f18e9e1d1c8f84a21828a050c51052cb9502124c53d52bb87fe1162956c62520752ba65768ae8a54b078c1ef52a38e8e1d543685279802200540385269809a012c17352619ab601d283fd07f03e920b63e9882d21c9494e17382eaa49b4bf4993834286d320643c28368a48b1d743ad82b505660c0c08d81dca483069c03a5229810e09e2051c0a3240f074c07d5177a2ee01928f8c4ed0e51476e0908418a3ab1d1c3aa86c8a2a708748a940a38a7214dc3ae918101f62bd4064861a813f028c001809e9e47008c79151bf809e4ec2791d3a900c938de79182171c6d46e6188811b0d2946b61d983dea30f032413c51818382073407d44a18046010c3e284a100c9459e0ef81aaa2cb0ebc8835163809e0de28afd3b7069d45562de90c4a257077c07d4b6780862064411881b20fa1e743c48b66857314ec29b82d52306005c15c51238a964a92890d1692641444e06892ca8f5b0a143d650c58a9e431237bc54d0ded20de0148836a1ef009c1a750e98a8e4e4286cc54727051f8630187e0a12b1dc491447b786421eda83ac4371a29300e2ba8c02960b047c5824ae389222b8a0c6c4c5031941962a591be8da70cdc3694da3804e0d4a6cac54f21452bae2628aea9b17124c9764d87865a494a5ebc14f17ad360610d915e9afb15849dd4d7186464c2a6b1c32f24f114960f085249ab71de44584d4b8ee60d0a6a0c44f266d1a7e065869e983b143483a43a387463072694c1c1039a0402691c54b223d221603e88849a2b15441a84d0b894e0e5a09ac039026931ee84e813a98ab1ac49664c458aea15dc3b04c438d3a0b4261fc5590465308e272924c9833006400980f7034202ca609c16f097130460f08520981f1d543a7866b2335302e02b83769813072c0e181ac873317341cc4c038b8a154c2a14bfb846201ca5fac57d06f12f963ae87550a1e054423f8bdf80a607725ebc20105c92f3e1e68a4e973f29fc2478a6897130a2419f91130ae12e160ef80c703b92da6115807296cb15bc0fa4b37845e47c258ad1cd224a156499e4b0583a2073c57fd265056d2bd628880cb03b92bbe2c2910895db1acc97d497b825625ea571c48f090a2bd256fc5d5012613ac1cb4ad38c22150a562c74f077d2a863b990f6951f0244257839694871d1c3a78728912b1dd4364418d82ca06323dfc39d151d1dbe6b993fd18b5026e04d876f0b12158423487be813714d444a876f0a16143c0e481d1097e026c2339083035a27fc5518a018a1e14342628aa093ff143c4b4409b912a1dbca0a85610b122e3c4ff809a912b16243b78561282a14d444a80c113ff4cec0ae8b40912b15845d387bf01820e7c233933b112a057459d48958a1e143444a47bf81824cec3df49bb87e20d423b7c5890ede03024dcc9b9090e26ea43dc65d083121b6026806c8fd30a4c075476f874621ec3f481270746142c287876f097e21b422d941e90db143432e850f0832004c0ae89cb16511dbe3b785170f7f05745a3476f8a6a1efc3f4854b00520d4440d8789103221343c2850b0a1e05745a08467021a29b43ef850109260574244859316820d8c1fc8601078e1dbc328865510fa21b23dfc7bf13fe057459949ff90f60e8a4fec65f0d1927b69e189769397158c4e549cd8ac600d44e5c21f03d5230e5628ae70792247a1d1c5891186302406083a31237057458a48c38b1203042c4891b0a961fa41a8881b0f12230c60c85350fbe142c28785110b124f142c9861d1396295c53683c707be30424e5c7490a161d5c23391651826145c36448c38a1e292425f8535024e0d24287850d08ce304c46184630cba1064009801702ba2ffc58a8963845601c248dc0290181000600083509187143c2868589239e4f5c5fd80c1057e309a1d1c0310fd2049c3a4850b0a1e07240e887570a1a16244618c190746303c1cf8b65035a060c4ab895912ba256c24384c307e6258c34286c8918714d43a4850f0eae162448d86c91186299c538844508ce304a48dc56108a20d721d1c535024e) (q (ReplayFast.packedGroup 6 0x47cc0af84bf2641514e3b88342a87f08ac11082e49ff73feca1f5447966e08ac709543fa8d24b2a7fdc49328a9280e05180f5014e02bc59b822b0442097c12a86951ff605c45014ffb8e9e0c4c501ce13129a3bfc79c826b13b5120e3b683428147028c241863315ed120e05185c50e8e1d5450191f323de0f64a098a3d0c3617e42be84e309da4eec2414a0381464df45018af784c603fa501d4670b8a1d54131920708fe15f41d9943e859f050c16749fb9ff6124c2458af293ef27dc4fd8af7140527ee4fd89f78926122c4fb49fb940612244fd50258afa0df24bdd0250c4a408a439c1291279103e20784bc877b032c1de47bf85f221ca207c4bb080e13fa206c0c700b50f7631387be81470f743a787470eaa028c07f9427253247bc9be847f08fa103412f82550626423ca29947f00b2511a206c755284e1d1c8f7937d08fa11fc07f840d080651e2206d46506de48ba051c3dd0eaa103405180ad014e42b451e83d928e5028e20683dd081e078c05181e706b110361ee8755081a51941ec83b3292510361ee87470eaa10348f9897b015a029c1ef9473876651f24f9c75d0eb619224bdd2070e8e10348f9875512f60ecca3a497b8e8e10348f9897a881b0f744f980af01de03dca4b83d928e610341ee9413147a1a34057893f04be036410a94991fae3f947048fd51fc201142a48f22a933029c056875d0eb61d54177821f221a41dc17393a9245d51ce04b857d06f20dd45f28161126e04a4a39549793e602bc20683dd0eaa0f7c27f84fb07664bbc9be51ad8922122c52f49f38eaa481c20783d903c603ec0638bf508fe031420683dd235a521c133833509de120e24193c913e612144eb54878b9e09428d6c0c7240e521c119944703ce46b4a245487a40e1d54177821f28fe079c8d6c2a92621103e207948692f70f741ef440f87ba46b2206c74707ba25ec8f780ff284e1d743a7875b0eaa103c622941528ca5224521872b065e51d429d840d06f6483400b8c3f056e4fd2206c0af08fa0dbc9178403081951e66c59454881f0f744bd80ff284e4a643a391ef28f21d54a3a874f0e8e1d54207920d28fe07a412f8ad30cbe1caa207c75508fa0dbc0f4840e881b103427b440f95a6103c91754798eaa51d4a09857d0c36173c9849478a9131554a0a497b8e8e1d3ca44872f12f60ecc1ec825f290d52562ab9414a91325ec06594912911524ea4380ad014e51f2a48c1df015e03eaa47cc5526f9523622f84f6a91325ec1d983d90eaa522427b937d08f2103423f8151291748bc903548992f60ecc1ec94870e9e1d1c3aa825f0e56111c23c937ca90f1d54903947492f70f743a3897b290b47cc1ef54838afa0dd2a31d08f08b5481e0e19206a21b031c0a7805a92f70f74a098a3d290625ea51ec53728c525ee1ee9413290a2fd425f874f0e8e1d541ef81e309c647fc27680a327761a443958317065e120c49e8a3d12f6062c886880d285a1dc49e45485818e07a495294838e9e1d1c1ef84ed04be1a443955481802a003c100907700b551fe9fa823293e70a2c4f94fbf927e3f9475682bf1f7d511e3ae8755288e233411954798eaa2fd402c801704660adca2943dda50a0f7405380ad28f2190c2d2875528fa1824305860d0eaa0dd42a1941108022bb453e547987ba18d4942860d0c12029c056860b0eaa51e4a3ed2ff26f951ee5eb88caa8f30dd483c943ea8ef150c156922e92a30c64192832712a1509e0e1942687bb1d54a3b80fb03a61834305944b08fe03fc1ee937ca8ef03fc31a83dd0c12182c3068755038650fca3ac47f26f9514e1778ae9843e0b9a571cae31b162ba2a20c65f288150fe3aa8bf506ea016423e823303d250fc17749fb851627ea4fbd45313ed5156a2a8a7aa8e724dc0c4876d0ee22a0249bc95f051624da241c9d7090651c6532828b13a929be527828b13a5275e537828b13ad063e192942d250e063aa37c26706220942a36c117262151ae4ee828b150151a614589dca8cf154ca0a493d927a0a2c4c554658eba1d3c3ad8747188a5054a31c5390c3528f60b28163147951862658aaaa8bf1a24521545d8a9e3c8a0c4c325285a4a1c0c45289864a4a24a16494f864a0c644a7545b8e9e1d543358409003526361928319126925361928319129924fe4c6828b064a0c9c49f498d864a0c9c4c654498eba1d3c3ad87472891516618a8334a8af17341ca4b0181960f7a501cb010516280aa2ac28b13b1514e1458af2a8a3197c89f544f810a020c0ee544d801e004406b544b80a60de2a24d17f0425511e2ba857f0465511630683e0a533070494c544388b6118c32e868ca883503422f4a7d9b1629f2a1fd40d05cd22c60f188b0a84b070ca1248c18c1618343aa8491091624044608902a87b23044eb4aed8926182c306875509222bb4a088a630802466aa1dd08f05c51d8e36c84cb02ca1d8aa1cd10701fd50de27689d4a86b43bc9e454338a120c72a0cc4e9283150c63918692a85f15d42d7542d864a0d0aa09c53f0a82186a460d41323351d8e0c588c10ec550ae0e1847ca8530b8c170814f041d509e0e98102a84b074c0805423863e0372a10c40108f950763408728a837423c85848b9863a1b6c19188b90e114ae66b8832302c64ae2a0ac5750b552b4e30a8ad29daf054ca0a8bec9d6f3b5c20f8ecc9d6b) (ReplayFast.packedGroup 6 0x459497e54ed8e861d3436454eba0b23dd2a74c74d0e1e2252a73c74f0e861912a72c5a30b3a4422a71c59f0b4a442204dc09b016d53863be8526a9bf16a4a6ec77b0c8d536e2bc85aea9b3154c29e85c7225216b29d7c0450c4a151c10e93ae9267071409e492b92560a2c4994b038306061c7494af995f22c0c2658984a9af29fc194895ca9ab152c87b54a38a9e43daa10c1a5294550663549420a7671b8c9d94ed78d623b5a91bc607246d41d60119074a7cb1b9ca0c53838dc64f92976c6b1270545962c292eca1ff17348b24331866243faa69c029277953461d98bf4a93f18c4a4f54cf94ee13144af54cd8afa150a557c843111d127624e834e87e70fcc55754cb81ea190aa64c013002e01c2a52c5750aae16baa4ec4ab02f53c5ea52843708723a9245ec8bd1e2e10e420f8ed895bb2b7457349e9a93a0a4414189e8a98f157499d54c58afa0ee48b154c3809a3892a60c1cb097152fe26a886590ca2072a5ed4bd1d4a10f474a54bd888210fc7c754bb9ed237b4773821b292d52e631a80fea96f18cc07f54b59086223c2f247a190861e82a59c0c901f515fe2bf820c95bb123c56e54b18b9e099aa57c4450d6918b63169446a95b37b47b4821b1dcd52ae2ba85590b5d52a62be83b30c3550f606480fc914f50f4527462d914e18b29bdc08126f546be211843520913b5621d843308423b527f9d1af273938c613584a09c573abc75c842b1d6538962bf820e8943086c2504dc59b8a110c21690009b8b3fcc2178fea9b8738946e18dc50856372a712ce25088610b47184e259c5610bc71254a78c4637faa52cf8f08763a52a51c03308924702a50ce991d3e3a542368e9ca93f15d42a985ae9343268418d8932a93b264414589aca937121453643bd8c2243f41de549989262942a4bc9af092626aa5f2c37517ea51cca4b84ab17c9525e5fa9473002e105a576c66915d9524e523849114a147de3b891f7240946b62628a96882704842094a71a35a299c2428a70a8e71d542be9411290551a63ae875b266d519e76a842b1d95511e3b88346a87b0f1c522462d8ee218b2a1bc15d1d5950d63b8862b114e4812a11c12308bd5076120816d065a0c4a9ffc3df243d4e4608c866aa643037c27d440f82e6103a98ec4fb08c5440620284fe9ccb156c4fe4e0f86664402621c5cd075e0e420dbcc43036e0bf2503c295140d277614489d2924f13948f640a38146277449349f99cca038470749dd93ba0a240f484910c16122c4fc5211808e07da89dc4d32275200e09481430536058ca1193b50e76200c3fd51f18386148a520c4ed0e59238652088e0927b1394908476386561d8a0c7c129031d244e27691f1118324f48cd40a38146244c4ee81e911814916314862720953fee276872e93e30a544f84a078512281a4f8c28913e1239e48f828b11cd3f5e2e285f89f7f05b419683109e7317dc2a14eff91561c12520c295148124fe49f801a924f249c05189129d6b4e3c86e4eb18516233a606c48b11d12bb6091841695af138c39448f7863223da540c047272123ce015806c91c323844794a7d93b60de2520c289138d238614588e094470dbc02d4a0591de0a2c49449f98c1a1d54a1e89d493bb27744bac29512e927760519376924318c4a3348e993ba248447449dd85120a544fc492185162482493c28913b923b649388ed05122812493c8ed124d288622f846307fe13ea501c11908b127ce8478cdf08b5276e0078c0c92eb0a244ed493d8e9e1d1ca0e48738cba44fa09fc33309e9028e09f928501451fb67fe8eb105823f6a3dcc5a50be6190a051c13f014607a457640a3814604fc033860d17ea1d540f4919b26fa4ffc53e413f827e17140518ffb03c61ee4057947f147a05a42fc84f112e91ee6051813f1ff61ee411585c50e9e1d5498e94130c3615fc1308257287e0b840e5814b06260ada3dccffb027e098ca3f87b9014604fc2e2861b0ace019c5fa944901b208543a782ef04c2095c4eb894d1dfe3ce47eb826b008e1fb23dcc7b91ff604fc131947f147a17143a385f9051627ca3dccffb014604fc131947f00ba1d3c4398a2304c2095c0a189d70f7121ce7fd80a300ba24f443983252641275e78483129317156c2fc493f8eba1d6c08d93a88f73262c5028a410f722b5a09fc93f027e275c3a3943493af4b2c49fc13f1ff6280ca3f94130146019c5fa87470eaa51a48f990ef09ca4eec8d6413f9ff6280ca3f9413147a04fc18b9493127d04fe0518a031ff6019ca3f8bf513ae04fc540805d0eaa3ad4a1f847f144104fe540947f00ba04fc7df51b9848e02527dfca3d28263efca4983171d691ee60b181290a121ee27dfc93f1d6b120c40787b3264e24da3dcc0c30f71275e7fd89d71d6a0a2c3a389f3892250dc8f949d793e63ad45018ffb28fe504c051806717ea078c3ae875b28e60cd4129944701e23c240ee89d706693c260ba8f0893af1d3c0e583150916491462a89d693e7028c034806714060c5c1338ffb28fe173c30d90e30456504c51e868d03c61d743a7875b288e03c44f981dd2372521c00c82b71f7d46e612391b8a6431d1c99054938e9e1d1c395872f09da1a4275ac8730146280c7fd947f28ca078c034822b288e3ad407889f2a8ff078c06583d9020151ce59b822b1fc618947f05321a8a6203c40987b30f7a))))) (q (q (q (ReplayFast.packedGroup 6 0x1aa4414c65903aa11f23f7c65d0a8519c620d80990a060f142b0855b0aaa18fc33887ef1a72188c53d851f094e50ac9e447ef813215842ad86710aaa140c1e28829149a188c28f84a7083e3612338cd3f083e10c46c484a71b2d0e163388099078a0e1432e8ad28ce3158c04c43858eaa555423e83b915890266338955b078a026429381c7038a070caa79567070a14043f786a90eaa2b4c205847c8d531b9c3b083bf0d525562338c509148902661e2954f2ab6559c3a2845d01321de43be88490a1219c452a445d89c2037c0e185208133559caad954f070a0264875835509c20ffc22e4099aace556caa7809909c24aea3f7c53f06da557a04cc3852ab61dfcaa783c510920264ab387470efa291c20d87ef07760db41aa85ab24691fbe3f79560aacf141c52447ef88360d7401d84330fde129c21d842117b155960b9801a95ab11e43528ad4aac710cc3f75561886e10cc2108d33094e34ba4a4c01112912b562488ad4aabf2b4c1dd83c1071a074caaed53b0a852b160e581d3158a12f2aadc503149955661c68542aaab11ec23c81d30eaa0f02a15d4e10d4a50aa923d24706854a1e9438342aaa714142838a6aaa331de4a8c554f8a0a292aa5ac5050a0629d29d5d33b01fd48d621b8d38a11b05e491a4d61a8423582373c6e70dd6150a6d5c0cb078133de4158364987b154467b4bef81220e5a5d6c11925352b6e0088ada952315dc35485428ce32a4c3388a908133026431185d90b120f144144b57806a07aa1c5c8310715000e284850500052b3e2198d3290b343ac22e484b8a12141c2818acf159621063be851e813302641c293708fdf10ec5ee43d58b92150a04cc3d501311e862158bfb109e216442043d5909215246d5438b8a12141404085c30715026669f809904c62dfa04cc7ef17920094284850304ae09846368c3d19fa18a4072807d03020f543d080988fdf0e1428485030072095c6368c3d0c5203941ea884b0fde07ac10a829704d6301c9bc8cc892c700bc4b14aaf8ef2147a42dc3832aaa1352423c77b2a2d21163be951690873624a108be89083141c28193aa90531424281954e870b15941c243cf89ca30421c2c55f070a210c42485090a0634fc414884510822abc1e748458a72209442683831a4e2ff45ab8d2e9053210c5bf8559108634fc42485030a1220a41e88841104a0e0c693884710ba0e1429d8d390a0e140c35b8495083610ec2108bc9175a34ba414c84317dd0e164218849070a34e42a98d3f1a661bf463685090a06189ca5a83ce870b210c4248d330a12141c28186b70866125442d8845079e18a4636400390521e1441a8819070a000c1a748439092210c2a28dab8a0e140c21b86b706964fac24a4d458a121414aac4843909215146a28559086e1424281834b1036210c1e786271915369e2248bac89ab141428184d499ef10ac67b4d5da3ae0d426a2c5590abe368267bc35123ae2fee28285070c9a0fd25abc64d0a0a141c5ab4bef81ca31b25d1c08900352d5e21083f4955f189c636488f8a0a141c215864d111e450a26ac6fd09a9223e8eb83f4806300c48464849909233da1c1c5090a0a16f41c1484990922d5c6ae815d17dd21265578d45006221248408da690932fec4208785174621244458843111e2abc6a28031213636ac31185472aa6165410a8070aaa700c484d8dab0a8e14bc2f14c018a12141c6004bfb8a12140c1e880d92aa62fec6d3555980fe0e12aabc5050a0e04341fb5555904a218aaa9c5090a060f3c3148c94aaa31dfc28f4d5d9aba2abc6a28dab0076142428183c506b2155c6d386232a9f293c5228a4d0efe43c2aa6c04506c935765578d4518b315748754ba38a12141c01f804f06ca3572557d54d17463254284850304aa098c62c8dab0b7e189c2a785e3155e0f3aaa6cc9501ca009c284850307a2212c42187a7103644cc6d582572716316211cc2f904d608e21c4c5bd0711552e8fe921d8a6e4872aa4c8fd149a0f2452255478cfa1a0c569554586721a9c3b042d38d2e1d5416981ed04fd48c62f69230aa87183ca6f539581264e52a9ec0592a7955062d1859d0a8554fe3a383c0aa7b16141bc553b8d5a11faa9cc53d0a7216c2a9bd26505652a7662a8a708ceb19d433c8a9caa5f4284a978394aa6b19943308760aa671aa43b08665090154c654f8a9d8ce62a72a97c0cd04f954b69d885792896016409e552b91fa018c4d15529908a2072a93c65b0cb21d82a92c2272339548e2b18692a1bf1dec86f51e38186478aa90c5530b55547e35186a10a85547630785f526493ce62f78f38aa371ac497e551989da147aa8bc6a50d91480e031828f01d7480c075551587ae18343bf8646aa271a1444a55118eea1ca2a87c67d1129543623a805706f5541e352847e933314dc29d94112776105c00b837891bb541c4cc828911b927c67db84311f1d239e4f888e6a9070dd4a41950b8b021d829bbcc450b5528ae1938a2a92eb25d49bb55099ece3dac37e8f6caa0f0a5414588d4aa0b483413f86192905540e3be8522aa03006c8d5804d04fd21ee231887b08b528ae18c8a2aa9ff197420854fd8a7e512aa5ed4bd1f123edc2218e9ea9f70dec02983be80df013c03754f980760d5aa7bc5d1072153d634294f389e61cc2a78c74f0e861902a77d41b21814bf60a98c552162) (ReplayFast.packedGroup 6 0x22143ec87cf00ee4db468f878f1a4a0e2461d82391a7a31ac6438885212222342df875d26be34dc3cb8c4d126b0eb48df4797871230ec11c8d3d18d6321c44287dd0f4a1e5c04b8b2f183e1f16070809c8f1f0e2461d82391a7a31ac6438885212222343ee878f0f4a025c2df838726be0e6c69b91bf165e307c9c3438998d609545be838901c22cbc1298cfb126a32846968bc687130e241298cfa871324d46508bc707122c54663438984aa2df449a8ca1178e1e5c1c4809d1a5a307a1c4c3890f3e41f43e28cc6978f0aec5e34d35842e08645978d11966e34da1c4cc6b05120e2265ac025030202821c4c33b066e4e1469282391a7a09545be85bd04a633ec49a8ca1196a307c1c493311a861e9c44b912e996b32d41298cfb1a2234b669682bd1a8534b68e6822b198d344619d8337270a349411c8d3d04aa2df42de8c6b178e009499887a7112e0a2c2f14cb5847234f42a685471a8634dc9b78ca1166e0e2619d8337270a349411c8d3d04aa2df43cb8077165e307c02193310f3e20943c183890222042c24b8d2d1a822f1a11cccb518d6095c1318c3b190e08e46508935a6de4dcc6a182c1178d08e65be831700ee0cdc0e381cf06760be411c87d90f9e331c3e28b15178e06ac0c089348f8b01dc115822d165e1f1469b4ce78ade165265ac26119f5321e03b826b187531362bc822f0ab216bc2d8877b0c892e66017822f00e12e4ea6588f296074274016813891ff3adc21c8423208120ee0f78ee6906716fc2f3449b960638ec0c28e5087bb259c54f84d115310a3614683dd016e321c314875b0e920f1432386050ea207240e8849b04aa097c6888313035e253224dc28d07ba02dc64386290eb61d241e2864703b607245c9810101ca24421eec28d078a1d6c0ed874903920f741cf93cd1726366464381010c8a0394313891087bb359c24d8d992ac2354414683c50eb61d242888c870c8a0f7224dc2632ac23544146839d0392076c14683c502022e4c288955911fd0a366bc93811a6a20cc05b854b018200a41a7881d1122208c3d38819051a359c24d8b9304aa31340408b9889374e0469a8833016e152c0608029069e206441187a7103a22441468d670fbe01fc5cc8c4d1076026c6ce8d8304ae126c6cc483ba70234d441980c1005232d43c1883b008e35425ccd3811a6a20cc0608029196a02dc3ef854b0b861e0c43b883b1b0635446ce804701350a3684893811a6a20cc0608029016e152c9fe839f279a31345c98d99110a4e2c864828d190d2d1e03e878290674e0469a8b37168e008c4198d9917320d34a5a882297334e0469a88331b3255a46b38263172601fc67385511b3a106c5cc54b584c62e4c59b8b470f4e52d4aaf4ce784c62e4c59b8b4700465592419d5691ace4e0469a8b37168e15642a785bd223e20744488ce703d600d45c9807f0a9e008c28585110bc6187441992aa99cf08b46735569a70234d459b8b4700464ff41cf93cd189a2e4c6cc807d0a9e5596a5a92aaa75f03849d755618a1e1444345555f813a4e2c03f8c4d27fa359aaacc0e5190d4aae955911ea96b03846434cb5821a042c65a4d838c9e193465accb527f2360a95dc55d162141fe83f823c836f0a6c36d8673036e1fcc16241b78ff220040db4ad1a2ca0354a9e4acd82de078427281ae957f1a9423c4a938d0e19fc2a1484b8676185c3b0482983be02bc0d846b9a336191a345c57906e90e16aaf85610a42147c0e0877d296a1974225868a837711443544099870a14242828a59078a4aec1c280990cda1cec28481bb0e6e557c4148a930382212c35c94b490974aec1c280990cda1cec28481bb0e6e212a549c82901320f1495d955f070a19b439d850903761cdc290884b89c22a4a414c3c525760f3caac46b98d720ffc54946b9878a4aecaaf8385013219b439d850903761cdc2838ad1065220a455f84e10a3e212c3bf86b91599557e3bc84e30a3d2a4e5498829150d55661c2850912c952d625c87430a3d05de0bb9564974700ac5d152bb8a0614241c28a5a8e7b1504349445d90ca135a1c2d55b0e7a0e143bc877f0a0e117495d8aa5155252d42708491152952d604c866d0e761cdc28383c5182225a419486b98d721c1c24152bb88ba0e143be8507154d117604c83850ef20f1439e874508ba19b439d81bb0e6e52d460892baa96b0264336873b03761cdc27292bb92a6294c4148a468e7b14142818a750132158c95d46b9813219b439e87370c46189c35c52bb81324aec1c28779296a1acc34654b5a96a0e14282877d14f155560f18520a5774aecaa753c9a84a11f295dd3c9070a1d0c04c865d257612e40e587450a0e140c23e8aa2a7930e141e287430132197495d84b90382148295dc5032576138452652bb870a556c3be9492a56f04a44ae4385870a556a3d8c6e70a860e3425d43858f6214141c2923589c2292a1c2c385148d22ce32d865d182514960bc86ef06210e1628385250a060e145514525870a22cc1e28525013219b439d81bb0e6e141c28f84e312b229cc414c32910512b162bc8bf89167554c1c2c385038a0f14293955a8d730d1c45986b890932234864482989a64adc89d47ef8aaa1a2a1c2c3852a9d1aa62b0835487ab156c1ea4671aa4e19744144385870a0f141df8671078a0f041b683bf071a026428087ef0a86)) (q (ReplayFast.packedGroup 6 0x1902af0d43f0c81577e0ef80af29654fa60648e70a34708d414c93e89dff0c8c8d1486f9dfe21ba765d04f1d96108c81f55dd85222a82aedc41d1d9157661ef83e901960f0aaebc76901d51c263368708abab07443b055d38d4e0b8287bc39d21ee20c41c355d182da0c32424c7f1212221221fec5070a0a0ff2ae7c0e100fe153c95555cd84460842ae5c45f0e4a116a5bec6a716f957262a7911eab8f434c1a855c58a9e178c85f911eab871d343a186ccab8312645fb52118ae64842adfc6cb2b7b1d3439555bb834e117a3f4c0630fd156e63aa827aab6f418c13f505581aa415209bc46f211e047c09b55b58a6e14fc2ce8786ab331b8ca898416936b56644da55b3a58a2fd413f55b18ec212c44c955af88c64fca389c71d0e261d82990d32109fd56b62ad85ca87a754a41e955ab875a4e724c9d535082d23664c988d8a33f19143238579233d46d619691b4ab530f6c32151b982ea46e2ad3c92f0f6e267aad2c0cb07b60402978c04f25e1568e2588460ab43013c8f5559f83c65382acec5c50b8e1d824c9c28913254fdea2793f6ab374f0427d53a38a6e4e8aaccc29511b1503e358940eab2f156cacac65d0d2524a614789288b9745a42a185cb04f9564e386871308c5564638b871d08c5563e3ba86d0ab1b17142e59200ab0b4b14a2b958492230a441478910a73714e49cd558b91a60a2449d5589a522561e09190b0ab0b428413d55838efa484a579c48f15e55606201957f829a2272abec65d082d4ab633e86830a85411e82386292559411e81c8627208d30363a2847c937b078c08048ed981a23b248fc91f051e26f2abdd57b1d7610dc762557b887210ec80b5059a58a42824bdd05912f555e6201845eaaef0cd413355759d9e10cc76555738e4a548aab8c439086e3b7aab7c26b0b7e2d94003823caadb08ac997556b8ef61ae2ab4c4ff09f6129c22f52f3a5e613faab2c40f09f5557e22a9240900b150440248eb85220a0c47548e5851e0a0c47248eb851e23aaaacc0cb018a0e52805c5510a96402aa98c54b0ade457aa7bc54f06953c1e10c8f06a96b19741ea4adb81522b6aa1fc60f01454f5e3a287550c8d4f36013807d013a1e7c3d39091104608f4295834ea7931c844c553af8efa1a9436853ad8eea1cac3a68894a7533ea421b8f84a6df032413f5337805e01b297ec0cb0c1a0f6c1df489d8d4a11f2382c705113a18aa948c6b127ad4a2e1f88d229ce7129c576423f847e4d8a402c24511890c86190829b21ea201496047eb888e39ca3ecc3ad18150a5e3ec87eb052d49ae2328418a48b08840178d3aa42b007c9d751e18ba212b41cb5147875a54f28a2c5a32a3d44e69ca91e5072543a604683b1072542262728074a09714fc29d85aaa08312b4a7b4ff1842245d4028827c9fdf125c9ca4be797ce0eb41ac800f00224dd41bc4fe78ac20d6279dc3ad06f121560228467001a21541fc4cf7808a119c67b83f69d6f1e1492a4e738cba129c20b4e7183f609fa44dc89b2271397e2f39089228d38fe306836f07811cf629c873c91bf0a4414a88de9c5745143464dc584d622126cec43d1b4536662538d409b07143c9354d798a7e14ec2d84d67a8324fca6a8c53b0bf10bee11a82fa9a87118c685845e9a7b054c35890c105ce07ec17a4d3786620c4437486929a6b077c0d74d2d8ed20594265928a9a4b0bd41724d1f8e720bf2688d53d18a933ee2a582a4998f14dc29f8692990f00e409c41b7864206da635c0d52a6a4cda626c6a70da130466e28e2a975b14f42a082b72851225e2e4839690770a0c41d48538b42169c2a143cfa75a0772176c3cf182213bc0f085270e8a31ac6269297250a538490a80af05da214c44b847d15da331c59b868f175a39c472f82bf1c7d2eb63478d1f1cba39cc722924508722a6a44bc0af2849214e0578c1103c2149c3a28c6b189a1d2c2858195284a11f40ee811926210bb60f085270e8a31343a58c1109de142c17681951606074c0628bad08f90bb605781e10a4e1d146268c6b0e96142c17691670396073423e8cfb08fd0bb66928c1109de48540f094e10d1e02bc90f83cf0a4e1d146358c4d252e4a1406c817d065a094c04f947f284a321c3cf87a708fe424441188971a220bb4a1f92fc85db2cdc6128d2d05da3fc47f78fe910a643a2696c22b1e023cec7ae849f1fcd344659b9297004e34441a98f17133207ac1158e1309222ae2692c1e10a4e1d146358cc71899347e21b95309a23153c2a58551209533ee027927708ea0772663c0af02020984a128d292622459c08c847c994314f429c85ac990f51fc948839298d702aca3f81e1079e304427785270e8a02ac6268c6b0026458c29f8417279131aea12847e989b0784a708c1109de29c261dcc5522ca4bb260fc33b0efe183c3b04bc7864e19cc1634b7d8b521dec17486d0965f0ce40a593a9138f1a9c17147978aae47823c7d27703551e1e8cd864087131e1c0fa423980ee0cdc19d8c6b071230ec643878f16fa2c1c65082390f2e2cbc10b825f19f60be44c7822d198d08e63c78b07194231ac1c48c87047234f419b875d0e960ce419d8d370c8218944e7829b138d1e5e3cb878f160e32845be8c6b0712321c61d83370676097c1178cfb05f2263a3cbcc6b00ee0864688478f98d601dc69a8389187608e469e8c6b190e) (q (ReplayFast.packedGroup 6 0x15643ad81db17562f14111857b04a607ac13e8c49801e083a55bc55904464492559c063013d29ce539802900462c3a539cbcb00422cca415c50f0a2220aa4ffc57b2b9920ae2bc837c9023119c408882b2699279e1f3905719b927960168132927315ec2d743c9879229fa430d6150c09212686c8c969023119c87246dd81c64aaa280cc971ae6316c312826b109112360ae8b2c87e70ddc2c343c9891229ca1d5cd471b5a534c6b9435b82ba2ca20b3c3c915850526285850f091a26fa05ac4bf016a05240b387510a16143cb198a94829305241998167ac5a02d20a4c149062e02d425f875b0ea2076c3a4850d2c520d6cb1886850e5217642fa825b299e09f40b384c512de24e4300828b2445059e556909513c90526285850d02920fcc05a848713fd052605a850d06664fbc2439300816b142c4088a33016a14040a48ab4816b5074285881114660c6405a850d155612fc0e481d10a2206c4686911910c10526a0e850b0a1a2aac4088a3302ce02d42888a8d0a1e2a8c3ad81db06662adc3b4814914321b7413e89e70186181c5598499075658d2559c50b0eb6076c13e89e70eae3204624828b050609ac55989b305d216a404d95ea8dbb142c1998ab70632143455581670dba08d417f88012c6b202c973541d8a16204451984bf0ea21d241ad96310a022ad4342941d0e51140618c850f0a161404551541d84c2142c4088a33063202d42868aab097e1d443a485111a1a1cbc24c88a1a796341a408c50b016a143455581d1102258c44b6832f26120c949fe8d0d10c3126468348118a1620444f380b50a1a2aac25f81c903a2144419688290362243c88c82892c6a3202408c75103a2507412093092c6102d628593f92c6e28cc2878aa3063202d455a85018d361db4280862b90160d0a280c50b0a1a2aac0b386dd0a222a340ed8501100221f417f86010c0e08d455991e713cd02d69fc850b2c6e28cc25f87510e92143c28680b5156e18ac396886129fd18ae28593f92c6e28cc05a8ab70632144454684bf0eb61d440ed87490eae0ccc1ad86850e5217642fa825b156609f4300877128a6279c4089513051622842c4862a816b0c64285850d1556059c36e8511151a143c551875b0a0205149738813101606fc9b08801016a279ab1bc75103a20c44197832d2c6158d624c8c74a6034c0455e4a958912123c54a563390c24df2b18c50b0a1a29a6534962bac5625cc261896aac5f32fc15f8dacac5b12249f7562b898a134455854cf878e533a1adc50d06b646b6b1584cf235958ae4b584c112cd58a6285850d0a222a2c54684c512c92636145898c9a63010c0228534940334c49fc8ca486b7142c4b6850b06b62a624ffca0113fd589e35186a10eaa48c49924c6b8c32144419d8c6aab4712b4ad152958f72466c35c86450b3e48c2573c77725290f2e8b492c887930f241e58ae6ac4b459462a56158ab258521fcc10d085a0fe2b11c5550d8a27f2b10c6b70696231e40f881b11321e24463561f8c0650d2b0ec6a50d994da683e87891b020b2c9b444a38996128ab0dc3ff08f550c62ad9430ac3315543494bdf80ae2f7ab0bd2770359306e60d83970ba21cba95dc1ed22fe15ec04d485f81a6006a251c1650946217c9b343b98b9215742bc8359001e00441bc837b072e0ee454886e7216a1d842d58775257558561169124852f0a5c44243fb821a0feab09c6e30e5558463aa87470d950ae610f82b903d5583e2a188a30b55583627085230386037ab05c3330365542e01d8119089a04e2416c82d24214d562bd85550d8242bca9385d30a854d4632f856308de0acc00981fb03d5166e9aa8785110612449a845998b3614a42cc457d8afa542a68fc80f10161ff44008d1eac1319942548418ac0f42bc2e98a92ac0b1d3c32355d5839e5752a20c53b288126d621989b4a1ef153c87b5603804e0d32696c3291a5919c628786709c7f034c71f4e718c1e39c26cec5511b39552e110954a983f142c60f550f8d42543a5eac09917a931e604c8c789a5702646954b3d81322cf26bdc0991af535de04c8d76995f02646574cdb8132336a623c099188d35fe04c8d7e9aeb02646ba54bb846652ea5f2c57d17c9200e18f8802a88314fca2043bd877a36aaa3dc6ab28f5232e35588caa35f10ec8d752579ef23ddc2128f6e85fb1de492b423785fa08dc17f4d098bb621da41ec77f21dd11c604c8d088757142441e831d0f2211c41d542cd804e301211bc2370599580605d80eaabf702ecafd55ffa61e0bd2afec74323d9347e68f82d09fd7078c6ad4eaf9fd6107c2118eae9fd73acc21c8feaabf71db407555f983c213bc0d655f7a0b2461aafac61928ad51860d2808924594f8e0228573042e2bea8d8c451236126e6319863b2a4d123624689b894d329fca30895c944f1a8c2c3432194c2289c5348a5f064228321a0c76927c60d02af9c32712e540fe37486ed2a81395e2df8afd804643124dac437084240fa475c4330862107482144d38992134c2678afc8937126c72b48dd91d623724bec4bd096e1b8c27f491f864e0c944be48db923e0a5414888da922324444da53e78ee24f9aaf8c5530bf157be33f8687224157b63bd91ba916b48940e688b4abd71dec2d486ca974305945d055e98dca0cbc78e55e78e9a1cb2af2c54b20ca15b48e955e38c1a) (ReplayFast.packedGroup 6 0x208c302854b106d18162348b32891b026c0f681db0eb609fc05b80c127fa34c4302848d18e9181606081810eb61d2407088cf0516095c32088d2891b01fc0128c81021a1e0c3cf8cb488d707b406080b727fa1d6c0ed8749039245040f58a730026095c15a864101f609fc16588dd163e32045b78c751a62360408693d2875709549fe823503ae21843b78ba5073e2d64115914127a2463c6d683ab0c4a325a1cfc181004a01fc6c7810d1a624e6464b4389a3ea22ba1adc255046a00340eb8861166e08b48a08a7304ae0d6c3b78ba516b2351c6d695cf192d0d6e0eb86c505e90cf600681d710c2142c2878d0d178a3474086833d0d8a4df219ec33d04aa2dec9fe8d0700fe075c4308bc5001a3474ab68b2d00420a5c16287f30ff21d6c0ed87490a1e072405b809b0fbe34c410d83890f1a09a43e992db2582095c3208c6901f623a219ec00d1a3a158c32f81d7016a0a343ad875103b61d24285850f03a20c4c23783ed0566004c14081eb045a0ba4634913f0e4207ce32089f6801b075c430850f0a1a0cf48e781f301820b041ad8b7b04aa30e4286850f03ae218419e91cf03e60304160835b16f63434086864d016e15243ef846b0f96123459680211a620034040839f1a0d1236286850f03ae218419e91cf03e603041608d0d085e193405b822b228247f467f85372bca505c681435b8a1a143c0eb8861067a473c0f980c105823434217810d0c9a02dc2a487df004a0d6c61c807d08d621dc3e488190f1a34c4596822b22824f4467f914b1a3111ae28685110b7e170c4508d1886b7143428781d710c20cf48e781f3018200941608d0d021a193405b85490fbe4ff4683807f06b633fc8a0879504ae08ac1d18d19165a010c6c6435b8a1a143c0eb8861067a473c0f980c105824ff4683807f004a343405b8549106e2074448835b165a08ac9e88d1921961894634435b8a1a143c0eb8861067a473c0f980b71a622064286850f03ae218419e91cf03e603041608d0d021a1e0a19ec297193e0b045dc41f38ab2075c11681eb001e20ac01a8b3710c2450453981f3058234345968cff16f6340c086842f0aa201141a8881910461e9c5a38c3927fa341c9c38c6883e715640eb822d03d600d459b8861228229cc2868511178a2c3c5e58b5f17b615442158351103a22440f98beb2796095c5e98baf176a020449141f38aa21bfc6ca88330679075e14b875b0ea2076c0eb87490a1e07240e887570a1a326c8e78ce106b633e4326846b198a0b045df80c1166e2adc59482e517fe09fc63192cf06264ff412b825519ae33cc3958b7501f615342de86ff01c2433447a81f311dd11ae129846b166e2ca414b8c9b19ba2efc010850d0a1e473c670810d0ab2097c5ba875b03b630d41308cf318c609f42468bff044615ec62481ea891b01f402192a688d7143428782971936473c670835b19f202dc23580c104be10bc5ba8253186a12341308cf2891b0d6c67c87df0a1a143c14b8c9b239e338432683611032452c9b88cca88d70d6c67c8297193611ac05a828d0e4e33cc29c80b70a1a143c8e78ce10182159466585490fbe193428685110722335c2de91d3216d11ae29c835b19f2143428782971936473c67080b5051a03042af8565085e11ac0d48b75199633cc1ad8cf9016e15243ef850d0a1e0a5c64d91cf19c21934288839119ae368c2de91d288d7143405a828d0a1613ea1adc2971936197c3ab81d706b6026c0f682e520d60acc05a828d0e9211ac39286d128a111ae5df80b70eb61d443a481c903a23314189825704aa33cc5ba91b518c619040c0862512dd0d6e2358bbf166e0d6a235c555052e326c32f80b5051a1d7c3a881d70e9207443ab85c120d6337c22a82e5062616d434992bb04924ab214bc0b5051a076c285850f0a220a5c15e82bb091a11ac5df8455239a030459b8ae300ea16a4a4889e6891b2fc49a6860488d71a64060429788d60afc14b8cc51a3a55b424646998d8a0fe611682f4852f11ac15f8299016a0a340eb8757052e0b8c67c85170ac633841fc80b708461a645ff822313fe003c0f54699816a0a3428b8ce12ac2204466843f98b121d24285850f0eae1b449be429788d6486c05b87df057e042c3ad81db052e08acab68253228247f412f827d18b6351c29b8ba5192e552c03e8029282e309c6af826b0432011c1c4429788d6486c14c81d70eae0a5c04d81ed05ce0bac2358127016a0a3428b80b70fbe08544248a7302ba2ccc5a086990a96195c1a88819103621343c483f90916165a911c15d163d212605a846905190a5e90d80b7057e0a645ac8849042a087c6138c9704be2e94070825304c2316cb17826b0c4a0a5a424d21b016e1f7c15f8299228209846a3962f1a46206c3c48848a4370afc14c875b03b62cdc2ac822d04a6097c8a081eb04c209f4007921b174a049c539962f18b6325c6a38b590a9e01f4491521b816a0a340eb87570e4a1b1434682f10a7e486a235d22308d62efc5d5c0c10eb6076c0e48b37045a094c587825f175609f45d78b5f176a03ec135821701c22352235c0b5051a11ac302886119c2044459b8261156e2ca412f825319e62ffc5ba8c3518c64fbe021801f00fa4a9e9538dc4a57b003c95e534dac2a33e2980c62513f5488e6628bc52c2a030266ec0b5051a045c0d391589757)))) (q (q (ReplayFast.packedGroup 6 0x119c7c34b598ac2112caca424f8552093c00d4b53812207725a0c2490bad12d637384b496771d143aa8644966714f41284b2fa0f211ea596c85d09290a36549828c96534e2c5a3879e964714d415a4b1f8b7e397a58cc6e709752c3e2de854d0c9a433c8654b0b866e40fc1664b03a11e482c8e74aff82ea438255bc6cd0d420ad2539c7890b3128062a98b1093cf112c35449bf9376190c8e5883901fd26ee1d4855d275526e61ed90a893371dec2d491ba849b09340ba9250932f154ca6d43018602423a4cac779247d11ce23984a909560b3400694d09327015402881dc9247048c3348da49237111ca7f46dd80461b7247ac54920f523be983814b083123a622a935891a711f40a68138919f00b41ad48a39146233c76c843d1d91233e21284271d9d228ea338eda9143023c0ee4861872a0e4c2e884b888a311448ee400d801a2f7a425c00d26a915f6006857c90930034b0743b9801a0ee241bc00d137120ae00696068fff0034a9b47f9801a4fda3efc00d2b391f5600695b08f9700344c94713801a1c4a1e7c00d079d1f26006884a8f1b00345814783801a2cba209c00d08251dbe00695328ec3003457f475f801a4dda3adc00d289d1d5e00695348ea30034a934749801a520a399c00d29b11c9e00695448da7003463d4649801a2e12302c00d1889170600686d28a6b00349324517801a1f52288c00d25bd143e00692e482430034090450d801a4a6a285c00d24cd1406006916a84ef003413b448d801a228a243c00d22fd11ae006873288d3003489443ab801a44b21d1c00d215d0e7e00690b487130034879435b801a192219ec00d21390b36006876083bb00340ee42b986364a1c8d24297801a54d48ed428daa3e1b32140c00d032219220edc00d17be0de2005c00b000a02720ebc02b1a7506a631190c8809b01341149218827f1adc2338aa6818314fc29d85ae816f14ec2d640b58c9a0d8204dc53f0d21003604d80b5001a075c3ad81db04562cdc1298bf3074609f490e409b816a075c006831710c22eac3ad81db0136094c116855904fa07ac00792191235026e0eb80b5013600343a48757016e1b241d18535043e098412f82f105aa030205ac1d7001a0c5c4308bab01360a5c287850d016a325c62f843b239e3204326813f163e08ac59b82532282098405b8c2d192216fc15c40b5827e02d20a4c62515f504fe0eb8861001a0c5c0ae8baa816b06a414081a903da076c3ad827f013600340eb87490a16143c3ab813f016a08ac59b8253016e1b240a4821904d6266c4cb8487132902d60eb886101360a5c05a828d0a16143c2868b23239e52320d4c1d7013600343ad87490a16143c3ab856522822fcc130822d0c822d4c1ad80b6827f07b40ed875b04fe075c04d800d0e92142c2878757027e4504130822d0c821b244fb413f801a02d414681a903ae218404d82970e92143c3ab850d027e2c2c5d28b7104562cdc8e780b70d92117c35b8219137d04fe006813f04a605260eb886101360a5c3a4850f0eae14346188b19239e08ac59b845f016e1b2410c8148827f075c006831710c22eac012817d01360a5c09f845f07d64fe45008d5704c258ba09fc0b5051a142c286813e8573151c3ef887710322234832935f18dd0a060eb886101360a5c287850d050233048e7918e8503075c006831710c22eac14b842f088628020f9c2190c0903060eb800d062e21845d5809b052e2c8cb178b71242a317a04dc1d7001a02d4146872503e6588c05b87df0136197c42480c10b8255b4a28952314e61acc20d815d16662c7c2a58219137507ce14b80c103ae55b40ae8b2283a3114499c40c1801a02d414687250b82075c14b80c12c462ee20e4c2270ffd003614b80b5051a00340e4851727f233020e4c00d03ae0a5c05a828d039233046588c9f2ada158c59181d1016e026c0f98469194907ce10d87df03ae218414b8bb90042152c21688af16ce317a0e8c1d710c20a5c5dc8021021a08b48a081eb194a003c01a882b16e232a40c08045050230c49fe8257195a32fcae78c5e839300340eb88610ea2074419e81c9062607cc59b822d0ab245040f58a73001e004c01a882b08de357c5f88d8f174a316c5ac8d47008a04340c08281968e1e7c16641f38ea207440e48313067a003405a828d0a1a144405b80c10502025c0128181057207cc01e8267279646c46b9839f16b107ce060802503020ae405b81d710c207cc6c78c5b16b2351c8c7810d00fa34c41c442b983ae2184115956d22824f4462d8d47231e355c6d64281816e1d440e881c9062600340eb8511050208acab6802f23fa4f445d282b90a8a14e46d683a3220e1402140c75103a20724189800d016a0a34140803d07562e9c8d88266875702dc3ad87490a16143c3ab8ba5192e098c6d6864106b71b249804281816e1f7c0eb886103e62e9462d8b591a8e463c01a8263115e0ae46d68819184e41f41b0821b25b6192c16582b283e703040eb80b5051a1d6c0ed87490a16143c32f856308de0fb41598013050207ac174913f0e4207cc91141c9867a00340eb88610392074412a81ab06b602dc06087df0756197cab68563013611ac10a848d16de2c2c5c7802110922e042a5842d0c0b2d9c457448d83b6075c0e4956d04aa03ec06080b727fa02d4146848d16822cec03f8cb50f4e) (q (ReplayFast.packedGroup 6 0x24c64e1832b1261406e98c955c832f065c2fa82eb05de16a491142af84920abc188493f8eba24fa267d07908f9065e177819705d6144c30e80d90ef616a4b1386c92b6202bc05395cd2b764c944dc91bb2b6a182454984ff099e406cae7c2552292548a80dd487043e548c32e947312a2406aae6c2632b630bac2d4877b2c4e1b24ad893252b6a1824549822b03d21a4c903865d113a4bd2ad8c1972b62460490395cd25ea22740da825706195736ad894b705d616a43bd96270d92343461c85f301fe20dc34992070bda1bc406f92f4ab7708c4a65419784be0bac11682ef2b620bac3bd96270d9203fc1ed83c51a1a0c5c4388261264a56d43048a93099e077c0cb92f4ab6308ac17553e3a9ca1b1478e52238eee56d4320860924451ede5298a250f6e254a8d0c971157a1edc51b5195811e094280dcf792036386c78893e31e85326e8ca8c9b2342228a267c513099d21ee22d812110f556762898ae2ab2b2a84437828313bd558609087ca899f0f7426684cf12e50fce2f685f32a3e1dec16686c90ea250c491886f101be0fcaaaed2db03d521be3b3886f0a31551693c86e7072d54de352958eaa6b538c1664bff83f6469a5e9c77717fe4c64ada8bd3091a4ab2a99d53d0af24bb41ba5529a3360b32a93c0f901e2077263dcc7b059953fea728468a9b31decada523f86721ddc91f8644a9a7547ca8941258cba0492a67d51f20f61c3416654c381220e4aa4cc993041d02ae05280ab0035523657b86429e070c143b04e5f82de397a0cbc19708fe074c90381511e05520e3a8935aa8db1d3c3974e5f839e57540b68e5e91a3234486454678cbe466a460d45f1181513e0f6820d090f01dc243541d98165072a03d1650af2501c1bd43418db20d02a1bc57d19fd50768b2930706e9505eb129290a7fb3c0410d8e0a873b3ca47ba8ee91ee20e747b953f99a4a0bca9fbc2ab05d549de4d889ab09a224ba07ec1e301f906c60d881b3005a49da9e9c1cb012a41da9d5c31302e22c8c18751ad867241dc00d81dd023e0b9a0cbd44b03b6065c07d4bab8a022eaa0f7c1ef23c513268d68aab153213244b644c5898a2932925d24b14a54e663b7955ca70f152c3e1834aa6ef1ab42c3535f89f656ec27a4c0f8c1e530a49fc93f003604846075359a1624df29aad51f16154d364e989a31076282a99cc33703b9260e956872a898313044c15301a5da0b9491c805701124bf41be4ced867a048422f4b7584362dd22e1d27928f90f4e1e99132873b170c040839d0f3233b297ac48914914b968a295410ea21b3296fd37d216a16c242ac42110a94b6e2b186c88e931dec36487590e91211e4d5848913511d263bd86c9108e1d2296cd61309fd4aee00883948e931d343a44d119a224a42953d37d291e54f4948529b949a294c4a984d123f347e452652879ef637bc10d8ee8a4cf29443398a5286070c0c66e52658eee1caa2b2c56521594946685918ca47f17ac2f8910919ad48ae98c93b8a4474ab48ea521d8a96151c7c6521b80724f6490ac12f24174c4489551f58452532a8edd53d28e944a60799128a36b14d4aa051b1a822074c1df51a598be0b8a853c1d3214e09fa8c7d2d9027945fe62f82e6a2d71ac49be5101a20213ea881c605220539f610b8e7ca2bf1404a05512da9322932894c0ed067a1a5288ac3150dd2247276dcc691db543ce3a8875708bd433e3aa87470d9942d62bc953a99230cdc1668389192142be3ac81d508fd427637483149db31d3476c507baa3e1b22781c0a522293b662eb8c5e930b04a44c24ec9a5da4df2734c6ef25e9397e3ef86f09b5b158c3674d8f8eee19026c6c6a30425360e2ad88370d2535ce2b7856d1e05357e2c385429a8f05c40ee811b062934c63a892dc82ab00540aa476382521d8a68ed0c124193466174948e9a1b071c0ec80fa9a0f1d0cb024d038ea244fa57cd62b15f133fe006837a82f733743ad817a99f3077c0d64cf38e9a0c141734ce1807251b238fc77505dd1c5638a871e99bb03dc07781dc99af317c1664cd380a208425dac015176933464d5848f134d332e0068376998b14fc20a4cc1aaca006a65fc7750e4d32c619d82cd04fe317c2c18210995b183c19d877b2a3e0b32654cd4327e532962438210993f10fc4514c9b9146110c8ca4c978b8e32463748542990311645714bb5801e2ed263dcd830d5a150a63ad22b062a24763768542922f0cec2be911c878f245c1e3891c98df048420a471f8e3e0b32634c439087610d48224c638afa0de262fc6af0d56150a62dc1770975312630b861315264752622c5d1059930e635e86c30599055600c8154986b04948d545118a2206740c98baa970308745c04c31a9c61cba616c69526220252613c02717012ffe3a5875d0c812fc65958c371c62344a5f5d07918152f7ea8f86ca97b746048b34bcb979639a25e9d61126492f2e07280e11c312f16a1b8e08977f07b403b853505be1f7c2a14bb98eea1caa5dac0172a01075e11481d6835f07340e281ae834306840cc81dc975f47941f243d18a2a10c41e8952906992eae0aa81dc94e741d435b8a7310350abe1578542974b547c1d54b8f8e2e1d42463c6b7086e231c83a4b858ea2150a5c0c54b22bd2dee0098b2296eb010c2b78cd296e3121c1094b6fa7721b3c2ad951e96cf1bf43818f7e96bf) (ReplayFast.packedGroup 6 0xc0c59d869f85ea0b8a181c1970d3e0c0c42482210ef61a9c49882ab25b61e1a498c6a71262004caae49318d4e11bc36448499262065c34f86a70ef6088419c863516162122498c3030442190c8cb8b372475232e01c905c8f2f10a464f90428d3f0994110869f032e0c0cad483db16764bf4465893122ca47941218e1100b21e5c2bc8ec9245e51dc08b855519513b2613283db060656a4582cb3701fd24c62bc82e525da053c1bd48cb85aa0b5c692486f802a083a132c19704ca47d476448498ec2004c8cb43898ef618c48da430384c617b40cb833906060f6c30683890ef614d4aa0864687130884181869f07b603fc978804f284a4bf42f981970bda317c2fa82f51cca0b948b2858523ca090c91888cb005a32a2181c1970bda0c0c4248b6f071121262f985ed18be0ce431886370c7214d4a1292310af60b921f9c20902790e2618185f3032e17b462f822123fa481c8fa82e4860717cc0cb85ed18be0ce413283032a82199c1cf43038606065c132877b05aa469c2f985ed18be17d42ec822106720e2407f9181296e0f1429a87270daa0fcc18493c1224a459c364866d109229a4aca8a4c9093400c49889b72c5621ba1f9d329056d0e2611091fc8607065c132877b05ae0b542fa8339060652dc39383051e06005c1f9430384ca1dec11081970672532418186331e061c9a181c2650ef617ccab586470cbe4752132c2f5044308841c4826504c608b4ad44265832e088417492a704420c0c132819705d20ce416c8b0521b6167c2d2884929c6197c78e50db83d2535a582c303044208b40cb8221071202b405780bf05d2029c83b83390c8633749c094512b5e26e627f84fb0956117a3dcd10d245d0c0e131838884cb065c1108389015e0ba413295bb06060f6c97e95a91372509c4df8b3b044e1ddc173962321b655a4ad743038442065c17492a706060cbc3bb87b904420e24132819706720b5c9808cdd0c6a2c12181c197071208843dc80af05d20cd4953833905ae0c0a3dcc22107120994add819706721ee4a138b3b2466167c11382e72642123491f940d28ee51cc0639480a6430e240cb822104ca56eca138b3b2466089c173859f29ce1ee412c80ad015e0ba419a82ab0552466c2a1922f2622175ca4091190d16037c9f9521ba5224df21c4c389045608821c4c3890bea065c11082e9067203fca5b863b1a62532c16c82cd270209849f992072302486c231845f22ce048c9909608a99703fc0cb822105d22f5e1ed92a68713088411583892632065c11082e92302481c5eb938103d2532c12994d713fa4fcc90d846322ce5162a6bd4f10eee3c743c386810b69532e1c4819704420ba45eb81e92702481c98c8267260227f49f9921b08c6117c847832d28b34c849be5301832e088417495a90eee0cbc320908f28e6523a5ebc3892b52065c11082e9254d0e261168221832e0e242f685f3044202b4053947b2462317c377c203247108860cb838917ae088437751f5aa7a523a377c5f30bda2f5c62f806906720b94170923904ae072c0e181d30296509404a95a50c7618cc9e582cd0dde1d828edc5f30bda013431c942517ff317c1724bd78be617b407f9207296e317c31d91a505ca080c5df4389832e0e2405680a717ae03d48fa8b3b24712f5e1c4819717fe16a45eb4bff815a029c83b83390c8608cc98c8cdd04020b8c08f922e97af065c1c480ad014e41dc2cf945907b61a7c59d930117ae0b8c9069587245d0e260cb8b7d0712065c5ff937d2a964bb21c4c197240e476c2d489c707124c9430495b0a3b703fc1ed9207299608cc98c91daa99703fc1ed9459832e54cca4751e9865e423cae54bd38eae11f22e1c25328b1065e0cb912c8aff091c18a43898b5217d45e94197832e0e242d4962727710e262bf85c3071202b405385590b622dee2bc857728f9170e1c480ad0afe168c0f543898afe170c8f4857f0b3a170c68683892972168c5d28e1122ea065c9a645c3966e15fe1c485f50eee46ec320857f2632065cac785c32bc90abe157831287130e245bd92e5815a465a96fc11f03b949de05681eaa45701dc63082171649400e93b887113552dee1c48b7b200647a6903855925bd400e0cb838916f603fca5c863d1a1a4b9470891752699384612291fa96f72cdc1c449b38ef61b321c4c19701b248ac1c480af29962dec8f494f104aa4e049e0831302e248bc01f84fb29ae26ccb1590051c22400c7f685471e4547a6131838896f7097c1c4d22b23d2065c2e1918116f653c41c4826706220924b0295b1a6321decada86cb152646ce32f952287132dec2e19181245647a40cb82532366579498c877b2b6a1b2c1c48a932b612dee2e180ff230248ac19b85f3296e18ec130825716f60c32a6bc4fb1c12583cb1594d6ac1f38447b3821d20052dee5bd81ea925f24bc19489b0874b00640ba83a4ac0f1dec3654fe18bda2dba704cfe11eb6087470454cb84c6532a915d22b036d58168d995e59ba2525a2e1d22b27a24c6401785c2a95b010c2b78afa9ff3268c6e8cdd12959170e038804f0b853c1e7fc8f071ec548ae0cb95e5245557ae98c86d0abcb17b40cb8b6e92970c9418c894a836f29445128a53036e282a9fbd3f7061d573619392478ed2491a0cbd285032e2932ad8d14d2a451c1e3b487072269270e398961309ed))) (q (ReplayFast.packedGroup 6 0x17442348ca090771dd436543d3a54a01cc06c83d31f0a395441d8f6305ea1acc017919727a247f4ab68fa51f4e487429d8fa91b5a110c21e842b1d363e8c6d38fa09b5b55b47d4802706a6208c40f881d0f4e2264448938b1e5a094c7ba912f0dfe14cc33d43d3a2820f4a4abc65f0d251f56094895687a709946d683d32b424b844f443d380e636b41cd80d90faa4f4459b8f5d1c9e3dac7b480270c460f4a6d6c073297251dca6482650faa00bc8cb8dad262240244de92caa98b00bc6d65477a4f251da6d6d1971b5a47f2a5cc0730faa20ec7ae8e4f004e4f447b5913310461e9c7ae8e4f004e0364850938b1e4d52de7ae84391d2151de9ce883aa78b1a144c552858d2636aea098750988b17346224839a50a52f23eac2f504ca01ccacf87d52b4236aa3eac2eb05ea1a9c0399279299234a4a128d6d0faa099495586c5107620e46a1923b9e2e291a156c2ad05cd4416a2b91048fab0bd413287d52b4201ccacf8dab93d24b8445347d5a28220ec17a82eb00e649e4acf923b278a01cc175942505ea20ec93c959f299236ac3ea8c5512611f5636186a70672531461c87d50ba242c41cb920d21660b9a6d5d4c924f201cc175833905ea1a1c33f8ad3187236ac2e89545072e16148599306a78b0ce4978523b85d60bd4353807324f253246949425247635b619c8d6ca4770bd417586a7112a01cca128d29067220ec13288a7278a48ea942c4a723193a5e74b8f9905823dc28afd15f0052009c71d523b9e2e55a4231896707ba04a474f51bfa736262a6b6cd6d24760b9a852c73d131509de3e490a504ed20ee0399477137a032441d826513d120ee03994772b3e0bd4a3f93d1250a20e48df883aa50b4f44a3b80732b3e09949424ca58e4e3292a4dc6850d9d5236a87916923f551de039942528ee56844df523b805a48ec05f5477a54a0994017919727a24a168fe856305ea4a12a11c11728454406880845ea733174c2e78c38927724ec74a4e258d863892904d20927312f7e2fb8bde931f0a2c4c75441a55657c2a0fc77517bd4dd61d6937522c54ffe3be86c8a6531dd43965321838a0f0a980d0af18f5335e19c8cd6a5fb561493b52f5aa1e3ce2660c177097602546605105a20a0b32978d457072a0e4c3758c389277108c7c3492b92760a444954415882a22f2972d45723c20b3296dc4eb0365436e12290daa55714f429c85aea54f49e469d9238a54b09949235285a3b62ae47b58f630c463da2579c48515e549de9ca85252709229e4538a4c816f14fc05b4405880a12d2923c9a3134f0a4452742218442269a91fcf6d1d22110c7ae523b83be14328facf5d1d2210b47b249f1a3ea27c2919c55f0bde47ee3ba94cea3eb10dc2198f88a3d7071c0d551db9ed21adc7b651b58a7e10628d3cad30781467e8b4827ea2bf394c0128e94a21b268c5288591149d43de3a6874f0b0d081e10392b4927724ac141893a9db7082476d50db8412150a821cc5f247135462a08d50a007118c22f84e108313c763aa82e69db709ccad64a95a83e2a54a4d4ec98ed25802759c2d50a6a261a3e1c54b0f860d42712c6bd0fbe2a4a708d2390d561abc91893189aaf070c0d54b0b8ef62c2a0d4c5470351327e36f8c9e900b14e44024d37804e355a658c54128810936066824c890f07b424347058eca1c12654c02325552e862828ba0993f1d34acc4c81a6322252634c5bf2b892f5e0b68d36973f01349ff4b99809a4a92399c5c50e651f3610d87cc930f17cc918919b0b0d25fe4c3848b12fd239647288d895ef4304104940c855f05c4157469f88621a7a506cc692ae921269e091ce9077393c7b18f5d1ebe3dac87b8f608d3f10dc76d43db883e10e4759430388be118c274841884cb0134039422193aa20ec50641258cbe0492026d2850099065e5298a5112a61d8c525404d84ca01342fa922304ca08842d1830324ee09942d1859d009a065c353833929720eaa181c265032e1a9c18192691731013634f826304ca065c35383031092481c02683db05ce54f44dfd50712634bd4526404d90920134a464849832e09943538303044249a48f5469f809a065c13286a706061dec11091bb0c82182ca14869f029e052c4b1948a8d3f1a9ca1482e71c4a003c4e586c8809b065c110869f0c7201340a7942728165092026c69f0c722bdc132877b032e0ce434f86310b3a48c43ab86a7073e168c18189c705ce1b9c36286d50c7226fc2ec8d6d009a43cc45e921f173e247c26492468d3f065c34f814f029648bc0cb869f029e2e64903469f84424b94132877b032e1a9c18182e7138e168c2ce88490c6a32441e28221067224c48c0869f2bbe192490c4931a4d2258a424c19704420ce442481cb0386509c8af9424909309940cb86a70606088486f82e70f6f4864007919684cb0c0c0cb8bd7032e099418182210f6e097442447b784ca065c05680a70f6d21268fd941726f91ede181822116760bd43b7d07705c51a7e3db8a4c84cb0c0c0cb8bd7044209941818197284a4f5c34f42658ede03fc1ed82648edf1dbc1ed91bf291e065a3b7c76f109208840cb921f05ea476a3b7c8490be617b4a128303032e1dbc026917e8edf212431b82210c62467c2f985ed0bea509441c81970672081c8d380c9041232c42a1865b0cca1b9c3b784fb190121261108197284a) (q (ReplayFast.packedGroup 6 0x22822c1c37506ee14f45e0420d841a08cc7fc420d841a18e40268e6704c6083610685832925399e4fc88fc8b07160c3bf90ef12a62944192876d091604a4a168a49101e4bb43fb8a0b05920b0c14d866d0ce62894af48a5293bb277447e40d381a60dea70ad3a7201a1c04802430986125572705c77b16161d82668cf7f1efa1bf47bc4a2382a2288a106c5a9041930ee6ef826b1bd12f4e71d80e31d352eb604992fc967706949164a2381a6288a587c56f161d2b46013938c952316fc9c64a79a17e0d3a4e3c1d327a5023604681dc933b161c64849918e9a161a46cc12f0322003400d45838b0644b47f0877b0b5218c42a9859d0bda48c48a2828d0d9a4a9c338922b108d17462498a788b07083411985a922590836106931929e201342c18c1f17a5160e1069319277217449be94971876160c8dd860f0eee236423f81d323ce48941298a2b1c1123663078ad120e611d4912943a8ba308347fc43db8d021a242a14221816202a491c420d841a2a442d19370841b2a442ce85a30ba21dfc11081ed133a01dc31a820d0d76212c3a88b0b1fe20f6c4c881d326a2271a1edca910442267431a859d041a1aec58585d103da01dc4258ff10efe1d445d6954084432a44110863519a20cec85588052a0108862e88a910b3a168c3bf804d21be149c9098b3b0c8a070c98982e50c12466c146865d044201d41ed94b71c162362706cd5b2ad52a462ac8a9097eb282c9268a50952317445488d792a7218d43bf85b117ea29c42bc8577216a4eec23c9301038612a42914bf58ba22a4431a95391af216c48ce857717ea33460268bd297eb1dfc85587c904fe09040e285231ab613843784bd391ca54ac6f64a918ab217443bf8527038e539c30285b0951f259c18d8a2c933f42d42a18a9117a510463ab84108fdf1d443f742078c1e081a4c8d0db23cd174678594d90ba2267431a8991041926762d194d90ef6437c59d864522ea50a4a3386cc841b1decae186cd0e4e4514780820c932318d40f68077009a1dec35d884b0ea22c2c7f89541175a47941f045d19e161dec2e888470d4a1b3497685a329b22a3c31a8671161655041598805133a26444cf829b19323d3477c882b04d63cd2547d4d90ef6191466886090519174678585a329b21dec30e8e15224a465c8a0800f0022004c00e8e0b17ea18d42e895c30d9a399c39386a5228a4ef44028e0d151e08825fad4d90ef62cec32290a90d9a18248cd8bf50cba0a3455f8a948ba348ac2d1877b0c3a4a9c1d1841b051a17449de8e0c9e1747642ac85b10af215dc8cb801d00224504a9c861d27e6525c9be841b1c2a382c97793bd072e3832782c035232d3c061228ff09c1b3d8478282171c191006200845e9c2b385478582171ed5382e7ae8e0b042e3c02a7dd4fb0d1555ae270913caad3400ca098296aabb174c378447788ee31baa1ec1e32879551602685b2981754f4605553ba5be0ad2a99c04d07c154063bd85a30b3a4514366882b90564a9aa71d5c32a2145761e080d3243127e68ae89f91ec5533e302854298174bb41ba8c0b0b020b927f8c57b1fe1527600a8017293a0032170cc5f05c1399e21b84391d7139262e785d3074517a662a85e89b6b399c6da821b1c912cb640f86b71659532619e9050a69b15bc9454bada432005c5d645e9a0e617a4a8352a78d821aec1d587512c31160e858907308f211ec2c185e8987730ec1059165041a0544a9d504fa5be0ada783cebf204e0afc7e244c189a613342604ecba09e3b2c21a95da941b1b0c3a88f068d3f1a7c5065279a372006a5d0c145174140961938a9e9e0f1bc461c4e5f864a57ca6abce5f035526fe30c9024877b072c6ab402d877a00b403980f52b3e26fa69dc463299e117a4dfc3bd005a502c027804b137d0ef6039802d01e6502c025804f01ea00ac69d94c924f20ef429387450e8e540417a92a726990ef602685b327e64df4a4794972c360bcc78383bd114d31d60b88c74a9af1b9c25c54c58c463e12a00cf751f520af47a953d1a9da559276cc7551db146f629b91bca78b030c90752df82364b7a99cce931efe0afc7a74c9b867a04e2451cc4926dd1e5e64d88a308821e5a934c77d0ef21a3a626c77d1899491e17a82eb0efa2bce35386c8805b0994923802c85e3523c1784add95e62b726b6c209144d00b693c802c91771f7c9e243d3988a0e42016c02d298a00b413285b3221a3da2016c8bb299227941e9807301e203e401680710096143c09c82f505d61a9c9348d6d19be32e484781950a764cec22c48bba28222ea868ca47091e293245dd32f1e2e291c59b932f299222ec1e9807301f2118c22f86cf266a47f44b1853b009e012c2809507299d2a3e22f84631a86129ca0048bb951e4a5c99793d11e2e2a3c1e982650b6601cc07c80d927e629c41ec802f23fa01c483c85450a72434423f88bb0eb21402547d32f151d42f6834865f1f3b047c08d933905652a3e8a094d705e2117c0da94b89177457c8868f8b1cb23a847dc83531032208c40e88250f4e224485e88bb1f3a2a3c7d954d786720f4c03980f901e2118c22f8121005e47f4038853b009e140462a94cf89561062a65cc45072d52e67488f6d057e3d32a3bcaa509162ae2952cd371e4d402621884391d3d36b621c841f1d390f4e8a083d29943551c8ea45cd8b9a) (ReplayFast.packedGroup 6 0x87c5c594d31ab613b417781c1038627d462f917328c60b9a5c5c3dd202e47fc3bc8075171603fc28f872120652e2e10f825707ba1de42f785f724164bd4a87951f20f62e2c386938d0a4618540e382cca4170bbc842d38914e140ce4ba923aa02f17bc2fb833b291a095cad45011a302482c8b343dd84ae0f72508c29514213f360548ed38162006a1eec26307b93aa601990dd017e04541864e6b9aa24e8c96e90a4934343744c7ceb50226045466e492b9b561a4218dd20d21623092141c92b0636263c4d08283139d263e148898e925b0c644964e219d123aec7608dc11c6239ea70dc98d129933068f2953d118a53f413c4bf180724de49c8491f80724a4a3cbc7971d520b047e6479785760af47694665923e2544332879697b73e147d28df7269a3bba5d7cbc112452dde7bd8def1ede4d3477449f598be210246ec4f32c1522ee5a78d8090834f648ac811305cd19de10982e9041d0f7646e8841214a22ec1308841230223745f88bdb01b22ebc2af8b7729da0c4c4a8957b09fe2c441ee8f79205e386c735901f202227d433b807f19512fc6130855f007201d409c882902324bf427a48dd91763434420937111b9248e8428f7b1bde3ca47b7807d0a9632a246ec8dd08be22ec1308bdb08c6210427d83ff2302157c2fc92590b8e4bcc588841b240e343406c8baf211e254499c89f70d66248c10a81e7043e4c44660803f17e24854710903319f6405a90ad21502ba385a90ac0290aa23454152881b1ba64f4c70e4bf19d8a3aec7608dc10a920a92491c2eb0d4e248c17348dd91764604686855f108200e490a93710266046422c92fd09f522ee42088bb214a22ec5d78261108223745f894ed28524b8c4ba8f1714764f42a14d42911ce55ec45e866512a150a678b891f27a33a4c6abc15d1bdd2fc645d826116ef0bd4177821f2ab9237645d855f00724de409c81192b0e04e408b82ef25222b8a45dc2610abe210445d88dd16ee2fc433f86bd0d863f5c9b881c71aad2dde46e88bb175e09842af8841224a4de422a906727a20ba483595d116ed4f4673289b8a6e34e8c6a892dc989328ac99c48dd91762ebc130884111ba53b49718b7787d225d447e8a2b178123762af884105de0ce43c085f922d61f7a45dc261108223745f886bd0d8622eca148b7697e3157c732939b05ea0bbc5888c5f03ce087c9b84b7780ee08e46328b7717e126e69cd917f05dd2376624845f175e09842af884111ba26e4a7682e9036a0c3c4a88975267126e617783390f02118c0f285f909f626e42e392af286e523a46ec45f08c6098446e959b12a2423c99c49238abe07ac007845f12460b6c9d188cc9893157c420803926f24f640998113023211645888c4927a20bba624c2e70e9a55925d7c55f10822ebc7eb9200975f09842af88412b4a2ebc6248d6d1fae09f2624d0a5189130d613c81cd03a630d2624c2612b4a157cad494ed23aa09ec13e821f039a0bac18982d52b292ebe42082612b4a157c6248baf274635442e58d6d839a07140d54c498676157cad495991892087c6b64baf9082569422f81e504c2157cad495991892248c45a895123ca2ebcaa48f06ab530bd417781e7043e0ab6adc82acab4b157c9bc8fd704f5568620e8f86ab33312413d520b825e04c4905559592a255ec46d9338aaeb3de4ab5cf111c3640447a18e312055551ea768314a72309ec46282790eaa1d3c8d58117272121062fb85ef04c22104ab5821f03ce55d417787752a1e41ec5c588c52b2a582cacc8d0d01fe47ecaa383deab33291c4ba849b091e2572acac1390232561eabf8a94aaeb21042f785f729a60bbaab5c2eb10832104174912caabb4e245715501a6d604e483b811705cd0ab6462827903a60ab48d55485a8460b9a420c5ef0bee317c19c82f50eea22548fd948d0e42551c9c689e910812ebea598baea8cf4f045d88396a8770b5c16c922d2baa077296ece2525b950a619b8950a7a71e2447a4d6d9c4a0bac2c28d6ca74f0ce49488ed7076614d243fc60310fd41162a89044a6e3271c173485fa6e20b32067c0cf10bd251618c8944a4672b4c9bb42ab85562702887c32512a54256527909513a52f3e3a295e690831c8442085d9149e274c52686030c5a229c5e7954711fa443c919538da90a0f8a7f9cff327954dde1b693769e37403423e419f9a2a154478d4195833e06540ee5389a52248ac858536b80224daa9b8c4870c3527562bb8712931326244ea5301812a41e297ed3a316223cd294dd2cf20de199c971522d83ba0c2c8275049a0ee0b9a822c07d0db9299600b918293132994301862c91d723ac4c44a3b864e0c6451d4a3f864e0c6451f49b58e8a48b2332d3c115da19924c4c9b5208a107c8244665861e0c343329388930305bc25b44c79312131c4c0522d8e9a1d5463d522b95da4f0484751d9a3b20acca0987fea3b30c4c9d581cd282654ea84cd09924211cce39995f09e7f3014050807f1e7d40363a687550eb231ea5f7c5c917dd3e767ce82b4a00b15f42a14ff99cbe4a6a53cca790bc53f860268f019e02190a79ac6e709793c2e0d391929e03578c1f04b77965631940708b769df300440f39539072d36de01480231b8130c6884872a979700340ee81db019e006a072cbcb01ca039c6db4bc19ca23dd40718dee91431ddc618408b8116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14dc04d4e1da2124ca2240d00d0901379696f94c29bbf03445c54cfb9c6a08646ef4149a0262bdc0a482a519f6153c81841499ba638746f28e1f0ade052257bcaf7202954ee15e8e02a53f37bc7748043202542fe71c82c11b91404e7b78def19f63dea79ecfb91c6a085c7904f0d8e964a7a70bc54d0bce42fc85b4af7a026385c7868af71e79530ea9d9413164512be25794c2898b47e44a984c51495281627d8a04aa27544cb04c7450e9a49c422a872a9d6f3adc4574ccb9a1a46046655569aad2117a580c04d160203fa2f0c5490bc12c0658080fa89bf060c26f4d5f8e9e357a9d2c61f274958167c782bd1ea13b9677282bd1ded13a60d28eb4883313a40d94297852e4f7420c560184363eeaafac5bf15a1264639589911861376e6f78e01057a37aa6d7c0271b5d30d661a821d0432376aaf9c0190806133aaf4c1fb25894b762a5834a9c9b38ec72e82bf1c992c8e96e8b22896f218425b50058fbe4012af3c43d084a3ec2af2c1930265578e8f38cd304f5245e48b827eabb736cc10d8e469597140c28385091595573e33f86b8ab9717d452055c5a55a547c3e455bb806604e2109c487042556e67a68f5b05763a42adad14107b956c6a568eb4ab5f0064157825094631b6c36c8a3083e7152c0f9556f94d2343a880ce1d042e3c4a870d10109fd2ec61868bb121c10bce179820ca95b04bc2354e4181c239029fbcfab08563eda9bbc5ef1749271615489c497bf01d4332471d8bde1c745ef4af7842e2bda4f6c5a313d90a060e7828083e7008c0f95355843255ba5d1c9db174517fe3a185fe9e0718549bb42378e7208da42ac64d10a905ee07b817a985b01a46164c1b8dd24fda5c0c25f2b9d2bde31294ac93db1dec9aa428183820a020f9c56f03e5260e0448c1a91872bdc97645ff8e9e3c0a2fec7751305131e0118b80898327b426084c6878f17f42ff887682cf230c0b383c6a603325c97143cd8396074c9804167879a059aad6c131025e006a822cf5d1c9e3c9c6f68f6d208a3d8aad4c9c705c52fbe2a484372c41264e15a82b3023e45ca046cbef011a225a235c1ed00ee11aa108c99304213ade75b8818a01b1d1480655a7826600643b755a5992e0c4a935c4cf20f249aaacdc42b11cd47c63a291f08da700e436955999eb656567b682bd1e99564e7ad8f6d05823a42ac8c7fd2769561e2ae816ba1d6237204ac16b0129541619c82d90fbd53f648a82951575534e13a9218a91f086c73c51ad87d6128a82fc15d1b6529069c083dc80b7496484f81c1039a05d416c805b2359271682f801a92531de48848a4091bf237c49489c49d3f485c1ee442f9f563a7c2178fb6a91b4d641774f0783fa3c1a95ac1fd2569518e62c83dca86f3dc47748f7710223d3aa14cf7b0d6e3dfa597c119165d08c6118802ca83b475451353d38026460e6d2853f23054f46277948ea6ff4a4453853718d4a4bfa9a6c01326fd4c2e1218694a60b23f414a8a4ea02f4b1480b52fd8a964c1297ac0cf07814b7619b82b082ef05dc79a5017a02e57d2954c04f29a149ae3a28f1aa4b74bcc22f52158f1a06aa8d5c22b00592e8e9c78ba287bb0f74016822b07b94636112802ca24f013c479511d867625d2665caf5199543967548950a0b31de48f94fa399724a42278c4f120c53e4e06491e517313c7e06a8c249c67095c92d4227844e24e2660d2912839281e5418896940b11644cb84188d8f281c50240d5a3ca1b1a068d50501a203541bb4c359c66085c78f46c7998254f429b930a87bb1b1c1ee822d28812f068938df08d8f1b1c3bc83dd0aa641642d7949f0aee2f048f9871304c634325e0c3dd0d8e41642d989110d8a2f04b0a93c3148d2f06b0a8f1691b3066c46c49e9a6f6378a399c0e5178110262048c348d8f0f7482c86c705d60ce439946c784c61b1a4c4cced02f51b1e36380ff078a343482c83dd0aa617642d9949f12721b1435f936f0e2627a44f896151312118cac89593220539fe2bb947494071c3438b875e932f280c23146c79f460ccc37983dd0aa60fa482b822d0b66265c060893912221acc36286c71f263bbc7c28df71f524ea473f802320ea067c40c864d0c9e1e147d08f5321ca048c9354fa387ba154c82c85b3293e16bc1f4905712221b1c35f8c770c0a1c4c3718fa309925854ac95059845a0f7273ed059270926c64d895a71355370e8c68e7d1b8525862498960a12b0aec6f54409918a102479fd1ab04f13c1e13a92b49ca33bbc7d2821b1bed1e5e3cb8f069bc3086410e8de0975f33048b24a83802207aa4fad11d04fd0f7613083dc93bf2a0c14589de924737bc7bd8ee904362dda1eec26307ba157c4fa82570bb235442fc8b11118a171c5d792e31ca203645158a6f124539460be8975145639447b78def1ef6009c79f92a91a452ebe4fa83dd0abe095c6a888c50bb22ebc07f83c51cbe42525d7c3dd13ea095c2af8d51118a17644ba8e5f175e0f1484a520b88c6116408c9158a39f2cbc53850d7883601d4abd4e6b8efa41ea1eec3dd03da01dc4fa8e6aa0ab078ca5943dd843e491c1ee5033a3ca480413e83e3038a53827c3cf871f1e109c7c45017a142435a5c5d1e5272a41524fac9f507ba1de417a82eb248e4bd419c87210e1a30e430a938d0a3d23be29f91cf11dd27d6130826307ba47fc2f785f704ae) (ReplayFast.packedGroup 6 0x526064936f28b6467a052c0a501fe00f40269463014a481c8c0803d12f2087c01c81e90d5601d494981df15ea052417746aba02245649ec89890d5658244c246ab84ce04648088bad1292481c8c0804d07be43ac17792c505ce4a4459986ab1409262613393d9175a456408c8949240e460482a82ef16664c1c4be819692f300f44bc82ef27264dac10f88cb26fd25e60529207230200f44bc8649043e4f6490d82ee8c931924a4880c52b5925e6052803d043e07a44bc498590820bba4bcd181240e078c0ee80c5018e56b49ec825311461384874846105dd228e9c0920a88c33b6417340a5807a585445180a508c1228e01e80af014a097c10f81e904aa2fc44bc90dd023200cc05f92bd00ea509c1778841260e4a44b04837b21ca228c5874979a3de0bbc3a28840814b00f401980ef01ee268414081dd014a25e24bec77918610a2e145897d091627aa4bec28b13c525ee8bc852509f525e683b82ee807b08b401e428b809a0a2ca3b483983c6032c1ec81028ccb4fcc510937c8abb2b7419a4461809a26ec1ee44078aba0f721bfc62316e90aae16a8f9c82933444538403d807a098c0a4418da046403c78781f31c310526155866506fe00f401a821f042a02bc0f480a704aa06341ac929908360364203895102924a7a203d3c106261d0c23191ef09f50526a139299083603640a4803f003625ec20381e32b3e2bd4177846309c2446476c9484880f0364026925b08c255ac2038af8831b07a401a8359015e1cc4276825525324c24273841b043e085406c818d0803251494f418d84aa4a64984821f230e02bc04b804d1c36087c02680d91c4225ec2008d4b10261ef44af818d14ed10060268984855700f401a81e906b200f405782ab0cca106c1bf821f042a03642008e5f253d100601e80ef2c1e095405380af055619941bf8035043e20e44a893c112f2118c1ec80f701de013428d8ced2ad21004a8b907905de028c66e92910d6248b4aea4979a78202bc98e4839807a0954332837f043e085407b80ef08360364676922f007e0522155c03d006a07a41ac803d014e19941bf8035055620e49d682ee855700f412a866506fe1cc4276821f009a45cc3728171177248bc17782ab1a76288c1ef48398e6213cc27380f701de41dc4c4466586fe00f410f82150cca20e494c8d350e62036412a86b517be25e45f548398cca0dfc01e821f042a20e404b80d9015e095427e86b5278225444bc91311d264a7c2218f7e92f303644bd89791c4120e610f837f0cca4a6401e8215015e095498486b5251e58bc9b794272532013427b91770e8a1dd417782e7245625f44c8894d131a20e4547499181b2264441c929e93230134a3c466586fe00f44c887310d6a087c10a80d9015e0954332957515ee2faea5e929e95ef03647108af7087e291a4c8c03d06fe264435a80af04aa13f49e089512af6291a4c8c37f2c5e00f407b80ef006a087c0f480a71f6e0f643bc872b13221d34a7686df0dca2fac177904f05cd3ede01e8255015e087c1bf91770eea5574177437f84be00f61bf8fb7007a426a7dbc37f009a0f725b3c70116ce3ef2679cfb50dfe3eda587cf771ee23dec09f8f7e86ff4e041bf43cba05640bc788902d203e0f2c81443098a6a0c24166496192c2257238ac3110e9a53b49fa43cb8c4a2c3a1bfc37f08c60f2c06c821506fe106c10f8715253e404488743cb86fe1c5410f804d03d2079c1e5905514dd0f2e22f84bf202203fc1e2804d20fe438497983cb1cbe33ca83fc04d2c5e4dbc537471586fe460438a81df2bf22c02665c26b008e41fa38ad3810e2931d62a685471f75228e02689f68e2b0dfc9039181043e1c540f193c301f60cd406280c703d2079c129801b284655e463a85c3199643da38ac37f08be0c5c8c0821f0e2a0ba4a7681b50b86228c23184bf01fe0f1427384c501fe01341e28cf390e2515238ac37f08c6481c8c0821f05de1c5419a825319e60c5416c94588e2b118c25f831701fe0f148fc9207009a435c9b7871525571ac44fb50d78eaa47a41734cf98ade07da1bfc04d0d6a0f741bf4addaa8e0bba1bfd18106fe459c67c912b01fe07a40f3825326222b74a7691d521ae39ac27290e90bad435e0ef8b0095bb087c955437f8d6a01341ee837f25b253b45dc86b503d2099c56e8e6b0492254486b8a4695bb53b45dc84ff0d3e291a1bfc6b5043e013496c82e923aa4dbc1ee91d529da03fc35a804d03d2094c1bf83d90efa39ac9c686c90a82175c352939f13df22f45234979809a25e21bfc25329da03fc35a920723020dfc2e181b5071b227454a437fa3aa53b418b83c5009a1dd444a950f2a2241ec35284bf0bae0dfc9cf84f7117a0e3456e945310e2204c4f78ac3107e4f1296cd3f303c603ec10f81e726224aae538958905dd45de96c84f68b2f45dc2cb47138b664aac2a9949f2882547c38940b7816e4d6ab17c7470e9e1caaa75c97b29d54cf6ab6933cac5b1b94b15c7790e5558a6b0c870f0745589672f9179128915f62be837aac434a44983837c928b0c944a25613a0964d6a599c52516663cd2b07c21f04aa09e2259c3c3012212ccaea471d8e421c72a61c6e51771523e750948f1b7d50be7dd82bd1ea94ca62df8e16a0631c6438795d4a02b016400d5013947a50ba71ac091072912ce25983968137)) (q (ReplayFast.packedGroup 6 0x1c7419991ff13d649c450292ff099e18fc9f984032596006c80a8e13009e52ea571c4f327e527e64fc833323fe1c7493884f3152927e605b91ff2b1e4df241dc83b0e3a02dc19991ff13f249c483381b32b1e2b8c227847d26f92b8e571847d15bf00e49a349f9816e47fc27989eb2b1e1a9454a49eb89e647fc9f9483b8e3a02dc19991ff29e605ac41d93f291ef01fc6ca926f24bd237612a85d68ebf2b7c133471d87c202dc19991ff0bea0f743af88dd11ee0fa40ef80af00ce06c4279871d27e523de47b91ff0bea23740dc875f07c2079c1ee806d0092095c93d89751ec523de8ff85f511ba06e43af83e107ba17bc19980af02d248f4033916f1052459c06293c920ba3f020dcc3c5114e06e482b48dd805a1d7e13191ff0bea1d7c1f4905707c20ccc12b92750bea0f747ed89f911ed1d7e8ff81df015e2c021f0c3e111ba4c8c3af48dd93d6237435a4b7ba2d2521a4f5d0830ebf0ccca7986b48c7f1ddc31f41afac5e363a05bc333016e046c3af81af131b1dd42d085a71861214e59b9490835f0ccc08d875f02d643e4a7981af209615642d58579277629c23f6d04905dd1d7e2aa811b016e06bc19991ff0ebe1dd42d086c510a6383c884872f0fda02bc05481a522e2415c111880519b21a148ee86bb0eea1bcca65897506b91fb63af877502360ccc2aa80b70b4244243978853035e47fc3f6917120ae1b141338cd91c911fb60ef87ec8ebf15540d785ab0af215dc19991ff0ebe26348339474931b13ccb09475fa3fe06bc05480b10aaa2dec2d5411b816e06bc19991ff0bee17bc08d87210e2e1c344c683e920ae0f8434b885319b21d7a429c67d10a526360578b3720c6524208dd1ff0236077c05787ed966e2c0208dc0b703ce046a1f0c3e1242d046e8ff81af0666415c1f485ef0bee02dc840869704c6046c2d08e1d09e63f04a068223045e095c8228fe90fda3ff47fb93912b35046e19990810d2e47fc0d7905707d217bc2fb9521209615ec12b92751f820adc08d8bff05650d767c28fa71d363e6c014915482d71d14ade40b79e0a156405b833309e605ac1ae868529e62f3c34b93148aaf0c6487a40b7a35206bc8cb8011002602dca6d8556816f0ccc05b8797839e47aa05bc1af016e1aec19981b30e1e1c6439082cd0c0a52c4956455786660d743ba85570e9a1d543ac86a326ee1caa2abc3331ada4b6c0b581af23fe1dd43668697266a58bc5dc94cb0dca0f0c3b088a707be1e5a0b5d1dd2396155c0b547b78e321c3c3a894ce87c30ea4ac3435d835e16ca151c0b106b906be4af8f3b035e3c1446e41af835e2cdc15141af809a47fc0d783e125061eda151c333041a4f8c6bc935b035e17d4199804d23fe0f84a739264835f3cec199855912be06bc5ab8d6c835f0ccc79d860d035e13cc4c682a30ab217d43bb8e0f0b6254e42bc83c315be43f413342a38ab217d43bb932529ca4f8c5dc89eb23fa0a8c10641af8c1a17d43bb8e0f06661cc4397960b0aaa44244c18579035e0f0a79dd1a912bf08b44af4f118d0619f43c34f0fa9ca53c25c2c09b0ac62e1276cc319145939fe177948105e9219643283529cd33e1caf393f69c433dac72792a51eb9386e03f81469ba75504a76447788ee077269dc51d08c534d6a1d8f9c94cb14ec29b8a651b4933863bb85550e1a17ac3188b8f299d332e3118a7888db3f647ee8fdf08da3f52499c21512224b14a96813d03a624cc2ac8e7f0b6124ce026877f0a4e24cc4724cc1a8364a425f5d3fb1f452f7e0d294c8975b12a4ab04ba58d4a0b344cf94e896e31484291877f07c52cce1ef883d07c50f7ea9983de868f0a441a34b0f87ae43c257cc02d01fd2bde016810295eb06944d04ae7a3fe498256ed4c707b90f3e19e95e5079d1fbe1d187ee828f009c0a3925e94ef01344534a29a19e4dda510c57319951c2e3b4870a941f41b47f6841f1ffd28163a3946c93d718d41d1948293c7013446b49978aa62e94a9049918af23cea4c6c60d15cd262609087ea92f713841ff960d0a461d349e74979866a13f484690a11cd1257e111822f04191c5638185e68d570cec4724225844a4b1234bc5f507b9192687990028abb0db423f403d807a37f2278c2470a4a225a188d1531e790966880821d0432374a052d165198100f60ae8ea0807700f401d804d28c500ee01e961509e203fc05784f1014a00f401d80ff00ea097ca89825f0066437408a80bf012e567c0268259097e25ec4a88a4d29d61dcc0c7895e84b301d44cb90dc807713c407f80a509e200f403a959f08a653b4a88950b007604cc08a84b914d202fc17486b3042a0964188895129d640b47bc902b0b32220c10f8255212241f478893551e85096612c855c89e31a5c0ef80af160200f434b80af2302481c32494912bbe02943598215009a53e4355821f09e2338438a8a2b14de2dda355c697014a00f40d3930c8d2f00f405289a10d561a5c10f826727b22eb49c0915900ea53b4a899565241522069ec85c28d2f0c5c35580a5007a26848c08075078a0ba402683df043e4b149c093d904a653b4905855d062a12fc27388950d2e21c453d8a75141e276451486030ee22202355c0a5007a26848c0807508364af41748215009a03640f190550efa356c36491f329da1a8c350845316e241bc0f491590b860abc4a88a6f253d) (q (ReplayFast.packedGroup 6 0x73c64944a1812e114c58386fb039e1d4c3a5833b04be1cb425089ed0d8e098c3ae8d9b19660af4687475d864e346c37e8d168943097c12a809708a62c1c37d81cf01b212844da875d13db324c4e8cc5d057a31923aec23900ee1d7465b8c99185e38c458a822b16411d7611c87530e961cb44e8875d0e021c0c67a83dd1b51274603b8c371a26330c7188b1504562caa3aec75d057a315a3aec077066e0cec3ae49b58942095404b8453160e073c03b8753066e1d2c19d961504be1cb46308cf5198630cc64c87010ebb09ac17c89d08943114c11c84a12c2a338a250c07719060954625826b01b236442508b43005a08ac67144538eba4d74229475d839e1d2c3ac91cb0d91114e0e7934529f207543a581c70eb21134229847d0a464df237dc75d0e961bec471c2630c811beeb0a895f00ee07b4016820c839f1d743a591cd04c6073c4af8640839f098c12a825f239a1d4c3a581c7039e00cc37d822d11c6381c057934908aa148c78684b921ca55ba471d1cd0df608b488e8c608df7238cab6826304aa097c19c906b00ee0cdc19d8cc3193233a46778c330df63182471c26304aa097c03b81ed0ea61d2c0e381cf0066238c06c80af26924d9484185231e1a12e48728a692ae9238e03b81ed239a08cc10a826304aa0ce4835803311c6322462e8c29191a15bc2a385bf26920bbc63e86b30cae4aca471c07711c609ac6298c2f189e18941448d5291c70ce419d88e100ee238c14d8b21197632dc2a386250f99238e19b833b11c6273a4bcce151fca3f7c37e8fe29267086c8498d8084eb090c13a875503ce48e2369d04905ce02b490341498026005c0a4416d866e07040e6816d0da5240e0138af09203156c6708a0290d7078c5d691f290b3032457b48559dea3b847238d371dd51d9e7a88e95057e3e3a157c32d055d1cce1938a528ce305b494d830c8c6f41ac55b40d181a24b82318c03b05e9142e29a8d34897b2bfc28542dda5be0b7493c904e85bb4b7c16e8b530035121657f917288b3156459b8b4882ab0554045440b8e8a0b6459143bb87fe138498b43b9a50221aa179c2f30efe149c0e381c1242602342f985f50bda39aca8f83b909fa102ca1583ba881719742549528877717d427e804d0be617b4a8f808d16de0eec16684bd0c1a466c97893a12142197c85d914d12a225e43998901090a240a1ddc08d1a0d0ee6179808d0bda17cc735877f2b9d0bce3bf8527038e070c909804d077217cc2fa85ed1e36403490483bb09fa506491892950b0a01cc69282f28777102c2549004877329c427084bf0efe0234323860b0be60ee429381c104c2095cad243b9811a1dfc5389519242601348e385d912a22774529924914950e7e79a81cd04fe42348ca408d92be02321c4c85908b109964da8478811b0ee431c86370c62154c2f6839f0e9a02342bc92310dce1d5c5038e12811b0ee42f6839f04ca17d4026808d2a9223f45298a45149a268c3b380bb240502361dc86390c6e18c42a983c1077607140e9808d133e1b9c2ce937c84cb09941dc85ed073e1b543a685f50c7218dc31885d92aa2484c29384bf038607141e0904107120c5c9254389805a17b42fa86390c6e18c4026838904ba4a844ed9219041a0e744a889ed27f10e2647e8e5f0e6509962fa86390c6e18c4026826511ca0e249098527038a479c950922504b62544072c0e511f90e2631c85ed0c620ee41cf85f5270218dc2a986710b3a550437387570ea20e249af88eb08b2291a1c4c5530c7217d4132804d11ca4b84aa48671077217b41cf86310c6e55043a895c30eae40fc47e83892a5e1d349c0893310aa4a8451580e490ab09cc5158e19201e406480e8fc5204e40847a080230102044442a49338c621aae85392528ce30134472919d1266525a1cfc6370aa60e7c30291450b610ee6026895f0c7218dc0e3852703b20cec31883b9078255244728c7687730ee403b81ed158a4d3c106800f1bc10ee62fa804d12be18e431b81c70a4e07543ac8631215e42d423e92310ce2506420583b909ea1aac63b8c8313e214545314e138af253ec8d8899e877315e42a98359242e003c9d8837b2832074c0ea83b9077d381e0268075015e100c85282669b5f156449c4d95844624e25bac1531e3d2d262d9919d0419278e07a9126845308a401647a385ee4cfa3cac7951f851e6e90690c11e3d0dfe071837e8f2b4e043ca8f590fb6381c3cd8fd1043a098c731801f01c23f2c2a589e3043e3bf43d18b7493c7278c1ee479b8f2a098c73187db1c0e3d64070822d22820f7402688fc8f2b46ac7038fd31b2a58547e885471b5e3f2c8a08795042a3d6477e86250ade010c3e690d904d6222c79b879b04aa2d247314daf9fa63654b0a8fd12356381c0118dae9bc308b48cb4daf898e3d626caceab235605747034cd98a9e29e2263c6250a8e131c2978a788fb72da40268adc8f4718741ee4281a57a0124007828103361402050c07d0fb61e8c448936301420c8c4194c7b845600ea5ffc5bf0b7a3d2a5e7cc7b0af92b8e6f08e3693f30d3c88f8dae93d716fc2de8f48907700a40138e448c7f3ee46ff8eb71f2d133e32e844f0d21100e38e80b7066647fc41d80af016202a44fc95370c7e2b8c93892ff099e27ac20193f293d7006c80a804f041a0fa231fc0b713f254dc41d80a90162) (ReplayFast.packedGroup 6 0x13422688d688a7023476e444d843e3ae218dc26906350e662a7802314f216fc12a8e8c871b0e340188ece871b3a9459b8edd0a960e6476f8625089a20ec12a8e8d071a4322226cea5166e3b741cc8edf0c4a152c1a78a79103614bc3c48595042a00b21cccb371dba152c752825704c63a34722883b069e206441190910f4e4e2c06c806b1d0a09ac24f89d31da2405c13d438d911a424483e8f4526aa09a4aa58e8486bf119c52f42e38efe5782156c553124216ac4ea93a285474754a6e405591e63054024804b034101460f6807713b6014402a81a0850300440448176844343045df92ec83ef074c1718cd283ab4864106413f99a22d9c679412f8bae403201fc16703d2075412a825f006600fc097897509d201d4949934705460a0409f41cf8862568209fca47144a0c6492b412f807e059c097821f03d20954131825f2c1e2fc4462827b245207140e9865d167628143479503071900fe0b3812f043e07a40ea825504c6097c019803f12ea583c8f28bf1055a231413d92290442073422a906b0cfe43ec1cc81ce807f059c097822b043e58540f4821504c6114c01f8dff1f723bd420d813f23a2115c2268fb51f7a3ebc38086b70a92193447a88890cf504fe2b7921d1f1a22bc02dc81926d2206a01fc4530836059c097822b043e585410a825504c6097c0e38033007e37f4779805b0596118405488d91f2a20b490887d3104204fc7c58023228504fe22684671f59016e097825508a6098c12f805a807f114c0b3812f04aa098c12f803f00b70bbc75a867129ea28aa01fc5470456087cb0a81e9042a0954131825f038e00cc16582e908c206940cd80a924e656b446c9481019e00fc02d856f03ee04fc3e88de31bf622442df871480b741dc2a38ee11dda3bc42df856d0e060d7c02d90491dca58244dc435f8c96433209fc1c704be098c12a8461015200cc46c82cb0a8e106cb0a856f1b021f4c3e78821115e0d7c02d864b1dae04fc43c85bf1e551186420960921c90d7e12a826304be071c01981a5032202a483b904908c21d143aa960910c2340c2269604827f0d7c12a80330a8e585412f93d90152016c32585410cd24f9432f8879072e27ac09f8bfe80b70b5c16c8cb900b6357c971445382ce04bc115821f2c2a0954131825f012e3df47bd8ee91bde151c22993d908da0b2c94d446d9ef615bc20d8d810fa624cc41088af2262115ca14445382ce04bc115825f1bde585410f81e91e9e114c177825f1ef63ba420d8097059636043e98821115e42b48984453ac2a097c7bd8167043e3ba42b782631efa0954794822b042a1acc2298f7f0c9e3ad420d81a51ef21bdc1b088a888a7115c5bb412f825e3ad216fcf7d1e523ddc7b98f791bde3dbcae088312b9104be201812f05be095412f8a2b2ba2114c5c0412f825e097c7ad42df825e097c16f8f5a88d702a44a442df80660b7c94982df04c6097c22994f327b1114e08b81670066114c96782b712a202a4a3d445382ce07a412a825f00664f640c880a9253652b492c904285bf04bcaca428182da0c32097c1d5025e3ad420194fc8443066c0d28033295a49cc79f412f83aa25d41108eb500664d2412a86f323ca097c0d28191015212dc8418861025e52b4140412fa1063cfc097828188da283c812422184c6097c75a81a512f1059e8e681d504c6097c5ab853b02ce41bc75a81a50e620bac4bc88df2b31059e5ab85372282473412a826304be00cc0b3822105be0a04a5693d92b4d0b7e0e380330e9a05ac16f830f1d6a06940c8819b015252b49689499268e44e4515846c876f008c263422182ce45048d4802d239a075412a826304be3744110875504f625d47ad8ded1eda3dac7b48f5d0dfe231a110c22110810a06019929315b61dba0b3c1672b62059c17a86a70d6645048d4802d03aa095412f8033108206940cd92732bfe3cfc4ba83e920ae09de7288bda82cf0bd43538b570a7614e429b9141239a075412a826304be071c019929300ea56ec9a38adb272654040d281910336574408988cd0e62479425b86f104ee1df4475816707ca236ca0041d583aa08462ac895f16ad075675a80a9033606441db81d504c6071c01993190ede0a040168b57041a14dc1084281876e3ad413194f10c86114c201819b034a097c0e3828108d652b408c833d0d1e304c4bc90e90cea2ac47fa900709324002140c1c704660a045c94453876e098c3bd95eb006616a48cb43b784c6585498c864303aa00cc75a80a9076e52b482482ef05d64c3ca229324876f066c0c882632c2a4c64a788643038e00ccadd8c9b2726044c145877b2bda0b341db87f885170bbc17a821f2a0107560ea8117038e45640c8819b015211ac286820c83ab098cb0a94f1022e095412f803322b24a4c0d292e319be0adc847853b0711073e8ac82ef022611820e3c09706761d640ea81cf0df6114c11c8b070e5a095412f81c709420a2ca3082630d8e1d2c224875d08fa23b2363c2550ea60cdc19d82632c561d2c36388e712a219e468d474b98ca324c62e8c29191a31c42a882f90dfe2c7a145c25f0e5a073c3a982632c561284a1081c703aa0cdc3ac833b0eba11f44a8828b18c9071e0e3872d0e960694291472d84be128437d81cf03aa1d6419d872d284211f44fb875da68a4ccc1168b148e5b025c2298b0713a2)))) (q (q (ReplayFast.packedGroup 6 0x27544708d1317c21e9404b8b07057632da4eac5d9046a0a743d28097160e330c5dd82bb19311e96133829d84721e9414e825f04c2094c4ea49dd91c230ca4eac8e116e62eec6198cef025604a469b49d1811a25d2490cc6111c308b499a429d8f4a0a74b0a8c60853b071c3ee937306720cec2ac82612c2a449459b825312be23845b98cef00ee3264619829d164923fe36685aa8fbb2cdc686429d853a4fba3d2c23911fe009c6448077066e09841298d9f189e153c6e287dd21221e944468c05268220ca47fc25f1729165e02180230a9615bc2cb48b58b7e33623cbc3170f2e25123cfc2152a5506360c68f748d1b450434b452b8d22533461c444b88965012216d32d002611ba205cb5704cd0d360b380af27b10a9659b822d22820a941a6815d1c510d3659b822d1e0a0d346dd82a50816378400e800f0ab237fc34682531bd201f445a86c5085a3014481879f0a56424411e8269243230ea45acb37045a3c141a68dbb0d1a094c6f4807d054a102c71c85510886240a346cb37069a585470f8699217d10b620d842d0d221974717434d82ba0a96205822d1bc200740078f05228258542ac8b371b923b3472182a51d0627fc90c868d21b63a8c070809f0f4e208c83a834d071a197447f468d9bc2003c1169615054a3a0c90c82691e0a390c8a08ecd166e37247458ea301c24f32152d615054a1a641c642a5ac2a08b48a08ecd0aa219b459b8dc900863c147218ea32ae2038410b82a4881708b47829615166e102c6e48e430d1a0384751468dac2a102c1169141166e37246f0801d0ab23a8c3468e830086085c76680651e461e742a88823071a0d34362841b280a23fa346d61508162484745822d1bc2003c90c94d303921a3445a8ec3125305f44a24921845a3c14346823504cd1a361168f052c2a102c72191411d9a2cdc6e48de1001e094c7518e8b01c24f34134826b24323a0a205c40b057e2cdc34c89d4881708b4782855913a2102c3ca8e6112421b140c18fcf0e4a35e4346440b845a2cdc99a8de100263c142ac840b125227560ae8e38925311bc1979622881724a42059035030239da205c40b0cbe588c38c870f059a466c88149d1845a3c1459b89d1030205746dd49d1966e27440ae8e1e93a32cdc4e8815d1c092746129843b0cda58541168b371bc2004c008800f1e0a45048c1815d1c5236ec6ff8de9187601f485b881921221fc411e8e2d0b6e56146a189e09373397ca61894491eb086c47a49b581120eb405983df159a0e4a4d0c3ad220d265e116927c931f411ca624979843654c2494c929030a060473a49299cda060c81649219f8e06047304919842e5172488c8e5027a2442479c08d29b923b6943929e8fbf4944a5e47c5803e1f12313c62719b11ede30182708e5f04a419282c88d5b1ab42d287b718610da66f68f5d1ebe3da469180450ada0da2038cbb500e104262a191090fbe1cba020c07d0a9e1b742df817f003e431466c911f19521d9440c80db21222214301862f114a06fc0848041168d23ae0d2898f11d1237e4c790508563072c0e181d325be0b5c8b982b091b7071c89448d9811a2dba42cc859238923460e38af4919b153c86548a18a9624623acc3371a8d1d4e00995f2880b14fc20246ad811a22822bfc7790eb1102e3aa840a8abb1ab42ae417582ea15fa2ffc7530bfd101e2f98406918f27f44dc48a985b23aca444c555254d21e601988d890830cdc9d5483ba15e4822202c53b080920ae84f94668ff3071c4d047d18aaa20aa3e7d09906cd1dbe34295108ebb078c27095028e9747fc3a547598dc62b5a3a5c1df015e100c1158b008e5b05a48c0472993ba013453746478efa1b446268d8c8c8b191c04686448e2b18341ef46fba9e21ddc39486810f0d1b1e1ef86428ce3086caed8ee12bea3baa2fbc60d0bdf0134aa445958ed61d9454243db80760baa148c0c9233d046eae585950bea293c2fb85ef0ce20a445378295134623f408d80c9224214fc36f826107b629443ba95c5283d0f6e2498491149a291c1ed89288ce309847ad45958bea16541ee8403221d16561f0910e823719c408d85948ce317d452785f70bde29bc14a833b11fa2cdc06491210a7e265c30c8263173116562c485f5149e17642ca961f13a5046e08d910e8b2b046c2c485f5149e17bc2ec833b221e50d42fd8601132e29142bd92c48acb0324890450d88fa11ec2c083788933514c6a58a7a88a737f40718fa4889b1dc43b48aba882b106c20a4399a66e08ca1c6c38d09323b7c75283991dba4e04229439987322cdc6e58ea5089a085410b8daf1d09113659b8dcb1d4a4e0476784991dbe153c2868e4501c21132286c55916ae08b475c44e997fa129c2a090e9082e306409044c7a6da2d3c88f44a18ab2365202ac0f500a9127e1d6916289330e649c083dd1d7111b62a5844c88c3001c791438d871a372a226cf23000e32a21ccd3810c3a113476f8ea5073239141c68dcb003e038476784611d1a094c76283991c8a113476f854f071a372c75280e10c3a27e4411881d0f4e224404f832b0bc911862a788d0873315941cc4453876e3b3a1ccc44d1dbe3b3c1c68dcb0c3a0e62226cea5089a0e346e5821d08a5113622682631c8911361c68dcb0c3a3a94070844d1d0a010c0468edd04ae15bc57d8e8c889b0e346e58ea501c2) (q (ReplayFast.packedGroup 6 0x208c40f881d21221e9c44c88910602523c9ed91cd1dea16ec2ea95db0c4e4a1c12985491dc22154338800b15b243543eb8885106618843d68efe8c4f1bfc89785e50a66164433d45d5842a0c04a4791cd016a086c12f834d1dca4a1a2a4c02304a63b845a3806127150c060ae80b482b3056421c948e82b308548e684370b7502d610a91411be202d470091cd291e10e46fe8215016a380499680352bb64734a4791411be2152c0ac8dff04c2095c9438de3030206a603e890282b337f410a8dcf016a380499680352bb600748e6948f228237c42a5914b1032208c40e90910f4e22440ac928704a6378c69b87d7152222149c588330352060c36d915101721eaa0acc215228237c48a588230f4e206483e881d265a0074009854b0ade2c740c080a1196a027c003807900f60aec6f59069059607e418085b904de1f9c0ac81be8603152c5688ccb0f521fa205ac2151bfa45046f8866d0a92523c22180b5002600d4aed85d51bfe452c313881d0a66192c327864d112237ac6fc82b705ee1f5c6f18301225e4a1a2eac66d0a92523c13085d48c4f37f43368549291e02d401a95db042a373c8a08df1088615bc8a58627103102d610a91411be207ac2af8dff016a36cc12a825f1bc64a1c37f9328816b08546e78dfd03d6157c6ff91411be2110c2b7914b103202d4313c3611bc6094c2eac2c1250d02d610a81eb0abe37fc8a08df12296206440f8899103a224405a8df90a66193c8978deb250e423c12982f70fae378a2a4c2151bfa45046f885bb27b6477c6ff85d52bb6452c40c881f103a226444880b51bf204643138533225e22dc9438dfb089204d205acdfd0a92373c2b7864d016a378c12992870dfe19ec2c885e48c4f08546e78dfd228237c401385490ade1adcb019387033e342440c45d584be0d346ed45bb9c02580477b4597848e006a1dcc1ff192d0ede10f8a6503d50cde93f8201066d0ea612b90ab0e510bfe08b88e883b301dc019855f007e076409c807503360cf2082c60d25c24572072c3a9044e04146e0806b01c909ee35b838c81cb3a4c0728ec304f63b043128e7b0432153c17f8e8919ce220c19dd09120fa4d5217fce931cf609ec760856f01ca3b0c3128219184e095471e42a78a86094437495ae84f70cec082c0e51d863a4c08283b71d8104162ac8e9300460394761854f1786447c40c8823103a04143d38891077238f407087c50016027c998938b04f601ec03c8ebd1d1239ec2ea857b0a863ab43258de1001e27fc0e482cb1d4e0a9c0ad879123861f040df87f7100e0b2417f85bb116d0ee601a8de11d5909ee0218918844f4e0475d80e51d8609ec1c682271d823a4c31283b91b82087453943b980ee09ec0168c7b1d59089e7498b371b8215640728ec327023aec2a7804d01b20ee471e8ca9000e517410b8ead044e39ea1dcd3811d762cdc6db80e51d86153c12a8e890b7e189c75f834f10324244394826924021fc487f8ebc84f70ee413d8ec12a8a08b4756427ba7023aec0728ec30e2a09ec6e043b98d660ee43898ec10b2e370438ad56d1d59165e10a93811d7603642cb8e7b043e3ab21dcc56323fa37041dc8ec10e271b1475643b981ca3b0c9c08ebb04f70edc74940e581ca09ec0268add1d5903967498dc101ca3b0410e93811d7609ec06c846d07710ea69c08eba81cb039475f86390aa6046c2fc8e9304f6563439440e581ca09ec02683dd1d5909ee7498729260a183c13d40e5878a3a4c4dd83a9298e039213dce9311fa1ca413182571c7a09ec070806b1b810ee61318e3c873b310c1d784e307bd0cee59b8dc0867301dc2e4863914020ab438983dd27921684514427d8192090413e874f04990cde124824720850be6197962c85bf090418681cd07710a762b78932849b0904126831302e2079c00d827783fa3cfa0c6c6c5291104960c6829d03b200d498881d3039a04942b180cb01de071402682770d2253844534277806a4c440e981cd024a032c07781c5009a229cacf8d5b227d063614e803503b24c440e981cd024a02bc064825504be03b40779381139637840c686b30e5209da0c6c563227e1a44984841b128a063214ec07704aa00d412f80ed01de00ec0f580af0a6e14e4aac80770076071442c80cb0192512c394863113720e7211cc7291eb5076603b80352622045c07680ef018a07140ec8239007607ac29b885905d618c435386d2847300d40ec8de1019209549888117018e03b406c89cb239a097c0578bb1042a01d4841841b0e5210020ecc1d901921ca20ecc0352622045c0ec8255006a4c4408c8117018e03b406580c5039a097c703845708aa02bc5d88861128a0b7a0ecc25f2b31071e38a83e880ef4e040ec8c61038e162414e81d900ee071c2b7823906722c6c10d935725150a76115933c83b30cec39441c784720a740e3892103b2313c12a8b9506760cdc9c28d691a26095c6cf82f90de624a447b42f9853a071c49081d9066e28ac68941d993ba09543ee833b00ee07b40ec891112be25d20e3c2f9038e1e9419b88e10f2e367a470c8e119de0cdc3cbc2630f2d0be614e82f8838f0a740e382f99a26238466141c780ee0a74490826b26e6071c11a83370676099c4e88cb705f227224e8c1c706761f744e84921924232223d2c235053a17643d281c704cd1e962ec8235053a) (ReplayFast.packedGroup 6 0xc540b09181012e062217bc275016a1ca43ba951d05ee16ec2ea85e5865e09f22eac0770e5203244a28a3528a6050c40787b30ffa4c9c169805d07b61b322ddc6830cfa15922d3c29514690bde39480b52a3a4c1215cc275016a1ca45048a1f065e547413e8a1111e1037606e82c304b30bdc13a8729016a547450888f114361dc409482b9097e416450c848f0912284c12c8a1485ef282c17b80b50e5207ec1438cc114a204a43b6848b05722a9425f8295121a124c82c8aa2850f07ec402860f051e0a1c2d28c5e85870a6c18f81630252050c68f82c305a21cd41a142c385360c7c3fd87f50585037618f816305ee0cd42d38abd04ea287c14d81290286039468f92cf285a11340268c9d01ba245213ac0b50e520ba4353924304ea4c122d3c2f7066a0c7c05a87290d661db41a1880f0ffa169c50f81fb052604a424580e517d62aa22d3c29b276909d695881fb04ea4dba0dbc0770e524c1406480b5036e524490f8b9f00d205a4a938619084a053449841b780ee06dc9878729016a4c142d381df01925244057885300ce05a494b9215275e14445d581210b733abc52345a7816a077c39480c925621e0c98584bc836f01dc3949305019202d48969491243e361c03481692a4e06dc958824320ed06de8ff81b68a932864487896d156a200c51944dd8da2169c146424d8dca0932267c1e109de46449398ed3036512f625e87292bbe4c1225ec4bd0e5202d420184cf12be08cc0f681fb0e662fd2267c077133616a4aa196271b06581a25ec0b50e5212f44cd9543261e4b5c1ef44bd907a44b225dd1a11569125e17186c688b302d40f3895f0e52183c147823303fe07ec0fe863b04c248c425e81b6887f10fc54d444b864a0c644b78d63146910fe14a890a884b4ad496443fb85ea08321f7c2f508b102d64d180b5134601344d3434d9b0607c2188c7770bea1902180cddf07bd0a4e0be8075025219d4347838c851f17d498c828780ee17d43bb95350c810a169a18a931cd509b6306932484b31dd434280770d4a545c3668b370075086603b928483f301dc2cf808d0eee123435641f18be617b43bd808d20f5076603b8605090e08ca0c2c6f30e2e1c6438d8def03b236fc0fc8dff1bf637c421f8185211600a41a9881f10ce137424b881d112207c20fcc7750e3637bc0ec8dbf0ac2112c0fc87790e8a0aec6f5821926b241a210cc75326f907e6348865f2129076684187750ac6133c38c87170de637c46fd8df9084a37fc845834b10322074426889103b207c685188330bce37d46f185b701260e5a0eccdf9092e4c5c5cd8cdf1bd506a625d8a6882cf0fa48d34159886e10e41c640b5851e23f2005c215005a002c0f880b5004e05640b381d9043206a413083110c4a2a441298dcc8353002c0ec821903e2152c0b38159016a009c10a825903520c44312914b15a24ef440c881f103a2a442998dd7109a22644488dcd0c4e17945718703239a4cb461a8dbd00261fac6ec8fef07f506a600581d9043207c42a5816702b202d404b821527b6095c8c281a91b9907660b38159016a07c41a4800b042a37440ec81f919f60f7412b90ab06920f7402688e483f309646ee8097042a452c40c882320fa1e9c1368ae3239a4cb46e39199002632d404f8007050a0a4c56882bb0a5e380c0fc82cb20d109b68a5881d1122208c3d3881920fa009c10a82c1218e44bc15e8dc705260a1c2978e03224a027429d800720de0b2c0fc41d98016059c6ee8159016a07c41308311229620648488dc504a6379a0b3c15903e202d4005821d042e03840b3815d1d01059e013821500724f6c8e68f2115c6452c41187a72716027c771817d04a6096415e80bf1df505660f8800b042a059c10e821708720564740416783e2002c0b381d90872371a0ecc21502b1059e0f8800b042a086421c8dbd02b3473421b8ae2816b07c4005821502b202d40ec821902ce36c42218035265a2b8a0ecc0b503e2056420d800b042a36e401a932d16ae2b8c0ec84431b8d02d605a81f1801608540f8821d042e450478c41f1801608540f88219228237520f8c2152282389a0acc00b042a02d40f8825902b2059c6dc8dc7239a2b8c1a6953a82cf002c0f88259042a08646d88dbd04c6059c12a8311009a02bc3128ea9129907c600581f10432097c6d841f184be36e20acc0b5001608540ac8db904c600d4188932d15c6095437f93291bcd056605a800b0a9608648328db1103a098c448825506220fbc6e640b580160854725821d042e098c01a825f1e263c84996825515c63b8c37f82bd0b7e3bec1a68e171d01002e10a80b52282453c00581591cb2098c12f8255006a3ee49438f2f265a16fc2dd942f0dfe0d3470b948e82b3002c05a82151ba245040ac8fb907ba01343cf415983e24a1c05a800b1de6010c10a9141229e0564011854f22962064411881f103a41f43d3889911220284136948f007244948e6853b0b761bfc89785e5057a14bc29985b91eaa19ec83781170ed60b2c0fc830101c6226a180c7a72172027a136c181156507c60058ef3016a08548a0914f02b209847dc914b103a224441187a7103242442a780431916008c1298f2f21aa1f5c2df8885152220cc5a382f70db609b40f88765020e425c43b86530c960adc7aa400b816a08548a0914f02b2086c2a588af1032))) (q (ReplayFast.packedGroup 6 0xa1e03b835a84fb01dc19e427580ee0b320eec07703b9037e06f83ff298107568cb800f03a909762608aeb09a62b942688ae080e300bc0384259863e0392126c07701160942113c993138108968b4920081af01dc9c980d71935088e15d82bd071906de3948c4882e317bc453414991b600b206ec07711bd02d63948171029202d406e81b703f642acaf48257092d06de03b872902e202d406e81fb1ce2074c402860f0292167c2d2917f0a86175429a40dd8e5205c430780dd036e12f45da804d016a079c03641b782920bba0d4cb8b07bd062619994f282e31ca405a80dd036e05c4982414981ba02d4394818902e206a40a480dd0e524b9ca7e91ff1ac6126418c844b052a23e20d4c149016a1ca4a8e824d145644d4529418981ba02d439482f7036d05c6064822b2921052603b8189101a22ac40787fd0fee037405a8729028605241128769044e09640db81a90192077ca4880af10a605c411182d300ce01a43c68a2b2c2e12fc27293ff14621c220d4c43f064e04ac33c81a9058d096603b82270312052405a87292a860d344cd422780ee08940c48149101a22ac06e80b50e524c3c113860f0ef6550c4cd9627049a0b342ec8a2b07be1b5438591e5258a12fc121825b04ba07f4ad681b2835303743948299053606a419682de844f1ca405a80dd261e06dc1119304844b06240a48a5284470324a488225173d0526405880101ba1ca48ff83331ac61c743ba8e0f29ea05245198557155505260a4848f152d05264058801091e3b6487a8a2c81bb052406e818984ea282a06ec14904fa062402680dd089a1ca4111822704b2058c1438a1f143a4bac50a86db26ce141c34d8813101606fc18e8801258d0a1e0c4804d01ba09f42268287100218aa143c1890e5202d40fd9187046a089c02680dd04fa05241118259249e0ae212cc44d016a1ca44b78973128225c44b495e90906141c34d896525f2202a113c223031202d4394822703f6461c1208a37091628ba113c223029228742458a148447052406e8189016a1ca4113822304b209048c381fb1282287414984930ec628641dd8a1684b302d43948947146e28249b381fb2522203c14c87f702522f1a111c227029209f40c4804d01ba113405a872904460d0c4a0880b03f64a4440091a3230d088e113814904fa088c0c4422781ba0ae2111c163016a1ca49b3881310161ef4400913b249e08d48f29201230e1d543a3861703f6287450984931432583450b91ad2821052603b8143059609f40c4804d01ba113439480c9016a0d0c12c880f0f661ff40b882c304860a1c19a82cf2bde04a4993822700ba0f6c3679159259e07a41118148859f04a403a822685871ca405a8189009a0374226827d0686203c3fe81712402184c161833504ce07a42fc42c38312013406e844d04fa0d0c40787fd0e52461c05a81fd02e202b4917872923ca48043099107012e0134226874f01920a1c19a82c303c6103c534818e858701dc1ad828f825203920b8c241244e461c3a781ed03fa0b3c14c83151e1205c4917918084fb062405a8729062e09f44a242598312013406e844d0e520d0c405880104b24b148c3936f046a09042fd828f0d3a294c161894728662592161d24f14490a3e4b88abd249e28da12cc729031203240a1804d01ba11341a1880f0ffa0b4c3d980b503da07f492682cf260625c414c8aa705260b0c9938a3700ba1d4c1209227245e1d3c8c0831481bb096439480b50312179437980dd050f2514026872912de251c0a194530536203c40587fd10020b3c16881ed0e720bec8c342598e5202d40c485e5128a013412c81fb04ea461c9b795f7046a095c3aa828712de25c44a3945310162004249922112da25ac9d9857f09c604dc9db42878de6037212cc729016a06242f28a0904b225020d4c5a711f1062698280cd816a1ca430781890b52179c1e584bf051e57a40fd82871ce220148558e7d039a074c066842508b217cc17194f10351116603b84bf18be45fc84784b714d21dfc184442580ee167c2d2863d1632317c184917e85c716942f982e2851f179c1e285a903121ca430780b512be0a3c17784bb0e5202d430781e7084a005c4af84588797179c1e285a903121ca430780b512be079c1478425002e0f2c17784bb08b30b8c0368458897712ec249854887971ca405a860f03ce109400c895f051e0cd40f4894503f6052c40290ab04ae39f470888c722fe0b8ca789565211e0f2a2f3c7290c1e19143bf8189225916a60c485a90e52183c32285d58efe44b22d4c0b50e5209048f283df0efe0ee44af91ba877317b42f9860f0482489485581cd03fe150c648866322290bde03b96270b52266c3bd860f0d961d4491881ff04ae42aa0c4c729016a54740c482b981ba25ca126c077133617ccb13860f0ef60b341208c9703fe42aa0c4c0770e5202d4a8e8e5f2c4e183c3bd82cd0daa266c2ec81890cda1c1a0c4c729016a07c44cd40dd816a1ca40c480dd065e093206ec0dd1449062615c80dd016a1ca472f8a39157a090417b94fd230e06240fd8a1e85ef1ca412080b5215607b40fd924d143d0ae603b80dd016a1ca415c82f71cbe28e4120818929fa183c3bd899b2c4e42ac16685f3077106263948241009a489c8c38abb089a1d3c0f694530252050c40787b30ffa4c9c167805d0532) (q (ReplayFast.packedGroup 6 0x155c6c947018046061c3b18d97087a1e346d082a519e1110607a844089a71d8c2a88123030e2e745c8844390ca13521a9c12700aa1e9428485030d3e118c1a98a6288571e940918b7f01ea2cc21a9c3d914a901561a9805508562f2446887a488571d8c02a82c119fa097c1a94003961a2f44001876880ab01541a987a50856234422184df09a62ce40ae8bd089bf008c0148b0c89a701343b184370f1a30f426f815d0f962f645de8bfd0076134a215c05506a6110c2158b3928c2137e5868763086e00a43c68b4b0f4a141c28190b7187a206440f8b3f0f0a21742538bfd092a446429c86b3075a2c9c59a87b52a4a2c4a215c7a50ec6008c83a815d103230f43c287690856137c5e88b5b17b1137ea308d6088871d8c21b81870882008c0ae8375187a210a220c0b5163910ae6a49461179901563d2805506a7048c3b18b7f06a62d7401484430f1a2e5c0ae8b3716110dd61c1883122850d4e091876306a62e342158bfb0f16207c1ba907516110dd60918763166e1e845cb4353889204d43b18123030e2e745bc86ff0a0a140c3d68a97153e0bf454c412382461d8c0c38d7f06a635d41ba8d770dfa1e4469584412a162f52220c6fd0a06110426f886711264b4c62382c104a611c21bac1230ec6061c6bf83751a5610dc3cb8d7b19b62cdcb0a8b3d070f05745ea437586a652bc6ba4135823204d21a9c353270234aa1a9c027111d048e3b183750866009c44787d1070e10cc3b183750a9a1c0409183530fde2f442248a468fdf14142538a4a86a7009c2a68353103e219c26a8bdd0f2e364cb0a8ce482471d8c1ba83870866009c2a68353103e219c26a87ef0ec60dd41c3843302461bfc013854d0e021fc405a8c728fe3141428184a70f822aac1eb8aad0f5602d404c873f23ed048e013854d06a6207c43384d50a0a140c09187ef094e2a5c55884ed15551fbe3cb8d93166e1fae0ae8b448247153438087971ad6156415f82c1195633546828669024636941298c73118a1ca23f4d2ef0e8a25ea210c50308422a623eec5090a062b2c1ff8ac288674e043d444218a0a141c2818aa307fe2aaa1c3c763083610cc1c384372ac653e4699438788360dd43b18421086e1f7496a8119070e349c6d3854126d6342a1c3c41b0a1216f41c38825111a04d48978cfc8fbb106c21b843b0b171ad45e444218b1610dc21047d1816a31fa3dac5090a0e2a02219c4330ec50dd60c38375270234fa1bac1870ec6154401384370f561c046d08d6f0f6a35641ba8c3d1b111ed60c387630f56368421b8d1510321e143b4823196a208c467843758a1214142bc83ad0f6a0dd23e5c15d17c51f1619c91328f831424282850715121ed654583ff150d1eb621b87628f5710dc3c647a9816a31b23d2c0b518f11e5e28385030d6e12549f592dc8f1b141c281878c8f2314142818d9d087a52fa380cd451062368a0c3c0b5030d10862108d2e830f098c3b1818716d90e2e68a8339a1a630020c3c26118ce14142818339190a1c040c3843309b2219c40f8d9d270231b219cc257185631e42af85070a064e046368551004e10dc1c58c730672322c3c6cb2d1a290e2e1c58da28ed31424283954c8ec702d464a45c5a19e17149568fd68c43188495c8eff0c9e1ed443b856b274917c63bf86408bd7112c83d443f8be217ac21f4761a87e19123adc67302520e323abc00d27611d461eb860d0efe19120a6c14d245d1ce674d873582ba37da38ac12912ed18663ea94a082d3077c0b480f50c311c4e280801a8e1702d47ad4557809a2cdc01d85b2885f0324a9e80d526de56cc120855728e510a693885870211109e21784291d3a109c1c64709a35e3b541c64429885e10a42208fb080ef01dc47544e980ee13a202ac07700a90ac603b82b08a5701dc295410980ee0422383c07710d51c0e03b8c9a82ab01dc0aa42dd80ee0b72318c0770c611ba603b8900855b01dc15646cb80ee2f7a23bc07708ed022e03b808a8d8f01dc5c246ad80ee31ea34ec07717490f3e03b83ce8d3701dc5e7426580ee0992338c0770fdd00ee03b803a8afb01dc2be450b80ee142a331c0771311192603b86488c9b01dc495462b80ee3792184c0770611189e03b96288c4b01dc802429780ee0a5a30cc0772429181603b88788bdf01dc42f45e780ee47620cac0770329175603b8e0a8b9b01dc4cf441180ee10420d0c077034116a603b8bca8b4f01dc50645a580ee22222cfc077209d155e03b949c8a9301dc3e8453580ee392228bc0772995144603b8cec8a0301dc96f44d380ee1732268c0772731130603b8c6e897b01dc88244bb80ee311225bc07725c90f4e03b83d2893301dc6d5449780ee4bc2246c0771949120e03b94fe88e701dc43d446980ee22a222cc0771c49113603b9526889701dc6c1443f80ee47ea212c0771755104e03b90f2881f01dc67f417b80ee05ea1edc0771a610f2e03b8d02877701dc28843ab80ee33721d1c07718c50d6e03b8c38869b01dc5c7434380ee11ca19ec077119d076e03b81da801b01dc006431f80ee212a18ec077106d0c6603b87fe862b01dc3e542fb80ee104a17bc0770ec10b8e03b875a85bf01dc3ab42d380ee1d42168c0770c090b3e03b8534859b01dc28b412180ee0482163c0770a010b0e03b848c857301dc234429b80ee0eaa149c0770745) (ReplayFast.packedGroup 6 0x11ec22e9160869f13541ba87a5022201542828503069a365c23d84d6869b02341a643398222152c091802706720d3a26ac39d09b204421bac39d02220dd426a84d9887210c45ee44d5824613546a288251032580c08844d586ea0e7408881230a0a140c6b28bd109aa060c26bc4d710ce207c40b4375aab6553c27184e1097e0e74088812309b2351405a8825103253541ba843917650dd60918111016a556c3d2802700aa19b439f873b0a120dd45438a9f0e0a0f5c54d44d9aab6553c27084d5148d07460e88a9689ab0e74088843917a10e1609180990e7e060c0c08d4f070a47da23dc39d02462fa40c18d96873b556c02a8505073a11545258507037629221cec505149642242828a4b073a01d4afe893c873b556c23d839d00aa12e693491ed00e911ee1ce87a500aa1414281844f2ace135426c83ad08f211ec3a681cb09722aaa26cc7a5073a015422795670aba13562848505095a0eb454581bb92f61d140dd44ad88f247c423d43d58ab61c5c31d85f8873b1e9402a84551b3213541d783ad09b20f5c1ea839d0e4217244c543d582221e9428d8055148e107caa78d4d095a138c1c286711b090e7602a87a509aa0ebc26c851b05a6366422a83d5073a136a26cc5070a0629b43d284d5075a01546cc8455157e4fca26ac0551b32115426a862709b2140c2848ad51585136602a8d990c4e1e9426a847b03a61362313c55d0f4a16d625790410a3a146c006c00d0745136e0918111004e362465e8da107fa107c8eb916089ab14242838a5687ab1e9402a906b19be0e1c1ea80551b32142428384d52162295a26ac0551b3214142838503075a2fb4535908914d90f563d2805520d6337c282850709aa4c5c26d83d514d5135602a906b19be0e1c26a455d8a12140c546438780aa14142838455089e0e1a0b6ccdf0cbe41ac2b191cd0072548c0b685b505d20cdc98444db8a12141428390b11591135626a80112525135632f906b22f61ac40a984d5075a11fa26ac3df072a49a425d43d5875a2fb21ced61926b60e7431343858246044401387c4869b15541a641bb8e86037a0d6c22b22ad044628381111491061e272816f03c206b2088c4d502222f240918187037634cc0c189528377061c26a8111037607445238bc9025a254a0e8c505246906ee0c384d502222f2428192b6830f13540888bc90a06061c526850509ca13bc0958a60830f1354282818703c206b40b78a4a830f135460480550a1214142818a7514b622cc0b785630aba1ec2088c18709aa015428485050a0e140c2b08111037612fc0e8838514ea296c53688b302de1ec456981ad06da4c821c2c111181207840d6816f00aa1584282850714d60d544f38c0d21dd074608884bf18120154282850717ce07440f081ad02de29ac4f3847a83a32f9c08884bf181201542b085050a0e140c1aa8a752c3629b20ddc4d500aa06ec0e8426584ca2afc5aa41d197ba01542b0933b0fd5044609180550ac24cec282850703760d541ac89e70836004c0e88385161a2f640888bb70cbe11bc15a8387a62e42c453541118a1214140888b9b19ee21445e6883517ce35145e8438583061faa0e8c0550376158428485050a0e140c4aa895d12b2256c3f4836d17ce12d20c3c4d50246015428285031a562f540e881871aee060c4ae838512b507465ea83871aee07440ae8b3c83a3074402a438782fa2f5421a8387167a136c43183d489b7015442695571afa35d226cc03908aa147438144d580aa420c3d444d3a10634821eac0550a0a140c26b84db083a1bcc5ac8d74869b172458893c90e1a1c5c16894b507aa3fcc1d7834c88871ed43b48c0704522cc2220d08300a910f66008769169510ae01c934887fb195c08883fc8717152c6ae955686a70ce483241d78b8e0a4a0c3c1bb00a9048e05a8b6c80ab4e0402a406ba842353a02ac76300aa01ac56787ad00d701ac1a980550246008c269803f00aa048c035802302ba061c3b18bdd08862fa2091c35300aa048c0c387630a0a140c5bf8d3f1a661bf442d8d270112075c431838a83af048c5bf8763030e34fc02a8d3310b6349c04486fd06a6141428181d7071713640be80350165075e0918b7f06a621a4456803f0ec61e143d281871a7e0154699885b1a4e1bf403585090a0a140c0eb8d21075a118c5618ac10afe2b1a0ebc5090a0e011492a836b1a72159c29886f70d66265c664406b86a601543d28123030e1d8c282850303ae2dfc69f8d3316621bf41c5885b1a4e02249ba8ba31a4205f426c88630f0a1ed40358c068717075c02a878c83af1d8c21b842b06a6015421e8b4503ae00fc5ee41d7830e01546cb87a50ec600a41ba8d6501124dd46a7838b1b26075c60b87b50f0a206485b443d830e1d8c21e802908862d442208b371b4111063b180290f5510f61a9842b0ec61e5c21e8b37007e2c3221ec03f17c510ae3b1835300aa1e940918187173a2e44584843d09aa218c3c2882507062e1c0358b630f6a2e0c3cb8935172d0d4e02a876306a610ac3808441087a1e42220c4410f491e46091876316122cdc3cb8b968e031e940918b9101ea2d121a9c35300aa1e94091805d0e022dfc5e480f701de00cca4882868f1b2b3c3b147018f1a1c02221c55108851e363b1843700461d8c283850320ea1e3440f885d10ce125435984d519ca))))) (q (q (q (ReplayFast.packedGroup 6 0x9541318b13163a2c5c19d8b5080030154000956d19b5000600689e30002001459a80552ada333a002c15d0007003402a8003000a4c8c5e4400580060014006819b00660152002c003001a11ac02a80050067420c69587f900190016002800d006601542848503034a18149a48703088234bc6958d33076a107425c8ac2800b00042698054800700040068055000619740028033089e45ec0358083010e0b8c04284751a02068c8e04087801a00cc02a844f02324e4c00d4085801a0154227865d22f600cc00085090112021c94982e308ea329c62087bf1a91020e0f091c080d7003402a844f023201ac042819b20a101ae00680550232350401980010106033c00d87dd00a610c40354085801a0154227865d22f602ac01980e9010a064405940e9801a0154227865d22f600cc0ee8adb20f102ae08c8033238206440cd80ab262205440ee400580060004006805517aa2f3400280f701de048407484210836136411d957d095611d41d540e9801a03bc07b80f50a121414283883914ae296405680a707fe0b3452a84ab09b1001600185050a0603a4ab3800514ea0ffc9f94005800a2c345de956700022f345ea80030a1214140838a5907fe295426c851d0a360d0a083c001179a2f541a483ad07ae2f441ee8be92b9220c41c140e9977a041c0008bcd17aa015428485050a0e140c5368a5b14ea0ecc074835a820f141c5248bbd00aa1b0c0008bcd17aa000c2848505020e29641ff8a5509b214741a14107977a00045e68bd500aa14141d9835b149603a600183ff09521364523400580022f34893800c800700040068003179a03a4893800317b2107c0008bcd0a0e140c26f810717c600142bc8495177a1acc4cb410780062c345ec841f177a01542828507115e206483e884d07ee0ff40838bb720d20b2c16a818681d3000c5ec841f00022f345ea800d00aa141c281804d01ea137c5868bb3000a12545de86b3008a2f8c0f989cd175101162aa85790b55002602b8017006606440cd85a8800b1414283885710ba213440f83f50a5a0d42001c00d04be00fc12a80af0ff23aa44a28470800301542838001000a0024074843d0f0a20640018b3f1b0a0744457859b27c22f62001c00501d210f43c288190012003402a80031af62cf40e888af17aa10c408c88e91aed000e0e88045037a048c00280e900122f8c2a5800283a303a40048005087205741a98b4a824703a400484df000a10f43c288190246152c26c8350824703a40028122837b03a400484df000a10f43c2881908360d442a5812397c604460ae8b4a808b0154022800c81d30444000805501d235d49a58bd481d3003407a8111024603a45de4123aada0152088c009000a015421c83532ada33aa004c12300aa0004697800d00122cc40ae8bc9008b00cc9a4400982460154ab68cc8800b015400480050cba01146bf808d00cb0194601811080cb4e8c03241118dd21c34149404580aa001432e8045011a300c032853d0aee4e8c1ea870d04e9019660185552a42075c2a14045801204440918d3f00aa155400680d9009a03d46478b5100461da4022882f0f3a019410a821712723082088c00904620024074815d17d103a601f800c800b002400080051b11002659b8009024634ac59e854f0ed21e1440c911e801316240044003801a13a4a108002813301342504009801a025c04c873f0a1206f439b8503149a291405a83d707b2293c47e80e90c5d0016131800c800300040068055000a106c20e84230b1600241fe8111210601dc699400580020034002884f104e1ed400481231a562f24603815d166200ac07a886c824701542b090ad001900264278827000201548418c01088634e2002c0010a121414283955707fa0fdc1fa8009020e14c4325836b105e1e4c0068055000a048c5e48bb70ac2472c5f1933b161a2ef48348da50596061e6c08ba88247015422b8ca320d60e1c66f4005801a56ec2c540018a121414283841f00020fdc1fa800504c900062848507109e1e2c413881f06c60d9429480008223003402a8caf05fe35da006c187001a08a40918111004e14242828507083e07441fb83f504cb002429695c706c90746088800d0452061c20f8123004e1424283884f0f16209c40f93bf06c5061e006822900aa1e941ba81872ab61474132839d02222f6421c835303a23612006c7a506ea061caad851d0a360eb42579041001908a602a87a506ea061caad851d04ca0e740918111004e2f341148d4d08720e2c6aa4265894e43a4331422982220e745e6843900aa07462aa955b030e14140e8955b030e0dd402a850709c2138c253826514bd061eaa7839d030e13541ba87a50222048c02a833917c60d345f4914b10321e141a78bcd0ed21ed4586822917510d3e1ba87a5075a0d3a19cc39d030e13541ba955b0f4a14242838339148e2f340dd83ad14ad061eaad87a5069e0f5c1ec8186869f13541ce81110692142454387c108b5061eaad84d506ea1e941f183ad030e11745234187869e556c05a839d0a0e554c5528187070a25a222ec5050376292a1a7c4d506ea556c3d2811100aa14241a7845d0b920f5423d8d9306a6353c1d68583279625ec52a447baab601543d283750b920f548f684d502461414283818312ce25ac0dd896888bb13540918111004e14142818d971b42) (ReplayFast.packedGroup 6 0x1b1401d40b1875e0f7a03bd50308a2433a037c4bb071e01463be83de8007097c131806f13361ca403b83df16fa257c001877b009a02c43a786090c1647542fe8a93264601441328b810cba197c51581919eee3dbc20f943680a30144a2440b180de098c992407780de098c136406f84c63c143bd86412546098c78294d92bda013403789db0cee002c4d1406f81621dec7828263203501ae92e8309231d0146028930d13b5015e353944e8057402421a8e948013087c8b24003809a000c75a802b000616740cd81910012076c1da827d1f9900ae3bd804d000600ac13186c900ee3ad49868f0080571a8c126800913b5000e13194d900ae0134001930f07ae29f2001c26329b2015c3bd804d038e0f7c7809325076a168c8e5802b00d61b1424182b908c6117c373950d000501ae3bd820d041e01643a6848c80af015c00b826300d65344992406b84c6005c3bd94d11e0a190202bc2110ef6015ca6888e280af00dc026877b04c6015c029804f00b2276c0d0800f041a47b403781f904761af41278981265a0834362806b16fa2e04765832083f31dec02681c7264a0bac5798207046101be02c804f03f100ae015806e84cb158c3c3424f89762682126c74d0d4a15f2118c6a7161616744af951b280e0dec00b85d4845316742d1877b0e4e1b9c353829b12be174c184954105be42c4a03920d13e9083e2d1895f0ef60834366831f175d07ce2c083730ea6006a088c95f009a04441cc41d78782074c23f41d184ea1b9c28b41878efe13841e940e797a6039c72041798d0619f48b48cbe82c30a547584125864a24b2064c5630191040e22680f101f23c242cf40c982da197c06481c10386040c09286e5056e0fb400c829124ba05841d5826682c3049432f86e5056e004c159908f020603240f1816d010e01342168de105d242c44fd94eb129e124c4a54125824a03240f181c102da197c5f980ff04aa2d5c4c9831305d2423ca464125819207140e181c10cbe0eac226812502c205e40c382ef05b209d45698b98830f04940b081790192070c0f1865f0d0a1344295883b152905e63ba87470e8a03240e081c3089a078c0e281790eea079c17a417985ea08b417782a920c2197c2cb81870492150c1b9937c82c3049406481e30cbe423c15b82b307da006400b829116f6094465f853d02c256241bd416197da4df2092c0c90382070c1d5810302da099a081c0c903c6070c0e0816d0cbe1c5c386825713260c4c16c9505211e1894240868d05d24df2064c16d009a197c06481030e2e1c3412b81d10bce0ac416c95050c4a0494189908f090201341ee86b50d0a356c9be412585aa095c0e6811f0b3e075c3dc91808207197c064816d010e4e0409290bd0a02167c15582d905ae1b940ee8161060e05e40eb91810206025c86e8b57245e0ba434881af03e640c423981f994460f7a0f9c65f05d21a441e2816d010e013450280a3097e111c85889fb0ee22a84944897e83af275c0164125824a032c06393810cbe03240b68087009a099c5f981d70dca09240f986b30eea1af436285ef0e52443c49141f385de0bd40f3927e83af05b45f9826703a64e0432f80c9010e03641f6824d085a134410a822d0d22106c05a840081930a4406482aa83a32b4c065850a835f1de47fd416d8e4a1c4439181af0ede05b435a832f211e3b2c52341af835e0cbc4a141af83a206bc3448a70835f06bc32f8691065e337c8f441d1a1620cbc84741bf9d9618620deca510373122c52441af8cbe0cbc15b80131fcd06962aa82d10b5d068e243820e830f39fc2c3824f0a8500060008620830b000443f4041800201020b4c001117104de00087c6824700040df40b780021d02055c00110f902a638d871104e9021e05a812308061c7405b83e1066602ac0438169016202a412a89cb24ea061c5029271030a1b8c09b835b0fd906165028d8f0ac62d5c10a80972ada1bcc87e8393130616dc1cd8775030a0bbc94682cb0836068c1d681a515fa44c47c5898f070106967dc8ea31f1a3bd490e805b20c9068e0d18afd0c7d068e77587cf1f01061e27584f30e3243f428b86bd251905a6091871d06661d7c0d940878156048c38e8333010e00e401f934904ce30749ca4123880602ac8ff938302463504a4680ab0806048c3419379024602ac201868526d619f4341871d0666021c0b6803f0662099c5bd84d106b6094438795b682471c7405b808723fe048c3bb8f008247021c8ff83e90de647fc1f0871d03720d72083d62f02d6041a088c04f046502ae0558402820f07e40d740ab820e02ac1168111066606ba088c3e10d2d041e8ff808707d2041a02dc56f00b5041e055822b020e021c8ff9057016a1ce2083c107066600e405b94f30222225414541119e1605aa083cc590d2d03a6787872681570ccc05b84030e3a4eb417a4087815e077c8ff8b01015603a40d384f3010e00b4078816881d303a4895808723fe032c1ef40e983be00b40338333036102ae0ef91ff160200b4034806706661e3a043c0af0e962be2042c56d1dd9020e286837680d7098c3bd8f1080ab107c7bb40339456574472f400d8bda2362002c08d0545000e0d084fa8003000c0008033022200140068055006a08b499640058002001459340338002000c21984390052458440c815d164e003402a80351396)) (q (ReplayFast.packedGroup 6 0x257c8b28104849f1c44127430594820234182938104c23dec34b825700650c169c083dd1482156c32f919b07ee3dec1c2943106b60c144f943f7a7021a5c39943dda7021c841ee808d04c21ccc7bd405580aa3dba1facf090eb210921f9c745116244b21f8c57705450ede1db800f27a50fb608d872a87cf1264ab943e1ab02006a161c2c30dca170430585fc87ab46f42bb857501510f4e057803e8783098c0018642875734f4177439d80322cba1ccc2c11d1d088e111933887171bb45a043878bea3a7a066c04d019904164af810486bb008c4bc411d823a0d72076c0ed00590e160b689fc826b112409a43478ee20d1a171c04d05c50e0e24c854285bb0b747ce43818eea1a7216fc0b509890a5e16f829686ff02d47fc4375862e5892140c01505010dae278882a86cb14dc91943638cc211da1aec475198a54321a9c1c303a6167a1a8c3e90001093612686c8869f02d424d81b312a503ce1d685b507bd03b607980ec839f073c7d5841f1f110d361f3905700010d2668e95d283a30ebc0e8434392be01ca19dd5c30662455a19cc075010e1cf2199d1d50c22185454943318b42169218fc60f0c161834437945686134fcc9b88a94852b0a541a0428f92a601d414743078d4e48e2180c95f05e90bfe3bf82f30a3d0b8e307860d27b90b66016806712c50b5e82591c885ab057475142cd838a54fa158c0b5000102c69518a2680030b3439c938101620b349d48001056102c605882b185623e92058c0b121063e12058c2cd0692000420d841f01623e82166d1ab1ec50ac6b0a8f62839301640e44065811a0192058c1190cba02c2000cdf70e6a3a6c0008f531ec6045c01c8f850b12008c1db8eef001615bc15582cb20d20ac47d440018e6a3a6c01c8f851bee22bc2a58f6300023ea48e689cb042a016c77740019f0a22bc40f88991032152c32782bd1eea09847d386b70bc21bdc12f82531caa3cb469b8c690fae16fc00041698ad605a2158c66d1f0a4ea48b086b707e10aae45d88ae855315642bc8208826f04dc3f2826e8547154c104429180ea0694146c12b0fa90a2e7dc86b71f7903b634a80ed0a0109f6057872d105109de464961080cb0194825867d1aa109ce00f854706fd09b65ba920c84cb064c0ce81dc8357445c0f08acd223206aa0ddc4e10375097629e85390411093e168820881070ed404142419496254c2658a5284771dfc5874231810e01d20a5c14b291508a63bc87210a3d0886a8082ee841316c44af85aa83ef302ca40406180c22d1a038c60f12be01c42ac800d169106a605a8dec80d7508c538400d8c1e1dec006895f0b3a168c03581a9051a08243538727161626cc2e991e721564d440fb41a9801a183c15c86bf1616120c035808d21be000c4af877b035255dc2e99541228246a420941a9801a183c15c806b011a437c026930f0352174c8f28b32835300342ce85a30c1e0ae437390a7011a437c3bd85cd060101ae006822112be0bac110800d0b3a168c30782b90dce1afc58586c50906429c04690df12be1dec1188243045201ac2f48273082208ec03a819523da06a211dd1dd13dd08c6006895f044216742d1860f05721b9c362877b21562ebc2f49141235210444f74221801a168c046877b0c1e082435380e90e4e26cc32d8692841300342d1859d12be183caf185492b860914656400d8ef6183c8dd82210ef646ec00682090ef646ec22c81f08413183ca6e877b237614dc29e86a30f9241ec46c823b04620f7c28e8e0d077209041758209215508ee3bd91bb009a14f429b907b11b2183ca6e823107be2dc40e295ef07e60baa118c53f258a479476d81ff05d508862f681a1834253743bd85f30bd5083e62a90b106862bb4a0b8c6b1a21081e222929683f31e6492a41dba81a46920d2c0b51d21068621f922283370734259418da5da080c11041778e1e1c6413a413b92be17d46c7945f0df503ee52584a312a5030612b9200816300e4a9180870275026602694ab013203ec03b80b10c220f7a058c04d0e9e52242aa80770aea2a4c95685430cba030405892f6818315d459b804d2912155403b80c101de52442ba8b37009a52242aa85430cba01dc0c680c121fe12d49568a9304aa09740bb914912a23f7a0bbc04d29122cdc2ba855500ee097c060c5430cba2a4c3a392071e362a5203bcb37009a078c03b81e307b21d1c0268177034202bc060953d01f6404c217852281f715d43a38755166e013401d8c3f11fd03060d080a7015a03bc0bb81e307b21d5459b804d0182433c2d9904b282a519497f8c3f03fa069413e80fa8183068407780af02ee078c59b804d0076155c060819b034a09f486e41a583c6069452385112005069620d84c1117906860bb81e307b21d1c3aa8b37009a52cc809946500761b320bbc1e30aea1d1c59b804d0aaa0634a44852302ee0a3422a861303b505de2ba83d903c601343a38523031a1554a44874f034a17140d080ef02ee02b400b81f904aa09da0fccb37009a52240c687470aea0f640f185230aaa17140d080ef0d96076a0bbc04d031a2cdc3a78747034a52242ba85550b8a068436580af0eaa03ec0098019096e04840bb84fd0b76076e394915a834315d459b804d2966186ca0985cf2ae6099a07dd22f01f6079c988419baa0e05369038151029901dea4a94a500ee) (q (ReplayFast.packedGroup 6 0x45a414d41c78aaa0f5410441b780720a1a0d9c6012216483a0d0d2690c99066e4ca93ba832b0f941fb413d8eee155412794e5052503a631c86350eee257c074800d09062cdc8ba820c819b1c1c13a4009832a290406680870012257c0cd81a104c60ba400681f1027a06cc683958303fe07720d9c04d1666112a0d0c19b032a2904066804d03422ccc54e82ee8343065452080cd0012068420e821f0751068690982ce833706545208407019a021c004895f009a066c131877b0e9204f41d1865b1a0e2ccc349419b84ae0bbc0ca953d14820334004826304c2079c09e837906ee14fcac493891a2220f415b89c5059d065652080cd0bda101c004895f0c1a066c1e98039027a065431d821f04ae06cc1d683b50d3602543a695ad034208820d9c009043e4b14520895f2a2a34640ee419b84c600240f38a41032a18ec30682610336101c2f6813d0d361b5406681b3097e00244af9515010e17640db82e9001a06840f88c2508b23c0cae683c8836f29040668261080e0d640ca863b0c1a00244af9515010e0f6c17793f30832104c22f9231043e3c0c477419b94820334306800912be54541318d6d0786066c174800d043e07720cdca41032a18ec004895f0c1a033404383db05de57a4234836b036d06560ca81c71482066c91880090c1a23cc4af951502a6359a0e3ca4100121834479895f2a2a4df20cdc009032a290430688f312be54540e3937c832b290430688f305dd04f60ca813d05de290406680870012257cb1381f1001a1ca40cd844b063a11641028986833729043bd80cd2b060e5c322413d832a2904066805900a604f4177877b03e2080432287290336560c2fb4201819a021c520804d08962ccc1b88458832b290400480cd0fb617b4007840706b20ba4100825704c20a5c00a907722fe021c4638303032a0bcc84243039482033400a95ab112e4e746118e3f26f90bce00b8cb124620dcc181419580a6005c00a800f027206541c48b0303e6503214bc017001e39fc8318d6d27a204e20eeca410012257c177877b2c4e07c44c382d30bee1ca40cd40cd8012087c0668a41009a00e414b81e5050e0bcc09982e311e60f7c1da80092c4e1dec03a840712be26740ee42f3852e033401c813302325232167c3df02e21d8400042978012290420380cd0072257c02690eb0bea4afc72f826106b9096e2708196819b4e0406641ffaa861dec1748212819b002411581ff05e629042fa84070012257c72f80cd0efe0d7429386b904b60cd40e08cb1213903360ff8a410bea033400082f3080e17dc479944305de13ec957937c83ff0b3c39482f3083607fc52081f108b2159c9c0826104c61acc2fa861d060a457c3e18e5f1edd07fe1678a410c6618ec17985f5080e0134004895f03fe0f6c1de82ef2a2a34449c094431a76117c270829683bb0024520895f03e211643198a27078a17b42fa83350b4e25441bf8a410012257ca8a81bb278e0772167ca410bda101c004800d03fe0bbc62f81fb231d07fe52086330c7600244af82cf246210041dc911303fe04f418c908f03a6020c234440185de4e042038a41009a17b4319863b19ae0b3c2fa83bd05e600241ed895f2a2a11a42008c5f0ea617fc91883731a76142ca26806d1cbe0d72200c377002e4e0432443bda702290431d85f50c660f6c332438783fe4b12179c2f3148e0e1c52085f5089604ac33a838c870f290417986330bda00244af81a085e7291c520800912be485c2fa83872a86537c8ea95970e52000476582f30bed0e1e52092170bea00241c383bd0efe1d8478b43bd89fe1a7a1cbc60d08010e1e1c3868e86cb1e14412836524aa27a46fa43659f224dec79542dba852248a101c56f2245071e29f820306c90026ada8261011a107c16d81c7231a17d472f800922820d7216dc41f001617d421681c7125e002403981dda7020d720e3c00907ae10b459991ff0896491a004c0092b69066e31980008013101c216843303d60044892842f05d60024203842d086607ac00885ed03360e5c31d81c705d6335c62f800f07be095c892826104c610c4217800b03ba306c6488365108d077631d83df0bda17d4378913d086a4e9c1bd419b886618ec203842d0bda071c1758cd718be07ac0098011224a098413185f5086210bc87690b30012002c8bf83bd1361002631d84070bda071c66b8c5f07be095c8f2826104c6002416d819b086a0ec48f081dd0366079221ac5f5078635b41bf4433883e10c60468a40885f05c42169057078a183447982f4885b01345204425a40e2272211c775131a56fa210c32f22f10d76a8a804d0c3a02d46f78f7b1ede0d746918ee9103654f43c48f710f3e228220fc41f005a190c02682631ccd107e32185f50846183c20f84208847537417a4421805a190c2f985ed1a0e08342108cad05e91086016820d1346190c2fa800b083f0bd40f68643009a23cc2fd89d311fa1ccc5c4441d8efe10060b8800087ff4594839920d118642c2015d00900563e221fec56316ad0fde82b82b0860306d484792ed10910bc63bd8fe0841f083c1754289a94e37f213bc6a10cd505860b0958a8393416c4e7828911f5034602680c12b1a185c13b400592be001400680d12a5a0bc2068c005001a034496292e103920eaa002c3010d8a1dec00290a902e20f763948000820b) (ReplayFast.packedGroup 6 0x48dc50585bd0ada4b0414f92b281bb122c52840d1a8a2170a052c0a500ce01dc01d83d905de34440649450814b019c03b803b015a006c0f183d9009a1df435e9503014a09d4068844728e62afa068ca3d09322f940cd8218814b00ec026877d03c6540c35e869929d2109422384a91332086203bc0ad03c60f6417a80d101ba01dc15c82eb2a363154052830b0ead037617a81e32a0603443be88452812111c10740d185ea03443ae930f1fd602b41ec80b512a6274c5228a4914a6292c0618ba081a3291c05683c501a21624066c729009a0332068c1e305ea540c3be80ad07b20134923849907ce4734a9191ff0256443c07240cd93a6293c30193e68163109c52340ad8036078c03394b28127436c9b7401b816a013452780af0036254a047c2d51bfd006e1ec8a450ee2006c0478feb012e0f14026860127ce44343ae8241031d023e056801b006e0374523932d1e2d006e07781e307b2019c02680af014e02b400d800900761a64991808f04aa583c12f81e901261df41748523093218ac058821905fa1c3c113835b17ca51a43948945032102c603380d908361ca488788ec8127078c02682ef034241dc6ad88c6811f02b400d8067139600ea00dc0ad014e02bc07781e307b2019c9c0808f04aa098c12f81b7003631343be9157254621044a28bc4803708cc0f181b703d2013400d8bc5128a397c2f287791ab6193200dd53d003607f4102823912fa397a047c04d094201dc03380ad014e03bc1ec8c3f04be4dbc12a82630126005c0fb808f278244641c580b10d1610340e5830d06261d0c59140b1a4d641e42e683010e860c3a047c06701de097c03b936f015e09540498263187e02540f1801700ee26546ad808f02f616840a88a70812702b405781e3245e14045d889450471023e104877d186207c4956408ba10e1eec77f406f87ba00041348fe9001240ec037822d0456087c81c90471c463c542a387cc80df01bc0168e2280df3fa4004800100de40e420f808a80df3fa434c903d2c2a3b1c7828e6f001240ec15f82c11f92403c1db825300de3d1a045d047043a26b2037cf150b7e01f411a809700022be40708217144209ac81b80d511a901a628f82cd0a41019e0378b37005a1ab4367806723b62942033c0f100ce491413c872880cf02d4033401b8036048428891ce80cf00c4037802d00d203c407c806708361c0c78b406780de019c01680f101f2291c2888695048e28ac129822b1eb5019e07880f9010e00b419e806f00ce01a4045824300360484068408b816203c407c8087005a095c19e806f00d201349c280f502421a54047808b0206024c08e836302aa57643bc80cc81274f0c23184e7012657640aac2532c5d040e1ac9297040e14dc6ad8a432a1a576207ac0f101f2021c19e806f01a300c422f89ee816300b4033806901e203e47848421048e1c4a049d50d08ea46d2048c0b51e2d01be9228091005a03d407880f900de09f419e834e80df03c4016806904a6019c110806f227e197404885630cb208aca28939b05c246f49ea80f501f2024c23c847d093e0f32049c3cf1c550246110806f227e196c048802d04a6514411580f501a21a3c20d93d5012605f40ba4093866a3c242e14091844201bc3478455005a019c03480f501f21e3c11580b5053501be01680f101f202441108cc700de019c59b804d01620ba43c192a3189a1a54049808b02a60decaec40b181e203e485e822101221cf401680690e06331c037806701ea2cdc11592450ac6548c12992a326de197493b878f073e13f41a74091805a2cdc34380910efa02c4a8f822b0da102c601680f1012257bc987806f044213441248335012b254411c40918cfe1a1c0378b3723564a8c0489189152600b40338069009a576412583e117f1024659b91ab22ae4a8c33f806f005a0344033806901ea03c407c853d012202541c390e3248a02c4129810302aa091c2cf83488207093c00d4095966e4f1c9228a2681232cdc8d592a300de00b402695810d2a024c04885852bb1024659b81b080df0884037802d00d203c407c870327aa08aca91865d0b7101be0168b37020656043528695012a0244037844d1526054c0d6930f248a06c678183de835b00b4068822101ea2cdc133867f066a06b41d24095805a1a54110806901ea03c407c8c2d012a0f34784833d08fa0cd414b4103883600b406893d501ea040c0be822b02eb02d471041038cfe1a1c016822100ce01a407a80f101f22cdc08182e90f061a9c95191570d2a06c419a8f0902ea46e422682dd0fb2161c03785428363034407a8266820700b4115802d01a2088407a80f101f22cdc8ab83f52aed034659b80090362040c06887288363013411091be82070134110855b04ae0024016806700d203d407880f9020642f41498b6b0bf2171c130830f036211543c789511eb506c60d8829b9cbe3d6a14bc447069d0a4e110804d1aa1040e02682210ab62c44016800904ae01a407a86a7138e56a432f8102849f1404a374221844200b41158685010e0a42110c02d0456046ca4986890d0200b407880f9010e0cf403480f506b208841a7870f0e3213b41ef8ad307e609d2110c41b0e4a094c0d280b51c9e3d9c0c18e2084034c244a2415982b240f421d8ec683ff168435d86c10d3214d426e41f184ba1b8414941dd8cfa)))) (q (q (ReplayFast.packedGroup 6 0x3e3a07dc95f011a01343bd8f01011a1dec4af80fb1e2203ec4af808d190103ee4af808d264a536430482850c3a023499285fb12be0f04b1380fb0ef6085402680b50d9219b435480ff1cbe01d4146915f1d423a54a988b8911f903fe05a8927261a12fc52987330682292a07dc08d1336274a07bd05706a103c600a83e881db3ee47dd86fd1f65034632886550155011602280a7805a085405380d1014602d459b80d927020b649228f5d1ed2393c773900b004e02540788f2704ae3daa068c0d1014f029c07680b504be0b640a495b881a3005405180f714ee078c08080c5016a2cdc9ea8d2923de1d0c89b82ed2b3e4a3c16c80d91eba3da4727854b012a5144793939b01a2095ca3740f7a8fe02d400a93d5284a0e6c16c80a301b23d74727802707a224c48968f6721a2111c44e40f18c4654c2077c07d0a9e01040a340e1816a3dea02ec04d00e6257c070808d009a01cc4af9319217600bc02e9245022251f2070c05d011a0bc202ec04d068603249c08b3707ae0f143bf808d0c3a4c6432093b92552182405a8f5f1eba3dac7b4805d042a2284445888710422244a518e4f220e23347b0405d816a013402e8c0f001626bc4d295fb11ad037601a8de081af023413340cd8d3201c44af932f03a9032e94686c68193023432140c7843e0eda061d36b01ad023606383c50186002404693d72772032c30695150191032e0658171018d032e06383c505fd03260eb937c818f4e04131825704c217d415880090c7202d47ae8f691eb63c9c727854b00fa294c1948146818700240618111011a031c9eb85ed0be6002412b920d0b0a09b478f81db08f9031e06180090be618cc31d8111241a063412b8f1e818700b42f685f300120ffc10640bf816a3e2c7ae8009243a3e042b686b300de3e34311859311061e1406191ab1be2031c666925500723e0c1cd80bf03d626b429c80632872241a05fc0091f1a087c77582731ca600fcacf80be818f02d45e040c3816a190c0048f5c817f05c40514095804e1272049c0150126028c05f8a4d02e2123c0658095077d030600a959e817f005405f8a492b3e037205fd47f017e031c0e980152b3e5554947850d14a60faca4992e909c203ea05fc0151379028e00a82b0812b44b41998a46812700545824067802a0e6c9318171287a274a022c0ff002b019c02280c30029006e29f857b27d900561e2801b002a0dfa022c25f008901de07280b51aad011605780151cbe03bc05780f7036e00ee03b80e4802b005404982f5008a087c01d4045802a024c17786b1008900ee00a809305de00ec06480670129024e01d80870d0a01d404980bf0e4a028a05fc03b010e1a1403a80150126032400d83c5017e12fc06080e509ee14944a240c19542030205fc03b010e1a1403a8093014502964a2828e81474e0404cc02b148d024e0498728812b038417340938076025433e8683002a16ec112916901260baa04ac03b002a032403382ef05ea02549f481fb01c23c7204ac03b012a005417a82ef0192019c05180a50132481c57440a5a51a1d143634099814e00ec00a80c900ce087c3694095802a0bd4177803b0192019c04a80e115d1025600a82f500761a24340856505de006c02692aa808b006c9be4015880600ec1488689002a100c89280770349005601d8015008a1dd434286d101320cc2022c0150076006c0268095008a51d405f937c812b0054033803b012a006c119856303ce4df405f80a5228e54f41d9836f06da2bbc05482750e32316c23e85630cba35042a188dd069d02fe033814c814b019c23f80bf25fd0056052874500ce1d3401d801b0d0a1a9c2dd86bb0d4a08cc906821303ce005418440a5803644b201dc0950036019c1e280f10076021c0528317023618c406695110dc6132443840cd862e0f1425f8870814b021c01d80950036270c3ba93f2807702540c480f1014a047404a83170e6212fc00d803b009a0f1455080cd0ee6146443a8815285a2582066c3170e62139c3ba80cd084658746ef82828077025418b8731097e03c403383c5009a00ec31880cd020504760789381078a21c425f920a823721c425f94e31b15040e09295dd129903e61c883930a722a0a07ac0b51eba37b47b58e571e4d03c600d8a4c81c3053c0a540cd865e530a060c12b0e2902fe0539206815b3a8c6df945d1d29025608d80bf009a025429e95f0812b02fc2a98099018200240338263015a460413082572b4a025205fc26304ae019c0668f93017d0336066800900164f6c05692fb034902fe0668009003602b407089ab25f606942448039257a02fc4d490c104150386033918104ae00241308e090402397a066c06704ae3e4c0048215270203643948ded1eba3da42368e4e8187077c00d8b00815b077c00d80671601029600d83de81034e6c8de83911c6a535a03bc12912a5006e03b80ad00360f6403383c5009a1ca44e98a45149e030c05289a3019a0d1c2c885890b1e4434407881310164ebc9c087b3107e4444524920f23c6498c0f7814503da0a74040936127fa36d40af817f028d02961e2801b00ee02b439489d307b22914303804d149e019c06c821527024f9c7ae8e4f08da37b203bc3c507b202b403b80a50e5208540268a4913a6291452794470916180c061862d101e204c52893e70a8e1ff441f82e9074e) (q (ReplayFast.packedGroup 6 0x31340528e6501764e0406294ef00d60ada062c0a504c202349d1855f0bf202ec00b806500123134732825726024a749ec81cd2b26172c06240bb814a02346a840a58012005c0328c4d23fe4f64052866921624e046588a70814b1de4004802f002e0194626855f00123ce413082570d5e029415b86e522e6076424381cb1a490296357801300321bbc0f54017814a02ec15a82b30026005c1308257090902ee32f8667014a1de413083ec814b02346a88261011a157c15a82b3023e38ca032c009014a1a9c0329312814b023400482a307e209742bd82e5038657c4156926c8133023407b4093805e08ca01ecbc1001600f497e856f1b9e057473c40738cb62472033c26724ba00de0088de0802b005412f91ff09da019c271877905f258bc18a825f006e019c82888bd151e0a3a00ac015174e1c6438791ff00d215f405a84e312361c94276807323fe443a039cf711eee01541af4031816a026200ac25f002a00d412a808700d2121200ac3fd010e019c237803504aa087c0f4805d25220224052871f010e019c2379291012601cc34c80bb04be002401882fd05de1a1435e85df002a0c540bb81be814b021c05d825f00121d3c07b81af014900c6018874d025d00c616980bb02ee10a4084836d0061024e074808700ce11bc05d83ab05d61af4341867d03ba44848b4853d070e07140e98381012600c207bc0b5018503a6043806708de054c34c83ab113a327c0bc40d984f63a82062c93713be1d6ca354015802a040a061c01501ed030600a81008167005406140af802a0d32053c01527b9028e00a89b4807f005401f4093802a2dc2039c0151d6901b600a952a80d300544ed4067802a4e3a02ec0150165013e00a81e4809b005447e404b802a2422022c01507c500c600a8194804b1a9ca804015802a01345274015808a00540608a510922291c0dd81b8802b012c02280b50062294c52294471026202c8888025015e029c00a80fd018a0e4c049402590121ef452586d9016a028c05380d90482254c72f84a51a5a0594251818b0742025c012810d0246019c0a08b28806300c4022404b802a4a3c022c045014501262ac85ac808b011404b80af12a61dc45268515031d00c60538838805f02d40538b6900ba03dc07480a716d200bc85d924500620c1c05a806d0092013c025950700d24c3c0f086b527260b1c287816f06420bec8fa4069a48a029c5b4802f006201b40278073045e02d47b48d730d660854034938110362d347ae40e9814e2da40188073045e02fe043949b052101a60538b69016a01cc1178f69269a27941489381034a106c8328f5c806300c40538b69248a00bc036804f00e608bc05a8f691ae63d7c773806900ba08549a68f5d07c60e6c1b387851032220c8b691db017e021c4f294b725b902fe439868f28a23d9420d88111e9901a605a80a716d20174039822f000203a405f8069069a24948ed8f690c463dac13082291cca095c088c0331eb501a605f80a7005e01b40278b6900964d3497a87550e8e11fc9be806924260a44276825a817f029c039822f005e01b4027938101d202d40008b69042a491435980bf1ed235cc311916d1ed6222c131882129aa393a083d23f1c41040e0b088e7039204b412c41018a7a15041bd816681f70dd47ad40eb9eba3c9c5488f6a81d3020452740dfa3a6528a055c6530155015e3bd808d2772455c8dd805681770844064808d0006021c02689db0102502c3bb91bb29e2068c1fd400d81be293404082b107ae03a407580e905620f5c051800d010202d405d86a702020cfc40987af2a5602d407d4101811a0c5c16189448177020417a80ba801b020406f81011356028c4828063017602d417a808714fe575c05c800d13b1040604082b107ae47fc07480eb816a028ca958a451d92294a074c0a311f902ee06f80a301d2017408088fd01461db41588081016a02eca9580ea8177020405a83d7017646dc4d24101810202d405189ab236e241207dd0e7148903a607480a3020203ec4844101810202d40518073020246dc4d7410181d2028c07dc77b010201cc05a86d11e76456a074c0810d4e1ac4158937d07ae03a40dc80b5014626bc4848a8523163b2452e40e98d4e1ac49be87550e9a023453884ed035e464c09e931881bf03a415880df016a2a8425f80e90102023407d80870202183c52188c1140a05b4a0b959c82031ddc28985c104ea251437182de81f7144c8b540e994a602d455084c3149602d45298aa1099a144c52392af1261037e04680e92445020608080fb02061a3c08180df0efe02344af85630f0e1974080823b263203ec8778107030e0202083c19709c21012081c10101be4e043bf80fb020643bc083825b08c5041e06f877f020643bc4af80c9270202342f88039241625248ac92bd0a3a07a4171893e820702344af80df01924e0498c94f1183e08ec02680b502063c5c4f880390a3a030a081c08d12be037c2f886090c1603ec05a8a6723b607a4245821f05de503c52f410192be037c9c0808d0be202d44898101020e290c920923a8203037c3bf808d12be07a43c385f11226182c11d931901f61974a088a7081bf257c06483c501f602d45268aa1097e037c09d8d8a81bf02d407d895f01920f145268aa1011a4c64a7884bf27e24fcc9be84c301be174207fcf8d0dfe) (ReplayFast.packedGroup 6 0x27c24d8049033e106c7398dc28093000c59b8dbf045a1acc245804926a615e474b40619d3238ec2c4800701c6036c07389910fbe3a5c33d83670ed606ca01dd4a3103a224441187a7103242442a68ad926c6301495c883280532cdc2c4800700561d9ca5c825f04a6154407d915f1c9a528c40c8823103a42443d38891005236fc7478e8718d2193c56c9363180a20cc86a83c7011500a615f8deb01de3c92003d38100c600ec030959300563dfc00480c705323bdc00a801f1f760e347c780290ade152c72e94a30302309c1018819103a051c30f907d0142001c03c8b6519f209bcac887e280c3018400b801e80c301a414c8253062e4e047c780631f76152c1c680151e6616fc7c780291cba018403e90c519b2051c36d81831ae241c48a8406984a63ccc9c08f8f00c63eec2a5838d00521e547b68009003e16fc00a8e5d00c201f48628cd90542051c3b2861f01be060c0b440619f1e00a472e87d7025a08fa01dd3811f1e018c7dd854b071a00a4005806900561e5412f82610216397400f8f6d29462064848803b1c02094c00f8e5d294620647998061012901a6031800b018e3db2031c38d166e05747004057803e03ec13095928077031caa5825304d222147998035857e3c9200ac25f002a021c12a8035007e01a42428945010e00ea00ac0b5002900ce00180f6802b000c01f825f002a00cc0618e5f145613bc0f092c28067018c131801f270200cc0f480150836095412f803f012e03947948f6f0b7e00a402b91431032209403380711ee62fdc696806d12a501c612f803f002a00d404481ab099e4c3c01780a3076239fc385406d89de4c3ca2140678006030a031c003006a018c033808880c7098c9c08033002a106c01a825f007e01b472f806280db000c033c01525d2030a031c01f01ca3dbc7b98029277a53ac6f0822f22b5017600180ae806702d41fe825f04c600fc00f80332b263c14063800b2356017403b86ff136d017612f803f2b2646ac01f91411f1e097cac980c71dee3c147dd8f7f16ae151400a841b0212016c45740578a9e430c8a1403387fa097c01f802ba672088c1cc8794802b02d412f80570056019c04380150ac600d4348809b0cba017427b803280bb021c140805c8057005412a825f0066018c01584f927822512015c02b00ae00cc00a819909ea158ca918cc70cba3cd2031c05700662e9c523825f007e039421c8f6e8067291c01f80328057015c52380150ac600fc829802b09ea129c6d6893a802b291c01f801500671ad4015401580ae2e9c12f825504c600fca5b80152a4646cc019865d00a9015e52386b5007e0242016c00328e100861d880a6803f007c0168dfe803f015c00f908300ae007c2b1802126f23daa00fc01f00da0a2a010c06d00163bd402b803f1cb63ee47c6921d00424b3200fcf6b27023e3402b803f1cb6007c01c806d1f72018c7de91cd139608541018ef480c74e040368fb91f1a348c40d878911ea3bd40638f570c9e01b47dc93811f1a348c40d878911ea207c44c88192122487402b803f1cb6007c21b867b057a3df41298f31012a01f407180632246166429787650fc208f2036c0fb1ed5015e016808e806f000c250402da3563daa010c56f01b6038c00f8043243a3e34891911f2a621dac40c907d1b0207d40a1911b113e22943fe8123276a043c995400d85a6032c0339522800700b40014005816a48ea001c0b5000a000c040808d0c3a01b46ff8df51b6616f408e8df1004e3362002c021000a00340408071006e04140949174806f00b4002820c804300140068081005a4e04106802100ae02d4a8a811e804300341d680c8800b0034306800502421dec07e40058d32001431e93810042265c6f0961505a2004477c95a3016a478425881108043001431e859d0d7e168c01b80ba800b00343a88004801b020401080f9001a00441ca86eb28ae0bd4175877b0572125c579400d804202048cb80c9078a020400682ea8043020407c802d0102083418f80cd062203f43bd80210ac607ac9cd92ba8043035c040811d041a0c7c06680e90622428404680f5095e00840d388808043047404690a101ea129c0d4861d034a304401080b501d50336040811d041a0c7c85080cd1fe20494094c3c50019049600180b520890476040914081af428406b8003800600b6040802c8007047406e80c9023a000c090c08105e9047e9be846506d104760d4808100d902162b780848113022402e40b3833a02ca080c101190d03d605a950901e9046e30885d6822339a4523410d82061dd445e841502b24e7c2088173276603c2033c103021a00240b58067131a2252086c0670206005c21141099c020b046df40678eea040c00b8bb902d658bc37286df2b8653b43708dd3002e378406e84a10026019c17b86aa82071a1435a8685010e01d40848103016a00aa084c1090e4a1a14043828e82130c94043895282071a14523408383a6020a080c013073903f6046864081f7002415240e9811a53c202dc21b00b5031608b86368177074425e4033862e00ca00cc019054d02963a7833a8107014c0414065a7264c3c95e401780ca005c0048261013302d4acc406580ca002404c80170e421c5c29181c10e46021c05a80fa80d700bc8ad4065811a156c98d80170012098405a8110802f0264004801700ca))) (q (ReplayFast.packedGroup 6 0xd8400e4021816a00943674003800600cc34c802100aa247c35d8043014a040c05a80751f7e2a54515930d2abe3d6a02ac0030066040c34c8017270202d420d81ff013600b2019c02100065854019891f016a566400b82312482542452940338066014605a8005800a019a019c02100065854ae190cf007202d4019877d00ca4c3c39380c500d2566201ed0c50a66067a010c003016a00bc008915a80074e0400b81e703d200540178053016a0854359800305d2087c0308051007a0024a76941d00aa08c409c939315be4a4c0808075055e09dc5158543124601fc12983bb012a008408d4055800600f400494ed043e079c3598033000a4c3c01780b5257a397c9ec80691245014610a80b500a600bc00a801700c2000c10f81e703d200f400494ed00ba014409c939315be4a4c9b58075022655fc1bb824d01063efc132877d00aa01bc016405d80ba019a030c06100c501763be930f257a093201ec003043e005c05a801f002a014c359805d0206294c2ee805b00da02d4017841b00790176001821f016a00bc3598f170079000e04980bf0d9e4a8c046805d08562afc001952305a61df454a400380ba024c95186cf03d202d433f800300ce0194047405d816a01aa001c0b50122000c02e408d816a48349d7806680fb01f4a518147103205f48488c510669014600494ed190e2b7cabf91d500f60144046409d82ba37c204bc015005e0384129809680b700bc6df8ea11c763a5402d94a2813700541298e210f4645f202bce011f763bdc1558f8e8063009c35b803100471adc5f7834b25fa1bd437c8823103a14bc2b585690ade02dc3d388910bc6373c72387e50046015a018cdf1053a3baa013cf8b1cb237f47798f2f004e4b342df88b51a6e2b643eb90c50db6058c01840979f1639647508dfd01de3cba02ec05d13a500861348020812b09a405940038006274a048d31f13a5013e134804e811f09a4323408d922e274a045c40913a5022606a89d2810f3c1c4e94081a722274a03fc80513a501ee96289d2807709a401d407984fe274a03bc24513a501c612189d280df09a4128404d94a6014c0268a4b24ce0a52036c12b148d017e03d813680af1edc05c80bd0139004634c93812c2a0042018c3230172180c3b2805f00621f9c40388bf030a09c4826823680631ef409181571dfd00969c08010803715dc1a9801a80333e0c6f88e531f0216f403f81f88027528c88f8db2801b0034002c005002614745738025003201b2012c025270200c434c8090806300645234025800a004c0128019078a291c018810319422114a8786b500ad00c600c9492805b00541334013802e1de429181c323fe006403a806f00621aa41aa8357232615fc29d8013082e1c2423e802c80630064018402d8afe00646ef802d0161006603891ff12a6040c00c880f0fee19b4397407384a63c9a038d1ff09da228a037c025000b4e04037951923fe01d4002406faa3247fc5578725221e0a3a00cc0b516c2511c00c406da3fe0a42034c5c315fe0cd2031c06f208e3e2c014c6290051016e10f805b1cf101768f2805c80c3007c2a780010c460a2472c845308c21b72001c0032065015e001810c80ab000c06040538006293a027c0030705012600182d6808b000c825404180061e0201fc003221900ee00194a8804b000c022401980062ae2006c00301e1002601f800d27be00640818009085600cc25681bc80330024006807508ae02d422a841b085600e44e5801912a2337c19a94368033003434c8009016a397c21585630072272c0e792bd27b204cc57f94370226170c463874f144e01ca004c00d001219b405a89531cbe0cfc40787f70e5d00268e685630072272c0068009020600643408025224200ec56992bd12924f640998287022a10840209109009e0bbc3bc95890af9010629e858104a202a4133403b801a4af400c8039001a00ec1bc894903e500ee0818039139600341be8581130900960818039139600340e9805327b204cc1779589260e034cb10401980ea00360068131089e115422b841b07a6021c0be8699001246ac4e58563001600cc98781e1237a0bbc46382cb2162072c8338253081e02d400f8855003220b490887d3104253dc5af40199be63e541558f80801b021c34780b5001a4c342729083034e35045238055007628aa006c00d0326069c043868f00821af466380391396158c2158043004a535c1968320801b010405a80870d1e1af43618339198e4e4c1e980090072272c2b1842b23660034021813917ae099c00c8a3b137e50da020c0870d1e1af40208043807210ac4694041816a01040d3803b034e4e5c043804900860152024c48f147d010e2b091d080834e5c05a9083039d00ee043856312ae2f5a01acfbb0dfe0382014c623003d003e9c0800705820c5cac9800f1d4200ac0638e790ade002c8af80d922463a52007c22d2282003a00ec0351d0d0046008959304a6097c59b858904c2015c0d481a51eba393c7938041020d004601480111bc2004c11680090ab2102c2ff8003045a52ac15c85b28023003c129800705822cdc6ab400f800e03ec2a68de1003a00440078029018e03740048299166e3a546df8e3b1cf2528c02188191046207c40e87850f4e2264448803b1d0e094c07290c7225e1bfc29785330b6e16f474c8061015a) (q (ReplayFast.packedGroup 5 0x17c0a3400f800e004405a801714a6014c00f80030b2a00b401c809323b656647b681ed022e1bfc00c8086800302d402980170022007c52980350052000400381e9027e474463a8015005e03cc007821f05b603fc19586ff1cba386c7cf400f816a004400b802d03d2001c0499599001e00e418d80770019004605a8013006e001c0f49379005e004400e9083085600867af836908ce3d9200ec261000e004c52981e926f24e047b6867901350066001804b00a6180c2b8911110160d12009c019016a004a00cc007000600240e380928027000c00983f924ce3db2009c0110006014c2ca8a532702098400f8007005e014c2ed8c75007207a41298081002a0c5c10a8013023204d44f880ed010a00748ac8f8f1e6639740be8d368027001c02985db0c0631d40938215002619e4339866f004e021495940139f323e3c77b82c91f6215cc00987f301a2474a008c019016a004200cc007000600240e3868f0126113c18d825301110046003803900220164906953d0b0a00540f4937904a602243cd8f1f0636045c46594ef281a033c1c791b88023001c01c8003005e00540f4825305520204008938100310076339866f2565006600b801f18ea024c10a800313e20bbc165803100ad004600182a903d200540178017062e001c10a84bf034e04d48e8805300c203cc19a908d0099001e9c08006801b0c6c906807124d5001e05a800d002a0d3c002800703d20034035821f00061a3c4fe8873083600443999436802308540178015000e01ac10f8699002e000c439939b00a60184041801100760f2c28d8066801b02d4035821f002e000c00381c7062e007c0178097243a005410a805300c2079c0f4805b20be00640068e2a8033000c0e38317002e007c0178097070a094ca0187250836022c8de939b003a0f2c02783af07660e6c1b280191032580a00ec51b0081001e05a8006801f079c0f4908f066e06d2003c007002a00bc0079593045a087ca1493811245001e05a9381005e456c10f822d000e005c00f854d04a60c5c00a821522be3c5c04b805b0d6e0274891802301120212008c07b28e601e2001c0030022473400880210d320072010c0530022040c5298017000602d400f85db0bba45044d18015005e1d943368327012e481430f858d101e202c3fb82c9058a417c01080df1781008636b80aa803b000c8a080b51eba014c008810314a6005c05a801f0bb6177400a83271c9e3d6c03e80728023004400191a90d9e02d492380668023000c4d18003228202d478b8017003e00840088015001e025c8af800700a61acc005858d018e1d9c726802b294600f412988190cde) (ReplayFast.packedGroup 3 0x2d40028001239a000c1f780071d42450400b801f1346002c04b82bb1ed2031c7aa4005800600041f780b50012005c00f8007006a00145294009816a000c00083ef005e094c130801f2282001c7c58fbb1bfa3cbc2df8afd0de6499a003c001000600fa000c0510006004400083f90092026400181e9000208241fc80450022005c01680070072006c19b906e8003004400b802d03d200bc003803900060004841800908564e6c049800d016a0082000c011002e00b411a81e9002a00bc0038215016a014c529801f006a04fc63a861f23a20004007821f05b603fc19586ff1f32380472e8ef7008e131ca2e815b01b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38584 : (runProg 6 (evenMask 217) (s38584,get4 s38584 0) p38584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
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
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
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
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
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
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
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
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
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
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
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
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h44 h76 h82 h86 h88 h90 h96 h100 h102 h108
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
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
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4553 u36 36) u38 38) u100 100) u102 102)
  have u81 := (R (R (R (R Z4554 u36 36) u38 38) u100 100) u102 102)
  have u33 := (R (R (R (R Z4555 u36 36) u38 38) u100 100) u102 102)
  have u97 := (R (R (R (R Z4556 u36 36) u38 38) u100 100) u102 102)
  have u12 := (R (R (R (R (R Z5012 u36 36) u38 38) u76 76) u100 100) u102 102)
  have u26 := (R (R (R (R (R Z5542 u36 36) u38 38) u90 90) u100 100) u102 102)
  have u32 := (R (R (R (R (R Z5708 u36 36) u38 38) u96 96) u100 100) u102 102)
  have u16 := (R u32 (R u15 (R u12 Z764 12) 15) 32)
  have u28 := (R u32 (R u26 (R u12 Z1406 12) 26) 32)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s38584 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R Z7677 u28 28),(R u1 Z3 1)⟩,⟨Z951,Z5503,Z951,Z951⟩,⟨Z2112,Z6250,Z2112,Z2112⟩,⟨(R u63 Z2814 63),(R Z6805 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3774,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1181,(R (R Z5786 u36 36) u100 100),Z1181,Z1181⟩,⟨Z2241,(R Z6380 u88 88),Z2241,Z2241⟩,⟨Z2997,Z7065,Z2997,Z2997⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4861 u36 36) u100 100),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1478,Z5869,Z1478,Z1478⟩,⟨Z2401,Z6499,Z2401,Z2401⟩,⟨Z3196,(R Z7333 u28 28),Z3196,Z3196⟩⟩,⟨⟨Z688,Z5183,Z688,Z688⟩,⟨Z1885,Z6064,Z1885,Z1885⟩,⟨(R u113 Z2634 113),Z6652,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R Z3316 u96 96),(R Z7522 u88 88),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,Z7712,(R u1 Z37 1)⟩,⟨(R u82 Z999 82),Z5640,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u44 Z2139 44),Z6287,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2870,Z6838,Z2870,Z2870⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3829,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u26 Z1242 26),(R (R Z5802 u38 38) u102 102),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2313,Z6410,Z2313,Z2313⟩,⟨(R u127 Z3045 127),(R Z7092 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4891,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1507 26),Z5978,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2502 u108 108),Z6535,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3220,Z7395,Z3220,Z3220⟩⟩,⟨⟨Z712,Z5255,Z712,Z712⟩,⟨Z1981,Z6098,Z1981,Z1981⟩,⟨Z2682,Z6703,Z2682,Z2682⟩,⟨Z3373,(R Z7546 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3689,Z7757,(R u1 Z90 1)⟩,⟨(R u86 Z1051 86),Z5705,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2155,Z6315,Z2155,Z2155⟩,⟨(R Z2907 u88 88),Z6894,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z318 15),Z3879,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1307 26),Z5818,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2349,Z6448,Z2349,Z2349⟩,⟨Z3108,Z7125,Z3108,Z3108⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z5118 u38 38) u102 102),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u32 (R (R Z1628 u28 28) u31 31) 32),Z6008,(R u32 (R (R Z1628 u28 28) u31 31) 32),(R u32 (R (R Z1628 u28 28) u31 31) 32)⟩,⟨(R u113 Z2534 113),Z6564,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7437,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z742 79),Z5299,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2028,Z6126,Z2028,Z2028⟩,⟨(R u49 Z2717 49),Z6737,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3460,(R Z7571 u28 28),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z147,Z3739,Z147,Z147⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z5769 u36 36) u100 100),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2187,(R (R Z6354 u28 28) u88 88),Z2187,Z2187⟩,⟨(R u113 Z2952 113),Z6969,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z365,Z4800,Z365,Z365⟩,⟨Z1389,Z5843,Z1389,Z1389⟩,⟨Z2375,(R Z6472 u28 28),Z2375,Z2375⟩,⟨(R u127 Z3152 127),(R Z7293 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z618,(R (R Z5155 u36 36) u100 100),Z618,Z618⟩,⟨Z1783,Z6038,Z1783,Z1783⟩,⟨(R u113 Z2575 113),Z6607,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3263 127),(R (R Z7504 u28 28) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5474 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6158,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R Z2775 u22 22),Z6778,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3536,(R Z7640 u28 28),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R Z7685 u28 28),(R u1 Z9 1)⟩,⟨Z961,(R (R Z5589 u38 38) u102 102),Z961,Z961⟩,⟨Z2119,Z6256,Z2119,Z2119⟩,⟨(R u127 Z2834 127),(R Z6818 u28 28),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3797,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1190 32),(R (R Z5790 u38 38) u102 102),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z6390 u88 88),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3008,Z7071,Z3008,Z3008⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4866 u36 36) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1491,Z5955,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6507,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3200,(R Z7340 u28 28),Z3200,Z3200⟩⟩,⟨⟨(R Z692 u16 16),Z5189,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6072,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2647,Z6667,Z2647,Z2647⟩,⟨Z3320,(R Z7527 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,Z7719,(R u1 Z44 1)⟩,⟨Z1006,(R (R Z5668 u36 36) u100 100),Z1006,Z1006⟩,⟨Z2143,(R Z6294 u88 88),Z2143,Z2143⟩,⟨Z2878,Z6846,Z2878,Z2878⟩⟩,⟨⟨(R u86 Z281 86),Z3842,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1273,(R (R Z5806 u38 38) u102 102),Z1273,Z1273⟩,⟨Z2327,Z6416,Z2327,Z2327⟩,⟨(R u127 Z3056 127),Z7100,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u26 (R u12 Z471 12) 26),Z4902,(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,⟨(R u32 Z1516 32),(R Z5984 u28 28),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2509 49),Z6540,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3224,(R Z7400 u88 88),Z3224,Z3224⟩⟩,⟨⟨Z717,(R (R Z5271 u36 36) u100 100),Z717,Z717⟩,⟨Z2002,Z6107,Z2002,Z2002⟩,⟨Z2691,Z6710,Z2691,Z2691⟩,⟨Z3392,(R Z7551 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3694,Z7839,(R u65 Z115 65)⟩,⟨(R u86 Z1058 86),(R (R (R (R Z5755 u36 36) u38 38) u100 100) u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2169,Z6328,Z2169,Z2169⟩,⟨(R Z2911 u88 88),(R Z6920 u28 28),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u79 Z334 79),Z3884,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R u26 (R Z1314 u18 18) 26) u28 28),Z5823,(R (R u26 (R Z1314 u18 18) 26) u28 28),(R (R u26 (R Z1314 u18 18) 26) u28 28)⟩,⟨Z2355,(R Z6455 u28 28),Z2355,Z2355⟩,⟨(R Z3118 u108 108),Z7131,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z531 15),Z5133,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1712,Z6018,Z1712,Z1712⟩,⟨(R u49 Z2543 49),Z6571,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3251 127),Z7462,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5445 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2039,Z6131,Z2039,Z2039⟩,⟨(R u113 Z2732 113),Z6746,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3465,Z7590,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z179,Z3747,Z179,Z179⟩,⟨Z1129,(R (R Z5773 u36 36) u100 100),Z1129,Z1129⟩,⟨(R u44 Z2197 44),(R Z6360 u88 88),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u113 Z2958 113),Z6985,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4807,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1429,Z5848,Z1429,Z1429⟩,⟨Z2381,(R Z6482 u28 28),Z2381,Z2381⟩,⟨(R u127 Z3163 127),(R Z7309 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5159 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6044,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u49 Z2595 49),Z6618,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z7509 u28 28) u88 88),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R (R Z5478 u38 38) u102 102),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6163,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6791,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3543,(R Z7645 u28 28),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,Z7693,(R u65 Z20 65)⟩,⟨(R Z967 u81 81),(R (R Z5614 u36 36) u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z2130 u97 97),Z6268,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u127 Z2846 127),(R Z6825 u28 28),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3813,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1200 32),(R (R Z5794 u38 38) u102 102),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z6396 u88 88),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R Z3015 u90 90),(R (R Z7083 u28 28) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4873 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1496,Z5966,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6520,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3210,Z7349,Z3210,Z3210⟩⟩,⟨⟨Z702,(R (R Z5212 u36 36) u100 100),Z702,Z702⟩,⟨(R (R Z1918 u97 97) u102 102),Z6087,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨Z2665,Z6690,Z2665,Z2665⟩,⟨Z3327,(R Z7531 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,Z7730,(R u65 Z65 65)⟩,⟨Z1016,(R (R Z5675 u38 38) u102 102),Z1016,Z1016⟩,⟨(R u44 Z2147 44),Z6300,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2886,Z6873,Z2886,Z2886⟩⟩,⟨⟨(R u86 Z290 86),Z3861,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5810 u38 38) u102 102),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2338,Z6428,Z2338,Z2338⟩,⟨(R u127 Z3063 127),(R Z7111 u28 28),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z503,Z5069,Z503,Z503⟩,⟨Z1536,Z5991,Z1536,Z1536⟩,⟨(R u49 Z2515 49),Z6548,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3228,(R Z7409 u88 88),Z3228,Z3228⟩⟩,⟨⟨Z721,(R (R Z5276 u36 36) u100 100),Z721,Z721⟩,⟨Z2007,(R Z6114 u88 88),Z2007,Z2007⟩,⟨(R Z2697 u100 100),Z6715,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3399,(R Z7556 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3701,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1075 u81 81),(R (R (R (R Z5759 u36 36) u38 38) u100 100) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2179,Z6340,Z2179,Z2179⟩,⟨(R u49 Z2926 49),(R Z6948 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4756,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5827,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2364,(R Z6460 u28 28),Z2364,Z2364⟩,⟨(R Z3122 u108 108),Z7151,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z556 79),Z5137,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1736 u33 33) u36 36),Z6023,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u49 Z2549 49),Z6588,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3255 127),(R Z7491 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z750 79),Z5453,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6139,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2743 113),(R Z6767 u28 28),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3501,Z7631,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3762,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1154 u31 31),(R (R Z5777 u36 36) u100 100),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2209,(R Z6370 u88 88),Z2209,Z2209⟩,⟨Z2977,Z7000,Z2977,Z2977⟩⟩,⟨⟨Z386,(R (R Z4829 u38 38) u102 102),Z386,Z386⟩,⟨(R (R Z1444 u76 76) u90 90),Z5855,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2390,(R Z6487 u28 28),Z2390,Z2390⟩,⟨Z3175,(R Z7316 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5163 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1810,Z6052,Z1810,Z1810⟩,⟨(R u49 Z2609 49),Z6624,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7513 u88 88),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z924,Z5491,Z924,Z924⟩,⟨Z2095,Z6168,Z2095,Z2095⟩,⟨Z2790,(R Z6796 u88 88),Z2790,Z2790⟩,⟨Z3553,(R Z7650 u28 28),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,Z7698,(R u65 Z28 65)⟩,⟨Z977,(R (R Z5621 u38 38) u102 102),Z977,Z977⟩,⟨(R Z2135 u97 97),Z6280,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z2852 127),Z6832,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3823,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1235,(R (R Z5798 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2300,(R Z6402 u28 28),Z2300,Z2300⟩,⟨(R u63 Z3019 63),(R Z7087 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4880,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z5972,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R Z2478 u16 16),Z6528,(R Z2478 u16 16),(R Z2478 u16 16)⟩,⟨Z3215,Z7359,Z3215,Z3215⟩⟩,⟨⟨Z706,Z5219,Z706,Z706⟩,⟨(R Z1923 u97 97),Z6092,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2672 u36 36),Z6696,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3353,(R Z7538 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3668,Z7751,(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R Z5679 u38 38) u102 102),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R u44 Z2151 44),Z6308,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2897,Z6883,Z2897,Z2897⟩⟩,⟨⟨(R u15 Z308 15),Z3873,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1287 u81 81),(R (R Z5814 u38 38) u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2344,Z6440,Z2344,Z2344⟩,⟨(R Z3093 u28 28),(R Z7117 u28 28),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5093 u38 38) u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5999,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),Z6559,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3237 63),(R Z7423 u28 28),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z732 15),Z5292,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2015,Z6120,Z2015,Z2015⟩,⟨(R u49 Z2701 49),Z6728,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3454,(R Z7564 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3726,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1110 86),(R (R Z5763 u36 36) u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2183 u108 108),Z6347,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2940 113),(R Z6956 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z353,(R (R Z4775 u38 38) u102 102),Z353,Z353⟩,⟨Z1371,Z5838,Z1371,Z1371⟩,⟨Z2371,(R Z6466 u28 28),Z2371,Z2371⟩,⟨(R u63 Z3127 63),Z7162,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R (R Z5151 u36 36) u100 100),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6028,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6595,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3259 127),(R Z7500 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5469 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2065,Z6147,Z2065,Z2065⟩,⟨Z2753,Z6773,Z2753,Z2753⟩,⟨Z3519,(R Z7635 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3767,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1176 u88 88),(R (R Z5781 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2236 u108 108),(R Z6375 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u26 Z2984 26),(R Z7054 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z397,(R (R Z4840 u38 38) u102 102),Z397,Z397⟩,⟨Z1452,Z5863,Z1452,Z1452⟩,⟨Z2397,(R Z6492 u28 28),Z2397,Z2397⟩,⟨Z3188,(R Z7320 u28 28),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z660 79),Z5175,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6059,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u113 Z2623 113),Z6640,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3293 127),(R Z7518 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z943 u17 17),Z5496,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R Z2107 u33 33),Z6242,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R Z2800 u102 102),(R Z6800 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3572,(R Z7670 u28 28),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R Z7682 u28 28),(R u1 Z4 1)⟩,⟨Z952,Z5504,Z952,Z952⟩,⟨Z2113,Z6252,Z2113,Z2113⟩,⟨(R u63 Z2815 63),Z6815,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1187 32),(R (R Z5787 u36 36) u100 100),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u44 Z2245 44),(R Z6386 u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3002,Z7066,Z3002,Z3002⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4862 u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1479,Z5870,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6500,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3197,(R Z7334 u28 28),Z3197,Z3197⟩⟩,⟨⟨Z689,Z5186,Z689,Z689⟩,⟨(R (R Z1892 u33 33) u38 38),Z6067,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u113 Z2635 113),Z6660,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3317,(R Z7523 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,Z7715,(R u1 Z39 1)⟩,⟨(R u82 Z1000 82),Z5650,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u44 Z2140 44),Z6288,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2871,Z6841,Z2871,Z2871⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3830,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1251,(R (R Z5803 u38 38) u102 102),Z1251,Z1251⟩,⟨Z2318,Z6411,Z2318,Z2318⟩,⟨(R u127 Z3049 127),(R Z7093 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4895,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1510,Z5980,Z1510,Z1510⟩,⟨(R Z2503 u108 108),Z6536,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3221,Z7396,Z3221,Z3221⟩⟩,⟨⟨Z714,(R (R (R (R Z5268 u36 36) u38 38) u100 100) u102 102),Z714,Z714⟩,⟨Z1989,Z6099,Z1989,Z1989⟩,⟨Z2684,Z6704,Z2684,Z2684⟩,⟨Z3375,(R Z7548 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,Z7758,(R u1 Z91 1)⟩,⟨(R u86 Z1052 86),Z5706,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2156,Z6316,Z2156,Z2156⟩,⟨(R Z2908 u88 88),Z6899,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u15 Z320 15),Z3880,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R u26 (R Z1309 u18 18) 26) u28 28),Z5819,(R (R u26 (R Z1309 u18 18) 26) u28 28),(R (R u26 (R Z1309 u18 18) 26) u28 28)⟩,⟨Z2351,(R Z6450 u28 28),Z2351,Z2351⟩,⟨Z3110,Z7126,Z3110,Z3110⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5126,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32),Z6014,(R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32),(R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6566,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u127 Z3248 127),Z7440,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z743 79),Z5309,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2029,Z6127,Z2029,Z2029⟩,⟨(R u49 Z2719 49),Z6738,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3462,(R Z7577 u28 28),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3742,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z5770 u36 36) u100 100),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R Z2188 u108 108),(R (R Z6356 u28 28) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2953 113),Z6970,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z366,Z4801,Z366,Z366⟩,⟨Z1390,Z5845,Z1390,Z1390⟩,⟨Z2377,(R Z6478 u28 28),Z2377,Z2377⟩,⟨(R u127 Z3153 127),Z7304,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5156 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6039,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6608,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u63 Z3265 63),(R (R Z7505 u28 28) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5475 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6159,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6779 u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3539,(R Z7641 u28 28),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R Z7686 u28 28),(R u1 Z12 1)⟩,⟨(R Z964 u81 81),(R (R (R (R Z5608 u36 36) u38 38) u100 100) u102 102),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2121,Z6260,Z2121,Z2121⟩,⟨(R u127 Z2837 127),(R Z6819 u28 28),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3799,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1191 32),(R (R Z5791 u38 38) u102 102),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z6391 u88 88),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3012,Z7080,Z3012,Z3012⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4869 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1492,Z5956,Z1492,Z1492⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6508,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3201,(R Z7341 u28 28),Z3201,Z3201⟩⟩,⟨⟨(R Z694 u16 16),Z5190,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1897 u33 33),Z6078,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2652,Z6668,Z2652,Z2652⟩,⟨Z3324,(R Z7528 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,Z7727,(R u65 Z62 65)⟩,⟨(R u82 Z1010 82),(R (R Z5671 u36 36) u100 100),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2144,(R Z6295 u88 88),Z2144,Z2144⟩,⟨Z2881,Z6847,Z2881,Z2881⟩⟩,⟨⟨Z284,Z3847,Z284,Z284⟩,⟨Z1274,(R (R Z5807 u38 38) u102 102),Z1274,Z1274⟩,⟨Z2328,Z6419,Z2328,Z2328⟩,⟨(R u127 Z3057 127),Z7106,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z5058,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R u26 Z1519 26),Z5986,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2510 49),Z6543,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3225,(R Z7402 u88 88),Z3225,Z3225⟩⟩,⟨⟨Z718,(R (R Z5273 u36 36) u100 100),Z718,Z718⟩,⟨Z2003,Z6108,Z2003,Z2003⟩,⟨(R Z2694 u100 100),Z6711,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3393,(R Z7553 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3696,Z7852,(R u65 Z116 65)⟩,⟨(R u86 Z1059 86),(R (R (R (R Z5756 u36 36) u38 38) u100 100) u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2170,Z6334,Z2170,Z2170⟩,⟨Z2912,Z6929,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z335 79),Z3885,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1341,Z5824,Z1341,Z1341⟩,⟨Z2358,(R Z6456 u28 28),Z2358,Z2358⟩,⟨Z3119,Z7133,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z550 79),Z5134,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z6019,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u49 Z2544 49),Z6572,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3252 127),Z7467,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z747 79),Z5449,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2040,Z6132,Z2040,Z2040⟩,⟨(R u113 Z2733 113),Z6747,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3467,Z7596,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3756,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1130,(R (R Z5774 u36 36) u100 100),Z1130,Z1130⟩,⟨(R u44 Z2198 44),(R Z6362 u88 88),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2961,Z6988,Z2961,Z2961⟩⟩,⟨⟨(R Z378 u16 16),Z4810,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5849,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2384,(R Z6483 u28 28),Z2384,Z2384⟩,⟨(R u127 Z3164 127),(R Z7310 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5160 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1791 u33 33),(R Z6046 u88 88),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u49 Z2596 49),Z6619,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3269 63),(R (R Z7510 u28 28) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5479 u38 38) u102 102),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2083,Z6164,Z2083,Z2083⟩,⟨Z2781,(R Z6793 u88 88),Z2781,Z2781⟩,⟨Z3546,(R Z7646 u28 28),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,Z7694,(R u65 Z21 65)⟩,⟨(R Z969 u81 81),(R (R Z5618 u38 38) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2131 u97 97),Z6272,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u127 Z2847 127),(R Z6826 u28 28),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3814,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1201,(R (R Z5795 u38 38) u102 102),Z1201,Z1201⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z6398 u88 88),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R Z3016 u90 90),(R Z7084 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4874 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1497,Z5967,Z1497,Z1497⟩,⟨Z2454,Z6522,Z2454,Z2454⟩,⟨Z3211,Z7350,Z3211,Z3211⟩⟩,⟨⟨Z703,(R (R Z5213 u38 38) u102 102),Z703,Z703⟩,⟨(R (R Z1919 u97 97) u102 102),Z6088,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R Z2668 u36 36),Z6691,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3328,(R Z7532 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,Z7731,(R u65 Z66 65)⟩,⟨(R Z1021 u88 88),(R (R Z5676 u38 38) u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u44 Z2148 44),(R Z6302 u28 28),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2888,Z6878,Z2888,Z2888⟩⟩,⟨⟨(R Z295 u102 102),Z3864,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5811 u38 38) u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2341,Z6434,Z2341,Z2341⟩,⟨Z3071,(R Z7112 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5070,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u86 Z1546 86),Z5992,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2518 49),Z6555,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3229,(R Z7410 u88 88),Z3229,Z3229⟩⟩,⟨⟨Z722,(R (R Z5281 u38 38) u102 102),Z722,Z722⟩,⟨Z2009,(R Z6115 u88 88),Z2009,Z2009⟩,⟨(R Z2698 u100 100),(R Z6717 u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3434,(R Z7561 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3703,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R (R (R Z5760 u36 36) u38 38) u100 100) u102 102),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2180,Z6342,Z2180,Z2180⟩,⟨(R u49 Z2927 49),(R Z6949 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4765,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5828,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2367,(R Z6462 u28 28),Z2367,Z2367⟩,⟨(R Z3123 u108 108),Z7157,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R (R Z5148 u36 36) u38 38) u100 100) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6024,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u113 Z2568 113),Z6590,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3256 127),(R Z7494 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R (R Z5464 u36 36) u38 38) u100 100) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6140,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2744 113),Z6768,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3505,Z7632,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3763,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1167,(R (R Z5778 u36 36) u100 100),Z1167,Z1167⟩,⟨Z2229,(R Z6371 u88 88),Z2229,Z2229⟩,⟨(R u26 Z2978 26),Z7021,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z390,Z4835,Z390,Z390⟩,⟨(R (R Z1445 u76 76) u96 96),Z5857,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2393,(R Z6488 u28 28),Z2393,Z2393⟩,⟨Z3177,(R Z7317 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5164 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1811,(R Z6054 u28 28),Z1811,Z1811⟩,⟨(R u49 Z2610 49),Z6628,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7514 u88 88),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z935,Z5492,Z935,Z935⟩,⟨Z2096,Z6234,Z2096,Z2096⟩,⟨(R u86 Z2792 86),(R Z6797 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3563,(R Z7651 u28 28),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3633,Z7701,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z980,(R (R Z5622 u38 38) u102 102),Z980,Z980⟩,⟨Z2136,Z6282,Z2136,Z2136⟩,⟨Z2855,Z6835,Z2855,Z2855⟩⟩,⟨⟨(R Z269 u38 38),Z3826,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u26 Z1236 26),(R (R Z5799 u38 38) u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2303,(R Z6404 u28 28),Z2303,Z2303⟩,⟨(R u63 Z3024 63),(R Z7088 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4881,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1503 32),(R Z5974 u88 88),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2494,Z6530,Z2494,Z2494⟩,⟨Z3216,Z7361,Z3216,Z3216⟩⟩,⟨⟨Z708,Z5220,Z708,Z708⟩,⟨Z1977,Z6094,Z1977,Z1977⟩,⟨(R Z2673 u36 36),Z6698,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3357,(R Z7539 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,Z7752,(R u65 Z70 65)⟩,⟨(R (R Z1045 u17 17) u22 22),Z5692,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u44 Z2152 44),Z6310,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2899,(R Z6887 u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u15 Z309 15),Z3874,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1294 26),(R (R Z5815 u38 38) u102 102),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2345,Z6442,Z2345,Z2345⟩,⟨Z3099,Z7118,Z3099,Z3099⟩⟩,⟨⟨(R Z510 u90 90),Z5099,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6000,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),Z6560,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3239 63),(R Z7424 u28 28),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z734 15),Z5294,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2024,(R Z6122 u28 28),Z2024,Z2024⟩,⟨(R u49 Z2705 49),Z6729,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3455,(R Z7565 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z139,Z3727,Z139,Z139⟩,⟨(R u86 Z1111 86),(R (R Z5764 u36 36) u100 100),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2184 u108 108),Z6348,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2943 113),(R Z6957 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z354,Z4777,Z354,Z354⟩,⟨Z1375,Z5839,Z1375,Z1375⟩,⟨(R Z2372 u38 38),(R Z6467 u28 28),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3128 63),Z7169,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R Z5152 u36 36) u100 100),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R (R Z1762 u97 97) u100 100),Z6030,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u113 Z2572 113),Z6596,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3260 127),(R (R Z7501 u28 28) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5470 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2066,Z6148,Z2066,Z2066⟩,⟨Z2755,Z6775,Z2755,Z2755⟩,⟨Z3521,(R Z7636 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3769,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1177 u88 88),(R (R Z5783 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2237 u108 108),(R Z6376 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2986,Z7057,Z2986,Z2986⟩⟩,⟨⟨(R Z400 u88 88),Z4846,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1469 u31 31),Z5864,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2398 u102 102),Z6494,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3191,Z7329,Z3191,Z3191⟩⟩,⟨⟨Z669,Z5176,Z669,Z669⟩,⟨(R (R Z1815 u97 97) u100 100),Z6060,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2624 113),Z6643,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3295 127),(R Z7519 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z948,Z5497,Z948,Z948⟩,⟨(R Z2108 u33 33),Z6244,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2806,(R Z6802 u88 88),Z2806,Z2806⟩,⟨Z3574,(R Z7671 u28 28),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,(R Z7683 u28 28),(R u1 Z5 1)⟩,⟨Z953,Z5506,Z953,Z953⟩,⟨Z2115,Z6254,Z2115,Z2115⟩,⟨(R u63 Z2821 63),Z6816,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3794,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1188,(R (R Z5788 u36 36) u100 100),Z1188,Z1188⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z6387 u88 88),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3003,Z7067,Z3003,Z3003⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4864 u36 36) u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1480,Z5872,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6503,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3198,(R Z7335 u28 28),Z3198,Z3198⟩⟩,⟨⟨Z690,Z5187,Z690,Z690⟩,⟨(R (R Z1893 u33 33) u38 38),Z6068,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u113 Z2636 113),Z6663,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3318,(R Z7524 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,Z7716,(R u1 Z40 1)⟩,⟨Z1004,(R (R (R (R Z5663 u36 36) u38 38) u100 100) u102 102),Z1004,Z1004⟩,⟨Z2141,Z6290,Z2141,Z2141⟩,⟨Z2872,Z6842,Z2872,Z2872⟩⟩,⟨⟨Z275,Z3831,Z275,Z275⟩,⟨Z1254,(R (R Z5804 u38 38) u102 102),Z1254,Z1254⟩,⟨Z2319,Z6412,Z2319,Z2319⟩,⟨(R u127 Z3050 127),(R Z7094 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z455,Z4899,Z455,Z455⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z5982 u28 28),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨Z2504,Z6538,Z2504,Z2504⟩,⟨Z3222,(R Z7398 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z715,(R (R Z5269 u36 36) u100 100),Z715,Z715⟩,⟨Z1990,Z6100,Z1990,Z1990⟩,⟨Z2686,Z6706,Z2686,Z2686⟩,⟨Z3378,(R Z7549 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3691,Z7765,(R u1 Z92 1)⟩,⟨(R u86 Z1053 86),(R (R (R (R Z5753 u36 36) u38 38) u100 100) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2167,Z6320,Z2167,Z2167⟩,⟨(R Z2909 u88 88),Z6900,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 Z328 79),Z3881,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R u26 (R Z1310 u18 18) 26) u28 28),Z5820,(R (R u26 (R Z1310 u18 18) 26) u28 28),(R (R u26 (R Z1310 u18 18) 26) u28 28)⟩,⟨Z2352,(R Z6452 u28 28),Z2352,Z2352⟩,⟨Z3112,Z7127,Z3112,Z3112⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5128 u36 36) u100 100),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u32 (R (R Z1630 u16 16) u31 31) 32),Z6015,(R u32 (R (R Z1630 u16 16) u31 31) 32),(R u32 (R (R Z1630 u16 16) u31 31) 32)⟩,⟨Z2541,Z6567,Z2541,Z2541⟩,⟨(R u127 Z3249 127),Z7445,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z744 79),Z5311,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2030,Z6128,Z2030,Z2030⟩,⟨(R u113 Z2727 113),Z6742,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3463,Z7581,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3745,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u86 Z1122 86),(R (R Z5771 u36 36) u100 100),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2189,(R Z6358 u88 88),Z2189,Z2189⟩,⟨(R u113 Z2955 113),(R Z6975 u28 28),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z369,(R (R Z4804 u38 38) u102 102),Z369,Z369⟩,⟨Z1392,Z5846,Z1392,Z1392⟩,⟨Z2378,(R Z6479 u28 28),Z2378,Z2378⟩,⟨(R u127 Z3154 127),(R Z7307 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5157 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6040,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6615,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u63 Z3266 63),(R (R Z7506 u28 28) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5476 u38 38) u102 102),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z2080 u102 102),Z6160,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6782,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3540,(R Z7642 u28 28),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3615,(R Z7687 u28 28),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z965 u81 81),(R (R Z5610 u36 36) u100 100),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2122,Z6262,Z2122,Z2122⟩,⟨(R u127 Z2840 127),(R Z6821 u28 28),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3810,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1192,(R (R Z5792 u38 38) u102 102),Z1192,Z1192⟩,⟨(R u44 Z2254 44),(R Z6394 u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3013 u90 90),Z7081,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4870 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1494,Z5959,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6512,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3208,Z7343,Z3208,Z3208⟩⟩,⟨⟨(R Z695 u16 16),Z5191,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1911,Z6079,Z1911,Z1911⟩,⟨Z2654,Z6670,Z2654,Z2654⟩,⟨Z3325,(R Z7529 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,Z7728,(R u65 Z63 65)⟩,⟨(R u82 Z1011 82),(R (R Z5673 u38 38) u102 102),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2145,(R Z6296 u88 88),Z2145,Z2145⟩,⟨Z2883,Z6861,Z2883,Z2883⟩⟩,⟨⟨(R u86 Z285 86),Z3848,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1277,(R (R Z5808 u38 38) u102 102),Z1277,Z1277⟩,⟨Z2329,Z6420,Z2329,Z2329⟩,⟨(R u127 Z3061 127),(R Z7107 u28 28),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u26 Z478 26),Z5061,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u86 Z1534 86),Z5988,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2511 49),Z6546,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3226,(R Z7404 u88 88),Z3226,Z3226⟩⟩,⟨⟨Z719,(R (R Z5274 u36 36) u100 100),Z719,Z719⟩,⟨Z2004,Z6110,Z2004,Z2004⟩,⟨Z2695,Z6712,Z2695,Z2695⟩,⟨Z3395,(R Z7554 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3697,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1063,(R (R (R (R Z5757 u36 36) u38 38) u100 100) u102 102),Z1063,Z1063⟩,⟨Z2171,Z6336,Z2171,Z2171⟩,⟨(R u49 Z2920 49),(R Z6946 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3886,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1356,Z5825,Z1356,Z1356⟩,⟨Z2360,(R Z6458 u28 28),Z2360,Z2360⟩,⟨(R Z3120 u108 108),Z7135,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z551 79),Z5135,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z6020,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R u49 Z2546 49),Z6579,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3253 127),(R (R Z7489 u28 28) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z748 79),Z5450,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2050,Z6135,Z2050,Z2050⟩,⟨(R u113 Z2738 113),Z6764,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3498,Z7617,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3758,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1142,(R (R Z5775 u36 36) u100 100),Z1142,Z1142⟩,⟨Z2203,(R Z6363 u88 88),Z2203,Z2203⟩,⟨Z2965,Z6990,Z2965,Z2965⟩⟩,⟨⟨Z380,Z4811,Z380,Z380⟩,⟨(R (R Z1442 u90 90) u96 96),Z5851,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2386,(R Z6484 u28 28),Z2386,Z2386⟩,⟨(R u127 Z3165 127),(R Z7311 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5161 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1808,(R Z6047 u88 88),Z1808,Z1808⟩,⟨(R u49 Z2597 49),Z6620,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7511 u28 28) u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z917,Z5485,Z917,Z917⟩,⟨Z2084,Z6166,Z2084,Z2084⟩,⟨(R u86 Z2783 86),(R (R Z6794 u28 28) u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3547,(R Z7648 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,Z7695,(R u65 Z24 65)⟩,⟨Z970,(R (R Z5619 u38 38) u102 102),Z970,Z970⟩,⟨(R Z2133 u97 97),Z6278,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u127 Z2849 127),(R Z6827 u28 28),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z244,Z3816,Z244,Z244⟩,⟨(R u32 Z1202 32),(R (R Z5796 u38 38) u102 102),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6399 u88 88),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R Z3017 u90 90),(R Z7085 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4875 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1499,Z5968,Z1499,Z1499⟩,⟨(R u44 Z2465 44),Z6524,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3213,Z7355,Z3213,Z3213⟩⟩,⟨⟨Z704,Z5216,Z704,Z704⟩,⟨(R (R Z1920 u97 97) u102 102),Z6090,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R Z2670 u36 36),Z6692,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3351,(R Z7536 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3665,Z7732,(R u82 (R u65 Z67 65) 82)⟩,⟨Z1023,(R (R Z5677 u38 38) u102 102),Z1023,Z1023⟩,⟨(R u44 Z2149 44),(R Z6304 u28 28),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2891,Z6881,Z2891,Z2891⟩⟩,⟨⟨Z300,Z3866,Z300,Z300⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5812 u38 38) u102 102),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2342,Z6436,Z2342,Z2342⟩,⟨Z3082,(R Z7115 u28 28),Z3082,Z3082⟩⟩,⟨⟨(R Z507 u76 76),Z5090,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5995,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6556,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u63 Z3233 63),(R Z7411 u28 28),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z723,(R (R Z5282 u38 38) u102 102),Z723,Z723⟩,⟨Z2010,(R Z6116 u88 88),Z2010,Z2010⟩,⟨(R Z2699 u100 100),(R Z6719 u28 28),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3451,(R Z7562 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3706,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z5761 u36 36) u100 100),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2181,Z6344,Z2181,Z2181⟩,⟨(R u49 Z2929 49),(R Z6952 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4769,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1369,Z5833,Z1369,Z1369⟩,⟨(R Z2369 u38 38),(R Z6463 u28 28),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3124,Z7159,Z3124,Z3124⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5149 u36 36) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z6026,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2569 113),Z6591,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3257 127),(R Z7498 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5466 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2055 u36 36),Z6143,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2745 113),Z6769,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3506,(R Z7633 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3764,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1168,(R (R Z5779 u36 36) u100 100),Z1168,Z1168⟩,⟨Z2230,(R Z6372 u88 88),Z2230,Z2230⟩,⟨(R u26 Z2981 26),Z7032,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z392,Z4837,Z392,Z392⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5858,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R Z2395 u102 102),(R Z6490 u28 28),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3182,(R Z7318 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z658 79),Z5173,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6056 u28 28),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u113 Z2621 113),Z6631,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3291 127),(R Z7515 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z940 u17 17),Z5493,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z2104 u33 33),Z6236,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u86 Z2794 86),(R Z6798 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3564,(R Z7666 u28 28),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3635,Z7705,Z35⟩,⟨Z989,(R (R Z5623 u38 38) u102 102),Z989,Z989⟩,⟨(R u44 Z2137 44),Z6284,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2859,Z6836,Z2859,Z2859⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3827,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1238 26),(R (R Z5800 u38 38) u102 102),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2304,Z6407,Z2304,Z2304⟩,⟨(R u63 Z3025 63),(R Z7089 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4885,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1504 32),(R Z5975 u88 88),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2495,Z6532,Z2495,Z2495⟩,⟨Z3217,Z7387,Z3217,Z3217⟩⟩,⟨⟨Z709,(R (R Z5237 u36 36) u100 100),Z709,Z709⟩,⟨Z1978,Z6095,Z1978,Z1978⟩,⟨Z2678,Z6700,Z2678,Z2678⟩,⟨Z3359,(R Z7543 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3680,Z7753,(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1046 u17 17) u22 22),Z5700,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2153,Z6311,Z2153,Z2153⟩,⟨Z2902,Z6890,Z2902,Z2902⟩⟩,⟨⟨(R u15 Z314 15),Z3875,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u26 Z1295 26),(R (R Z5816 u38 38) u102 102),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2347,Z6443,Z2347,Z2347⟩,⟨Z3101,Z7120,Z3101,Z3101⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5100,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u32 Z1621 32),Z6003,(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨(R u113 Z2530 113),Z6562,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3242 63),Z7434,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z739 15),Z5295,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2025,(R Z6123 u28 28),Z2025,Z2025⟩,⟨(R u49 Z2706 49),Z6732,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3456,(R Z7566 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3729,Z141,Z141⟩,⟨(R u86 Z1112 86),(R (R Z5766 u36 36) u100 100),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2185 u108 108),(R Z6350 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2946 113),(R Z6958 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z356,Z4781,Z356,Z356⟩,⟨Z1381,Z5840,Z1381,Z1381⟩,⟨(R Z2373 u38 38),(R Z6468 u28 28),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3140 63),Z7171,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z5153 u36 36) u100 100),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6031,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u113 Z2573 113),Z6599,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3261 127),(R (R Z7502 u28 28) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5471 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2076,Z6155,Z2076,Z2076⟩,⟨Z2764,Z6776,Z2764,Z2764⟩,⟨Z3524,(R Z7637 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3771,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1179 u88 88),(R (R Z5784 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2238 u108 108),(R Z6378 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2992,Z7058,Z2992,Z2992⟩⟩,⟨⟨Z401,(R (R (R (R Z4859 u36 36) u38 38) u100 100) u102 102),Z401,Z401⟩,⟨(R Z1470 u31 31),Z5865,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2399 u102 102),Z6495,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3194,Z7331,Z3194,Z3194⟩⟩,⟨⟨Z671,Z5177,Z671,Z671⟩,⟨(R Z1817 u97 97),Z6062,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2632 113),Z6644,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3296 127),(R Z7520 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z949,Z5500,Z949,Z949⟩,⟨(R Z2109 u33 33),(R Z6246 u28 28),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u63 Z2808 63),(R Z6803 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3575,(R Z7672 u28 28),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,(R Z7684 u28 28),(R u1 Z8 1)⟩,⟨Z960,Z5507,Z960,Z960⟩,⟨Z2116,Z6255,Z2116,Z2116⟩,⟨(R u63 Z2826 63),Z6817,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3795,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1189,(R (R Z5789 u38 38) u102 102),Z1189,Z1189⟩,⟨(R u44 Z2248 44),(R Z6388 u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3005,(R Z7068 u88 88),Z3005,Z3005⟩⟩,⟨⟨Z406,(R (R Z4865 u36 36) u100 100),Z406,Z406⟩,⟨Z1490,Z5954,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6504,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3199,(R Z7336 u28 28),Z3199,Z3199⟩⟩,⟨⟨Z691,Z5188,Z691,Z691⟩,⟨(R (R Z1894 u33 33) u38 38),Z6071,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2645,Z6664,Z2645,Z2645⟩,⟨Z3319,(R Z7525 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,Z7717,(R u1 Z42 1)⟩,⟨Z1005,(R (R Z5665 u36 36) u100 100),Z1005,Z1005⟩,⟨Z2142,Z6292,Z2142,Z2142⟩,⟨Z2875,Z6845,Z2875,Z2875⟩⟩,⟨⟨(R u86 Z276 86),Z3832,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1261 u17 17),(R (R Z5805 u38 38) u102 102),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2326,Z6415,Z2326,Z2326⟩,⟨(R u127 Z3051 127),Z7096,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z459,Z4901,Z459,Z459⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z5983 u28 28),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R Z2505 u108 108),Z6539,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3223,(R (R Z7399 u28 28) u88 88),Z3223,Z3223⟩⟩,⟨⟨Z716,(R (R Z5270 u36 36) u100 100),Z716,Z716⟩,⟨Z2001,Z6106,Z2001,Z2001⟩,⟨Z2688,Z6707,Z2688,Z2688⟩,⟨Z3380,(R Z7550 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3692,Z7766,(R u1 Z104 1)⟩,⟨(R u86 Z1057 86),(R (R (R (R Z5754 u36 36) u38 38) u100 100) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2168,Z6323,Z2168,Z2168⟩,⟨(R Z2910 u88 88),(R Z6918 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z331 79),Z3882,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R u26 Z1311 26) u28 28),Z5822,(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨Z2354,(R Z6454 u28 28),Z2354,Z2354⟩,⟨Z3115,Z7130,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5129 u38 38) u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32),Z6016,(R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32),(R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32)⟩,⟨(R u49 Z2542 49),Z6568,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3250 127),Z7446,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z745 79),Z5440,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2038,Z6130,Z2038,Z2038⟩,⟨(R u113 Z2731 113),Z6745,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3464,Z7586,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z173,Z3746,Z173,Z173⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z5772 u36 36) u100 100),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u44 Z2191 44),(R Z6359 u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u113 Z2956 113),(R Z6979 u28 28),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z372,Z4806,Z372,Z372⟩,⟨Z1393,Z5847,Z1393,Z1393⟩,⟨Z2380,(R Z6480 u28 28),Z2380,Z2380⟩,⟨(R u127 Z3162 127),(R (R Z7308 u28 28) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5158 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6042,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2594,Z6616,Z2594,Z2594⟩,⟨(R u63 Z3267 63),(R (R Z7508 u28 28) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R (R Z5477 u38 38) u102 102),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R Z2081 u100 100),Z6162,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6790,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3542,(R Z7644 u28 28),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,Z7690,(R u65 Z19 65)⟩,⟨(R Z966 u81 81),(R (R Z5613 u36 36) u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2125,Z6264,Z2125,Z2125⟩,⟨(R u127 Z2841 127),(R Z6822 u28 28),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3811,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 Z1199 32),(R (R Z5793 u38 38) u102 102),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z6395 u88 88),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R Z3014 u90 90),(R Z7082 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4872 u38 38) u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1495,Z5960,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6518,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3209,Z7346,Z3209,Z3209⟩⟩,⟨⟨(R Z697 u16 16),Z5210,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1913,Z6080,Z1913,Z1913⟩,⟨Z2660,Z6672,Z2660,Z2660⟩,⟨Z3326,(R Z7530 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3651,Z7729,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1012 82),(R (R Z5674 u38 38) u102 102),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2146,Z6298,Z2146,Z2146⟩,⟨Z2884,Z6872,Z2884,Z2884⟩⟩,⟨⟨(R u86 Z287 86),Z3854,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1280,(R (R Z5809 u38 38) u102 102),Z1280,Z1280⟩,⟨Z2330,Z6423,Z2330,Z2330⟩,⟨(R u127 Z3062 127),(R Z7108 u28 28),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z492,(R (R Z5063 u36 36) u100 100),Z492,Z492⟩,⟨(R u86 Z1535 86),Z5990,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2514 49),Z6547,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3227,(R Z7408 u88 88),Z3227,Z3227⟩⟩,⟨⟨Z720,(R (R Z5275 u36 36) u100 100),Z720,Z720⟩,⟨Z2006,Z6112,Z2006,Z2006⟩,⟨(R Z2696 u100 100),Z6713,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3397,(R Z7555 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3699,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1069,(R (R (R (R Z5758 u36 36) u38 38) u100 100) u102 102),Z1069,Z1069⟩,⟨Z2172,Z6338,Z2172,Z2172⟩,⟨(R u49 Z2921 49),(R (R Z6947 u28 28) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4753,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5826,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2361,(R Z6459 u28 28),Z2361,Z2361⟩,⟨(R Z3121 u108 108),Z7136,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z555 79),Z5136,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z6022,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u49 Z2547 49),Z6587,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3254 127),(R Z7490 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z749 79),Z5451,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6136,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2739 113),(R Z6765 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3500,Z7628,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3759,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1153 u31 31),(R (R Z5776 u36 36) u100 100),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2204,(R Z6364 u88 88),Z2204,Z2204⟩,⟨(R u26 Z2972 26),Z6994,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z383,Z4812,Z383,Z383⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5852,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2387,(R Z6486 u28 28),Z2387,Z2387⟩,⟨(R u127 Z3166 127),(R Z7313 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5162 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1809,(R Z6048 u88 88),Z1809,Z1809⟩,⟨(R u49 Z2598 49),Z6623,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3272 63),(R Z7512 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z922,Z5490,Z922,Z922⟩,⟨Z2089,Z6167,Z2089,Z2089⟩,⟨(R u86 Z2788 86),(R Z6795 u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3551,(R Z7649 u28 28),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,Z7696,(R u65 Z25 65)⟩,⟨Z976,(R (R Z5620 u38 38) u102 102),Z976,Z976⟩,⟨(R Z2134 u97 97),Z6279,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u127 Z2850 127),Z6829,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z247,Z3817,Z247,Z247⟩,⟨(R Z1205 u22 22),(R (R Z5797 u38 38) u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2295,(R Z6400 u88 88),Z2295,Z2295⟩,⟨Z3018,(R Z7086 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),Z4876,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1500,Z5971,Z1500,Z1500⟩,⟨(R u44 Z2466 44),Z6526,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3214,Z7356,Z3214,Z3214⟩⟩,⟨⟨Z705,Z5218,Z705,Z705⟩,⟨(R (R Z1922 u97 97) u102 102),Z6091,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R Z2671 u36 36),Z6695,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3352,(R Z7537 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,Z7734,(R u65 Z68 65)⟩,⟨Z1038,(R (R Z5678 u38 38) u102 102),Z1038,Z1038⟩,⟨(R u44 Z2150 44),Z6306,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2896,Z6882,Z2896,Z2896⟩⟩,⟨⟨(R u15 Z305 15),Z3868,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5813 u38 38) u102 102),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2343,Z6438,Z2343,Z2343⟩,⟨(R u44 Z3085 44),(R Z7116 u28 28),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5092 u36 36) u100 100),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5996,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),Z6558,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3235 63),Z7422,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5284 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2013,Z6119,Z2013,Z2013⟩,⟨Z2700,Z6720,Z2700,Z2700⟩,⟨Z3452,(R Z7563 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3725,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z5762 u36 36) u100 100),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2182,Z6346,Z2182,Z2182⟩,⟨(R u49 Z2932 49),(R Z6955 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z349,(R (R Z4774 u36 36) u100 100),Z349,Z349⟩,⟨Z1370,Z5835,Z1370,Z1370⟩,⟨(R Z2370 u38 38),(R Z6464 u28 28),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3125 63),Z7161,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5150 u36 36) u100 100),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z6027,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2570 113),Z6592,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3258 127),(R Z7499 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5467 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2064,Z6144,Z2064,Z2064⟩,⟨Z2750,Z6771,Z2750,Z2750⟩,⟨Z3517,(R Z7634 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z194,Z3765,Z194,Z194⟩,⟨Z1174,(R (R Z5780 u36 36) u100 100),Z1174,Z1174⟩,⟨Z2231,(R Z6374 u88 88),Z2231,Z2231⟩,⟨(R u26 Z2983 26),Z7036,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨Z394,(R (R Z4839 u36 36) u100 100),Z394,Z394⟩,⟨Z1447,Z5860,Z1447,Z1447⟩,⟨(R Z2396 u102 102),(R Z6491 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3185,(R Z7319 u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z659 79),Z5174,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6058,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u113 Z2622 113),Z6639,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3292 127),(R Z7516 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z941 u17 17),Z5495,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z2105 u33 33),(R Z6238 u88 88),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u86 Z2797 86),(R Z6799 u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3566,(R Z7667 u28 28),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3637,Z7708,(R u1 Z36 1)⟩,⟨(R u82 Z998 82),(R (R Z5624 u38 38) u102 102),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u44 Z2138 44),Z6286,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2860,Z6837,Z2860,Z2860⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3828,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u26 Z1239 26),(R (R Z5801 u38 38) u102 102),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2312,Z6408,Z2312,Z2312⟩,⟨(R u63 Z3037 63),(R Z7091 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4886,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1506 26),(R Z5976 u88 88),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2501 u108 108),Z6534,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3219,Z7392,Z3219,Z3219⟩⟩,⟨⟨Z710,(R (R Z5248 u36 36) u100 100),Z710,Z710⟩,⟨Z1980,Z6096,Z1980,Z1980⟩,⟨Z2680,Z6702,Z2680,Z2680⟩,⟨Z3372,(R Z7545 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3686,Z7755,Z88⟩,⟨(R (R Z1048 u17 17) u22 22),Z5704,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2154,Z6312,Z2154,Z2154⟩,⟨Z2906,Z6891,Z2906,Z2906⟩⟩,⟨⟨(R u15 Z315 15),Z3878,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1298 26),Z5817,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2348,Z6444,Z2348,Z2348⟩,⟨Z3106,Z7121,Z3106,Z3106⟩⟩,⟨⟨Z512,Z5101,Z512,Z512⟩,⟨(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),Z6007,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32)⟩,⟨(R u113 Z2531 113),Z6563,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3244 63),Z7436,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R (R u15 Z741 15) u16 16) u31 31),Z5296,(R (R (R u15 Z741 15) u16 16) u31 31),(R (R (R u15 Z741 15) u16 16) u31 31)⟩,⟨Z2027,(R Z6124 u28 28),Z2027,Z2027⟩,⟨(R u49 Z2707 49),(R Z6734 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3458,(R Z7567 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3735,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z5768 u36 36) u100 100),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R Z2186 u108 108),(R Z6352 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2947 113),Z6961,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z359,Z4783,Z359,Z359⟩,⟨Z1382,Z5841,Z1382,Z1382⟩,⟨(R Z2374 u38 38),(R Z6470 u28 28),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3151 127),Z7172,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z5154 u36 36) u100 100),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1765,Z6032,Z1765,Z1765⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6600,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 Z3262 127),(R (R Z7503 u28 28) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5472 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6156,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z2774 u38 38),Z6777,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3525,(R Z7639 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3773,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1180 u88 88),(R (R Z5785 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2240 u108 108),(R Z6379 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2994,Z7062,Z2994,Z2994⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4860 u36 36) u100 100),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1471 u31 31),Z5867,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2400 u102 102),Z6496,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3195,(R Z7332 u28 28),Z3195,Z3195⟩⟩,⟨⟨Z676,Z5179,Z676,Z676⟩,⟨Z1871,Z6063,Z1871,Z1871⟩,⟨(R u113 Z2633 113),Z6647,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3298 127),(R Z7521 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z950,Z5502,Z950,Z950⟩,⟨Z2110,(R Z6248 u28 28),Z2110,Z2110⟩,⟨(R u63 Z2811 63),(R Z6804 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3579,(R Z7674 u28 28),Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38584 ok38584)
