import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s22455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136350381572148) (lf 57349) (lf 57349)) (node (lf 64325524299827) (lf 1008916279237279788) (lf 64325524299827) (lf 64325524299827)) (node (lf 6510272597) (lf 127555295051826) (lf 6510272597) (lf 6510272597)) (lf 17248919773)) (node (node (lf 11611119757) (lf 116561319460940) (lf 11611119757) (lf 11611119757)) (node (lf 33539064504365) (lf 1117015860944044084) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925315) (lf 107764085456946) (lf 1925315) (lf 1925315)) (lf 3522847)) (node (node (lf 12550643867) (lf 7084387479601361141788) (lf 12550643867) (lf 12550643867)) (node (lf 128107132035269) (lf 1008923970718318668) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 7453376426261984362564) (lf 16040943819) (lf 16040943819)) (lf 3514795)) (node (node (lf 128105521160359) (lf 9150404808059149271080) (lf 128105521160359) (lf 128105521160359)) (node (lf 15101206729) (lf 115458653700116) (lf 15101206729) (lf 15101206729)) (lf 2007157) (lf 92369916100648))) (node (node (node (lf 1597587) (lf 878307492936286266) (lf 1597587) (lf 1597587)) (node (lf 100617327796375) (lf 9150593961442522431532) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855771) (lf 111063828348996) (lf 138003407855771) (lf 138003407855771)) (lf 974959)) (node (node (lf 1704078) (lf 963886881576763476) (lf 1704078) (lf 1704078)) (node (lf 1441222253865304120) (lf 1008916280176803898) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 15906676933) (lf 120959567364166) (lf 15906676933) (lf 15906676933)) (lf 3522875)) (node (node (lf 103914386186389) (lf 1080973872201596956) (lf 103914386186389) (lf 103914386186389)) (node (lf 1053962173196812426) (lf 1146892) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175177957) (lf 8707773038774536716358) (lf 16175177957) (lf 16175177957)) (lf 3309941)) (node (node (lf 102816082649227) (lf 1008898681950797864) (lf 102816082649227) (lf 102816082649227)) (node (lf 8043744303020015894674) (lf 7305757411287486660628) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7986667575) (lf 878307491996762156))) (node (node (node (lf 13355835527) (lf 105564055633984) (lf 13355835527) (lf 13355835527)) (node (lf 66524816023593) (lf 105558217064500) (lf 66524816023593) (lf 66524816023593)) (node (lf 51132995575837) (lf 120959835799626) (lf 51132995575837) (lf 51132995575837)) (lf 2105593)) (node (node (lf 10182981059645083369476) (lf 1080983768276009050) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1663171) (lf 8855365002464456196160) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 8117459203021131530290) (lf 66528037642281) (lf 66528037642281)) (lf 3227975)) (node (node (lf 221199) (lf 8855419025868775440412) (lf 221199) (lf 221199)) (node (lf 59929625468997) (lf 129751768203276) (lf 59929625468997) (lf 59929625468997)) (lf 16040714415) (lf 774708756574732316)) (node (node (lf 130303739125901) (lf 819749693805723692) (lf 130303739125901) (lf 130303739125901)) (node (lf 7852433477) (lf 134151559610406) (lf 7852433477) (lf 7852433477)) (lf 136905775554745) (lf 837765199141748782))) (node (node (node (lf 10403029131) (lf 13423370316) (lf 10403029131) (lf 10403029131)) (node (lf 103916399648923) (lf 119852807847988) (lf 103916399648923) (lf 103916399648923)) (node (lf 843877) (lf 97867675353126) (lf 843877) (lf 843877)) (lf 3178761)) (node (node (lf 14429642899) (lf 7822194192156302082076) (lf 14429642899) (lf 14429642899)) (node (lf 12027664488512300269574) (lf 1008919579651211342) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905372803273) (lf 8117450199120411656248) (lf 136905372803273) (lf 136905372803273)) (lf 3162451)) (node (node (lf 88859811120682653817520134) (lf 8855211866882985787432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405666967751) (lf 7674755338759085572108) (lf 131405666967751) (lf 131405666967751)) (lf 1153054011731804368) (lf 954870333855924252)) (node (node (lf 130853629149350) (lf 900822191598682156) (lf 130853629149350) (lf 130853629149350)) (node (lf 134704470204565) (lf 1622086) (lf 134704470204565) (lf 134704470204565)) (lf 2056411) (lf 1116999921649516590)))) (node (node (node (node (lf 1138821) (lf 109963377926198) (lf 1138821) (lf 1138821)) (node (lf 64325255864341) (lf 981879282807177260) (lf 64325255864341) (lf 64325255864341)) (node (lf 189122443133012) (lf 108863999754296) (lf 189122443133012) (lf 189122443133012)) (lf 16443613373)) (node (node (lf 1171595) (lf 123151745384483) (lf 1171595) (lf 1171595)) (node (lf 35738221977629) (lf 9150449851752004452406) (lf 35738221977629) (lf 35738221977629)) (node (lf 8929278100447367282850) (lf 129754318340146) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326251)) (node (node (lf 12550627467) (lf 9150422815860589019164) (lf 12550627467) (lf 12550627467)) (node (lf 127556839325892) (lf 1080987063388209228) (lf 127556839325892) (lf 127556839325892)) (node (lf 15772246187) (lf 7748542345840383574084) (lf 15772246187) (lf 15772246187)) (lf 3211625)) (node (node (lf 15570763945) (lf 9150449844055423057960) (lf 15570763945) (lf 15570763945)) (node (lf 1728595) (lf 6936741465019331723284) (lf 1728595) (lf 1728595)) (lf 13724904574675183108148) (lf 981877088682983464))) (node (node (node (lf 565253) (lf 954865386523361338) (lf 565253) (lf 565253)) (node (lf 1107986675685179542) (lf 8265006131814288850990) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1126020867820175514) (lf 127556503011396) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 2105583)) (node (node (lf 82814444134824463330082835) (lf 1008922877850550356) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 141300197728441) (lf 954873085050912832) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274535) (lf 115462680232016) (lf 7047274535) (lf 7047274535)) (lf 3440961)) (node (node (lf 103914386137229) (lf 981870486714155036) (lf 103914386137229) (lf 103914386137229)) (node (lf 44535388921869) (lf 111060070252556) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 8707809069770579001418) (lf 1957999) (lf 1957999)) (lf 3449251)) (node (node (lf 8633913991695816810658) (lf 8855364989270316662824) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1744981) (lf 7748542319452104507412) (lf 1744981) (lf 1744981)) (lf 16712130743) (lf 954870334929666092))) (node (node (node (lf 891803995751956615) (lf 954868685058244672) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 16711622839) (lf 1080969471201902644) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 115462680232016) (lf 14832853149) (lf 14832853149)) (lf 17249018097)) (node (node (lf 10537312389) (lf 1080987068958376032) (lf 10537312389) (lf 10537312389)) (node (lf 11953940561512599404548) (lf 8855392024062220468288) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196226605860028456) (lf 8117477217419641045042) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3195211)) (node (node (lf 1237135) (lf 6420241649148895789096) (lf 1237135) (lf 1237135)) (node (lf 100344237589254090412032012) (lf 7453331359479384997900) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 13577380161132323242064) (lf 89620667072540)) (node (node (lf 129753983303820) (lf 94563100688428) (lf 129753983303820) (lf 129753983303820)) (node (lf 51132995510293) (lf 103365502009386) (lf 51132995510293) (lf 51132995510293)) (lf 141303956185273) (lf 95668450983982))) (node (node (node (lf 13624270987) (lf 116561655914580) (lf 13624270987) (lf 13624270987)) (node (lf 102816351084699) (lf 1117005965339246644) (lf 102816351084699) (lf 102816351084699)) (node (lf 876579) (lf 114360350015526) (lf 876579) (lf 876579)) (lf 3326217)) (node (node (lf 12416376981) (lf 900815593455075356) (lf 12416376981) (lf 12416376981)) (node (lf 127008023060679) (lf 1080980472224153684) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579048063176) (lf 7748515319844572790844) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342675)) (node (node (lf 100617059360903) (lf 819747494782468136) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071971074416623758) (lf 9002920912068589207564) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 8255332435) (lf 1008913529384468508)) (node (node (lf 32439284441139) (lf 9150422824656682041388) (lf 32439284441139) (lf 32439284441139)) (node (lf 1098995421161226388) (lf 1802332) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16846250203) (lf 13423370292)))) (node (node (node (node (lf 1138823) (lf 963877534855512118) (lf 1138823) (lf 1138823)) (node (lf 1499191) (lf 7896161321232462676012) (lf 1499191) (lf 1499191)) (node (lf 12765696388745191374922) (lf 134152767569976) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 1153058959936815292)) (node (node (lf 11745222795) (lf 131952334995532) (lf 11745222795) (lf 11745222795)) (node (lf 12685107373) (lf 1008906378532192310) (lf 12685107373) (lf 12685107373)) (node (lf 7047258181) (lf 127555966140476) (lf 7047258181) (lf 7047258181)) (lf 3506479)) (node (node (lf 33537051025421) (lf 7896071240443822080028) (lf 33537051025421) (lf 33537051025421)) (node (lf 50033081294923) (lf 8265123242996786741326) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722712109) (lf 9002947964452679057476) (lf 62129722712109) (lf 62129722712109)) (lf 3375473)) (node (node (lf 90068884532267570048622626) (lf 963880282695057448) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 102158438002440724053245970) (lf 111060607123476) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16712114405) (lf 1080971124227833896))) (node (node (node (lf 13221601413) (lf 981886984287633466) (lf 13221601413) (lf 13221601413)) (node (lf 31339772813353) (lf 1008901980485681198) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555817037) (lf 114362497499206) (lf 53332555817037) (lf 53332555817037)) (lf 140754267586798)) (node (node (lf 14161191059) (lf 981902379597906006) (lf 14161191059) (lf 14161191059)) (node (lf 17181450424) (lf 927847081589702720) (lf 17181450424) (lf 17181450424)) (node (lf 15638257863) (lf 134154512400466) (lf 15638257863) (lf 15638257863)) (lf 3547567)) (node (node (lf 846763051944411276) (lf 8265069172313467502620) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 59929625469003) (lf 134149814779916) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194347) (lf 9003002015344788996178) (lf 16175194347) (lf 16175194347)) (lf 3416479)) (node (node (lf 1417261) (lf 8043744278822639026216) (lf 1417261) (lf 1417261)) (node (lf 5704933397) (lf 1359910) (lf 5704933397) (lf 5704933397)) (lf 16577781943) (lf 1008900880973791267))) (node (node (node (lf 145138219270148) (lf 981890282822516800) (lf 145138219270148) (lf 145138219270148)) (node (lf 1116998273120780456) (lf 116561655005236) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1008927827197329564) (lf 120960372670546) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 17248952513)) (node (node (lf 1237015) (lf 6346436651858344083484) (lf 1237015) (lf 1237015)) (node (lf 117111478853765) (lf 113263120072780) (lf 117111478853765) (lf 117111478853765)) (node (lf 136904835915977) (lf 8560226096787239862322) (lf 136904835915977) (lf 136904835915977)) (lf 3359055)) (node (node (lf 6510092321) (lf 7084324435803647606824) (lf 6510092321) (lf 6510092321)) (node (lf 44535523139655) (lf 7453367388276404027404) (lf 44535523139655) (lf 44535523139655)) (lf 132507192074449) (lf 837759151358033948)) (node (node (lf 25841409253391) (lf 981879282806980652) (lf 25841409253391) (lf 25841409253391)) (node (lf 134705007206611) (lf 115460130095146) (lf 134705007206611) (lf 134705007206611)) (lf 1121531563521933496) (lf 954870335063883822))) (node (node (node (lf 1155085) (lf 123158725419104) (lf 1155085) (lf 1155085)) (node (lf 1126003273486450858) (lf 1080980466318344244) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1990885) (lf 107763548586026) (lf 1990885) (lf 1990885)) (lf 3375389)) (node (node (lf 12349259924) (lf 864776894657495068) (lf 12349259924) (lf 12349259924)) (node (lf 8486466157489772093634) (lf 1008926176720978010) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9150666052579047833768) (lf 7748524327043827548220) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3391835)) (node (node (lf 8486285992611741450374) (lf 92364077432872) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62127843434573) (lf 8707854071681992327180) (lf 62127843434573) (lf 62127843434573)) (lf 16443662547) (lf 774711505823563816)) (node (node (lf 837769598262853778) (lf 7896071249239915102252) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5839151127) (lf 101167015591986) (lf 5839151127) (lf 5839151127)) (lf 16846332125) (lf 116561319460916)))) (node (node (node (node (lf 1204363) (lf 1080963977066709046) (lf 1204363) (lf 1204363)) (node (lf 11437512781245968597014) (lf 8855401020266358947884) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 138003542139091) (lf 127555966140476) (lf 138003542139091) (lf 138003542139091)) (lf 1153055660864929980)) (node (node (lf 14026924173) (lf 963883583041880142) (lf 14026924173) (lf 14026924173)) (node (lf 12684992669) (lf 7822284280641524072506) (lf 12684992669) (lf 12684992669)) (node (lf 15906709733) (lf 120959433146436) (lf 15906709733) (lf 15906709733)) (lf 3506487)) (node (node (lf 85837127537679366701088780) (lf 927851484870721564) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 129207314800843) (lf 8855446081551400173658) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722466349) (lf 8707854102468317904964) (lf 62129722466349) (lf 62129722466349)) (lf 3506545)) (node (node (lf 96218878664843) (lf 1117002670025932840) (lf 96218878664843) (lf 96218878664843)) (node (lf 133605361361107) (lf 7305712375291212873748) (lf 133605361361107) (lf 133605361361107)) (lf 1117027414004498644) (lf 94568939159596))) (node (node (node (lf 581639) (lf 1116994973108994106) (lf 581639) (lf 581639)) (node (lf 66524279136297) (lf 864793387331960884) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398229021) (lf 129755660517446) (lf 51133398229021) (lf 51133398229021)) (lf 8658034753)) (node (node (lf 14161240211) (lf 1080981571400237142) (lf 14161240211) (lf 14161240211)) (node (lf 614467) (lf 1080969471202000960) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 9002839868166017318962) (lf 16577781959) (lf 16577781959)) (lf 3260741)) (node (node (lf 990895282651824268) (lf 8855392004271011168284) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 59928820162629) (lf 103363488743436) (lf 59928820162629) (lf 59928820162629)) (lf 16040943823) (lf 3506559)) (node (node (lf 59927477723149) (lf 9150593959243499175976) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327135158293) (lf 111061815083046) (lf 64327135158293) (lf 64327135158293)) (lf 8121131113) (lf 1080958479508570156))) (node (node (node (lf 2885787659) (lf 1080969474624847936) (lf 2885787659) (lf 2885787659)) (node (lf 67623924949035) (lf 131954818023476) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101296848) (lf 129757136912476) (lf 15101296848) (lf 15101296848)) (lf 3285391)) (node (node (lf 1237127) (lf 774704901304713244) (lf 1237127) (lf 1237127)) (node (lf 8412670170696942895236) (lf 123158724870220) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789388489) (lf 8560280139982768406578) (lf 132506789388489) (lf 132506789388489)) (lf 3490127)) (node (node (lf 1400995) (lf 7822194198753371848744) (lf 1400995) (lf 1400995)) (node (lf 12322920481182758518798) (lf 8707745985290935238668) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 141303419314385) (lf 109964250284060)) (node (node (lf 131403384971431) (lf 900819992575393836) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470319253) (lf 1458226) (lf 134704470319253) (lf 134704470319253)) (lf 8255266907) (lf 1008901984982138926))) (node (node (node (lf 10537246859) (lf 136352865214584) (lf 10537246859) (lf 10537246859)) (node (lf 1548349) (lf 1080981565829988404) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 7231970447087142141994) (lf 1990887) (lf 1990887)) (lf 3522845)) (node (node (lf 3959660571) (lf 963856087936040988) (lf 3959660571) (lf 3959660571)) (node (lf 8486466157489704943750) (lf 1008919572671742028) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 8707773033276978577468) (lf 16040960235) (lf 16040960235)) (lf 3408225)) (node (node (lf 3825541159) (lf 1080956277062271016) (lf 3825541159) (lf 3825541159)) (node (lf 14027448521) (lf 107762072190996) (lf 14027448521) (lf 14027448521)) (lf 16846315731) (lf 837761900606865448)) (node (node (lf 8929061901273685835922) (lf 927851485944463404) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 118211594469526) (lf 111062620389426) (lf 118211594469526) (lf 118211594469526)) (lf 16846135485) (lf 123156241842228))))) (node (node (node (node (node (lf 155655) (lf 136352529055796) (lf 155655) (lf 155655)) (node (lf 64324987412501) (lf 1080973873275338796) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120885333) (lf 129754318340146) (lf 8120885333) (lf 8120885333)) (lf 17248919741)) (node (node (lf 774704907278172292) (lf 117660831105100) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 33539064504349) (lf 1117024657037197364) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925283) (lf 108863597101106) (lf 1925283) (lf 1925283)) (lf 3326247)) (node (node (lf 14698127515) (lf 900822190524940316) (lf 14698127515) (lf 14698127515)) (node (lf 1044949476249747652) (lf 1080981565829988428) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943787) (lf 8707755023276515573828) (lf 16040943787) (lf 16040943787)) (lf 3539297)) (node (node (lf 12349415590) (lf 900822191330246696) (lf 12349415590) (lf 12349415590)) (node (lf 16174948553) (lf 127553281785876) (lf 16174948553) (lf 16174948553)) (lf 66528305913909) (lf 954855490918711336))) (node (node (node (lf 7158066364012550996100) (lf 109963646361658) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 135801968320663) (lf 109962840145966) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126020867820241098) (lf 114362363281476) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 1720445434587955310)) (node (node (lf 1704076) (lf 981901277938794580) (lf 1704076) (lf 1704076)) (node (lf 11806492703664571351072) (lf 1008908577555447866) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 16443547845) (lf 114362765934666) (lf 16443547845) (lf 16443547845)) (lf 3350935)) (node (node (lf 121506572230805) (lf 1117002669220626460) (lf 121506572230805) (lf 121506572230805)) (node (lf 44535388921925) (lf 103363488743436) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177901) (lf 8117504252211544850506) (lf 16175177901) (lf 16175177901)) (lf 3252619)) (node (node (lf 129205167055019) (lf 1080956277062467624) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929188018558074372242) (lf 7748479269057321205780) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16712130803) (lf 94568939356204))) (node (node (node (lf 11208417415) (lf 107215269232704) (lf 11208417415) (lf 11208417415)) (node (lf 12953526455) (lf 954868679756480564) (lf 12953526455) (lf 12953526455)) (node (lf 15101305051) (lf 127556905664586) (lf 15101305051) (lf 15101305051)) (lf 2105585)) (node (node (lf 83418980840616371454885892) (lf 1117012565295038554) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1728707) (lf 9150512907644345892928) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040680) (lf 9002902918560800620594) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3260743)) (node (node (lf 1288047087359016974) (lf 9150566931048665137180) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 51132458639373) (lf 7305712370893166362636) (lf 51132458639373) (lf 51132458639373)) (lf 8855513644349823500462) (lf 878296495806578716)) (node (node (lf 130304812884109) (lf 837764092583641132) (lf 130304812884109) (lf 130304812884109)) (node (lf 5704818709) (lf 1392682) (lf 5704818709) (lf 5704818709)) (lf 136905775456441) (lf 864786796906020910))) (node (node (node (lf 11476770955) (lf 113263121031246) (lf 11476770955) (lf 11476770955)) (node (lf 103916399583387) (lf 123151745384500) (lf 103916399583387) (lf 103916399583387)) (node (lf 876645) (lf 101166210285606) (lf 876645) (lf 876645)) (lf 3211529)) (node (node (lf 12282159239) (lf 7895981168451274506268) (lf 12282159239) (lf 12282159239)) (node (lf 12027736546106338197510) (lf 1080977173689270350) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803241) (lf 8117513249515194957880) (lf 136905372803241) (lf 136905372803241)) (lf 3195219)) (node (node (lf 96218610196615) (lf 9150359772062875484200) (lf 96218610196615) (lf 96218610196615)) (node (lf 1071971074416656582) (lf 7748542315054057996300) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1153054011597586640) (lf 963877533110681628)) (node (node (lf 130853629149326) (lf 837764093791649836) (lf 130853629149326) (lf 130853629149326)) (node (lf 1098999269653364932) (lf 1654858) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2056379) (lf 102265520603188)))) (node (node (node (node (lf 1204357) (lf 109964250497078) (lf 1204357) (lf 1204357)) (node (lf 64325524299797) (lf 1008900880974053420) (lf 64325524299797) (lf 64325524299797)) (node (lf 189124053745748) (lf 111063023042616) (lf 189124053745748) (lf 189124053745748)) (lf 16443482301)) (node (node (lf 1171591) (lf 123156241842252) (lf 1171591) (lf 1171591)) (node (lf 35738221912093) (lf 109963377213494) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876069) (lf 103366441533496) (lf 1876069) (lf 1876069)) (lf 3391789)) (node (node (lf 14698373275) (lf 900825489059872796) (lf 14698373275) (lf 14698373275)) (node (lf 127557309112518) (lf 1117015860944044108) (lf 127557309112518) (lf 127557309112518)) (node (lf 9224444023324234301610) (lf 8117477227315245695044) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309929)) (node (node (lf 1400875) (lf 109962437689384) (lf 1400875) (lf 1400875)) (node (lf 50033618231379) (lf 101165002326036) (lf 50033618231379) (lf 50033618231379)) (lf 16712114419) (lf 1008898686447255592))) (node (node (node (lf 1409392645) (lf 954870335869190202) (lf 1409392645) (lf 1409392645)) (node (lf 1107986125593821334) (lf 9150449847353957941294) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1126020317460381850) (lf 129755526299716) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2056439)) (node (node (lf 10134659219) (lf 1080980471888609364) (lf 10134659219) (lf 10134659219)) (node (lf 12953551032) (lf 963880284305670208) (lf 12953551032) (lf 12953551032)) (node (lf 6912794663) (lf 120960238452816) (lf 6912794663) (lf 6912794663)) (lf 3473729)) (node (node (lf 121506572181645) (lf 1008892084881031196) (lf 121506572181645) (lf 121506572181645)) (node (lf 51132458688581) (lf 114358605185036) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211023) (lf 9002956974950468698186) (lf 7584211023) (lf 7584211023)) (lf 3539321)) (node (node (lf 8633859947400709554314) (lf 7896161319033439420456) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6241820755) (lf 9002920916466635718676) (lf 6241820755) (lf 6241820755)) (lf 16577880279) (lf 963864889196724268))) (node (node (node (lf 145138219270148) (lf 954870336271843392) (lf 145138219270148) (lf 145138219270148)) (node (lf 12953526441) (lf 1116998268757737524) (lf 12953526441) (lf 12953526441)) (node (lf 15101305045) (lf 120960238452816) (lf 15101305045) (lf 15101305045)) (lf 17249018081)) (node (node (lf 14295474325) (lf 1117015863829921888) (lf 14295474325) (lf 14295474325)) (node (lf 11953940565910645915652) (lf 8855401031261475225664) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136905372803303) (lf 9002920932959310135346) (lf 136905372803303) (lf 136905372803303)) (lf 3375437)) (node (node (lf 10335993998) (lf 774711498374479912) (lf 10335993998) (lf 10335993998)) (node (lf 100344827939109294114947084) (lf 7748479264659274694668) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13577380161132323209296) (lf 107212853116956)) (node (node (lf 1062952877763674252) (lf 927836086473228332) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327672045589) (lf 107763548586026) (lf 64327672045589) (lf 64327672045589)) (lf 1153058410315284712) (lf 927837191689322542))) (node (node (node (lf 11476885643) (lf 117661167280214) (lf 11476885643) (lf 11476885643)) (node (lf 138001260109979) (lf 963886874261880884) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 120957419880486) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391763)) (node (node (lf 12349259924) (lf 7822203199355556839452) (lf 12349259924) (lf 12349259924)) (node (lf 118210990497927) (lf 1117009269243183188) (lf 118210990497927) (lf 118210990497927)) (node (lf 9150666052579048063144) (lf 8117450201319434911804) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3277145)) (node (node (lf 127005875298439) (lf 837761893560385576) (lf 127005875298439) (lf 127005875298439)) (node (lf 1071970524325265550) (lf 8707800028486463782924) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 7718199347) (lf 1080953531236483100)) (node (node (lf 30240126951443) (lf 900825490133614636) (lf 30240126951443) (lf 30240126951443)) (node (lf 1098999269653250196) (lf 1900648) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16846250171) (lf 13086851124)))) (node (node (node (node (lf 1204359) (lf 981891933365026870) (lf 1204359) (lf 1204359)) (node (lf 30239992635415) (lf 8265096202707324796972) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765561280206010400794) (lf 107764756545596) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 1153058959936684220)) (node (node (lf 11745222791) (lf 131954482479180) (lf 11745222791) (lf 11745222791)) (node (lf 12685107357) (lf 8855446061760190873654) (lf 12685107357) (lf 12685107357)) (node (lf 7852630117) (lf 134153036005436) (lf 7852630117) (lf 7852630117)) (lf 3424565)) (node (node (lf 33537319477261) (lf 8265006121918684200988) (lf 33537319477261) (lf 33537319477261)) (node (lf 99739700883462732043010058) (lf 8265123246295321624660) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 59930564993069) (lf 8117513256112264724548) (lf 59930564993069) (lf 59930564993069)) (lf 3441009)) (node (node (lf 90068884478223274941366282) (lf 981894681204572200) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438020455122562727954) (lf 115458653700116) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16712114389) (lf 1116985077504344104))) (node (node (node (lf 13221666949) (lf 1008908582051905594) (lf 13221666949) (lf 13221666949)) (node (lf 66524279136309) (lf 7896161322331974303790) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555816989) (lf 115462009143366) (lf 53332555816989) (lf 53332555816989)) (lf 2105473)) (node (node (lf 12013723795) (lf 1008923975214694486) (lf 12013723795) (lf 12013723795)) (node (lf 1597507) (lf 954868679756578880) (lf 1597507) (lf 1597507)) (node (lf 15638257831) (lf 129757136912476) (lf 15638257831) (lf 15638257831)) (lf 3178821)) (node (node (lf 990878240020267148) (lf 9150512887853136592924) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 51132458688525) (lf 6567788564747913576460) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194343) (lf 9003074072938827055186) (lf 16175194343) (lf 16175194343)) (lf 3359103)) (node (node (lf 33538124898317) (lf 8265105207707556298792) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995625029) (lf 101166210285606) (lf 51132995625029) (lf 51132995625029)) (lf 16577650871) (lf 1008900885470511148))) (node (node (node (lf 17717067782) (lf 981891934036115520) (lf 17717067782) (lf 17717067782)) (node (lf 1531963) (lf 117661166649396) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 127557442535506) (lf 1843297) (lf 1843297)) (lf 17248821441)) (node (node (lf 3691175955) (lf 756690502795198492) (lf 3691175955) (lf 3691175955)) (node (lf 1026937276696404162) (lf 116561655005260) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136904835915945) (lf 9002947954557074407474) (lf 136904835915945) (lf 136904835915945)) (lf 3408207)) (node (node (lf 319523) (lf 900814494748737576) (lf 319523) (lf 319523)) (node (lf 43435743043599) (lf 7674728317161321299980) (lf 43435743043599) (lf 43435743043599)) (lf 141303419347177) (lf 878304192388087836)) (node (node (lf 61026049810471) (lf 1008900880973856812) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510330785941) (lf 120957688315946) (lf 121510330785941) (lf 121510330785941)) (lf 1153058410315186360) (lf 963865988708352046))) (node (node (node (lf 24740957888517) (lf 123158725681248) (lf 24740957888517) (lf 24740957888517)) (node (lf 1126003273486450842) (lf 1117009263874179124) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1876163) (lf 111062083518506) (lf 1876163) (lf 1876163)) (lf 3391773)) (node (node (lf 1507478) (lf 109961632186396) (lf 1507478) (lf 1507478)) (node (lf 7896134315035445444742) (lf 1080987069293920352) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052578913616040) (lf 9002902924058358759484) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3473755)) (node (node (lf 8486322021408760414342) (lf 927833887449972776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62128917192783) (lf 1212436) (lf 62128917192783) (lf 62128917192783)) (lf 16443662515) (lf 783718705078321192)) (node (node (lf 1089973376620322978) (lf 8265006130714777223212) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5839052823) (lf 103366038880306) (lf 5839052823) (lf 5839052823)) (lf 16846332093) (lf 117658683621428)))) (node (node (node (node (lf 1335435) (lf 1080971125167358006) (lf 1335435) (lf 1335435)) (node (lf 101717107957927) (lf 9150548925446248644652) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 129754989428796) (lf 121510733373595) (lf 121510733373595)) (lf 1056891)) (node (node (lf 1163404) (lf 1008919577168183374) (lf 1163404) (lf 1163404)) (node (lf 864795044787617948) (lf 8265006138411358617658) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16443580645) (lf 129755526299716) (lf 16443580645) (lf 16443580645)) (lf 3522871)) (node (node (lf 85837127663781805736280084) (lf 954873082634993692) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1053962173398212802) (lf 9150593986731289870426) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 59930162339885) (lf 9003002007648207601732) (lf 59930162339885) (lf 59930162339885)) (lf 3539313)) (node (node (lf 129204361732267) (lf 927833887450169384) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410819158163) (lf 7453286327881157722132) (lf 120410819158163) (lf 120410819158163)) (lf 2023543) (lf 107213926858796))) (node (node (node (lf 2617368583) (lf 1116999922454822970) (lf 2617368583) (lf 2617368583)) (node (lf 35737953542185) (lf 109963645501492) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332555767885) (lf 134153707094086) (lf 53332555767885) (lf 53332555767885)) (lf 8657969249)) (node (node (lf 14161436819) (lf 1117010368419266646) (lf 14161436819) (lf 14161436819)) (node (lf 680003) (lf 1116998268757835840) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 7305793456577180106802) (lf 16577781927) (lf 16577781927)) (lf 3293509)) (node (node (lf 270363) (lf 8043744272225569259548) (lf 270363) (lf 270363)) (node (lf 44535388872717) (lf 107761535320076) (lf 44535388872717) (lf 44535388872717)) (lf 16040943791) (lf 3539327)) (node (node (lf 1351139265865949226) (lf 783720896652492844) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 6241820741) (lf 114360350015526) (lf 6241820741) (lf 6241820741)) (lf 8121131065) (lf 1116987276527599660))) (node (node (node (lf 5033271307) (lf 1080971125838446656) (lf 5033271307) (lf 5033271307)) (node (lf 11585104750433446281242) (lf 136352864600116) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 17181712604) (lf 129757942218856) (lf 17181712604) (lf 17181712604)) (lf 3293443)) (node (node (lf 1499287) (lf 6862963500321660567580) (lf 1499287) (lf 1499287)) (node (lf 1026937276495052932) (lf 131954818023500) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789388457) (lf 9003001997752602951730) (lf 132506789388457) (lf 132506789388457)) (lf 3539279)) (node (node (lf 1466531) (lf 7895981175048344272936) (lf 1466531) (lf 1466531)) (node (lf 114912858300615) (lf 9002893890470824935436) (lf 114912858300615) (lf 114912858300615)) (lf 1153054011731837160) (lf 89620667269148)) (node (node (lf 131403384971407) (lf 819749695282135084) (lf 131403384971407) (lf 131403384971407)) (node (lf 134705007206597) (lf 1507384) (lf 134705007206597) (lf 134705007206597)) (lf 8255135803) (lf 1008913530592428078))) (node (node (node (lf 11610988683) (lf 113260637044812) (lf 11610988683) (lf 11610988683)) (node (lf 35738222026805) (lf 1008926169741606964) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892547) (lf 7748479281151949111338) (lf 1892547) (lf 1892547)) (lf 3359007)) (node (node (lf 6107144219) (lf 981870486713958428) (lf 6107144219) (lf 6107144219)) (node (lf 114912455614661) (lf 981901273039798348) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846266603) (lf 9002956967253887303740) (lf 16846266603) (lf 16846266603)) (lf 3440993)) (node (node (lf 57728185999399) (lf 1116985074618105896) (lf 57728185999399) (lf 57728185999399)) (node (lf 15101206735) (lf 108861583835156) (lf 15101206735) (lf 15101206735)) (lf 16846315699) (lf 864783498371137576)) (node (node (lf 33538930286643) (lf 954873083708735532) (lf 33538930286643) (lf 33538930286643)) (node (lf 135254360342678) (lf 114361155321906) (lf 135254360342678) (lf 135254360342678)) (lf 17248985325) (lf 123158389325876))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878304194132918326) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538930286613) (lf 1117002670294368300) (lf 33538930286613) (lf 33538930286613)) (node (lf 8120967255) (lf 134152364916786) (lf 8120967255) (lf 8120967255)) (lf 17248788669)) (node (node (lf 1171471) (lf 119857706909772) (lf 1171471) (lf 1171471)) (node (lf 33539064438813) (lf 900825490804703286) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990851) (lf 114361155321906) (lf 1990851) (lf 1990851)) (lf 3162411)) (node (node (lf 12550627475) (lf 837755297698627612) (lf 12550627475) (lf 12550627475)) (node (lf 114362699792580) (lf 1008926169741606988) (lf 114362699792580) (lf 114362699792580)) (node (lf 16846250187) (lf 9002902928456405270596) (lf 16846250187) (lf 16846250187)) (lf 3309923)) (node (node (lf 15570641062) (lf 900825489865179176) (lf 15570641062) (lf 15570641062)) (node (lf 16175079633) (lf 129752305074196) (lf 16175079633) (lf 16175079633)) (lf 13724918087124272316500) (lf 963862690173468712))) (node (node (node (lf 1089541) (lf 102265520750650) (lf 1089541) (lf 1089541)) (node (lf 828762948696850582) (lf 1116988373152989230) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 990912328639266970) (lf 115461874925636) (lf 990912328639266970) (lf 990912328639266970)) (lf 2105595)) (node (node (lf 5570207763) (lf 981901280086278228) (lf 5570207763) (lf 5570207763)) (node (lf 1441222253865304096) (lf 8855446063959214129210) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 1099008067021611204) (lf 120959835799626) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3375425)) (node (node (lf 103914386186381) (lf 954848888547278876) (lf 103914386186381) (lf 103914386186381)) (node (lf 51132727140427) (lf 107761535320076) (lf 51132727140427) (lf 51132727140427)) (node (lf 15906676909) (lf 8707800062571324244042) (lf 15906676909) (lf 15906676909)) (lf 3375481)) (node (node (lf 129204361715851) (lf 1116985074618302504) (lf 129204361715851) (lf 129204361715851)) (node (lf 8929206032956583854226) (lf 7748515297854340235284) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16712130791) (lf 927836092177694764))) (node (node (node (lf 13355901063) (lf 927847087293972544) (lf 13355901063) (lf 13355901063)) (node (lf 12416639145) (lf 963875879145439284) (lf 12416639145) (lf 12416639145)) (node (lf 14832853205) (lf 129755928952906) (lf 14832853205) (lf 14832853205)) (lf 2105569)) (node (node (lf 10537312403) (lf 1117012567442522202) (lf 10537312403) (lf 10537312403)) (node (lf 1613893) (lf 8043735284817523802176) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004648) (lf 7674755359649806499890) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3342663)) (node (node (lf 1269911) (lf 8855446047466539712540) (lf 1269911) (lf 1269911)) (node (lf 59928551661581) (lf 7231970430594467725324) (lf 59928551661581) (lf 59928551661581)) (lf 1974385) (lf 783715955829489692)) (node (node (lf 103365704237196) (lf 864785690750517292) (lf 103365704237196) (lf 103365704237196)) (node (lf 7852433429) (lf 97867943788586) (lf 7852433429) (lf 7852433429)) (lf 141303956283577) (lf 878307492130979886))) (node (node (node (lf 13624254603) (lf 116561655005219) (lf 13624254603) (lf 13624254603)) (node (lf 138001394393259) (lf 136347495530548) (lf 138001394393259) (lf 138001394393259)) (node (lf 942183) (lf 103365233573926) (lf 942183) (lf 942183)) (lf 3260681)) (node (node (lf 14429642887) (lf 8264916049926136627228) (lf 14429642887) (lf 14429642887)) (node (lf 12027736550504384708614) (lf 963886881912307796) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789159081) (lf 7305793462074738245692) (lf 132506789159081) (lf 132506789159081)) (lf 3277139)) (node (node (lf 127005338443943) (lf 783718697629237288) (lf 127005338443943) (lf 127005338443943)) (node (lf 936862535504150670) (lf 8117477196528920117260) (lf 936862535504150670) (lf 936862535504150670)) (lf 1990771) (lf 981891931620196380)) (node (node (lf 130853629116558) (lf 7822257251347178405932) (lf 130853629116558) (lf 130853629116558)) (node (lf 990909030104334484) (lf 1704016) (lf 990909030104334484) (lf 990909030104334484)) (lf 16846315739) (lf 105564055535668)))) (node (node (node (node (lf 1335429) (lf 100066497495094) (lf 1335429) (lf 1335429)) (node (lf 93091568025198314593337364) (lf 1080958476085723180) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794139) (lf 127555697705016) (lf 1794139) (lf 1794139)) (lf 15906611389)) (node (node (lf 1433743) (lf 123151745384515) (lf 1433743) (lf 1433743)) (node (lf 33538661785629) (lf 954873084379824182) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315726437) (lf 134152767569976) (lf 7315726437) (lf 7315726437)) (lf 3359023)) (node (node (lf 8043618171440365453450) (lf 864776895462899740) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127557309112516) (lf 1117024657037197388) (lf 127557309112516) (lf 127557309112516)) (node (lf 1941613) (lf 8707773037675025088580) (lf 1941613) (lf 1941613)) (lf 3342697)) (node (node (lf 32438747504683) (lf 927851485676027944) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438020456222141603906) (lf 103364025614356) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 136905641320661) (lf 1008913530189774888))) (node (node (node (lf 4630618117) (lf 963872585778118714) (lf 4630618117) (lf 4630618117)) (node (lf 1515577) (lf 109962840342574) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 134153572876356) (lf 1810525) (lf 1810525)) (lf 2056431)) (node (node (lf 10403094675) (lf 1117009268907638868) (lf 10403094675) (lf 10403094675)) (node (lf 140750441906360) (lf 1008916280579457088) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040927463) (lf 129756331606096) (lf 16040927463) (lf 16040927463)) (lf 3506497)) (node (node (lf 121508719730837) (lf 1116978477548535836) (lf 121508719730837) (lf 121508719730837)) (node (lf 59928551710789) (lf 115458116829196) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584210991) (lf 8707854105766852788298) (lf 7584210991) (lf 7584210991)) (lf 3187075)) (node (node (lf 8633913990596238000266) (lf 8265096200508301541416) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5704933445) (lf 8117513229723985657876) (lf 5704933445) (lf 5704933445)) (lf 16577880247) (lf 963877534184423468))) (node (node (node (lf 17716789252) (lf 963875884313002048) (lf 17716789252) (lf 17716789252)) (node (lf 16711688377) (lf 13422395444) (lf 16711688377) (lf 16711688377)) (node (lf 15101304989) (lf 129756331606096) (lf 15101304989) (lf 15101304989)) (lf 17249018049)) (node (node (lf 14295408773) (lf 1117015865977405536) (lf 14295408773) (lf 14295408773)) (node (lf 97926681115943859833552900) (lf 8265123235300205346880) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132506789404873) (lf 7748569357542543196210) (lf 132506789404873) (lf 132506789404873)) (lf 3391821)) (node (node (lf 4362346525) (lf 6715389554328785485864) (lf 4362346525) (lf 4362346525)) (node (lf 100344827939109294114897932) (lf 8707709956493916209164) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 132507192107241) (lf 819744752848519196)) (node (node (lf 129754989961356) (lf 954857684640104492) (lf 129754989961356) (lf 129754989961356)) (node (lf 64327135043605) (lf 108863060230186) (lf 64327135043605) (lf 64327135043605)) (lf 9445854497302812360888) (lf 927848737299611694))) (node (node (node (lf 13624369291) (lf 117661167542358) (lf 13624369291) (lf 13624369291)) (node (lf 138001260044443) (lf 981901273039798324) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892581) (lf 127554489745446) (lf 1892581) (lf 1892581)) (lf 3293461)) (node (node (lf 1228948) (lf 9150368772665060474908) (lf 1228948) (lf 1228948)) (node (lf 127007083520135) (lf 1008923977697722454) (lf 127007083520135) (lf 127007083520135)) (node (lf 8855486620552901755048) (lf 8707746011679214305340) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3293529)) (node (node (lf 6715398561535624495238) (lf 864783491727261736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1712209) (lf 8707809035685718540300) (lf 1712209) (lf 1712209)) (lf 16577896691) (lf 1080971123422527516)) (node (node (lf 63225610018867) (lf 864785691555921964) (lf 63225610018867) (lf 63225610018867)) (node (lf 1761367) (lf 1933420) (lf 1761367) (lf 1761367)) (lf 16846119099) (lf 113262784528436)))) (node (node (node (node (lf 1335431) (lf 1008906383028650038) (lf 1335431) (lf 1335431)) (node (lf 65424633258023) (lf 9150539918246993887276) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765696388745191309338) (lf 108864268189756) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 1153058959399813308)) (node (node (lf 13892706439) (lf 136352529055820) (lf 13892706439) (lf 13892706439)) (node (lf 12953559213) (lf 900825491073138746) (lf 12953559213) (lf 12953559213)) (node (lf 7315693637) (lf 111063828348996) (lf 7315693637) (lf 7315693637)) (lf 3359031)) (node (node (lf 33537050976269) (lf 9150449837458353291292) (lf 33537050976269) (lf 33537050976269)) (node (lf 99740291179273090748661770) (lf 8855446078252865290324) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129722662989) (lf 8707809066472044118084) (lf 62129722662989) (lf 62129722662989)) (lf 3457393)) (node (node (lf 90068884532266470469812234) (lf 1008916278968844328) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410953392339) (lf 120956211920916) (lf 120410953392339) (lf 120410953392339)) (lf 136905641205973) (lf 1116999921246863400))) (node (node (node (lf 1105927) (lf 1008913531397734458) (lf 1105927) (lf 1105927)) (node (lf 35737953558569) (lf 8265096203806836424750) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398294605) (lf 120959567364166) (lf 51133398294605) (lf 51133398294605)) (lf 8658034801)) (node (node (lf 14161207443) (lf 1008923977362178134) (lf 14161207443) (lf 14161207443)) (node (lf 565315) (lf 963875879145537600) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 134155183489116) (lf 16040911047) (lf 16040911047)) (lf 3195205)) (node (node (lf 990895282651873428) (lf 8043735265026314502172) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 59928551710733) (lf 93467883945996) (lf 59928551710733) (lf 59928551710733)) (lf 16175194319) (lf 3383707)) (node (node (lf 59927477723179) (lf 9150548923247225389096) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135158341) (lf 103365233573926) (lf 64327135158341) (lf 64327135158341)) (lf 9150697582724241866934) (lf 1008900880973979692))) (node (node (node (lf 17717067780) (lf 1008911880586788928) (lf 17717067780) (lf 17717067780)) (node (lf 67624059232307) (lf 119860189937716) (lf 67624059232307) (lf 67624059232307)) (node (lf 12987084341976316379168) (lf 129756465823826) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3162371)) (node (node (lf 5838921751) (lf 900812294920142876) (lf 5838921751) (lf 5838921751)) (node (lf 954873085387358340) (lf 117661166649420) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 128108608430249) (lf 8117513246216660074546) (lf 128108608430249) (lf 128108608430249)) (lf 3440975)) (node (node (lf 352291) (lf 774711499985092648) (lf 352291) (lf 352291)) (node (lf 12322920481182758551622) (lf 7748515293456293724172) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 132507057856721) (lf 864780749122306076)) (node (node (lf 1360147563759878158) (lf 1116987273641361452) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 134704470319301) (lf 127554758180906) (lf 134704470319301) (lf 134704470319301)) (lf 1153058410180968632) (lf 963877534318641198))) (node (node (node (lf 42333143932933) (lf 131954818703472) (lf 42333143932933) (lf 42333143932933)) (node (lf 1126003273486385306) (lf 981902372551442484) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1876131) (lf 120957688315946) (lf 1876131) (lf 1876131)) (lf 3440925)) (node (node (lf 1507476) (lf 85767007666204) (lf 1507476) (lf 1507476)) (node (lf 8486430125394151096454) (lf 1117015866312949856) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 7748542341442337062972) (lf 7315742763) (lf 7315742763)) (lf 3318163)) (node (node (lf 8486322024707295297670) (lf 981877083783725096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192781) (lf 97866467393556) (lf 62128917192781) (lf 62128917192781)) (lf 16577880275) (lf 92369915904040)) (node (node (lf 1089971177395601554) (lf 9150449846254446313516) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135804116164807) (lf 107764085456946) (lf 135804116164807) (lf 135804116164807)) (lf 16846266589) (lf 117660831105076)))) (node (node (node (node (lf 1597579) (lf 1116999922186387510) (lf 1597579) (lf 1597579)) (node (lf 101717107859607) (lf 8265123224305089069100) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139035) (lf 134153036005436) (lf 138003542139035) (lf 138003542139035)) (lf 1056879)) (node (node (lf 13959807116) (lf 1008919579315667022) (lf 13959807116) (lf 13959807116)) (node (lf 1581121) (lf 9150449853951027707962) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 134153572876356) (lf 15638241477) (lf 15638241477)) (lf 3359035)) (node (node (lf 85837127663781805736280076) (lf 981894680399265820) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 981897982089117834) (lf 9150666047623862812768) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175177963) (lf 9003074065242245660740) (lf 16175177963) (lf 16175177963)) (lf 3178869)) (node (node (lf 102815948431499) (lf 954855485617045544) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605092909203) (lf 7674647256766074994708) (lf 133605092909203) (lf 133605092909203)) (lf 8121147479) (lf 837764099630121004))) (node (node (node (lf 4765048839) (lf 109964049014848) (lf 4765048839) (lf 4765048839)) (node (lf 66524816023605) (lf 1116994970222805044) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332555767837) (lf 114362765934666) (lf 53332555767837) (lf 53332555767837)) (lf 8657969217)) (node (node (lf 1220629) (lf 1008926174237950042) (lf 1220629) (lf 1220629)) (node (lf 1614019) (lf 7822347334334842257472) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 7748515314347014651954) (lf 15503777959) (lf 15503777959)) (lf 3342661)) (node (node (lf 270351) (lf 8855401011470265925660) (lf 270351) (lf 270351)) (node (lf 59929625501773) (lf 111060070252556) (lf 59929625501773) (lf 59929625501773)) (lf 16040911055) (lf 107215269134371)) (node (node (lf 103915460059277) (lf 900815594528817196) (lf 103915460059277) (lf 103915460059277)) (node (lf 7852499029) (lf 127554489745446) (lf 7852499029) (lf 7852499029)) (lf 8121032761) (lf 95668450787374))) (node (node (node (lf 5033517067) (lf 1116998271643877440) (lf 5033517067) (lf 5033517067)) (node (lf 11585104750433446215706) (lf 116553870311476) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 140752589652176) (lf 134155988795496) (lf 140752589652176) (lf 140752589652176)) (lf 3326211)) (node (node (lf 1761431) (lf 900814493943431196) (lf 1761431) (lf 1761431)) (node (lf 1630279) (lf 136352864600140) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 8560136028093227171896) (lf 136904835899593) (lf 136904835899593)) (lf 3211601)) (node (node (lf 1368103) (lf 8043555127638289121320) (lf 1368103) (lf 1368103)) (node (lf 131405666967755) (lf 7453376395475658784780) (lf 131405666967755) (lf 131405666967755)) (lf 1085498367919587536) (lf 107212853313564)) (node (node (lf 131403384938639) (lf 8264961094718503436332) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330671253) (lf 1540156) (lf 121510330671253) (lf 121510330671253)) (lf 2056435) (lf 1080959579020197934))) (node (node (node (lf 10537246853) (lf 113262784528460) (lf 10537246853) (lf 10537246853)) (node (lf 35738222026797) (lf 1117012562409111604) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892515) (lf 8117477213021594533930) (lf 1892515) (lf 1892515)) (lf 3408159)) (node (node (lf 6107389979) (lf 1008892084880834588) (lf 6107389979) (lf 6107389979)) (node (lf 128106595147973) (lf 1008922871206674508) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 8707854098070271393852) (lf 15906726091) (lf 15906726091)) (lf 3473761)) (node (node (lf 7046766631) (lf 7084369471799921393704) (lf 7046766631) (lf 7046766631)) (node (lf 16174948559) (lf 111060607123476) (lf 16174948559) (lf 16174948559)) (lf 16309182643) (lf 109962438402088)) (node (node (lf 64325255864371) (lf 963880282963492908) (lf 64325255864371) (lf 64325255864371)) (node (lf 135254360244374) (lf 115460666966066) (lf 135254360244374) (lf 135254360244374)) (lf 17248985309) (lf 131952334995508))))) (node (node (node (node (node (lf 1106053) (lf 864791194952532022) (lf 1106053) (lf 1106053)) (node (lf 64325524332597) (lf 954857684640301100) (lf 64325524332597) (lf 64325524332597)) (node (lf 8120967253) (lf 103366441533496) (lf 8120967253) (lf 8120967253)) (lf 16443613405)) (node (node (lf 5301985295) (lf 119859854393420) (lf 5301985295) (lf 5301985295)) (node (lf 35738221977645) (lf 8265006136212335362102) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990819) (lf 115460666966066) (lf 1990819) (lf 1990819)) (lf 3309867)) (node (node (lf 14698111123) (lf 8264979100320919928860) (lf 14698111123) (lf 14698111123)) (node (lf 1044949476249747652) (lf 1117012562409111628) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16846250155) (lf 7674755369545411149892) (lf 16846250155) (lf 16846250155)) (lf 3342691)) (node (node (lf 127555698237606) (lf 864783492532666408) (lf 127555698237606) (lf 127555698237606)) (node (lf 1080987069898670280) (lf 134150351650836) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 112434528969722038816768052) (lf 963877533915988008))) (node (node (node (lf 172037) (lf 927843788759089210) (lf 172037) (lf 172037)) (node (lf 1107986675685277846) (lf 7822284274044454305838) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1126020867820241050) (lf 120959433146436) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 2105591)) (node (node (lf 5570453523) (lf 1008922875703066708) (lf 5570453523) (lf 5570453523)) (node (lf 1441222253865271328) (lf 109964048302144) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 7047274567) (lf 129755928952906) (lf 7047274567) (lf 7047274567)) (lf 3408193)) (node (node (lf 121506572230797) (lf 963856087936237596) (lf 121506572230797) (lf 121506572230797)) (node (lf 59928820162635) (lf 108861046964236) (lf 59928820162635) (lf 59928820162635)) (node (lf 1080994218402152620) (lf 8117513259410799607882) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3424633)) (node (node (lf 6862972516324592599178) (lf 8265069178910537269288) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929206034056095482002) (lf 8117450179329202356244) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16712130775) (lf 954857689941966892))) (node (node (node (lf 13356032135) (lf 927848738507571264) (lf 13356032135) (lf 13356032135)) (node (lf 136901614297257) (lf 1008911876090232884) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733455517) (lf 134153975529546) (lf 121510733455517) (lf 121510733455517)) (lf 2105537)) (node (node (lf 14295408787) (lf 1080987066810892384) (lf 14295408787) (lf 14295408787)) (node (lf 11953868503918561476612) (lf 8265096213702441074752) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13282196226605860044840) (lf 7748542335944778924082) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3162443)) (node (node (lf 1269903) (lf 9150593952646429409308) (lf 1269903) (lf 1269903)) (node (lf 59929625468941) (lf 7305757406889440149516) (lf 59929625468941) (lf 59929625468941)) (lf 111225898279995991999184976) (lf 878297595318222876)) (node (node (lf 129754989961386) (lf 109962705928236) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327672045637) (lf 101166478721066) (lf 64327672045637) (lf 64327672045637)) (lf 136905641238713) (lf 109962841055278))) (node (node (node (lf 11476787339) (lf 116561655652436) (lf 11476787339) (lf 11476787339)) (node (lf 138001394393243) (lf 1008919572671742004) (lf 138001394393243) (lf 138001394393243)) (node (lf 942187) (lf 108862791794726) (lf 942187) (lf 942187)) (lf 3293449)) (node (node (lf 14429905047) (lf 9150359765465805717532) (lf 14429905047) (lf 14429905047)) (node (lf 113812943986823) (lf 1008922878186094676) (lf 113812943986823) (lf 113812943986823)) (node (lf 136904835670185) (lf 7453367414664683094076) (lf 136904835670185) (lf 136904835670185)) (lf 3293523)) (node (node (lf 127004935774343) (lf 900815594260381736) (lf 127004935774343) (lf 127004935774343)) (node (lf 1071971074416656526) (lf 8707773006888699510796) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 7852679251) (lf 1008895937198424092)) (node (node (lf 1466419) (lf 8264979109117012951084) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364884) (lf 1720402) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16846315707) (lf 107215269134388)))) (node (node (node (node (lf 1597573) (lf 954870335600754742) (lf 1597573) (lf 1597573)) (node (lf 11363716799950966136852) (lf 1116987273641558060) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 51133398278219) (lf 129754720993336) (lf 51133398278219) (lf 51133398278219)) (lf 1153058959936815324)) (node (node (lf 1695887) (lf 123158389325900) (lf 1695887) (lf 1695887)) (node (lf 12953559227) (lf 1117002670965456950) (lf 12953559227) (lf 12953559227)) (node (lf 7852597349) (lf 111063291478076) (lf 7852597349) (lf 7852597349)) (lf 3408175)) (node (node (lf 1286173) (lf 7822284264148849655836) (lf 1286173) (lf 1286173)) (node (lf 1663051) (lf 8265096221399022469198) (lf 1663051) (lf 1663051)) (node (lf 62129722712141) (lf 8707800059272789360708) (lf 62129722712141) (lf 62129722712141)) (lf 3285391)) (node (node (lf 90067113590792198824411146) (lf 954873083440300072) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 102157552558725185994768402) (lf 107762072190996) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16443662549) (lf 1080956280485314600))) (node (node (node (lf 10000375941) (lf 963877535123947578) (lf 10000375941) (lf 10000375941)) (node (lf 35737953558581) (lf 954873083842953262) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555817045) (lf 111063962566726) (lf 53332555817045) (lf 53332555817045)) (lf 2023663)) (node (node (lf 12013707411) (lf 981902377450422358) (lf 12013707411) (lf 12013707411)) (node (lf 17181450428) (lf 1117002671636545600) (lf 17181450428) (lf 17181450428)) (node (lf 16577798375) (lf 129756465823826) (lf 16577798375) (lf 16577798375)) (lf 3522881)) (node (node (lf 121508719730829) (lf 7822347314543632957468) (lf 121508719730829) (lf 121508719730829)) (node (lf 42336231399437) (lf 129751768203276) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 9003074071839315427408) (lf 7449731119) (lf 7449731119)) (lf 3219847)) (node (node (lf 8633913991695749628042) (lf 9150539916047970631720) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7852433491) (lf 93469628776486) (lf 7852433491) (lf 7852433491)) (lf 16577781975) (lf 981879287706239020))) (node (node (node (lf 145138219270148) (lf 963877535526600768) (lf 145138219270148) (lf 145138219270148)) (node (lf 16711622825) (lf 113263120072756) (lf 16711622825) (lf 16711622825)) (node (lf 14832803997) (lf 134154378182736) (lf 14832803997) (lf 14832803997)) (lf 17248952545)) (node (node (lf 954848892909928580) (lf 1117024662070427760) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125908377215173) (lf 8855446067257749012544) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789404841) (lf 8117504239017405317170) (lf 132506789404841) (lf 132506789404841)) (lf 3457357)) (node (node (lf 6509830173) (lf 6862963506918730334248) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 7305793435686459179020) (lf 1695823) (lf 1695823)) (lf 132507192107217) (lf 878301993364799516)) (node (node (lf 1433647) (lf 963864884029063212) (lf 1433647) (lf 1433647)) (node (lf 121510330785989) (lf 114360618450986) (lf 121510330785989) (lf 121510330785989)) (lf 1153058410315284664) (lf 954858789453594670))) (node (node (node (lf 13624500363) (lf 119860190797914) (lf 13624500363) (lf 13624500363)) (node (lf 846779546229620890) (lf 1008922871206674484) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1925349) (lf 103365502009386) (lf 1925349) (lf 1925349)) (lf 3326229)) (node (node (lf 12349259924) (lf 837755296490618908) (lf 12349259924) (lf 12349259924)) (node (lf 118211393151111) (lf 1117010368754810966) (lf 118211393151111) (lf 118211393151111)) (node (lf 9150634525732254580904) (lf 7453376421863937851452) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3359067)) (node (node (lf 8486322024707362447522) (lf 109962437492776) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 53331750412365) (lf 9002956940865608237068) (lf 53331750412365) (lf 53331750412365)) (lf 16846332147) (lf 1116999920441557020)) (node (node (lf 133603213631667) (lf 7822284272944942678060) (lf 133603213631667) (lf 133603213631667)) (node (lf 5839151175) (lf 1998964) (lf 5839151175) (lf 5839151175)) (lf 16846332141) (lf 116559171977268)))) (node (node (node (node (lf 1597575) (lf 1008913531129298998) (lf 1597575) (lf 1597575)) (node (lf 11437512781245968695318) (lf 8265105209906579554348) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 121510733439179) (lf 111063291478076) (lf 121510733439179) (lf 121510733439179)) (lf 1126034063100707004)) (node (node (lf 13892968591) (lf 954876383787122766) (lf 13892968591) (lf 13892968591)) (node (lf 12953559197) (lf 864793388137316410) (lf 12953559197) (lf 12953559197)) (node (lf 7852564549) (lf 114362363281476) (lf 7852564549) (lf 7852564549)) (lf 3424567)) (node (node (lf 85835946946058649289785356) (lf 109961632383004) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 99740291233316286277107722) (lf 8855419057754612645974) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129722662957) (lf 9002956971651933814852) (lf 62129722662957) (lf 62129722662957)) (lf 3482023)) (node (node (lf 102816082665643) (lf 1080973873006903336) (lf 102816082665643) (lf 102816082665643)) (node (lf 133605092925651) (lf 134150351650836) (lf 133605092925651) (lf 133605092925651)) (lf 16443547861) (lf 783720904101576748))) (node (node (node (lf 319495) (lf 1080966176089964602) (lf 319495) (lf 319495)) (node (lf 66524816023607) (lf 864791188308672564) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398294557) (lf 127556637229126) (lf 51133398294557) (lf 51133398294557)) (lf 8658034785)) (node (node (lf 12013756563) (lf 1080981569252753494) (lf 12013756563) (lf 12013756563)) (node (lf 581699) (lf 1008911876090331200) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 6936804531906789441586) (lf 16040911015) (lf 16040911015)) (lf 3227973)) (node (node (lf 990895282651873420) (lf 8265096193911231774748) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 51132727140421) (lf 7674611223571009454092) (lf 51132727140421) (lf 51132727140421)) (lf 16175194287) (lf 3408255)) (node (node (lf 59926403964941) (lf 8855446054063609479208) (lf 59926403964941) (lf 59926403964941)) (node (lf 46734814781461) (lf 108862791794726) (lf 46734814781461) (lf 46734814781461)) (lf 2039929) (lf 1008913530458210348))) (node (node (node (lf 1138699) (lf 1008913531800387648) (lf 1138699) (lf 1138699)) (node (lf 32439015923739) (lf 123158724870196) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345474257) (lf 134154512400466) (lf 141302345474257) (lf 141302345474257)) (lf 3219847)) (node (node (lf 1237139) (lf 756690504405811228) (lf 1237139) (lf 1237139)) (node (lf 1026930679425286276) (lf 119860189937740) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803301) (lf 9002956961756329164850) (lf 136905372803301) (lf 136905372803301)) (lf 3457359)) (node (node (lf 1368227) (lf 7600833269868454576168) (lf 1368227) (lf 1368227)) (node (lf 12322920481182758551566) (lf 8117450174931155845132) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 141303419347153) (lf 878307490923020316)) (node (node (lf 1360147563759845390) (lf 7084369473998944649260) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 117112149942421) (lf 134151828045866) (lf 117112149942421) (lf 117112149942421)) (lf 2056315) (lf 981880387217866798))) (node (node (node (lf 42334217805837) (lf 136352864952440) (lf 42334217805837) (lf 42334217805837)) (node (lf 1126002723126591642) (lf 1008923970718318644) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925351) (lf 129753781469226) (lf 1925351) (lf 1925351)) (lf 3490077)) (node (node (lf 1269787) (lf 954848888547082268) (lf 1269787) (lf 1269787)) (node (lf 8486466154191170060422) (lf 1117024662405972080) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7181262891) (lf 8117477222917199183932) (lf 7181262891) (lf 7181262891)) (lf 3375457)) (node (node (lf 1384489) (lf 1008898681950601256) (lf 1384489) (lf 1384489)) (node (lf 1513271052884099148) (lf 103364025614356) (lf 1513271052884099148) (lf 1513271052884099148)) (lf 16577880243) (lf 819747502097350696)) (node (node (lf 1089973376418857106) (lf 109962706124844) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135254360342726) (lf 108863597101106) (lf 135254360342726) (lf 135254360342726)) (lf 16846266557) (lf 119859854393396)))) (node (node (node (node (lf 1335443) (lf 864793393975787578) (lf 1335443) (lf 1335443)) (node (lf 135802102669479) (lf 8855446056262632734764) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 108864805060676) (lf 120410684874907) (lf 120410684874907)) (lf 1007727)) (node (node (lf 13959807116) (lf 1117005970372755534) (lf 13959807116) (lf 13959807116)) (node (lf 1441187618913452064) (lf 109963645648954) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 16443613413) (lf 114362497499206) (lf 16443613413) (lf 16443613413)) (lf 3391803)) (node (node (lf 86322065875085) (lf 1008916278163537948) (lf 86322065875085) (lf 86322065875085)) (node (lf 1053955576127045770) (lf 81373255860236) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906726061) (lf 8117477228414757322822) (lf 15906726061) (lf 15906726061)) (lf 3277173)) (node (node (lf 129205167038635) (lf 963862685006004264) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605361344659) (lf 7231970434992514236436) (lf 133605361344659) (lf 133605361344659)) (lf 8121147447) (lf 864785697394393132))) (node (node (node (lf 11208351879) (lf 109964250579008) (lf 11208351879) (lf 11208351879)) (node (lf 66524279119913) (lf 109964048203828) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332555702301) (lf 115462277578826) (lf 53332555702301) (lf 53332555702301)) (lf 8657838145)) (node (node (lf 46732801187861) (lf 1008926176385433690) (lf 46732801187861) (lf 46732801187861)) (node (lf 1630403) (lf 8265069192104676802624) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 7453376416366379712562) (lf 1908841) (lf 1908841)) (lf 3211591)) (node (node (lf 221207) (lf 8265123215508996046876) (lf 221207) (lf 221207)) (node (lf 59928820162573) (lf 120955675049996) (lf 59928820162573) (lf 59928820162573)) (lf 16040911023) (lf 756694358065217564)) (node (node (lf 130304812884139) (lf 783720898263105580) (lf 130304812884139) (lf 130304812884139)) (node (lf 6241820693) (lf 129753513033766) (lf 6241820693) (lf 6241820693)) (lf 113643749955258445950943288) (lf 819750800632234030))) (node (node (node (lf 9597722763) (lf 13423108172) (lf 9597722763) (lf 9597722763)) (node (lf 103916399648939) (lf 117653516156980) (lf 103916399648939) (lf 103916399648939)) (node (lf 17181712592) (lf 134156257230956) (lf 17181712592) (lf 17181712592)) (lf 3350935)) (node (node (lf 12282159251) (lf 774704902915325980) (lf 12282159251) (lf 12282159251)) (node (lf 47834057990151) (lf 954876384122667086) (lf 47834057990151) (lf 47834057990151)) (node (lf 128108474212521) (lf 9002857885863061717048) (lf 128108474212521) (lf 128108474212521)) (lf 3244369)) (node (node (lf 30239724216359) (lf 8264916056523206393896) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912858300559) (lf 8707754992490189996044) (lf 114912858300559) (lf 114912858300559)) (lf 1153054011731837136) (lf 927848736091652124)) (node (node (lf 96218677297294) (lf 9150404810258172526636) (lf 96218677297294) (lf 96218677297294)) (node (lf 134705007206549) (lf 1605700) (lf 134705007206549) (lf 134705007206549)) (lf 2056427) (lf 1116988376039227438))) (node (node (node (lf 11610988677) (lf 116553870311459) (lf 11610988677) (lf 11610988677)) (node (lf 35738222026781) (lf 1080987063388209204) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 103366038880306) (lf 1990891) (lf 1990891)) (lf 3490079)) (node (node (lf 10537361547) (lf 1116978477548339228) (lf 10537361547) (lf 10537361547)) (node (lf 128107132035271) (lf 981902372551442508) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 9003056046445689634876) (lf 15906726059) (lf 15906726059)) (lf 3490145)) (node (node (lf 7046897705) (lf 900819992306958376) (lf 7046897705) (lf 7046897705)) (node (lf 132506252353737) (lf 114359142055956) (lf 132506252353737) (lf 132506252353737)) (lf 9224480056519836713138) (lf 109964250382376)) (node (node (lf 33538661834773) (lf 981894681473007660) (lf 33538661834773) (lf 33538661834773)) (node (lf 1108003719927611542) (lf 120958225186866) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17248985277) (lf 131954482479156))))))
set_option maxRecDepth 524288 in
private def p22455 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1baa36fc7230dbd1b7639786dc8cab1cb432a46e18e5a1b82311c73b0c451a0639b86228cff1ce4311446b8e0e11aa33dc70508d5050e33f81428cd71a040a1465d8cf6050a054c66b0151001632e80048cb7196c00246558caa0012707c03307ba0b6a189c2b906250c5e15c831687270aec1c94bad87862eb26ffc2bd1bfd34f615e8d3c9baf0b0c6eb4da1897a36826c7c63f1b1d1a1627b86849b3f0b046cf4da78afa369a6cbc2c11b2d2dae1608b6a9af70adc6bd4d83857a360a6b7c2bd1add35462248d50834f05640d341ab82b206aa0d4c159035138361608d3c85b30af416c42d7857a0b5a16ac2bd05a90b6e15e82da85a70af4169431d85820c724c0c15b130105ce0ab817282df055c0b7417582ae05d20d6c159035907c60ad81f083eb056c0fa43a785860e9a1d0c2c3074105b60ab816c85ef0afc17b41f982b607e20f9c15b03e507de0ad81f6835f05640d742f9857e0be217ac2bf05e90bc615f82f085e70afc179431f85820c7a190c2c106410e9616183a49a8f0b046a34df9857e37e26f9c2491be52cd60ac8b349aff056c6bf4d5d806235726b3c1571acd356e0198d5a9c1714dc2b04e09814200fc0b84e0782da05cc25b81e28cfb19f40a1466d8dea19b40604e0581ba03b234bc7290d2d380e01f814a9c0314dc2ad46bb8d761c826ffc4a105b537f628e8521091137ee023830883bb18c40ee814a9bf3011c25e82f89bef024c048802285970ad41654df588f6005c0b84df38b52089e06d82269be3112c22d4def875e0f141e08ba49bdb02346b54deb829a09fc07c811a9bd312642774679829e1c0c08d86b10cf1379e2f182709367101c20189b29bcb12cc2774de38a6614c42444de181b60892393c7290e4d377e25984ea93d3189c315860e92130b0c15e83e891cf27a448a890904fa239a6eec6430a461842658cc9d172e0edc6584ddb8c861c2c6e98488953b0c24186835b05f127a654e89f504fe27a26ecc64508b51a2635186889baf02c41d24dd587560eec6124dd3897612dc3184a9d850a0a2c54e4dd183722c826c2c5e304e51c2e3218d8487470b0c1d144c5894e00e4262866780a21c2c37a86668453036c1144dcf82ae12cc0b74dcd8bc609d259cc101026d2cd6284806f035906d659a8b39036a2d026e5c1e11b9314fc29d848888170fbc20542c7856a0b1a0cac15500b206521bfc37f16e3193c22f4b65861a0c241b082f8859b06dc16646538ca60ac25abcb651b922d5c1968b709b932d946e4832b16b137261988b6596ce2d941a08b509b8f18ac31285d29b8b03741fd4d1986660cbc68c4dc3828a03b2342c15500ba0652166c345092a13d415a815500b200b40ca868505991aee37a86ba9b8305140794dbf8dea19b26dec15b01b202cc0b9847903e919be351866e931312f44c44dbb817e046a6dcc499096617726dbc08f06cd36d632982ac9b67194c1574db1852e36be32382ae9b5b177432086309b57170c2e486309b530f14060419380ba064a697c08f0139344661584931859343e6888d0f092e34ba688c493092a34426d3c0bb074d0b2601482c9009a198e33186b49b4b00a41644da3857e010404b82f89b43086c4c44d9f80ca0c726cec6a50d1b1cd43464d2588aa046437c86738e6219ca683c0dd01e51c4638886d08bbb177c2ee8488995b0234050417182ae05c25b5c065063d26260ab898896c332b41968ca296a72d846878b531a0d2d865b0832f065a2daa5b0cd25068a2d8218dc505063e0c6c00d85e50911366e24d85c709d5366607d841496a70cd41968b529b2f01941904d95893213f42934d9382a2363c6c8c4550d5a1bfe38086fe9b1f05441534d8d805e02ac0114d8b81b6090c0794d898bb603f412d4d878bd6361629886309b0700cc16b4d818b26184a6bfc57d017607d26bec08d013535ee255803d05c9198e39786629af314dc2af4d778ca635d61c0845e8bab178c31845d18baa189c2e84d7384c6052a342c6850e5a1aca061c3b9014a030a6b8c5b301ce0fea6b7c03105ad35b629a855e9ad714dc0f247258d2a1cd43924d698bc2109a6b2c2c11ac9359e2598181043a010c0b9456381d2052a2aec55d0c52158a6b2c50900de0c7a6a5c5eb04e102ae05680ab029518662a0836a8c2f185c31286188d07056c6a5465f8cbe1a0a399c6230a961ccc388c7350e211b1e39686c68d9f1c5c3674d5b857a356a6b1c72d0d09358635f86c88dcb03740a546598cb21b92384c4a705c5195e32b87089abf131423285849abb12746ae46bf8cae1afa6aec2bd06020b5a6adc4a307c20b6a6acc07d0265355e07080e50045037e07180df00453556047808b00460e6c21384250a0a0c7a6a9c0d901ae008a6a8c5e11a9f040c2134a898abe12642b04989808e05ca4c0c0af03e925f64be823d045e08ec4c0497d92fa2a24118898892fb08cc11f897c9a9b2c845f681b71785352e057857303e9352606d80f29a8f03fc08183209a830d146734c11828e04da0fec15708f207bc0ba41fb83f635040fe8c1c83f7304410381fb180935165ed820717dd350e312810104e507f60fe8bf29a83301c608cc1104022fc2570c37506e22b8269fc03f0086052a078c0db01e134f601882da9a7700bc0674bad875a0eec5d64d39837206d459a4d37836a2f0a69ac1510545) (q (ReplayFast.packedGroup 6 0xdbc69140d58b42035410c46818d3e1a02747cd5707f9363603181591b1934b65ab870b1a160d1469640b5817202d40a54e8d86d60e1a745c0070022020a744c10102953a06080827483fb07f474046bb8d76161236dc0d50db53a1e12e8e870549376e0c6827d0bb603f46ed825d1d0f1a7c3534e8580c639f627f81aa9cc70a4c73e4e5b82a2376a279c1011b0913c6278846d09e5062e080818a9c9b031c06680229c6f0e541fd4161806e0582541c541150536260f48d889c6b02bc0f84e1b81ce0ff26afc2c305821092541c09703c91b6e2d082168cd719ac36d4a81812e357a532c0311bfd296e0a380a0837719146ba417b94ca06ec5418a5b02f60dfc540417b9c6e05ea0ddca65037605ea6dcc5230abd05ee0bd8be496c32d8464b4a738356069c2848a728bbf177c0d64a7d8de21be2534c2a51497047451ec6770d592896322845e93ab190c2918d7891ff1bfc22a417b9cc605ea401c10b1b9920066a980f282f7396c0bd467b8102026a0c5c1971b9905ee540817b02a2292c0a78e8682f72a0c5408a65144a23fc7428a4b0c7605ec4ea8519031615242958a688317062c40188010e321c6c37f86af08aa376c218867b04fa29f403c807d013228f40818d510bc2052c13980df1afd05ee5418a8114ca289447f8e851496020433d8db9010239340bd467b831619ea0bdc52d0c7611546c986f70dfa1a34383817b0a9528967428a4b0c7610fc22a8e1b0dee1bf413f828b0d1a1c1c51e89d50c76062c7448a251c6a065c29485490a1a071a744ca4b0c76364c296854b02f6021c534ca6906f2296a0bdc4bf045a075c0ae817a8cf710b4218867a9d0f36c447f4e85831636ba741c0dd07f93a0611081f49cff1bc43694e7d8202373273dc6270c56185259ecb3f16760cac59e4e79832e0712637c18d18dd39de2d586309ceb0c44739c52f06ad39c62f382731cdf15dc31843339cde0d0c1998c949cdf32641978ca492f717ac13a417b82f6061c4bd467b8cf604da736c5e108861852735c56d0b3139a632882ae9ccf193c22e4e6589fe06a2731c38314b53986328856081d7354c0754e5f819203140114e5d810235f270ac6451c29396e1c08a5a9cb3032c07a4e5782a2386a72ac03105a938b631e8e2c9ca7077c0f2853b035939462ed83110829393e03f80a29c9b021404d4359810e0d62725c36d08b939263288d589c8f17b42154e4580fe01ec0114e43829203aa720c47103e938fe04580a09c7714b47164e35811a065c0f14e2d9c22387e6f785489ab3092c1584a73821610a20ddc36d06e238d20c5ce3b037638b4540827910062004532818b11fe0a5c52581511c3610b4218843b14b629f453980cb02060e0c6ac87230141062e71d8e2d150209e40a7843f0316386c525418b9c5a2a0421f814f1c7606ec13c8295051e275451e807701f2047433886730d3a1be422a861b04ba062c0c68e1e9c7b05240764e3b9c5a2a045328e3786da38da71cc12901d938de1b78e3594d238ce04780a096e30e145b84e31896605c2717c103085136f60a0852b06ad2cd625e82f6837706ec31486250c662a0c13c8a651c5a2a041ba86050c8e36f452588ff02a2386c1498299054a10c44ea86ab14fa146438381030a9210a4295852d166a29a4512809703c538b632281ba9c5718241f54e29819604ca713c10b0bda10a2712c62f07f9385e0a784549c2305343454dbd84f2053c21f84551c361be452586731c2d1a2e31e82a48377299413c8dbd052e292c14c89d51c2a2a0452d81510c7e0a9435587070d4e1a2c1498a3d037638445414e23872a3542708c3831c2106ee1ba8519037615240c5818d0a522894710c08d03c53856226845a9bb718fc1524dbd91fe376c5408e151b7a296a70fca251c3b02346c04dbd94ca23fc6ed8a81029e36f47084e1b8c7e36441524dbd84f20db41c18379150629a431d852b08aa1bf438187070d5e15241528dbc9c331c1c2a54e17852a0a3c4ea8a3d00ee03e408e4e15887e2992709c06501053846050808f14d20dbc5f24dbd8a3236f2703c5e1085137be357871a9bb735d452d4dbd94960a544ea4db99afa28926d4c4551b4b1bfc38c4d818a6e078a6afc54103c5355629781d6996337bc6584d25893a0b4a68cc0cb01d92a760be8bea8e771a24235467b820629f232dc65b0cf51ce624c84ea8cff050c33f43698a6a0da239bc4991bbd1cd65ef849717dd1cc61c1855c8e5f02ec2be81f68e5b001c00980ce8e53055c6ed47238112355238fc2c115391c5e2478d5e8e2b055c70342c9829e349215ac2b505911c3e0138da88e170cd468c47098bbe1c2a380c0db1b791bd60ab8db88db30ad46d2419389ee064a358c2b70e110c6e160831a862b19046c0419182aa0642172c2b705c905860a9816085730ae418a418f82aa063a1c8c2bb07210b8615b82e085c70adc171438d85760e321c7c2bb071d19ae358866a8d5f1ac435746a18d621a8234dc6b10d35050e38081428cef1c0433b46a38e021b62002c6a3000919a635186688cb71bd432d46ed8dea1bb2373c6f50dcd1c1e38b87148daf1c5c36b46938e521a4a054c73101511bc639886f08d9b1cc4366469f8e621a7a345c7310d15197639a865c8ddf1cd437746d18e6a1b4234ec7350d391a5639a86948e0b1c3c38f46eb8e1e) (ReplayFast.packedGroup 6 0x3c6603381aa9cff394473f8e749e2f2cd40d5806701353c5650089f906de27da789c38309b21572717c4491c5d3bc6073822a9ca73bc472946798cf211521dcc0391d4a0ee40274d91887e364277ac63f1b23364469a4d619dea052a333c0390cce3582788c26902953c3e1bd845e9e1b02dc0a54da39bf2368c0ef49b785ea024c0ef49a993523c344db4c45808605ca597cc3b16f6080c5fb4b0d8e5e08aa581cc2b165e0cbc6224ac1961a10145814ab995722b3c1b78ac0984f309c6228c2b06563162786c36f13453c2e02381708cc7198c02a421d80860872778c0911de13bd60a38ef503bd3c2613081f69e0f3bfc2a14f058c5218bc2e94f039ace052a780c3790a853bfe047837901413bce77989df045e27d277ec24b049a13c277dc0071df1087610e81729df3018409280829def00e40284ef584c601ac7294ef3846608f44eb4ef180c6077a777c28f03ed3bb60a4809a9dd702d41d34ee98c5218bc2e54c279dd2309c1988c209dd30cb41a08c4096931c9c3894b45811a077a2a3c6fd0e0e151a594cb49065a2d12592cb2918420cd45924b29868a0cb45944b4d865e2d32773c14701353b9613a8e810212020a1aec35d16d51c8e0a3872285d716ac17541fd808607f271dc63d1c753b8e1e082ca9b4b12b46d24ee1816e305273ac0871ce9394607e8e509dbf19441584ea18b563a82697c3791a5d062e148818a9dbb19146f8419382aa064a69ac63f1a693a160e08e8486d3023c1b44e138062384a165c49705953b6e20b83209db3394c0d34ed7825a033a175c487090a355c01182eb07f93b5605580ce9c3716cc70d4e41895a12bc3184e19893a35ba6a7c4471a9d37fe2cf82169b7f018c02f81e29a9f0e546a74da78c5e18b42bf8de29b4b13e424c84889b2712d417a4d898082052a67bc17f17d533ae045814a9873374c69f8172982b39bc0fb4c0f811e052a605cc0b06820cb467b4c0b99d60cc4673420d83d20832604c2951b5d301e29c8488980718fc6c94bcd80da106c1904bc780c606b25dfc6290c5a183a5dbc6410b952ebe3268658970b053c08d4b8388662bfa4d6c3ef0ad526ae4d5840513592cf62b883a6934f0dc44d34b3580c606aa58fc1291a750ee633486c487670ecc19583b894c312846b7492d83ea09da171c35105c523d627f81ac90ff24b42198b0a8cd719ac1ab4865806637fa39dc0af03ed0b8e01e84ab05c51c8653188f508662982387c47f074d1b9e2b981f68c3b187422a46e38e0a1612355c6ab08a91afe6b7809a8d6319bc15346ab9b4a152a340c5db0d023622337ce190d5519b6003846d05ad197e1618da686670ccc59e4659849a0ac22eac0471669161e32185d4898712c417a440f8bc2108a1dcc40f15f50e3627f8526842313f418f41958b721612061c5090641030600480c101862c7c5c2846f0cde2e1c5bf819516f63b4476b8b7c832b159c569833516fa0c8418f840d069e130c361865907de0e320b0c29303ed030e012800b0012001c5c18b210186159c052848b032a0ee4101816104210ee6337846f17f60ee437186bf15a60cd45fc831f06b60d3c5fb84c3894e00e417143b9872610341908ed717f108463908ed8832b159c6018203032a1c842c34195814a05866df870e818711b40b0817702fe05f40618c0f1daa2efa061c567014a11c4237848b08da030c72081f702fa05fc10881948187082c1dc81150e4236fc06141958576130c34386e707220e4c1f6840d05ee0c840ca44c3975e086c5ed421180722b4c19a821106420c7c206834f07263adc35842119816086c5dc416188da122c2b380a508e211bc15d866d041608240fa81f702c21b14374870d07220e4c1f6840d05ee0c840ca84a700720b8c261886515a60c44235850f188906561298c09182a30e4617821b04be0cd45db8bcd10fe12a40db873a82c3094c10886890cbe05845d7821b181e301c0ca825f178d2ebe1298bbf032a2ed412f8bae832b13d40db81948cdb0294336848b1db3159c2c34ed7866a2b4a76ac21b02e50586254816097072cc462f80090cde02942378ad3189e0cd46238321063e3b44206834f18760fbc01c86b11d6e0e3a337c33f15a50e2610d81f4818311c423680250016001c5c183891daa0bdc1f68d7118ba02942b383910dd219bc060820303ea300276acc3707de0e245728ed381ba0fe2768c46f08da0d6c17a8011063d3b3e01780cf1d9b00640414ec3882e375a534c14d14d11cae357872a8cdb19b4390458989323b0a1dcc3b90ace16226b0c4a709850ae66b082b89d9715c41d14ec98252020a763c66305950146014805105953b160e681c509fe06ba761c55509d11cee27b873b0d093b0627e8b6a9d7f142403781ae80a31af433480509d7b13dc15c4ebb88ee0c7a75cc3911d6f196436144c5891e16e42624eb5810e050a759c4bd008e05d2758c4e10b95365e27e8d969d5f127470745878b720f142c34d3d89460f6c69e4ead8ae23aae24d85989d5304ac69d4ea780c6069a752c4a700720b92751c4b105ed15ae2b580a707210da61be83689d430e741ff4e9f8c92138c2ad4e6f8af639ba74ec64f070a1172739c0871ce53a6e313862f0ab53a6608585ed084d3a5e32085930b9d3a56044808b00453a4e325845a9d230a446e64d238b6208aa10cc4310622))) (q (ReplayFast.packedGroup 6 0x133426c85dc81cf039c70d8d710a022c3212ec6250c56172a0eac62d0c4a157a0a0c4d70996177209dc27d031a18f4296813b03aa04f40a08e8682771a3c346869f0d4a097409d868a8d231a8c3484d0d899e136c2ee4c958c96117a626c63d1c3e0a8260dc4e30c921582606c49908ee13ec6d584ea8d5718ec0a786aa90ff0afc43f41fd816607f25c8c1511bb52e3e2868fc8872f16ac1cb4b658c6a3e7a5acc54d1e6d0d66297835896a700a47714b518c9635d2577c5e11c5d2bb62d58f208a0312f4785435d8a020d72573c0e11d4113ce14984f2951f3ecc5b24a8595ce2bb457a840115dd25fe4bf8a8f047209045424a8f951e08d45574b078a9a3f4a43fc4b509110ca65a9832906720cfc1938b50866f21fc58341b98372306a192c337064a3252576cae7080e2bb2573cae715d6101457241b7836e3132591cb9107820f0c5cb489b86ea0dc444d41b99a7206e24d4c9ed1f76237a194c9a906520cec68649a996b20c8c5b341b983722c8a4d3c997132a0dd44c5499b8932149a20fc439087e2c4a036c06d083e04321e5cc0d16450f264d4899b06ea269a1e3c3c9172e0f1c5c743c987960f2464e4da98a9e028a4f7c14d13dd266625b816e8a9318ec6d4854892ff26144cc823712fd27be4f782a68a8f18ec2a38454836f2cac0db8bce9e2f261460189949793026c0468f16837306dc0dc8bc8933726841b9899a9f733bb40794361896a0d842a14907920e3f0275ec98512a60a2c46a4def93de1a2a60bcfb915b527be6f78fb693cb017475e48e193de238413f89e4981b304c1978c16807b00f432d4bbd82b2071a0c9cc4703262f5a5d9c49718b9275e120823913ad05fe5d9817f02f22ef25d9cbb302fa303262dc4950922316a7ecc4b702e13f5e334804c972332741e28b8e953b2a745d843b397222e545c783b317253b360058ecc976b30640be8bb49fab0ad45ef4fd3895a12642764aed88062bb27e8cf4514b6028460780409f7b09fc7de4ae195c22b627e7c999132a10144c84ae386de2b8a7e6c98f132a10f446a4fcb9332263c20389949a6707647bf46638db200a43314d1d9a6634741d78d149a670eb41e08d3298cf00e401b8c669f9312546884fc19f82244a7e3cee708553f1669b8bdc9f7f0c9c19c8c94952b3efc48589eb050a2a5269bcd3717d93f0e281854298ef06cc69c8c768cdf18f43378e109f832a6c14289f295f710cc57d4fbf9f7e0a2c13f89e09f7f237413e89029f7b03e45344fbb84fe0a2c4f14a97850a2a5a1d0c0b507412bce006801b01052b865708af2970b03ec2198b8491831dac21988c0854f18f41534fb986e62b427dbc63d0a91241e7db890704fa23927dbc28b04fe279a7a3cde71e8e36127dac43f15fd3ece15f82bd06113ec615f82bd06093e6e0cb8291038d37fe03881c4841b1a4c1064d2d8d5e3d3a350c1f5090a354a34dc503035e3e6c033814a84b7167c11981e90c461a6c3508dff027f04fc12d4b57888a183a385cb571a5a1c2c1a383431a193cf62228f3c9f5f05640e24f7781f6292a519ca330faa3dda7d6c5250911380e0218e0302e9364631f8d9085df0bbc0244fab81620f8a173c2e700913cf631686291e793e264398f8910c53c26317822b02963c347844fa985062a52786c0b31e19027e047837b013d3e6e0358f9a9f4f11f424185429f4b18e41514fa3896a0be22b9c57303e93e8604783649f3f18dc31c8ace9f3b022c024404380863e124a0c43f086225027cdc503035d3e6660783869f2f12d417840e38116038c0244f8b88da3e2a7cac63d022d3e4e31686290b1e1842747cf2f1d1d3da62b98f689f2305640e44f8f8c760b227c6c8791f0f21cc202886c95572aac557840315512d965b284b506113d760578f8695730a447ae4ab195722ac455f8371156d2ac61b9837515613cde24c8f369f1711bc2a14f8986de21827c3cf871d29045e0a682891e9e28f408b4a4b829a0a245258f4e9f0f12140fa4f858c5a18a47bc4f838a020c7a7c0c83f0eb20a243f44d6180c2017c0a541db83b2076c6b04f5f9ebe3c646b9404180820bd2794c0611e513dfe28181aa9efb07a436d4f7b80d6052a7bccdd302e93dde6a98d189eeb047c0414f7381423dc60a480f29edf07dc1154f4387063d0a7b6c2c3057a0f8a7b5cf2b07c53da679583e89ecf215c421836f108d369e01080b11b4d3d962268e9c9ec7112c74e4f619c1208aa7afc50303510b2621f82c89ebb11140864f5b82be0352758c6290c5e3ac27acc4ad09d93d5e00a82f49eab055c0c24f539c7a026a7a8c0db048a03ca7a7c14d05120a8a7a6c15703053d2e23c847f0a853d26532830c91b7236c46c827f1385236e144827b11b53d1e08481aa9e8b05240504f4389ca157279fc149013d07be316862f03de3cfc1154397872e0fea7a0c0d901e536ee07c82831b753cfe0a282769e7b163c3074f3b8a062cd279cc4ad09d53cde25684e8980f13e4293453d8a7a301a5a6ccf9169a33b279ac00f003a020a799c40513e13cc61b680a09e5f0b0c15f83f69e5b039c1158d711e57056c161857d09111ede3d987b709113ca609380829e4f036c792c24901e53c8e0ac815716893c861cb8dc49e3f0e5c6b84d9182a20a246c84f1389b23c4a78ec38301453c4e789838309420c3278dc3830619) (q (ReplayFast.packedGroup 6 0x123662d8c2b091a30a22c5c58b0b221222374ca831ac91b8e203840113691b164ce89a5080e2682361c4b90b4e0be233ecab7080a2ad21cec08f1fe5038615f82e901c20fec1ce84888ae3190c2b044939b7e020a232c6270c5e15821c8c523038d0e3e04681e486cf023c29a837d06cd0d7e0a7843308a90d6e28c8375087e152219fc4ff03822f1a190c239146d0b963218e0085a7036c62241b584f231dc0da42bb9ba22fb20aac5b31de103061228eb280b301a41af831c805711e423884e8800b0d146408347000a00ac060868f1b060f7424e8cd880570d1c002802b018212346ad868f07ba0f5c66d800319a900160158005067e0cd41a38059199e2e746628e0f07ba356c757848b08e2334c6688ec30006333202cc33517f20164060c00516e902a6054867c80b30c040158335068e356c019805919b63364249800319aa0f5c05882db08e2400202ccd5b0602383c1ee848b08e23b0c600802b17fa3014001c3ef094e16e41d7856700b2000c17286e30d8500ae002833f066a0d1c06082bb05a600ac667815517390b4e5cc815519810aee6648b9b02ab0f74347402b9da20d6c16b800700123aec17a400580560014060c57105f6320a002c335067e0014004802b05ae2fe45fb8ed117f501662b3849307de16e41c886e10e3a1612015c0c120620f3c1d4802b17f900160608347000a0f3c5ff40058ae2321c190846f08ee03041d48335068e001415d82d7000e00ac0aa82f506b633241ed8cca805700ac02c42bb875200ac17d815500b300e41f7805908ca0b4c172415599820f6c6614005814a0c8406083a900560cd42b382bb00090166052802b00720fbc1c88fd70dd100165fc8bf70a122f140aa805900090aee237847705f60b5c5fc800706b60bd2002c2bb00720fbc00286e907210c8619080c120620f3c64342e180720fbc1704321867e2fec06083a906420cd45fc900317ed0c86052833500722fe4190831f07de10341a782e185c20e3a060c335068e0304005801905b611bc3628bff1db62fe2362c0c100160b5416d849d0d8a15c619f8bfa81830cfc5fd902d0ae2030418086c585f630040158bf717fa00e41f78ea505a73f5c36240c1817a14340388d2505a63fb416a80c117f915c68188571066a331a818c34717fd40be1808d24a05b15c419a834707622ff4800cbff198f40b45fc4571866a0d1c23882db001240041e283b1205e331c2b88ccaa05f11fc1908bfd0ae2105c66d500188e20b4c19f900118020c045fd500188e20b4c16d800908fe159419f8335068e2ffc5fc8bfb06420bec2068bf720023b6c5fe5001814a0e4c75b9000a05b105c1d2502b8292033407642298b5208a2814c43d180539461ba86aa9c2309fc708464d8c9a0ab2716c5c7030532de23c847109dd0abe14a82ae94fb07a465b46f38a3238b236bc4411b7504f603b8a6881fb0c442ed80fd1ca229f4379813d0dae0d5a813c3eb1db60fa2812c3bf077a2e5a811c431062229f622a8a7d082940861018beea03f1244028501d9332373c2b0501b811a2d140f1814b0a7e3112388c7111ce923fe31d88fe9ef7069c0338f7aa03316a42e9501790862104011501588fa11d4274501382b235343d14f2f9e5e0fec0a580b11d292ece2488bb296df0eb41e08b6ea02311dc23784eaa01f11ec23984eaa01b11f423a84eaa01711dc23784e8a013138c32482470ba5401e3168272a00b127425882fd09dd400e1ad831e98c7036c2d98631045609ac7704153846a057c631403d82a600f2800c3ef1d493b260178ec89fff0dd47f04ffd8ca2156a2cac28f1b0916362ca858d09113fee04081369ff3378c2b04ff789620bc27fac36d06093fce034831e9fe3042c2f68272855b0934156472b8e5616fa7f7c5711b893fb625182d29fd700cc16d4a3d947a0a8a69ccd3909113fa60a3842a9fcf17842154e478216391a7f2c5e50bd2122216cc03305b10b8675b82e08dd712bc2d584888dbf190c2af46c18dbe1b0236ec4770a4d1b2636e86c880bf017c032836688131bac2044fe38b4e37127f0c63b08a9075e04381d69deb054477a4fdf8b5218c27eec5371835030e03780c29fb70df40468d6b1f83011c7e04fd389ae132c2444fc99a7e05d27e0c4bd05e93e7e2d783fc8bbf09942ef4b7996f2080c5fa41e18a6e35ac7cf81e09f7711dc23784ee9e073c0c6b54091802202440b98d6a8aeb15e42ba863087ff16ac318857907fd3eb625082d69f3f02440d64f97896605ca35bc6df0d6d15be2b7856d0c613d5e2f182769af319246bc4d55810e355279bc49909d13c86291855c9e1716942d184889d3f148c74f4ee38a3e3eb2750c5b301cd08a612482289d0f169c2e541eb83d6085a739c64f0ac138be2688e2e9c67164c5db4e2f89ba177270fc6410c1d1886310854a9bb70a5c7344d3980360c8264ec37d1c650e7e2c58bb680ab169c1fe4053873e10aa000c0550002014a626ccb5077632725a4c52b18992cf625c8630961b390427441339b8604ca09dc5db027517562ea81e50a823e5a351c0c9018a37dc0a580ff1cbd1a461f58b3d07c9075e2978e730d22075a350c47d1ead0f3623c8040878f0f1c64c8cb5079a2e5234fcb490a951a760ad80d701b61a82347c03305a904fe35486a50d2e1a7409f82168d1b18b4312855a8d17) (ReplayFast.packedGroup 6 0x18fc0a782bd058622ec2c983e9017a19e414487c4882703f41a4864d0fc10d5620a84130c3e0fbc1aa42cd862239d429780870da619ac37883f108250a7e6d9834882371ea4306873d0236220415e82c11605046e410811b025a0a7c3b1840508961da214fc75707be046c14f8d8b059a092c242802103ea1f9c00b847b053a03f40ba88110faa1e1c14a815f11061eb403b8b32859b121401081f5059a16ec5f842cd890a00840fa8cb9108608cc408429f825a02f413c842d069208f431c814d05461ab433b8699080a213a08dc75704f210b416082c3059a08b441080bd025a211c1a4829f04921dbc33986ad0cee37ac08d883b1c8e2312339cd351e9e23343198df0853f04b44238349017a08b413c842d0d2a1d8c0a686990ce61a9c14f469985820b0c6f5811b105e391c4584695869209e421682c105861a5436d874f029a0a7c35686771bd6046c4028e4710251a561a482790d321a5433b86a51a6a213e13c842d0c0a37c42228769117e046e0a680fb0235211e242801708f60a741258243049a03f43ca8173130220743f0815f18c10b3639e84850042211c0fa82cd146e22ea166c485004207dc12f82530599212e1f78c56859b0b3415f8be0859b0af416183ef184a2cb45e882cd0c1a3152423c7e7107d210e15f82c319ae0fbc661483f857a0b043068b031105208630589088fcf0afc1618bfd07de2fda3abc7570f8b1ea43fa4757890a008400e800f0eae07d434e87e90f8a03ca32ec3f30cb91f1615e82bf04920914184817b201e10141bf87fa8eaf0b0c3e2875707de2ff23abc2bf05821d5c65f47c5857a0afc1618cbd07de32ea3abcb43065e1faa39ec3a900420af400782c30c163b5c658468981960f9230ec64d0691186e5d783488bb30a242b4cdaf0691129e1f4860b07c911ae2d49008882309140fa43638a5a14ac44f87d10fc10d5e2188e7e8693008400b801d001e20fc1a58349202d0d2e15f82c106f23e821a4c34b10a60d240a2840f088a212c5b38857057e0b0c200884e86972d9c7b3884710ae03f43e2801d09020afc1618431062239d473f86d30da2208437886f706961d5c7318293020206ac7fd8081089e212c2008eed109d0d2e6cc861b06bd0d2616082c31fcd088621a8e7506221b4c36883570de21bdc1a48455075a186c2084191857e0b041b140fd844203f46048f351af903f600e848105820b0c30e80fd10a6391c0c8885b1c3a148c0d6419181fa214c207884305820b0c222884b085a391c41082210eae2d9c42b814f1ffe1be433986d70fcd03f641f8b670fa2211c16088431ece0c4407e885b0706328a07ec7d1108e210c1888b671ece18740c8860d04421d5c42b8433029e143423984810a8a14ac31d8fff0a4e03f437c88210d9a065c6ff834a832308843ab80fb16ce215c219814f0c3a14343e888470e7a073c239848105660af415f82c1058620fc4218f67062208646858d271a3e0e0c42d85270a5618ec0d8854701fa408c24884a7104215a42ec819708d631f434481908c3b18745b3c6451aea20fa3d0c443081d187611087570fa2211c046801d057a003c16082c319821e84421808300ee0ca441f838310b614645b3831110a618747e34cc18042005c00e800f202e215c41f87d1108e0dbc1108757087e3e6c41082c1058633044ea885b0a5618ec07e88530bc2296c2154cc18fa2211c1b782210eae10fc7cd8821029e0e0c42d852b0c763ffc37c867301fa214c2078445109636ec3f342219cba11cc2408cc10a4e0234662801d09020882660c08d198a00742408cc1044337b470e81ad044213ca660c7d11b62211c42187a11982216a662ccc5003a120470e81ad090a00840fa84f2998b36c43d087d1108e11cc240885b1086149c660c51905822bbc42988430622329a643c21f02e5320e32382b08d9f1b3c466863b119d1b3e31a863711911b2e14b82aa8c3b0074240862d0bc606b40f1440f85820b0c20743578d961b3c36886fd0c3a0d5a427c3f9109d30162738fb2970f164c7b647d18a820afc160809706d51ea615f82c31da50d8e29a83628c33040c6af413f857a0b043b0813f0666220209fc13f02062294080882b028e11cc00e8481057a0b0470a88a90c32212c04088810f5206b4218827d1722302c67e87d11b02149a30cce15115204fc08188a508e612047348081115622043d485270bb714642188cb283f7025c30c413f827e1fc20eec32f110104fe2428473090204fc2cc861703ba178c7408b390c260704321852683bb11cc242813f0b3222b401082bf058607dc09a81fb01d238541fc88a9080a228209fcd5f114a121401081dd101e07d4279882b0bb607a4161864d1fc6212c74988a1045e09ec45485a1027e34d20eec641090a00842d48df303ee178c740861516723a1406d81dd04512c9612480f096072c945814b7588420a6408641ff83fe2e1c1008b7483ff07fc1058c04990318042fa86308d6f1adc1bb4c7786fa157262dc2431bc130ae0a784330cf130a61c28e7297f310c421f843b12692f162838265035d2de65bc8c2c89f713e427d863085d30ba45cec5b31e5915c629b85709737372424484ff03c508861108f10973317ec30083ea946f16a474b49b589f213fc71049a58bbe0aa431841a5834a14ec710471d8da20d622e9c6410ba5)))) (q (q (ReplayFast.packedGroup 6 0xab47c042df810a101420081dd02220cb421682c30c1a0a9416f805b089e0d4a16fc1dd010a044423984811e3a18341528527080a0cb41f6842d05be1114604834b06920a243f684130fed0d4e6a88352862f113c3b743038a5614b444e87d10fb50776196808507da10b415e82c3111e10042028881112a21842c9844508c60fa4443814f017a03ec7d984e111260d2c43e841306e609e431d867882230af415f82c3022207740548335062e2d52088c2bf05860c0c088832f16da0fbc5af432d859a2184042832d03ba0d54054432d865a0d5632287a110de0c447878862865b112c04281110c0e1e84437886901520b04161838b078234aa18bc3ef169d02a615e82bf05820b0c05441dd868a0cb40ee4303857a0afc1618d1507de340a0eec2bf05820b0c5ae83ef16c502163d4808482370dcc2958546810b046c04288b48237046c450842d080e22ec43681dd0ec60c0c30d83138ce63ec2181c2790605077608d835511420af4161812d0c1632c208dc83f023622ec22581dd0c6e22d20eec11b06aa1d8c22588b51f1a0774441411b86aa1d8c21685b70c9a0d242258445116a22c4209889906261a92016c11b0f5200b418b876306ab10b415e82c10586113c70a8aef114222d444188b1080e22ec326834906aa1a9444c831119ea0eb46734355890a385445a8407117619341a48021003a003c3fa827b105e13cc0fa869d1e490c5e016831706aa1054231c44f0eb91056447840111010d5608d802d062e0a9402d844f06aa100c20288a886ab0b0408d802d062e0a9402d8aef089e10b41a9840110e622fc1c5835506220d2c44e4355857a0b041618d0916c60d141e08d290c0e0fca1a9c2bd057e22b445488a510d219341a984e106110d4e1a4815110d222ac7ff83750dee1b4437783530696225c6de835486a70c441a5889680b710b43b48401080a1d843b7864d0692054432084450b261d943a5828704f6016c3a187530622178c3af86111bba1f44286876d0a921d1a18bc44b1c2a1d84201875916a21dba088c2bf05820b0c69483ef1a4100b60168317080604441a9844b10d10d4e08882cd857a0afc1c08304822300b418b840508061ea408d842d1f0e22a41b28353054a0444089c0fb02260d2c6be889d1f621f6c1b682cc854b105434c832f05490d4e202888e862f00b43d4811b010a3e1c45a84070c6e228444188b503bb053c2168445116203ec1a588991f663ec41b79023097e0e0c30f88b90a8e143428c81cd0f5902163228d7510d900b63d4811b005a077445d808508962282042c10f010a0c0e189861c810b0ea401082bd001e021418180cf173d0c4e14487f483bb00b4087811b00420af400782c303ba0c4c18b834905120a2c1a943f3857a0b041618d2b065e345a1f8c2bd057e0eb41d783ef1a090e4e15e82c316de2d541d78b5a86a71fc4067879b1962181c0e64317890a00846da87e7048607d2189c44b00590776016811b0d32112c08782a50606077420a43038042003c16183a9060500b608787a90236008400782c3005a0acc16f84150d320a941978881060702141d680cf17450b7e08782c105860c0c456864d069209fc16f882a8607043c16082c308022334326834904fe0b7c41a42b3821e10b416082c3114222ec45a886d0c9a0d24159827f105e0b7e7238450856719341a4863f057a0afc3528899010a0acc45880fb18560db41b9830309c222e2159c14f05820b0c723882f01f219e41b78882810b0af416183b1078633a2016c7a9010a00b408ac445116100b6042811b06ca00b4088c2c302220fbc5964111857e2c9a016c393005a016a054cd0907de340202dc2c10586016c1f78c3e80b70afc1608c2e805b045415f80a907de00b41ef8b7a805b0fbc1d482bd057e307c02d82bf005a0cbc16386b30d721b1c382831708c6119c2c28c3a81530ea415f82c318660454088814f07e60af41618c2500b60acc016832f058e1acc3638317062611a416f8353015219521c9c3a9057e0b0c20a805b054a00b419782c70d661ae436386e10e0a0c5c23184670726161467d859311290e4e1d483ef072602945d083df0b0a33ca152c2bd057e0b0c1524365888a22fa152cce907de3392042c7a902360afc16080fb0cd6197446688b5113a19341a4814d0d2a1b4c464863d0d4e0a941b683f1010a0d92369c2bf06d11a9e34c84150fa21f6c71d8335111d1a5614487fa8cbb19ac3d4811b085a053c34a865d117622643e887d50d4a0a2c13f87ad105e164c32085e31106377430888b90a1a152629683750a911a9615f82c11f4219ce1b68e568cbb046c3d4866b0d2a19cc216865d05121fb404782bf05820d941b5836d0c5e3a5c1168c028cbb10b415e82bf058219740428e5706da0d9418288628d330afc1618b4707de2d2a32ec63f029e03ec15283f1857e0b0c35686a5028619741f88cf08d2b0d2432686739f1a0d2c44f466b8f52046c2168413119a22d444785930c3a0c4420a80fb090a11cc240847b029a0a2c13f87b7106a178c6ee88c906e20b3473c87da882b0afc16082c319de0fbc67a441381f60af415f82c3029e104c44a85930c9a21841f48349017a18fc3f582891fea19e2209c14f01f60dbc20a83490826193416688ba882b0dbc188814f01f618fc22a86f70dde10543688354882b) (q (ReplayFast.packedGroup 6 0x5343ee863d047a0a8c35686771bd60b343ec82c30f861ef4144814d0fba18f411e82a30d5a19dc3e486d71dba1f3a1a4c7bd047b0b0c3e18157047a08bc3ef82290f7d0cee1ba843f1cad0cb614c8324862f0b0c3e1815b02b209e46f383170f810c960408fae862f09ec3de431382b20e4216fc15718c90b0e32382b10f7a0b0c3e082430f7e07a416f4303a01a2ed216fc15b17b10b3621f87c88587056c0ac828f1bcd077608581dc85830dcc3e58d2f0f8d0afe3bd87730f1e1de439f827f1c75027600780c91cbe3a5403c809c857b003c05180a101163912159c6e916890ab6139826f0a0e2cd2153c54f0aae15ba152c9b313550a861498134853f40945ca429d8d1e03b212ac255064a32941918c9884ab328c655832b192d08fe54e877c84770ccc119ca9d131508c600785e70bd63f4a112c3c1075e344a0f3c3bd07760eac68b41dd82b605642f68276832318f435841618c92196209fc1bd0bbd04f629687111f6d00f625580a50079049e36389e4822b18b4309411386760ed45b441118bc60a446ee410f8c56184a07ec0fb08720a2c09e405b981633e4676832b19f900b61b7835680431b842b540178c9e0e142af400f8f5200b409f80fd002e00b474988a900b61da4010800f081e22fc21b810e805b03f40168115080604443fd8edd0fe104460168115080603f400b8113022200b408a859d01fa016c00b82bd05860f8c76e85810ed23e3420788bf1f6612fc27288c90d9e0c0c0938349029a0a2411e872b1f49049e1258d8b0556205c13c828f0d0220d2088c02d022a167407e8017057a0b0c08883e31dba16047c6878d047e049c46486cf1f620c0c26085bf06da1a7a093c29f1f190446016840301fa044416688a8822b03f401688cd1dba049c45640fd805a016c00b82bd0586114c2008405022a22b47c6876f07ca02f40bd840f118a03f413c85d881fb03ec15e82bf170a03f431f8ff5185503f633a86970692191c6ac834901fa1f8424280210f2a37d40b0881d01b6090c1128eef055505861188f5a822b00b4200805b022a04fc3b04115822a10cc0168017057e0b0c61a83ef18a104fe00b8b86822b04540168401002e0af416183e3081e229208ac02d0802005c2078593114900b600b82bd058600b445083e30b26016c3b1802d11423b7445a814f0586005c15e83e50fea02f445d8f8d0c6e103c45880fb0866045433c8289051a0d2460487ac822b0af415f8ff4805b005c01683a900b61d8c010800f087a043e0678017057a0b0c054cbad174e0ec4689405b80b602a400b8e93021e21b460288b50c3222c4450842f1e4e20443c387f50462045412683491f620db46014115802e0af41618ce3075a3382087c0171d2602a430c810f090a00840c8813f022a05846f94191880222fc1c580170586314415e82c31ba9045600b80a9021e1214010813f101e0a4c41581f70fe207a43f3405b8152005c02d81150321049e08a8017024d064608981278806376446641139bb222a2054c017057a0b0c344405b802e044c016cdd9116900761d58ba4802f02a400b8873005a02a43d480171f1a00742008869175e0d24093805b06da06447c441278fd2077411d846b0efd016e21683491dea113c7c0402d8f5202a400b8f8d005a016c43a861b024e0afc160836d06e63e844314127885a0a7472b8c031f020b7c0ee405b815221cc00bc0a90f5200740168071085a0a7c00b88c900b61b3c466840311523ecc8078f51089e1fec40b87691e6a08cc604844506923ddc45f405b980a1e341818fb11f663c9c1b684bf102e2ebc2d083490c7a08d42a587330e261c6c2eb86970d5e1b6c15382a103ce09540a68279106a1da40938272802f0a7c05487a9003a10b42008405002e22ac4678c050ffe1e447d88f2706da206c4498baf04620d2477a8d9104f2113c02d40178f520074202802d054a22541a5887d06e6005a152c7a9003a10140168375054a0ab400bc63b085a3ec47d98099097e2ebc00b83490a96054447f8718855b1ea400e8405062e0452152c7a9003a1014016842d1f623ecc04c84bf1ca2005e1a5801708f614a4295852d06c61f346028f2702e6079214fc2bd057e0e0c18240a98f52007405482cd0896044643c840310d102a62258b5110d22d4470a81110c963c3c43180a90f4221ba054c7a9003a008400780cf05820b0c1c5831101520f0c5d44111859a218200ec02d003a003c0888349053e0a9414a8082854b04442b4429f853e00b40978111069222d4227864d02250a7e016812f053e04460168071085a1fd415288b50c7e0ab408988bb047a113c3b1811114950ab615288b50fea10b42428021056607d4156827b051220bc2798762856719042db802d049216a451b82df0b9e1d8c30582b285bf04ac59242ad862621b2152c7f5054a2d4443642a5805a01c421688bb0c7208f470a87a10ec63ddc45841dd8fd208bc40541158802101445641139142101c45d411181f60452042c24f01e900b60168085065a077408882ad022622a4303860d07e20e4c15283f304021fea089c08503ba0444306832d055a0b0c15e835307d202143fd80cb0ed20b7c0ee802d085a0a941b2820102262cc21a9c08503ba181c08842df855a0cb443942ad810a0774088832d07da100416f8f8d10d2113c3068601054a) (ReplayFast.packedGroup 6 0x56c0ac8de703a204e41b68a25042504e605f815b02b2379c0e888371b5e207c4128087022611d400d8483001a04e44198a25089a0dec1c0831f104e0b5c5778c0b027a20c209cc0bf02b605646f381d1106e36bc40f852d104a044c043848302a2395c6f7842d0a1a146409c80810f3907460ad81591bce209404381130036120c7b28c9d1bb620cc18f8215103e2bbc41884311cad021e0ad81591bce021c1b68a2503a2074c13e8213193a08520e9cdaf010e0db451281d310aa210464e836f10890856419882706de20920e8c2590f46021c1b68a2504b21ecc1ba836f0f7232743d2408784b2056c0ac8de7010e1e740898db10585021e0438545036f096423a848302b2149c7e240878226056c0ac8de70036120c0db8a2503a2085464e8ddb010e0c7c57782af103e05444194215817e056441b818d179d021e0e88113036e289410a807102b605646f380bf0036120c64e8ddb063e2bbc1578833104e209441880870432088416f41b7822609640ad81591bce02fc00d84831b6206dc7b28c9d07060c7c5778303057d085612c815b02b2379c10a81d1062636bc0db43138226056c0ac8de70036120c7b28c9d1bb60e0c18f8aef06070abc41142df889e20a2157c0bf04fa210442a884506ae21420e8c2590226056c0ac8de7017e006c241879d0f723d9464e87b30f4a0c7c3d18aef06ae074210ac2590226056c0ac8de7055e376c10a879d05870b0c3cf4215842a2caa15fc79d0f661e943d183570f5d0abe05f81590f7220dc0c68215166d04e609c81371a8e1c2c6ad861684b30c94089423d9136222c1b9887a842720dc41283751065074e42c884106ea21520e8c3130f5d044e5ee815b02b2379c089875103a219141a5874904f60abc3aa41138226074432281590626084c0e3845f03a611d40ab847d070213a41278182842708f41098113062630240e8864502b605646f380bf039e3ebc0e380710a1a3d543bc877b0f1e0afc07c863d06da29a4216845c847b084c0898c0902b605646f38157030a1de413f877a8427044c0bb81d10626055c0ac81c7153a074e23a847d06c61ce2089c1d303a2056c0ac8de7017e121c00f84750036120c0068af304b21e743cf87a3047a027c3d2831f04263d8c74e83850f4e0b6c216844306521ebc1d28607062239fc673811319e9084e3d1815b02b2379c3ce80bf08ea120c29387b904260dc43d784391cfd09660e9815b02b2379c1c9881f047a2f7212bc4431bb1084e3228e6c83a736cc0e8c40f181207440ad81591bce074c3aa83b5103d074e0e8815b02b2379c0e9875104f61d220e9c15b02b2379c0e8827f05121f8a0e8c40f02b2096418181d10e9a30241c8880710320cec40641d1881e0c0c0ad81591bce07443a881d31812207a0e9c15b02b2379c1898837067620920e8c2df07e2103c181834906ca02fc0e881d302b2095c0f4821307220c521a4c151029e30243aa43158c761ff2181c259081e0fc40ad81591bce02fc0ab88330ece205407c836518120c4c42a88c7029a18f42968c6503a2084a12cc40f07e2056c0ac8de7017e0d54181885510661d9c18988c70a5a18f470886af1bfe222c0ad815702aa22cc0ac8de710663ef421684410872229c45e85e1062a232c2ce862304b20d92181c303081e0fc41a4825706c90d260ad81591bce0d22181c3f1017e055c18181d118c90d261d8875086070c0c122834886070d5420783f306aa056c0ab840f0626104c28683ab02a2396c356814301a208ac2d48302875702fc1d5875488272ef420743f38ef60c4c1f9440f82b605646f3834b17b90fce39f878f06761e021d5c8591082053c1d543f182b22f0a1dac2830fc90ec60a7815b02b2379c05f81c70a1a148c4128837075710fc2a44393850a2f721c5c27b045e29f21b2c15b18fd0d8e5a884ec86ab056c0ab8c5a817f3c8c05f434b86960d543ce828d0ea10d5614082830e810d2e3cc87e3050a1d221a4c15b02ae378218bc0dd00a90b360ab8a9c842b05640d98bce8427096410982150cfd0b0e13d879885833d5c14d42a39182231a11ec23d0e8209fc3ce423d84fa0a2c3a841b78f72216413e8836823b3e4480940bf817e1e5c08e87c90fba146424184750a4e2fb208ec2c1047a047405f879702b20a8c3ec83851d3a18340db42a3847a1f2418b82c30f86006c2418e57087e10c41518744858308f408e8317017e0b0c3e18af3025e3a743ec82c106923bd2160c11d017e2bcc0978e9d0fb21f2400d848308620a8e3eb8c9d063e2bba11ec7c9023a02fc1b6823d15e604bc73382c0847b1f2411e82a305831f641b78c9d0f950a8e08e860d0c86392a11ec0bf0f2e05646a6411d862e2f7205fc11d06261f24007811d047a1f641c28e9d0c9e0a8c3a2848702b6007c23a848308fa0034291844b0c16110c6b687cf019e0b6c3de87d71a720e943e580bf16f20c445d583b5175108f608e82c105461d1416187c30c7e0d4c29187c11f221ef407c8071047a292a160c2a30e8a0474216843f1d3a1f62151c2990626047608e832d0e8904761a987c101f20b0c3e1814d0fba18f43de8289047a0a8c35686ff0cee0d2c05f87cf1dba1f64166811d1fc201c416042cd8f7a0d2c05f87cf1dba0b343ec434b86a60d2c3e0435382b605641488de686970b0c3e187bd0512))) (q (ReplayFast.packedGroup 6 0x16d427d46eb8976321a36ccdf906111ade18a814a892b125419c86b70db11a963528cac8dc7016c046800f0a6e387452d8e71067d1b6e046807d062a3a22360c6c106ed1b5e6ae80a08dab00bc1c884691a7d1a961c18a60854f148432182a70bde1a92369c4e90da3104c19446cf8bf615ba35acdab0e7113262dc83c109922d4a30fc4c30d6a187a15ac03705691b1e77f8ec08d7305d47e486b582023a2a359c55501450ec67448e8a824f3d2c1d8404f8052013c3308323024d1ac632e8fc88d4f192478285608d4b374c18146a3800e00bc07881748d3f02bc011452b94ce23f453f852b0cdd08de77989c1138a08dc0bd46998bee390234ace830cf11a4e21d84228d1f189c317855e8d1739bc0fa41198026005400884cb0231108621086308d1309b40d64567887610a221ec2310c61029661f8c47177230bc1f780a50ace3ae421e467f8ca2390233cca0513fa101450046778cea157470c80a28ceb2984051467396c23efc6538323193519c61be8d6c8cd7111c189465d81b6052a32cc08d0295080e1018b768bd310cc7474319863217a47f4836a8afb097c39740bb817615f41c4411f9daa047c0a5465787fa0154735463587be3aa211cc6350472130436d87250b7d087629b86511cd23b7c0468ded0cae052c781821d1ffa17dc6e946579c3a3b7c73485370ca2098c03589a511ea06b470085c31f75141618f831d0a0a109a32ac10b04ea09cc6b28f2b1c8d193e4be896902f608dc4b6458d8b1a26ba326c14d04fe28f46f546478aea3baa311c98d1316259c4ca8983005a264a30fc47b05e900f62b3803c8007123c001461d88f211c4276461b81f630aa30cc407080629da2eeca6f080a29aa2ecc305096213aa2e6c47109d5168e5298a570b3b10140bd459b88f216622c6c6e31371162e25882f88ad70fbc21e8eb70ad5161625984ec887b0fbc6bd442f885e10f457d442f925210bc492457988fe11c4293456989c606222a5c6431b7115261b88b488a8f19442ba453d973a142e2808e1a89931ae435a87050cae1c5a1a3c3471935131e0ab8bb08957055c716818489131c2c08e4485862a03b2240ca5314ae1004528447b808a3622239c4dd09a20c0a235c63b1c2d06ae2c7839907c501be037850903550a8608082a0883714ac28c8dee840730741018bf288130dd46c843f5828a04c41acc07900fa0c5216ec3d91d590b2625084fd193a149a107c47d08ea13ba106c47d096612c402480228233135c118843b0219012e08f8061028e00bc0388a5b193a0db41c285550ab215442348dc1030235ac02581471c923b541228181045a133c26d80ad028a02f408c8855148e2afc5148a8700460c9410780490c6216041ef82dd1cf60d6413c82910daa083454d41199c92051c0c084e509c602b40a280f7017a046431b8aa70592242a08cc915145621745618abb029e008c21f804902320b7438e8670841f04440f5810c809737040c0802f00c202b452d8d5d0aa215642aa8385193a139427184cf09b6051425f820f005e051c08f8177028a3b540258aed06061a8474183f90c560f4c1ec860e841f0bc41618f9d0045012e017811f028e3b541168469015a01840a280bd0906008c01a804905e2012c107846b033e18c408683f508e5083e24183250a15012e1f683a90636367c6b2863108360e542cd83e30b02071c13c804b0c7e34d435486930e4e083c2df817a80972f7c014804b08121992239c445084511ae21d826d021911a60308f7488cf2dac723435b829e0d6a231c62f0c52173204ec0c50139118600086690e1a132423084c688bb12d459e400f801e2e6a226c00f0b15112e0078ee28893003c2c6443b801e3f92219c00f0dd5107e0078ff88833003c6864415801e38ba0a0c00f0281104e0078f0a881f003c35143f3801e1a2a1f8c00f1fa50ede007880081d7003c07543b5801e14f21d8c00f1b490eae0078e94873f003c72f4393801e39321c8c00f1b190dbe0078dc886cb003c7224363801e37f21abc00f1bc50d5600787288697003c6e54349801e1bd2194c00f1b590c9600785dc81bf003c06f4315801e354a189c00f0e450c460078d568047003c0114303801e1222173c57908320e9a16fd02117b10b0e43b8871080a21aa15ac49505690afe3168560842711c41094225877a08920f5c5e116ad076e1c18fda81a7034c0f541d383b6074a029c10700a50abe2d1839e827f018c09f4259801e073c05f8df684431f4c5194219829e19e2109c4791ed1074e2818f5e83a3056c7ae41b78882107a0c6c4b71c0505e604a82e682a32a046d14139890e007c1d18cb110cd044e7a28e38810f2ec40bc8bda80b702fc0ac8087027231bc02d8c9d00b605641c881130906006c18f8aef010e1e8c3d287af0622323a02dc1b702260c943dc80871b5e1e7c02d87b31cb61ab437f815108ea120c29387a31ffe10ec21887a70f5e388c0e8405b836e044c192818d010e11d400d8483001a28941bd83810a4e1e8c18f82d700b5063608983251b5e04e404380bf090e007c23a848302b20034226844f0892149c16d83a503a6084c0c681b918f631e41db812b1711084e089844d085a0c946d780870f3e1ee43d187b306ea395a0e9c0bf114621244538b910f4d07460898487003e354422481030746185c1ec81348273) (q (ReplayFast.packedGroup 6 0xb247e28d5d01321d0437280e9016618c42fc8a850be60faa0b4c099036205a432e82c988d2370a0b4c25112fe2f6a078c00b07063eec2a88559013206c459a8bc71bda1b5416481690cba03c437582e784da18c2164c4b31f2e31141d84247804e2dca0edc07900fa04943a08751047e0c52085c2e707d102ce25785b4809f07ac3a640418706002c6a680410a063eec31240419a9a06c45e44017867e3a1403186db0925002e0bb855f0016138c0c48185009e091c020801714b63d1460d8fdd19d63e1200bc5450706298400b40419d66076c7ee400b8abe01040d8800b030a013c085838305921a94532830b01663aca164c00b1e36042e005804f030a157c2a2817714c2042c00b84bd1fa105d62b88e848217157c005804f14c206142a2817706fa3f0400b40b381660b241b340b3897a016c6fc8f1f06c5013e0c2855f0082016c2a2817703623d0c2ae8c771f8a02647e080631a66156c00b8d6f006211bc0418b35178e058c7448d430166008a00bcbeb17c212445ef400b82ea157c0bb84e5099e06046f6800b0aaa29847428be5193a3f447608bb117862f845f18bdf006e0d44027400b82ea06046f6855f008206c47e28f3b0dbe06c40ba81811bda01047e2806f06ce157c59a850708fe3cec00b8ea700c6133c27285590c3e361c122855900b606c42da8311001601f430a861103ea0ab40a2810b08a20f441fc41758082016c0c48183099e05d42aa85530a9a0aec2b641758306157c02081b11f8a018c69981750dbd15b652d8cad0ee505d60d8818300823f142af80990daa03c42af8189030613940208fc503622f742ac80631a66133c26d8e6900b6106430a86310c2215b42cc85b5089e3a2c0ba8a948abf06c47768ee7008206cc15384ff0136196478c41b397ba2c840d98bc28577147429083250e5d0a9e15d8bdc80830104271824f0311068e299844d1dd101060d180411c3a06c41538189030a09142c482bf0abd162670e85830aae17dc20745838d1a157e321840f9ef23bec3a342a79c92068c02081b109ca133c153854d0b121ac452d8f45048a38e42d842a789ca068c32181d50c86133c2728e490346010470e81b1070a02642a886a3048a0a9c0258dc2854f06c41318079025201f437282c30909098e14d87431cde3d5a113cad7145a2b645538b91153d07567a28a5b19d619dc0ea8be50ce2157c17a853117c22dac3398ad106a22f8a0d1c0411c3a068c04d80a3011615542ab8185031209142fb8f7883473534020c1770362056402084ff03463a1419f808d1bda05940b1825f0d4a089c0c08e490142103c1c181db054e2c8c39a87110efe2942113c04103463a1404680a10aaa06220d1c0410362026c776808d0ded01060208ded0a6e068c0c08624834701046f681a302c602341c880f4834735f4020ce49036205640208f3b166a3a9c23b846f08fe098c0d182450dbe0264372871283473a9c12f8b3508ee068c74d8187044e1ae2020c1b100de06a40ac809b1dda3c640e9847708de11fc3128f4306ce026c02080890116028c1c2836d1dda3ee42ac822d048a18c438980ed1b060e4c32b89e917de10b45818a4d0446160c5858c031575088e57e8c031565068e26784db0306190c0ac8f3b1d4e098c2af81a30e82088c3a741e58292359c0f247a189ae132c2e1832883c306b40f084b3012107ce12f81f308fe2f1a3cfc06b03591e766d58fb88bd71b947e742eb9e8a03b2070c2eb01c22b9a239c5eb0bce11ca3cdcde51a451e6626584d715e60ca23cbc02f01e91a6624c869909dd1e561d580a08f232de43bf878d892e2e3c62f478780ca0daa3bfcb2f1dee2de23b9c4b31f9116c676685b08d633d146b080a11d92390a351c1830d463be4358476f8ade15d41f44713860616d438444fb89f6149a2e7c74108d300bc23444338c5e18a42e741a38c62361c3894175886616cc0ba81a31c391db66b98f7a8def39f437b808902951da620985ca8353141c0d4476581661a2a3b1cd6101051d8609480f48ebf14c42248eb088f72ecc5bc426588f60be20d4c26503511d762ba83a28eb3061406083088c470c343114757853616c428e85ad0b0d1896321855a857f189415f475588da3f223a9ced5054a092c07a42f788f60bda2c6c56f0b3211b42da42a5854a16323a8cd3f02d91d3e09f82630e8d1d363a0874b9ac204323a4c08f01351d1e6e98fc88e8b1414385474385363b340fa8f568d6f0c543a045f98bf21ada3a0c09902951cf61c084588e6714dc0e780bf0a3a190c29085f70e5f16b4318472b872603b2394c1cf017e049403e85bc8e4b262418447238c823f7a38ec1cf017e18c40f285ad097605ca10ec38304391c6e29b81cf017e192420986308e33374c0b94717873e03b2389c5e7060516be73b85af06051c4629b81cf017e190c700860906c618342ba83e688c71134231470d816a0e8a35bc6050c610bd622e82f48b630a6c301868b1ead16b62d885ad060506860e780bf0342098c35b45c5839e02fc29f853b08923ba22e0c5c10b8a18c237fcd7f1da5103e0e780bf01d2103c0a5826305351bde131806b11e91bd62fb86030c611bc660381e48b7b0c5432c43118ab2026431880830b6a0c4474445bb8de216f42dd8cfe892300a424886668de3337c2dc8cdc834f018c15681a68ddf) (ReplayFast.packedGroup 6 0x8d66ce8d54844f341c33c417593ae27d411a89de82ab274c2ce89ce804f101c012c4051421005e285815480170094005802700b639a41d9851d0a420c8c53083c7002e15542a683b107fe3a1425984b117ca0da41b14017878e0c8c01285210a3a190c1d980271cd2016c00581b102ea0df41c2854f01323b041138e1d178e005c2f180070e39089e2a78a610c86016c742826b153a2f7c5f1827d0976374c2c38c810bc2089c1958be884fb190c15d816e84d726144ca898b04fa18fc135898282eb0f1c1d980250646298432180271cd2002c52d8f451c1615840ba8ceb0a6a3f646c98be506c73b041e84323804a147432183b3004e016c00581b10706296c7a28ceb072e153426683f307620d8c7048e850ade39dc5f280a1014a3bfc1ce873505f20c8c6338fd4872f0e0c7a283b3004a296c67585210c86009c02d8561083e14d41868a6506160e5c7d143ff8da237a21e8c323154e0a1c52643b18aa612642aa8ded09661b8a191c32317be2f845f183b117610c8e638832318e50f1e0138bdc876700940d88027036613fc5e44285850a23c21bbc27d05162412135ce631006235407e899283f309ac05b81f886cf09f414588ee8663037c011814b016e08aa158c0230422014a11dc2cd0f0508ce6358cab18ea329464c83b11941009e11d82b1004e08cc01285210bee147438d8649001606c41c1854f0e46103c54e83310c610ac601282330c12009c15843318efa104a11dc025046619240138da904761582158c465176d08ee01285f7046636a439185210a3a1c6c324802700160e0c31885a5082605bc11f4233804e009400581b10c8618342fb8e9d04660ac4121828f052e327411d8e0b1cc2028c52d8f45203a35847c184290ec62a740188622847708cc14b86430562090c012860d1d3a17dc290851d004e002c0d883830a9e0874318823b081e2bcc54e85af1f9d08ee776823b1b0603b2119c025004e06c4198836701b608cc0518255861a02965328031014908ce1b380db004e190c1988e0b004a183400586750146296c64e856119d63b047ec825504650d9e198800b04a23dca1a8c33d160a2bf421b892a867b2fe42174331804a183474e85f70a42147432183830a9e0cc431885b3058616b2198c0250706183474e802700160944198833599ee2f6a198cd071f9d08ee04d8ee7073a30e411d432792e225ac4b9897712ca00b44ba431193160c44516431d95aa0c7456e432187fe3e7c181431d880a2b62013c027004a15547a2854d0bee36ac0794293882610f2089ca2d1316054c5454027804e00942a685530aaa002c0d886090a3a18342fb8a5b02260a3c14b867f0d323bfc7668af316d630541b184290a8e02841d58031005e40ac12a83c714ba0b7c1d94113804a009c2aa81130362009c14980250a9a155452d849915e63b343ab4293804a002c0d8833f1d0a0a4c3998ded1d163e5a0b4c97d02d1009e3598025804a009c2ae42e380b6113430842b9805e3b52022c04501ba0be215bc0ab016a0fa20eac327056d04963cb83b6804f009c2708649024a00940ea4027804e2fb215bc35106ee1b244f240a59a321d8a013c0a5004d0ad632c8e08814b0c8401284cd001600f66568e08804f0c8426c81b10016049401282b5006240141b482e305720b6c0138e1300ca2dac18e84830cd60282013c03105b60ea40138327067a310469e8e0f079e02945be402780620b6c289851b18622eec5e78c3d056e01741988c4b1a7a383c1e78c4f16fe3124013803c85730cd401281250642136415a800b200a0b8c0d88bc31e8a13d415c83671c190b8e6f681b10a8a01bc5f18be517622f8419382e286cf346470941a997be2f840d48be285c70b8c1a886c08643049470c832085732ec45f082b917c50c860058025064238741b382b517d90ec619184f7057301741a882b905c50ad619a8bdf06720ad45d843678966382219ac02517c90c8600581251f7606c459a802519590c460af8a8a84c716cc29e8d8701cd08c65dd8bfb1862313c62483af0ad506a61a88494824b028c012c0251e4e009432485b7001615140928e010ab626645f58a9d08c1049611881a9001606c46ae837d070600947e28e1d0aa219241b682630b8e170c3cc8129024a04bc591874117d20fac5288765145e2a3456f8ad3131e2de40af832b03ad098e11881a9036200947e285510c923b7c07a8dc10252098a118c551035206c4012815903b636ac2838231178d076e04c80f51e820e420dcc1b9165106a66a681a902b200940d1c6490ab614c40d141a9804a002c0d884cb054e06a40ed41ef9322263c20089948353177c04881a883b715443ce802483730cd46a041b582de19b40b641698c9e05ec120832081e326144c5899511aa10fc6014041836a06e2012c38507060df40058545008203c434681691c3a07bc32882b104863f145f580990362103c54e81db0bd63a2c77c82f5004a00c45f0848d0ccd07be0b48e1d1f8a03c40208099001606c4188865d01b63be40928007053618947ec81ef1e110c467e281b104a2160c5ed817f0c9d05a60788e9b008206c40318311036205a2188ce9b0c86161c7008f7e82d31c245e340f180820e0c005855902d20ac412180f0859301e403e81250d6d03c602080f1001615641c183850aa205a41588cb70362))))) (q (q (q (ReplayFast.packedGroup 6 0x1c79080990c86148c2ad8e0100fe01ec0408291030a055c7c28043090a004c08f874d1e7a07ac2cb83568293148c74f84e3041e12ac774400b800e148c7c881411e8608b4107809b0292022404580ed0726028c1b680071afa148c3218671181207340e4827905222f1400581af05ea156c318846f0352195c4f4842d1dea2abc2038aa8841f138c0d141a988fe141c059863082173d0c0038c9d00fe01ec229802d0132042c702804b0dc9042e2298ff70586042c18a8363090900b664e80a11e8a00b404580ed150a0b0c1c9402d9e8a1a3c01683fc831b3b9c0c681848283001c604820f0352094402d81410b8e3772107c00702e201ec04086430a4619c4604822d052206f41288e1d041e13842e384d71c32027404c85510f421a8418b801f0b8e170c6d585f90bc2191c08683e30ac604e204ec00700fe01ec32185230ce202847a2854b011603b47c1809d06ca07446d3420f800e02042918c090c863c842ad836d13322a7410787810e7e1dec6c88774841f001c29181a28353001c2918c090c86156c34682510a6214cc1714171800e148c7c880a3181209440b885510f4105c600385231f2230240d1825080d701ac0d7416187ca02d4348410b88a62a1204ec00d08ea0b5c02d80070146070c339885e8123042c1f54027800e020433d8eed0112022c38b400b800e3bb434d81c8800f002c0b0800709ca009c048809d070a089a04ec027000e3d3405080a30112022c7218393013a3b3a003c00b000e254c00380910016258c013837f1a0e05d44af4161804e0624003800b02e2002c00381a912a50246003800b0122138c27089528123009c2b48007001605c401386a6805b38fc26140278016009c0ab809106fa0e0c1c28fc102c206041278643005a14dc70085210a3a0caa016c00b045a02441b6837d07060e140b0824f049600b20d6c5af0c610586005800702e2024601381ad0122060412280a1057e02343218f788123009c0b084b31ace02420b0c027035a190c2b88160835b296c69f41619c1238c415f8dd2804f001c0058ded004e39241218949129a05840b8c38312a505860058e49000e39a4147894f04f205844b1894b193a255c29789530b3e002c003877106fe02844af8637080e1a044ac895d2056111418940279bda08b4003800b004e0db41be8383070a05c44a9802d848a28144de89eb138e28044fc89d913ee18e42978d91080e23744fd844f01960a844f0827b005a096c4ff85d71a9e19e20b8c24f12a5009e5b8802700162804013800b13d6009c0b8822d1e8a32740058a05138e27dc78a84071b2227ec68c88dc804f06a427281a9099a3c4c1bf81710c8637b4003800b004e257a0d4cf451e3a09542ae4171800e002c127877112a613840b84175880a256a0b8c6490ac214cc2ae8f1d0ebe3d22052c4131c6500f61698d3f0cb205c2003c0071dbe06b40058bdb1a9205d2003c0a5035a05dc0d484b31ace001c10f803d1bca3eec6f4849b012215642a88631041e38740468f031792018c344420f9c62022c13e809a8123296c15a403d870600f2003c157014a06b40bb8f971b9e001c0088013011638743ca809b0706020c0488de4835302940d6800b0352036c10e8235070a15642a8820f0e82318c33c420f801606b410e81a9046a0e140528177041e036c1724235843a06a405280a10116036c0518d6102ee06b4107800b16e2098a10ec1a901b60874317822b02b608d210ec383043a1b7a11acf1d1ac20e0c52d8e3f06fe06b400580ed005e0e4c7978024843b029478e81a90aa6133410e805b0575087606d826a835302940d681770016087410781a9070a08d473482e701320b241498e8b028a018413142e7801608740d681a9070a02940bb820f1dda0b9604d80890116098e076839304c50a4e3728678846b002c6f681a9070a327410e836883533274052821d0142022c2618177035a3eec05182930a8a19dc5b581a917c908761c18f1d1e8a358410e82351cd106a60d48bec8527087473480a50aaa028c7a2826b9ac208d676480ec843b06b40bb8250814b0cd454e821d01b6087c0528e1d0a6e023432c809b01420b942ab82e7067d029654e821d043e036c0d68177001614040528235070a1a5211aca9d02ee0afc70486431ba502961c18f1d0e620294183421d845a06b40bb8235011a028410e8250846b2a740bb8c9d001626643a8816d1852296c773800707063be473482348453036c07641ad82ee08a40d684cb05a603cc0bb8229035a132c169824901da3e5c0458d3f08d2026a0d6c335045205dc12481ad0a6e26620d6c2490c92156c0d681770452387404689b501362f1c13585a50b0d09ae0b9826b1d1506b60bb8229049206b41c1839684532a741d8800b09c237b41148baf05250ec654e84e1045237b41cbcbaf16e232740058369845a08d21b1cf9d072508d611a89ea865719e434a862b0b5d0c8e20987690bde18c2149c9d9137a054c4f5427d800e34fc7948ef90c2d078603c807d004506b63248157203a387429b8d79136a382c544829303c10246236846f0122311474481ac84d738740468ded0122311474488f484c727ec5008407140908d650089bd13b227e46c7815f0469009e4b1840512b6098c1284025804a009c5108403142d009e01384011435009650a80251425) (q (ReplayFast.packedGroup 6 0xd8c2fd85ef07070e0c7e7435786ae05ec469896d051616ea1c1c0070af20df4250852708ee1bba1beca8f072d00ce0198ed482d305a47b880f506fa04a404d437d86fa03d46e08d4906ce0d8c02d83990ba2371c341827307060e2e4a8894d12960e2c4a7439981ea05a40658f711b821b941b182a486fb1b2c0b4c3671ee203d40b485d1013603cc06b837d0b262c7a1bec169175e001c7938dc106fa0d9c6e380f50ba21a0c13b836300b60e0c4af896111a225444a7827f067625521c1cfc507060a9a1cbc34706110e1602283088707018c092417381ba386c7cf817286cf3dc404d8383000e05a47b880f51b8200bc77f80f306ce03741bf82f70f0e020a1c1cf71013605a41be80f51ee20d8c7938f4101e6028438a80dd01ae0dfc6ae858b17be319c69d83a90b261cd4028437f8252016c1ac4169990603cc06d816886fb05647b880f5013603cc017837180c60c5217bc4b105ed0da631d861a86cf10cc24d8f5886c70cd404384b305a603ca0b4c16917b50d5e6a28bdc86ab17740bd434b92f60c0a1a3c63108ba16d21a2c011021a34fa026c02900990d0e2f18ee486830ed41bc8db6867f34fc718432b9ae226241fb83f909763112054c4b109d900765d680a9077e0072194ca55149a28fc5118a59027a293a191c3af078a2e020dbc1b7126d09ae13584b50425098e616820117e9080e28f826283ff07fc10143218bf617bc397431b89fa2f3218ccf4b1cdd0c5e14f87ee8627192c80c430785421122172c953140a1304501425b8dc20b920e9cd4d054e074c12d42f187d20fac81384170e1d0ba60ad82cd053e1dd2173c17b12de130452c42e597c22f9c4d68bd885c70b8c59d834719310b8e171834106862d02171ccb3068a2cfa16fcd6516050b0e7a5856e846b06c411a42679f06099a15fc3290dea016a15dcc090a4d0ad673e81b28543141c28185c0853f0b7c5b942939c4a0c8213ec6410c2509ae157844a84cf0c6c31842638a4a084a12fc47708de13b212dc631071e2f1212ac38706d608e60618ff11d7d08d60378d4c845f305c56c422788f2173210fc3990d2508760488daa841f083c62642138c820c8a107c3c1077a32620fcd025053e0f1465a41f789da11dc4cd40438086266a0f9c98b15ba130456d41ab86de0e3a0d4c49f0bf613ea0d1c46d0db9066e2d08238831b0dc420d413d86e204f205bc267016d003e791800e82ff236c143836682e306f40f9415f80f21ca2093c54d024d054e02d83f4829311140d5411988fe084a088cf230695039e29c831881bf15ec0fc40538bca014a05bc0b916e9013e1748e1a808713e4606402d8cfa2aea005c3e907d6111c1d340078016010c6f9800b000e037c040807f01b6190c291802d0aba1a342ad80ed01321d0408f835d015a04643a6811105220522016c0070a46002c06d8043005a013c05b8383099a039a027c0070a46190c00580db01be01fc040846d093604440a98099009e1d020a9c0070a46002c06d80e793aa039a0a4c6350c2904660f5844507b2108a027c0ed015a013c08f40e7808600b4005868f1ec1037e003852301bd038e02d839f0261037e773800b1dda037c021802d1d361a34115803d08da11e41aa40df808600b4005800701463b9c77683830aaa3eec05b849b0392026c32c8089022206ba05bc79b09dd010e0af80e30292010c324800b0b52001c040809900f6056c03f80df029602dc1b28119031a02dc07341198c92154408c863081cf16a437385ca81c7052402180e302b6068a071c15f0016010c2d486490292056c00385510c6239bc1f885070391010e0af800b01b605240038171029205fc74d815f07060df400580db02b600b400380430e8202dc1b281f708f2370410d8ded01c6039c1784043829205fc74d800b01b600b4003804308ee11fc773803d02a63dba0bfc15f07060524016800b000e15442ac8fbb01b605fc0b8c1710e8206361308269038d05fe06d80431dc21d02021c1c9013635f4021415f8016036c0ad815f000d05c60e4825f0399057e15e8153815e03b20a4c523000d044e76280890cf5042e21583cf0acd00b67a8800b80163ee4003800b005a3d3403f807b076d00b60058edf029205a40a481530996135c085814902a6373c270800700163b7c016807b02be044c04e415f800e00b403f807b00160eda0a9c0070a46190c0058edf1c02156c29885331332118c0bf809c82173c8c29b810b0da105260058bda82830a440d74113824a02fc40481531079042e003819b1c39042602d83aa813b1dd43bb822f0ef5012e00c81091259010e04481ae805b3bb400580f2804f044c553400b804e2dc404e800700f6148c0218f43005a026400588710095009e32180070a4602747a18c0916e2002c1168f91041e009c04d8d7d1dda022404580ed072602f408584db083207340e48291035e11fc2cc860f085a247c57a8aad154218e4326410b9afa06342ad409d8216001c6048b710016094427084cb0b86171c26b8171013a154438486d1017e20543c5815f098d042e00385231812002c12881a316e2055c54e878a8017050400580430302001c29181490215012e003807f00f60c54242804b029500b600381490a463d0c0164043800e01fc03d85230c863c8434680990086016c6ee8615062a12141ef811e8087) (ReplayFast.packedGroup 6 0xbe400982bc80a700b400684d50036070c02d844b09320c940c081c1168a147c1bc809905fe150c02980d91f39014e0e1805b06ca1b3c05a8f0d021e15fa016c01b0d8e180400684d50036070c02d844b09320c940c081c1168a01fc03d851f005a0c142f483790a86014c0a480990c02181c15b876f021a158a029c45100a60ac47ce814502d100b6300800d09aa006c0e1805b089606040e08b450a3e0bfc01684511e0e1dbc06382bc805b014c15e401b801a135427381810932143411680a31dda3b9c1b6837905fe04c413c81bf0c1218342fb8603168a00b400d8211066602fc420875b1c762242016c51f0a86143422582930aea109c1f181e7036e07d477a8377005904c602d8d7d024f3b140048019007d04060c085e305323a040ce81c1020213cc0c5851f09aa112c2bb8131019204dc0bc81271901019e54181c51d8a09ac0334151860a03840a8431195822c220bcc0ab062a05e213fc1b717d109ae3748ebe83f706dc655406780ce0daa0b1c725153904f67e4818481ff140454e402382c6008a006cc090019027e02d80ff02650036006809f0c0e376204fc09f06c6003204fc05b013e01fc03d8315001a3b7432280ed023e026422f409f84d6003404d808b01123b9c071805b1dda1cac322851f0a4a028c1c08d7d1dda027c02d822d1d8a178c30982f5052607ec09e825084d7003404d8089011635f476286450bc60eba115c31103e631b20fdc64b0ed104de09b8b3900d5013e54080c303f5003600684ff0382026c04780a3070e3b9c776865900ce1494045822b02b238f418483930a0209ac54e804e845700340e080a3045608be3a48386845700343ac81c11af908061008bee82e70e4c0b9404f809e09420b9cb990edd0376570822f06ea2b8a055c39f0909003600680810155030651d8a3f04fe23ca055c00d045a030419e800d0182147c29281c300b608ac03d807f090a05cc12780ab057a031c05880dd150902ae0bb81c300b601fc03d84850a3e02640558ed506ca059c16c8bef17be13245f5417380f6070c02d85010642051c0458751072605cc1248a84864301fc28f85250386016c0558ed506ca0294128821b02d6379c2258149068908ae1b3800c8183147c29281c300b60c3418480c1030a2d141b0807b00fe026418a8485023e02941c9825105da16b4115832119023daa060c30906ce0304280436795020eca19ec18501e32a744d380f0836f0cf41b381b68767070c02d808d00fe01ec2de80a1090a02b41c38dfb06c90ec60608184875f06141228f78873311ec3bf411195023f0408883cd03bd08ee22583250afd013e02782a480d3171412c81e2807f0eac04d401580d20842006c51f0a4a071430485f70c060a6400a8399001a06146be8f79007e026a006c251176e0abc3b485a7001a007c11d83a3019e32c21ccc245038a028c14886030bee35f4750809b011e022c1c3830908ba0be200ac1c505320a44301860d0bee182428f852507d60f8c0588399002a06140ab8dd3089605242ba83451afa3e1200ac2511c663a1c3b485a5002a0b343be87810e3e0cca1ccc1c5048a183430483eb07c602c414885f70a3e03346be8ea101363b9c1ce83ab0852121c1d3432f865e30b21cbc3d31b890e2e2dc8c1c84f709ec481432981160e4a08ac6290229043e313810e85970b2c24b86ba81531264054413d88ae0db402d850d0a4a147c2fa84430b5a18c419485291fb20e2c5da8aab051224844748917123204f448e438b930a265c4f788d48247048c0a54377958a289c54c8e7f15790cbe1978b3086a3016c29283250c250896475890f12722494497813d1269079e0f38224869309f41a48bb6836f0cf40db8350835b3f8c6b8825081bb03741fd8627035908961128d1b075a34c21b3c351086a110449f41f5958e2bf458a8a35162604f458741ad8c5618bc0d640ff826e03fc1cf40df930207d406b80ec817305bc3a880df1ba501b605c806c82fb31740be8bc0869b1b341a6432f865e311a1abca2b03ae2b0a077c39f01dd0cd61bb8a971219067e738819f06690d2e1928610866b39c41a542ef9e321db2072c01102190256072809505dd0c4e3068e2a85b3163c2cb8302842726744d089872052235a0cfc19f060507de24e82d882d311443ae8fe6825705ec30c8354804f009c1b383570ba2356c07a402786ce009c095836702d20e04186412b866a254a013c16906ae009c09585d10c96181c22d412b804e05a41ab8213093232542aa81f6804f0d5c0b4864b0256371c2e88313042632546e080f51ee23a4c0798c3901b2194c013860b054d04ae7b88dc102d2197407980d91f2e084c07a83571d263254329809b004f021c1b6812b072234dc0ef800712ce009c4c2899711aa14b437943638c1a37621abc1691ee2370432e865317b625fc1c080a0842706ec0b441759e1a07d20b4cdc101ea0d8c1b38169190605d41cb835700b6174424f8dc71e0a084c39184ff0d0637341c543978c1217421abc0f301ae05a41b381750ba2127c07a8f0500b6084c2c984ff03660dfc69d417586c60d5c4af896301e603740ba435786c60d5c07980dd05490e0e06e81ad052618bc7f7887e86af05a41b3836306ae17dc3018f4101e6036c06e838286af03d40658c8306ce0d8c1ab80f301b603747a0816906ce))) (q (ReplayFast.packedGroup 6 0x17e00380b902fa017c5678a1f03e203f458c405f821e244c3b388e5090a14642a489311a5e0de41da805e821f10e408788bd1a5e0de41da805f090902e605c843914f5043e21c8acd16222874070c14d031901de03b83e11c7a370c32e80ed01ae15cc06c83db07aa164c6b480e1026a0a642798e290502078405f885d118620e45c887ba81c301dc2c983db07c2370c1ea8d6917d2114c087833680ef18dc2db845307c238f46e1865d01da035c2b98e0505a208b41ed83d5058a163c6b4826b04a206ec20280b502be01dc0aa80e114ea291407e88f882bf0ea409a84f31c52057c13883590442213445787ab172220b203bc4050c6e09d403b836d06ea3cfc55a892715fe01c47bb40b581b2035c04d83651e8a055c05a4077880a18dc2db820908d601dc3818d2d156908262298c03041101de204846b13e21be428c8077069909d613a8b83124d09d621f8431127506ee31b85b708a603b406b8dc31c0a001c188840514f22b2c0dd8b17090a09c449e80fd1b2228641b682bc84e301e4714426b9b8635a42db8e3d0cba38142c08007181206a4140826b0b6e114c188894117d109ae6e18d6904963024702840504d610146e18281181218dc71e8e05045a3cc413e827104e90a0614b813484fb1014493893b0bb6238a13ac46b06be3ed2138c6fb0dfa1c9c38386210b7d09ae260899f1362176c4ad42658a323162131c96d1cae25da070c0e102f5096616f8d4c847705ec5f585b917dd06ce70d86fe82e705cc0d9420b893e082a11bca43180629ba112c263182506a60d185b5035102ce3188225068e02cc6fd80488467060436c422f834615e460385b50de90896059837c844716e45f542119962290a107c9cb139226ec4e88e7f1385082e2bc85988413245448984051221081e54e83268037083c00d40b9817223f2102c715153908065208ef514c507d65ec820117b907c64a0894483c7001c15d41c582b61a7a0e0c007118d06fe003876a8377001c45b419f800e22420cec0070f1d0666313858c821710ec08541938bda195208fc02f023d053e11b814e831f1b640c3418b851a05fc140890082fb05f4146828913e505f64728287122505e619a89a882e713fc7a38e6482d311141d341519b860c247028264829f27344e289d3205223620a4c17f14720a144e2413791ee27345388a5d148629b431e80fc820f07fc2088106826309641b781e2824f251c21c8b1a82371764186410f887e10c44a14107821e041a011c1990045044e1c280f28223383c07a410f821e2e5c1028c92821f081c1048b8c820f322c646820b1715041678681f082030c8c0be40b981721c82070ca63080a297a05cc431087e23ea05ac3010309027e04f8c110091029e2d58dc4812f029c170409398d2327c642856b1951019e087823a801f3acc540800e80a71754049809705e5003e0888fc108da26da006c00f0c8a003424c80b500a613b458384af00cd02d61278053001a003c24c84e916b212bc32280679902116a029c1bb001d004e0f8857b04e9003e604851f001a1264009800f05323974040867b00b6028c773808918223b142fa86010169003e00780670386016c0e08013001a014c2e385c90b8609f408a83510692178420a84b11b2e01747a282331f3a06dc083836480bb026474640538386016c03f807b0e6e1ce42788315096212bc7ce830501320cc4128400f802600342fa800f09e22c1c6d5400f8c0217d430380670386016c0e080130a3e003424c81b1001e094c0298e9104e2200c7208ddf0636086c6d08f2b08a2112c2db80b9075215940e78101179630946108c1f00ba03840c74101820200a4165410198ae30ec0c980e188161bb4343400f8a3e003c07084ad1e0d038630085f51c821ad2007c6010bea181c0e1805b00fe01ec0e0851f093202347108b451c82003c3178d6702a21d040708149056e1d32070c11f1b85019e009851f001a126411680a31dda3b9c1b6806706a60a442f18e911b0a065c05a86270b9218042fd873909e212c41bc8d6507fa381c32f83e303ce06dc00d40b59c82067c054cf0109d9019e0518013001a126405a84f101522c1c2c283870b861bd403340b581463b9c77680130a3e003424c8379016a170c26882bf0cb2150a05ac4990e6e1ce479c900d095e0e3c37a812680370ccc1114013801a0604009835300a6028c7768ee7003604047cc405385220d4c28f8499038201ec03f8dcd168a05140a38a5b020a0d941068f9d05fe0d84369401b814608bc009800d052207140ce81971dce3614051836d1dda178c1a981810a3e126425f850d045a139c26a837905fe112c79586550a863e74367857707ee067c0b98c810c6606dc0f3822503ea053c22a87030d5e0d547a78abd02362b22009c013053239740408112802700340c080130036014c0e1807b00fe016c0708f37016a12c42578f451f3a0d94098805b1d1e041c5424131893217bc2fd8b0c820f3eac1f540e18b8e17242698350816b0e1c04c81c300b601fc03d800d16b23cdc258836b1b2e02d46b484af0962026403f807b1d1e2a141cd836501b2083205ac145020e0832029c013005b08bc051401b801a126400985f50c02093c5864013805a003426a801b0302126402983050386016c22581c1168a01fc03d851f1dfe150c367810f01c2) (q (ReplayFast.packedGroup 6 0x722072c2910b26190471981eb0d8603942b141199c660446313862b1cf60f7c308410f830a055c01f410b83722d3207ec0ed01b6046406f40fb8b8e087205dce0702c102561258093859a1df2024c579035100b6003802c800b062c0a44003800639640498005000603cc06c80d7028a001c1b2848308ea35bc7a28eff01ea35741c0811116d602f41eb84250091024e0018027000a000c0798f451aba0622002cfb90007000c049807900fa032c0028e0501da121406b8153090e04bc1f383a7012a3d1204bc17b0fe610143fc409588ea35bc241837916d62bba049c00300cf032c7a94057849e098a001c0050752001c02b80bd01d2033406383dd07ae000c22c80a30142296c044808b011e0eac0e2848308ea016c5b5842505ae1d8c0e1804905fa019c0ab82a3047a024a033c15702b230d41188c5917a6310411e81d48093016c13c8157030a2a743c5819d0e7e0f2404a400380ae0334063809700b600fc1d5800305f60c0477f83dd01d200141d485631ac21d8c03381c5036201241c4821b08f2159423f8e35063e094c13481151c4205bc0bb80bb000219846b18c430d0a2f5205dc0010cc219946b187050176311c3428bd68177123c0ca406780ae0334063809700b600fc1d5800305f60c041ee82cf07ae03a40028d610ec60e4c024805b00ce11dc0b384b702d6185c0f1820304a1019e30b805b00cd025e00182fb06023bfc02b83dd0e7a0db41eb80c7019a03a405e8279012e02ec04c80d11ac238d40e2821b009102ee13c805707ae000c17d83011dfe0f7439e82cf06da031c06680e9017a001404b80990ac61d8c07b81c3017600ec11d40d592ee25c44bc8f8f11a502ee1b68279012e1d8c11680d5052a2a740ae81c3037a01c41b68bef0176088c07d89e903d617845db863308460c3c1ab811711da075c49940d58752035207dcf231c4204c429f835d043d0356000825b0cc102ee148874c812f026c773803f011214140ab8425030a2a743c5819d0e7e02561b487888007015c0668003000a0f747d686168007015c0668fad018e0f741eb80bb01f603a40028d5d01aa35bc23a80030ec606f46b083930132001c04a80491dba3b4c13c8387150206d41248243063a2fbc1118af512462bdc19d8aae812b001c0238a9d1bb20e1c04a8fcf0077097470f400381d20ea412781851ac20e4c0238ed31dba001c1c3834f063a000c20684310075000e0018c371802025c629400397da2fbc5f3800317c103ee02b80c7019a00fc23a8d82817703a40ad80d1017600fc1d5874b0ac5035602b83dd17d1034e5248c0314fd03460ad826101870eac2b140958656025205dce990e7611c416b40b99dce35f43a840838a56291a02bc08301da035c02b805b01b20d9477640839c7a3d4c36b8f5300ae016c018848500c603b406b8e3d1b8619740028083010a092c00981ff04de05ec0ff814907163062041cf5300ae016c018848500c6384c07680d71c7a370c32e8005000e004c0ff826f01061284530857903463b741a082d302161bc4103408380ae00146e18e3d0cba03b406b8f5300b600c42428063002607fc06c8fc5040a252a009c01301bd01de0a6819080e707fc139814880bf252c039895480af03b406c80d71c7a3814002805705a2017c6bb824b049a0aa477f80a101360c0403b8365059a1e143c584050f2501de71e809b01da03646e1865d000e020c031871520362a7403a829f12ca25c44bc88d3129625dc296835a80eb037c7a5876480bf015c168800500bd01ce4a888d11b22257a02fc0ed01b2035c71e8dc30cba028404d82fb0602012c0bb80b5030a020c03182c101762fac1238be1098a212c1dc404b84a2097402f829b01060abc031804a80bf0ba41b2405780ae092c07680d901ae38f46e1865d01361afc018847108ea05d41b2848500c60b0202bc0051c7a370c076865d01ae0364003809b0d7e3864018847108ea05d4242836500c60b04126829f05ce2faa002c3e1000a03d201dcaf1063a10e448f4005800a0f842518d6f1ea5001603b83e11c7a370c32e80ed01ae15cc06c82d107b60f542c9858f1ad23b740028135053213cc714828103c202fc4198855117a070409d87b2800b38f46e1865d01da035c2b98e050b02001c0028c09049606a42ca805f0076015c53f826513a5015e62c805715262a940f48bfe80af1464510895f13ba285c02b89e680bf298c58489a116162a445808aa300af07a40cd403b800e00ec0f88439163100ee02b803b11c9015e21c8a1d007714645f640059c7a370c32e80ed01ae15cc0688e05045a128c2c0800704a202d40d4805f000a298c5848ab71616282c548888b12562c044468889160a316431c814d1e9e145c288859f090a03ec35486ad00ae292c34b8727028601cc069803b042d0016002817b11fa29ec523807513a5001605c800518b102e658e8acf143e2c644a2807596ca03f2002c0ed01a238f46e1865d1c0a145428c850f144227cc50e87b30f621ed44ee8a1711ca2d940a68f4f01f612142cf86a90d5a292c02b86970e4e050c03a800501a600ee06a85bf03da12a401d865a80bf001c02f8b65024e2c2a02fc0ed01a238f46e1865d1c0a017c5318ab71522222c4958b01160a05347a780fb0d521ab434b8f7d154636147ab80c303420d045188eb515f1) (ReplayFast.packedGroup 6 0x464128402381f2002402d800500f60494127807f090a031c1d580070006003418a81c702960184011900b00560834181849b1dba04440fa85a28047001c00180f900b601ec092800d038e093c03f8485072600d406382bd07560ea40c2848d008e008c0398edd0b2e163c1c383b504a901ce11d806d80d20892032cfa9121501861348104800b002402d80f90006001c0028d071e823dc407980f51b82009c092839101ae03340308eff031e137c0c18773034a36fc098899b1f2501860048005055603d406680f91ee23d041c8806100122f72030c34315290016004805b01f200147a280a101da3584194405d930a25bc4ca88d50c7e045a028c28913d5001607c8051001236bc001800501f23b340048dc31c0a03f41288bdd0b260172008cd851529001607c80511c0a004407c80031dfe08cc0c284df0702092c127800900b6370c07e8bdd000a0ab413985e703550016483800511ce05fc799405d812201ca008c011019a03a43b180f88023092c12780091c0a3b742d1867917ba003e143828d1215002600480f9001e01ec0928c091e9a055c043809d17b5003e0048c830012009c00880091a0e03e400183a902ee003c7a08f711b820e44160868303063bfc39a8df917be3bdc5f0400f80220a6c76e80091a0e031c06680f9000e3d340c183ab014203cc6e0812503b60194160800f070e15040fe400f800e017417b800f030d004607a800981f2000c0038009001a0044028c0e9005303343b1401180060c4c004c0091812004200cc06917bd004600880c701d203e4004807f00f6000c00c8251005201345a88eff00a2058c2e185c909ba13442b1874104ce0eac5f28673047a067a028ceff16a203a407c800707921d045f2404d81d2094407c80070e82303c64a80dd17c9012e3be80c28053004400c8251018e03a407c800900fe01ec001814714b6012c77f8ab900a2058c2e185c9041a137417f8267184e06f41d48bdf00520b1c35e8669009a00d438a8c6680a303e403d80c716a22ae477f8a5b06da051c07b80e9017a01fc11680710006001c06a80510b86172410684dd04ce309c4d188d7130e268431d811680a33bfc0a380c700060394184404b802203e400481470032031c07481bd00fe01ec001800700a2012c0304069809a00a4763406184a22a74034815702de11b423b80a480a303dc00c8011017a08b407c8071000e26144b788d51f2a265a025c20d09da11d41c98edd04a2171c003825f14b60e1c55c8a8107c6373c05b8f9d006f0d846d540198022031c07480bd01f200240de807f00f608b4001800702ee093c00c81810096018477f85630e82022c0e883ab060a120c2c5839d006e0f7c1ec85f308b2109c1488be5047a0a8c0414037818e02f413c80030752001c036842d07a63714313862b08be09dc0418c23177600dc0284083956208f410a81bf038218fc32640519a1e0142036c45907c60e54613888b202e1d6c0cf888510f618fc1b9861a80c3031c07c807f000e4054061404b81f206f45a28019018e01fc03d80710006001c0a38a5b00960e041bc82ff1f3a0e4c24184871f4e2dac55c806107b217fc2f98ed3016501861c980f7018e02f4148810d027e07ac3198097184e405c08b875a8097006407c807b00fe031c0a3820d14b6000c003901509d20e4c7ce8ed10522043476e84450bc2108c1ca8c270639006607c807b000606140ab83931a7e37ec0b3804701f2031c15e807b0006001c76e8291070e0434222801907b2039c16c4019800e0f8c5df806d00b900460048c091c0a000c07c8009037a01fc03d80070022094471e80ed1b86121405080d701b2406c23e848308ea006405480fa8033094403f859300950046702800301f2002403f807b000e093c71e80ed1b86121405080d702ae120c2438185202a0de45b5814c801303e400180070012051c044808b0132004406681d10726056423a82c104960934806811b0129004671e800981f2020c030856301f2020c03080030012381403280630032004400380fd0582093415480a10e2a034c1bc8127044e0532004c0f900c6018400c80090006092c160829b0ae635fc06883e8810703e47648082827f3a0c76983d913d1020e07680d91b86000c07c8e05028a03f4050836d010609341548155027e1c641478ed882ab028407680d901ae370c0018e05000e1c540698379024e089c808831f029b129c0b480ba824f03b406b8e050612054422e85f30121034e702800709e22a7476e8fce8107000c07c822d04f2001c12882c10b263b7432084a707d607ac2168647024e0a7c2948f3b0a8212fc06980830d563bd4478414584960a6c76e824f045a09e407c8003000e03b46e180fd01ae03647ab80a106da05141bc8d65017610b4305829f02aa2fb40698519040105160ac8edd049e0e1c0a181451a660dac03782f10a12059416c4145830a2a0c8058b3482873a8c02983b0822304441cb8616827705d47a5868a81f303e47dc4135826a282a093c3e91dd23a1c32340f99dba049c7a980c7019a02f407c805b007d04d64df8a0d11be283c4ed89e3141214b431d859f05061a0207cc24d0496001c13c80a3007e0db480682cd0f16067439f863b0c361e240ee877901f2086421f8780824f3d4c06380cd0006001c773803f02b2056c02d82c1001a)))) (q (q (ReplayFast.packedGroup 6 0x35f40018251002e0a940159011028100ae07f8308802f35c42be8016803702c460481ac8013000c00d8099057238140768dc300123954018838105b602d42388e130e1a004e7f3845104fd0026001801b01320ae407680d91c0a093c7a88177000e014400481430026068c2bc80491e6e037c3868cb107322942009c0030036026415c80ed1ea2014400480d71b86093c125836d000e0174037837b002600e40c0802b03ca394c06f9006807306140b28645007215cc008c01117b900e602d84a50695004e15c80ed01b2035c6e1824f0496013c7e280130072095c322845b085a083c0ff85f1012a0eba037ce0500062a1202ec0030036026415c8e0500a20024125822d000e01741bd82570c8a0e8422d860b196200d601a89fa80bb006c001809905720024702824f150900260018f510036026415c805101da035c702824f049605dc1b6800707020de4119818509be135417f80090af2012411781070255002600182b901da035c6e1800900ba394c0f2862d0a7609cc0c9857308a2045202ecdc31c0a013c7e2802480132bcc00182b901da370c116800903ca077c1598171008e182c2b3827e808f2efc591829f085a08da004c29b0bc6000c15c80ed01ae370c702800700123cec59a806f02e2011c23f80771c4e013438681e700b9002614d82b91b860b0406f8d7f001211fc233860504fd014607680d901ae381404c824f02ee000c003800d00f601fc1b2869d02ae11d424381850b321c3480a804d19620bfc3bf87ee8037000c00d838100a20166776829c80a3006c1c080510106093c7a880071dce026c7768659013a01640d18f3702790166153824b04ae0164008810b13ed020e0288007001a0732028c01b07020144322824b0536178c1278f51000e3b9c77686590e8e0614015900b01be0bbc160405180363764003800d03920dec6b281770c162c0c030401b80a2006a03bc60508a200a47f340519ea2000c0168ee701363bb432c80911c79006e041824f04963d441b68003000e02140168eff1dce026c77682ff09be135432c80891c7a006c04e8051001636544cd838d02e6352c0a7822500ee0f0447083cb140d01de197817918390146153807700a1027671e80df015e11fc78c801280a3185c16e86571b0a014203bc077012b3aac2fe82c280ef016c1a586271d06009200dc085005a137c773808304963d44003801b0af20e3406f82c08037092c041829b010a026c71e80891dda3b9c32c802d09be0bfc127822d06da000c03b8095046a35347138f19036e11fc2cc801a812b0a6c2f18095058206cc01240959e3201bc539847f0e16375c2cc81e7140d01de7768ee70cb200b477f808304963d44003860500ee0c6406f407782ee182c0268eed1dce1964160806f00ed020e7a88003000e026c6be802d1dce38f4048800d01060732048c3011fd6021e3aa8184810700b404d80891dce3bfc6be8003000e003404181c91aca2f14214827e810b00b46be87588107001c006802d1dfe05dc30581c9009a359403bcbdf1606198a039c09b05c60054199407195ba28b40f98aa715b6245c296824100ed01ae03581ca80db11f423a84ec805f00bc3b140699316261475e88d5131a03844cb406795d62ba42608bea806b2b4c01a8aa915d2246c56f828b0a91018639a866317bd01763bf813680a723544c68997130a3af44a980e11315014628284250e8a04d4095404f966a069c23f8174801f003c02840478bfe011a026c78d1a2100665bc8019165d012e0ff8de70291011e0cc863080730b0413740379f163d6201acad313f6146457440298e1a3d2c3ae402388da166a005c003000e082a004cf0d02750016029804e800700140658003000e3814004807d00f2346407a848501ae11f4243800b0046366c1668f450efa0de40a84023800a032c004807d00f2121468c80d7000638140a9812f090e002c23e80db1b8638f404285b5017617fc2f9863106ba028200cc03900d100260338005800a036c07c8d6100060ea400380091e4e00a403f80230452403406383930756083401a84eb09160062011c00300460c2400280db01f23584004802900fe03b41868379008e0ea401b40478726071423e8f23002e0be201bc0351bf62a740264023800a362c00280db01e63b7401180c701f200a403f8009000a00dc32e804b059a0eaa01bc003000e00a4006848d004608b405e80f9000a002406d8d6100e20ea407b805d153a055c1c98035003100a600280db01f200a4011c229000900267a880058012016c07c8003000e001403d807f062a008c0928485001a031c1c982bd006e0bfc7ce81c70302373c32c8073010500de01180050012016c07c807f00f6121406382bd07020db41c98035075602f40038003024a003418a807107520c241768037008e12340b1814b01ee018406a806d060e020e6048250809b2fac80f8bde808f03e4002807b0012016c0018007024a00340e3403781f2001403d800900b601fc01184850726000c6fd8184804703e4002807b0012016c03f83150006001c0928485001a031c1c982bd0046011c77e84f104be01340e385c300e63e7401b81af0e9a38dc029403784da065c01b40738b8e17242e18dcf032e07641a28dab084210741f1404780460014004805b01f201fc03d8485000e000c092800d1812) (q (ReplayFast.packedGroup 6 0x4c16d84750909004e7a9800100f201f41bc800b000e0122008c08108d1002e0c482450016000400180a3195a296c03e830d010e0b6a005c00b01d2000406280c9001e173c087400f80020204196803e801700040768153000b0004776818502ae0b22000c0130016000424e8005000602847f58e3c800300147b9800b000a000c00380010022097c03684f1192a003c03d807f090a033c76a80b1015a023c1ce8fe701ba11440fd4011800e0014001824f202a028415e808b011e38f405884c31da60042000cc0900020014182800b000a000c05180a1002a01fc71e801f019d005600280a11dfe38fc15e8e3d0b1602c40d64001801600141828007001a000c0bb8f511c9e093c26f80a301423bfc71f8e3d03a2162c69d83ed0162029c2cc8bdf00c22f9400083390cc232bc6448d1d0041002e0058013801e000c767800505d5003e00280a2801700147b98c090016003c00280a300fe000c16a8007001a01ec0508e3d0116071452d8cad045a005c0e382390ce6005400981f31921005e0058005001e028c00180a11c7a08b458f80b1035a004400ac00514b632b40038f27192a1d440784011944a2a12007c00b000a0c34185800301423bfc71f8e3d1fd611b423a82f900360af2005c0050006001c0bb8f511c9e093c05180a1195a296c047800b05aa00340c28fc908ee008c5b5867300c1002e1d8830a80130c040fb4005800a3dc407a800305723ee2002c003000a40bc00180050012395402c40098016000c00280090702003c121824d002200cc4328feb1d9e023423780b91e322a746a680388023003c12682430702001400480ed01b2370c71e8e050006026c00a803102da2a743a9400f801e00141c0800b000600241b6803301da370c0088015839e02fc06d809b203600c41b84011800600cc07680db04a203646e1822d02da026c54e8af314ca00c402f831505b6018c23884a31f8a037c14f8010801f0e040058003000a0024116836d028e023471e809910ca3fac236846f007a3c6454e8d4d00bd002e00280030016051c0198dc280170014005800e80273614026400f8006003c71e809910ca0732008c6e504f208b4001803b055e10b438682370202015a005c0050016003e001814b0136035c06c807f06ca11d416d400b800a38f40018089013202344328feb039211bc0a04005800e002c004800509e23c9c30e80df002e171c12f8efd0006003c00882b9013500460a3808d1e320b04008400f9c0a38f46e182f70e1a32c45288ae500322de459783ef092e315a002c00b0012000c003800f0132001412682b91c0a2a146ec8db30c162c8c033898e800b003c04c800b002e00141bd8ecd002608b400180071c0a00d45ef8b23075a0f0c7658b92800b003c00b800501d200ba002c009002e002c0078099045a0db400180071c0a03b46e180d901b62a1400a8a9d007a1c543a8870103b2120423b829f070e2f1c2e085ed0009003e00580170012001c7768ee70cb2303c0078243049a02e454e80291bb236cc306822b04b2254a014c24301722a7412680031f95003e00b80091dda3b9c607865900160db40038053153a1d447938eed1dce303c32c8007001e01a454e8071007a068c12c400f91ba280c4fc89c713d626f4172800f0a5e19ba00acfcd1e2d004e07484690295002e00b800b000e002402182ff06f20e041b6800300263b3c0748ee70136196400a824d20220e7478c8d4d1606281c5058407141d0056005800906da005c1c0837905fe004c07480031d9e3b9c32c833f0136001c0218bdf0112000c003801504a2404470d8f191a9a009200ac22d0006170c2e484dd09a2099c58181d3140e27b450583bb1805004e00180071c0a03b471e8dc31dda0054126822720221c34009401581da3bb45798d6701b638f41168003000e09442e385c909ba134400a80631db211cc6d5838d069605c402340158e6a03b406d8dc31c7a3814003901b00ea0b040258028801700b40748003002e3b3c0048379070208b4773809b0cb200ac01b824d0072013c00a800b1b5e18341998060809f0964362403992b2257c2038962806f026c044837907020db4001821300be01cc12c860d056900b61bc83810006381471e815108ee11e43868dc31c7a000c04d801396d6004a00bc0390012000c0038017013201ec03f82b9090a11f40ab847509da08fa00bc039000e00340048d7d002e13c42e1802d06f63a4c01b85f9039900b601c802c802f302400b837b0072001c0068009009e3c9c6be836d000e07246b28b0300e2262a027c01700063d4c3968d7d0072001c006800902da0dec0e48a9d1aca2c0c4c5401781363d4c6be8039000e00340048089011e07240e68c09178a000c39680e9002e3c9c0b68a9d009e015432082f4809f000c0f740178006094400b8a8480330064528404d81820194144827a8093121423e900d02a100e61bc8381000e003400480030072026403d807f0572121470280ed08fa11d40ad805b1e4605440228d9b09d609e42e4804d049a00a6001800701da035c0148cb10032297410888f714e20cec53740399812001c00681cd1afa026c04481c9178a0de40458f910702002401c804f061201243618bb70c8216441508382809f13447e18daa80930c2454786c30b822eda01cc007001a073404d80890392) (ReplayFast.packedGroup 4 0x266c1ce8488801b00347c8400b818a005a002c0010026020403c807d00060014062837f08d22c7c675805b0155001617580130132000400180150032000400980030016395403c807d090a38140768157003e016c7658005153a04bc00e87828033004c04c800100060054001800b00263954000807900fa12147028138802b0dfc08f4013802600047a980c50192002c049803e802700047a980c50192043a008c12d0212048a005c0010006002c00c82ea8017002c00083790026006c074801500221d0200dc5d11ab6044c18484b90ba500560008013018a0324005800301d200547f58d5b10ca11d412e83ab0246387a00ac0130016093c1bc801480270de4000800301da3d4c03e835908fa11d416d81508017000400180130016006606480c50146005e1bf801a8017004c0058e430141004e0008003002600641bf801680333ee4005c0010006002c00c80e901920314051801b823e2c7c084401985d6002e001801301d2002c00bc099023d002e0008013018a032407483810016000c00b82fb10ca3fac237847108ea0eac744814b02460484081809f074a0cac00c879f0082009200cce5d00d5005e00983790016005600080c50192026c773803f0112022c07182cd0f0204b4039400f818a032400740138002000c7a9807d00f2))) (q (ReplayFast.packedGroup 3 0x4bc242847d02b6366c0fc8316801b0004004807900fa000c006801180b60044242800f023d00360028eff00020024001807d09be0b6c12284e709aa05dc0408079000e04a409780ed1c0a121439e80d70d3a0114243822f0746166404b81e70f2100260518007000a0024006806d0136003e000808901160e7c71e400d801a003a008c00101d2054a006c007000a0024006802700860c046978001013602240458e3d073e04b4039811c801b0034007c00101363b9c044808b01c50036000800d000204b47a9400d801e04ca004c0050002000c00380a301363bb4044808b1ea6002406480c500220e7c2418f4d001a) (q (ReplayFast.packedGroup 2 0xc00280c506fe2c7c08f805b001d0016000800900f201f4002805b090900160068001001201e403e8005000e1214009824f202900360048001001a00443b0805a80230034000800900f201f4001835901de03ac045811e801b0004004807900fa000c006801100270004004800500f201f400180070252) (ReplayFast.packedGroup 0 0x4001800900fa002c07a80090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22455 : (runProg 6 (evenMask 217) (s22455,get4 s22455 0) p22455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h18 h24 h36 h68 h72 h76 h82 h88 h90 h102 h108 h126
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6177 u18 18) u24 24) u82 82) u88 88)
  have u95 := (R (R (R (R Z6178 u18 18) u24 24) u82 82) u88 88)
  have u47 := (R (R (R (R Z6179 u18 18) u24 24) u82 82) u88 88)
  have u111 := (R (R (R (R Z6180 u18 18) u24 24) u82 82) u88 88)
  have u4 := (R (R (R (R (R Z6750 u18 18) u24 24) u68 68) u82 82) u88 88)
  have u44 := (R (R (R (R (R Z7210 u18 18) u24 24) u82 82) u88 88) u108 108)
  have good : Claims4 f s22455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4414 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1295,(R Z5378 u36 36),Z1295,Z1295⟩,⟨(R u44 Z2243 44),(R (R Z7224 u18 18) u82 82),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u126 Z3217 126)⟩,⟨⟨(R u72 Z287 72),(R Z4596 u102 102),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1505,(R Z5582 u90 90),Z1505,Z1505⟩,⟨(R u113 Z2535 113),(R (R Z7491 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3467⟩,⟨⟨(R u79 Z647 79),Z5127,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1856,(R Z5803 u102 102),Z1856,Z1856⟩,⟨(R u113 Z2738 113),Z7733,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3763⟩,⟨⟨Z1005,Z5245,Z1005,Z1005⟩,⟨(R u72 Z2074 72),(R (R Z7047 u18 18) u82 82),(R u72 Z2074 72),(R u72 Z2074 72)⟩,Z2965,(R Z4218 u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4472,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1381,Z5413,Z1381,Z1381⟩,⟨Z2340,(R (R Z7249 u18 18) u82 82),Z2340,Z2340⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),Z4652,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88)⟩,⟨(R (R Z1628 u24 24) u31 31),(R Z5668 u36 36),(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,⟨(R u113 Z2573 113),(R (R Z7535 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3596⟩,⟨⟨Z703,(R Z5154 u36 36),Z703,Z703⟩,⟨(R Z1922 u102 102),(R (R (R (R Z6903 u18 18) u24 24) u82 82) u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u126 Z2790 126),Z7774,(R u126 Z2790 126),(R u126 Z2790 126)⟩,Z3848⟩,⟨⟨Z1063,(R Z5281 u102 102),Z1063,Z1063⟩,⟨Z2131,Z7119,Z2131,Z2131⟩,(R u63 Z3037 63),Z4272⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4518 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1412,(R (R Z5533 u90 90) u102 102),Z1412,Z1412⟩,⟨Z2366,(R (R Z7268 u18 18) u82 82),Z2366,Z2366⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R Z483 u12 12),Z4698,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5729,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2665,Z7601,Z2665,Z2665⟩,Z3645⟩,⟨⟨(R u15 Z732 15),Z5184,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1941,(R (R Z6957 u24 24) u88 88),Z1941,Z1941⟩,(R u127 Z2852 127),Z4126⟩,⟨⟨Z1112,(R Z5327 u90 90),Z1112,Z1112⟩,⟨(R u44 Z2150 44),(R (R Z7187 u18 18) u82 82),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3101,Z4322⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4556 u36 36) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1479,(R (R Z5554 u90 90) u102 102),Z1479,Z1479⟩,⟨(R u49 Z2509 49),(R (R Z7307 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3351⟩,⟨⟨(R u79 Z551 79),Z5081,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1787 u36 36),(R Z5764 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2690,Z7648,Z2690,Z2690⟩,Z3697⟩,⟨⟨Z941,Z5205,Z941,Z941⟩,⟨Z2009,Z7009,Z2009,Z2009⟩,(R Z2910 u88 88),Z4164⟩,⟨⟨(R (R Z1177 u88 88) u95 95),(R Z5353 u36 36),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2182,(R (R (R (R Z7206 u18 18) u24 24) u82 82) u88 88),Z2182,Z2182⟩,(R u127 (R u126 Z3153 126) 127),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4430 u36 36),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1304,(R Z5385 u102 102),Z1304,Z1304⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),(R (R Z7229 u18 18) u82 82),(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,(R u126 Z3221 126)⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z4605 u102 102),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1512,Z5606,Z1512,Z1512⟩,⟨(R u113 Z2540 113),(R (R Z7499 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3525⟩,⟨⟨(R u79 Z658 79),Z5136,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5811 u102 102),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2745 113),Z7742,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3794⟩,⟨⟨(R (R (R Z1022 u68 68) u82 82) u88 88),Z5266,(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z2083,Z7071,Z2083,Z2083⟩,(R Z2990 u62 62),Z4234⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4486,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1392 u95 95),Z5460,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2345 u111 111),(R (R Z7254 u18 18) u82 82),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u127 Z3250 127)⟩,⟨⟨Z429,Z4660,Z429,Z429⟩,⟨Z1645,(R Z5710 u36 36),Z1645,Z1645⟩,⟨(R u49 Z2598 49),(R (R Z7546 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3616⟩,⟨⟨Z714,(R Z5160 u102 102),Z714,Z714⟩,⟨Z1928,(R (R Z6909 u18 18) u82 82),Z1928,Z1928⟩,⟨Z2806,Z7806,Z2806,Z2806⟩,Z3861⟩,⟨⟨Z1071,Z5289,Z1071,Z1071⟩,⟨Z2136,Z7146,Z2136,Z2136⟩,(R u127 Z3051 127),Z4288⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4526,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u76 Z1430 76),(R Z5539 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2384 126),(R (R Z7272 u18 18) u82 82),(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u76 Z496 76),Z4712,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1735 u36 36),Z5735,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2673 u36 36),Z7608,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3663⟩,⟨⟨(R u79 Z751 79),Z5193,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1946,Z6984,Z1946,Z1946⟩,(R Z2883 u24 24),(R Z4134 u90 90)⟩,⟨⟨(R (R Z1125 u82 82) u88 88),(R (R Z5331 u90 90) u102 102),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2154,(R (R Z7191 u18 18) u82 82),Z2154,Z2154⟩,Z3115,(R Z4334 u102 102)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4564 u36 36),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1490,(R Z5564 u90 90),Z1490,Z1490⟩,⟨(R u49 Z2520 49),(R (R Z7313 u24 24) u88 88),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3359⟩,⟨⟨(R u76 Z594 76),(R Z5092 u36 36),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1799,(R Z5771 u36 36),Z1799,Z1799⟩,⟨Z2694,Z7691,Z2694,Z2694⟩,Z3706⟩,⟨⟨Z960,(R Z5222 u90 90),Z960,Z960⟩,⟨(R Z2028 u111 111),Z7015,(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u49 Z2929 49),Z4176⟩,⟨⟨Z1236,Z5361,Z1236,Z1236⟩,⟨(R Z2186 u108 108),(R (R (R (R Z7211 u18 18) u24 24) u82 82) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 Z3164 127),(R (R Z4384 u36 36) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4448,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1341,Z5397,Z1341,Z1341⟩,⟨(R Z2316 u47 47),(R (R Z7237 u18 18) u82 82),(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R u126 Z3225 126)⟩,⟨⟨(R u79 Z340 79),(R Z4610 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u126 Z1535 126),(R Z5621 u102 102),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u49 Z2544 49),(R (R Z7519 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3542⟩,⟨⟨Z679,Z5142,Z679,Z679⟩,⟨Z1873,Z5828,Z1873,Z1873⟩,⟨Z2757,Z7753,Z2757,Z2757⟩,Z3826⟩,⟨⟨Z1045,(R Z5271 u36 36),Z1045,Z1045⟩,⟨Z2107,(R (R Z7087 u24 24) u88 88),Z2107,Z2107⟩,(R u126 Z3002 126),Z4244⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4494,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1396,(R Z5477 u102 102),Z1396,Z1396⟩,⟨Z2350,(R (R Z7258 u18 18) u82 82),Z2350,Z2350⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R u65 Z441 65),Z4676,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u95 95),(R Z5717 u102 102),(R (R (R Z1657 u80 80) u88 88) u95 95),(R (R (R Z1657 u80 80) u88 88) u95 95)⟩,⟨(R u113 Z2623 113),(R (R Z7556 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3620⟩,⟨⟨(R Z718 u80 80),Z5168,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1932,(R (R Z6916 u18 18) u82 82),Z1932,Z1932⟩,⟨(R u127 Z2834 127),Z7839,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3875⟩,⟨⟨Z1076,Z5298,Z1076,Z1076⟩,⟨(R u44 Z2140 44),(R (R (R (R Z7174 u18 18) u24 24) u82 82) u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u127 Z3062 127),Z4297⟩⟩,⟨⟨⟨(R (R (R u4 Z165 4) u12 12) u36 36),Z4534,(R (R (R u4 Z165 4) u12 12) u36 36),(R (R (R u4 Z165 4) u12 12) u36 36)⟩,⟨(R Z1442 u90 90),(R (R Z5544 u36 36) u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R Z2396 u102 102),(R (R Z7279 u18 18) u82 82),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u127 Z3299 127)⟩,⟨⟨Z512,Z5057,Z512,Z512⟩,⟨Z1753,(R (R Z5753 u36 36) u102 102),Z1753,Z1753⟩,⟨Z2681,Z7615,Z2681,Z2681⟩,Z3680⟩,⟨⟨(R u15 Z768 15),Z5197,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1978,Z6993,Z1978,Z1978⟩,Z2891,Z4142⟩,⟨⟨Z1141,(R Z5335 u90 90),Z1141,Z1141⟩,⟨Z2168,(R (R Z7196 u18 18) u82 82),Z2168,Z2168⟩,(R Z3121 u108 108),Z4344⟩⟩,⟨⟨⟨Z247,(R Z4574 u36 36),Z247,Z247⟩,⟨(R Z1495 u95 95),(R Z5569 u90 90),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2527 113),(R (R Z7401 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3451⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z5104 u90 90),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1812,(R Z5779 u36 36),Z1812,Z1812⟩,⟨Z2698,Z7699,Z2698,Z2698⟩,Z3735⟩,⟨⟨Z966,(R (R Z5226 u90 90) u102 102),Z966,Z966⟩,⟨Z2033,Z7032,Z2033,Z2033⟩,(R u113 Z2946 113),Z4190⟩,⟨⟨(R Z1282 u90 90),Z5367,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2193 44),(R (R Z7215 u18 18) u82 82),(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R u126 Z3209 126),(R Z4396 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4458,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1366 u31 31),Z5405,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2327,(R (R Z7245 u18 18) u82 82),Z2327,Z2327⟩,(R u126 Z3229 126)⟩,⟨⟨(R u72 Z383 72),Z4628,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u126 Z1546 126),Z5656,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u113 Z2568 113),(R (R Z7527 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3578⟩,⟨⟨Z693,(R Z5149 u36 36),Z693,Z693⟩,⟨Z1911,Z5863,Z1911,Z1911⟩,⟨Z2769,Z7764,Z2769,Z2769⟩,Z3831⟩,⟨⟨Z1052,(R Z5275 u36 36),Z1052,Z1052⟩,⟨Z2115,Z7098,Z2115,Z2115⟩,(R Z3015 u90 90),(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4506,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1403,(R Z5521 u90 90),Z1403,Z1403⟩,⟨Z2357,(R (R Z7263 u18 18) u82 82),Z2357,Z2357⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z450 65),Z4684,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5722 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),Z7577,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3637⟩,⟨⟨(R Z723 u80 80),Z5175,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1936,(R (R Z6948 u24 24) u88 88),Z1936,Z1936⟩,(R u127 Z2846 127),Z3885⟩,⟨⟨Z1096,Z5308,Z1096,Z1096⟩,⟨Z2146,(R (R Z7180 u18 18) u82 82),Z2146,Z2146⟩,(R u44 Z3085 44),Z4302⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4542,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1465,(R (R Z5548 u36 36) u90 90),Z1465,Z1465⟩,⟨(R (R (R Z2502 u80 80) u108 108) u111 111),(R (R Z7288 u18 18) u82 82),(R (R (R Z2502 u80 80) u108 108) u111 111),(R (R (R Z2502 u80 80) u108 108) u111 111)⟩,Z3324⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5074 u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1762,(R (R Z5757 u36 36) u102 102),Z1762,Z1762⟩,⟨Z2685,Z7627,Z2685,Z2685⟩,Z3686⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5201,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2002 u47 47),Z6999,(R Z2002 u47 47),(R Z2002 u47 47)⟩,Z2902,(R Z4152 u36 36)⟩,⟨⟨Z1168,(R Z5342 u36 36),Z1168,Z1168⟩,⟨Z2172,(R (R (R (R Z7202 u18 18) u24 24) u82 82) u88 88),Z2172,Z2172⟩,(R u63 Z3138 63),Z4354⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z4584 u36 36),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1500,(R Z5574 u90 90),Z1500,Z1500⟩,⟨(R u113 Z2531 113),Z7434,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3458⟩,⟨⟨(R u15 Z621 15),(R Z5109 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1817,(R Z5792 u102 102),Z1817,Z1817⟩,⟨(R u113 Z2727 113),Z7710,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3759⟩,⟨⟨(R u4 Z978 4),(R Z5232 u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u72 Z2063 72),(R (R Z7043 u18 18) u82 82),(R u72 Z2063 72),(R u72 Z2063 72)⟩,(R u113 Z2955 113),Z4206⟩,⟨⟨Z1287,(R Z5374 u36 36),Z1287,Z1287⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7219 u18 18) u82 82),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R u126 Z3213 126),(R Z4406 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4416 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1298,(R Z5379 u36 36),Z1298,Z1298⟩,⟨(R u44 Z2245 44),(R (R Z7225 u18 18) u82 82),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u126 Z3218 126)⟩,⟨⟨(R Z298 u102 102),(R Z4600 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1506,(R Z5584 u90 90),Z1506,Z1506⟩,⟨(R u113 Z2536 113),(R (R Z7492 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3506⟩,⟨⟨(R u79 Z648 79),(R Z5128 u36 36),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1865 u108 108),(R Z5804 u102 102),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2739 113),Z7739,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3764⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z5248 u36 36),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R u72 Z2075 72),(R (R Z7050 u18 18) u82 82),(R u72 Z2075 72),(R u72 Z2075 72)⟩,Z2981,Z4226⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4474 u36 36),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1387,(R (R Z5421 u36 36) u90 90),Z1387,Z1387⟩,⟨(R Z2342 u111 111),(R (R Z7250 u18 18) u82 82),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),Z4654,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88)⟩,⟨(R Z1629 u31 31),(R Z5676 u102 102),(R Z1629 u31 31),(R Z1629 u31 31)⟩,⟨(R u113 Z2575 113),(R (R Z7539 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3613⟩,⟨⟨Z704,(R Z5155 u36 36),Z704,Z704⟩,⟨Z1925,(R (R Z6906 u18 18) u82 82),Z1925,Z1925⟩,⟨(R u126 Z2794 126),Z7799,(R u126 Z2794 126),(R u126 Z2794 126)⟩,Z3854⟩,⟨⟨Z1064,(R Z5282 u102 102),Z1064,Z1064⟩,⟨Z2133,Z7122,Z2133,Z2133⟩,(R u127 Z3045 127),(R Z4278 u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4520 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u76 Z1426 76),(R Z5535 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2377 126),(R (R Z7269 u18 18) u82 82),(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨Z484,Z4702,Z484,Z484⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5730,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2670 u36 36),Z7604,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3647⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z5185,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1942,Z6962,Z1942,Z1942⟩,Z2855,Z4128⟩,⟨⟨Z1122,(R Z5328 u90 90),Z1122,Z1122⟩,⟨(R u44 Z2151 44),(R (R (R (R Z7188 u18 18) u24 24) u82 82) u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3106,Z4326⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4560 u36 36),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1481,(R (R Z5555 u90 90) u102 102),Z1481,Z1481⟩,⟨(R u49 Z2510 49),(R (R Z7308 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3352⟩,⟨⟨(R u79 Z555 79),Z5082,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1788 u36 36),(R Z5765 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2691,Z7674,Z2691,Z2691⟩,Z3699⟩,⟨⟨Z949,Z5206,Z949,Z949⟩,⟨(R Z2024 u111 111),Z7010,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R Z2911 u88 88),Z4168⟩,⟨⟨(R (R Z1179 u88 88) u95 95),(R Z5354 u102 102),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2183 u108 108),(R (R (R (R Z7207 u18 18) u24 24) u82 82) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 (R u126 Z3154 126) 127),(R Z4374 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4432 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1307,(R Z5386 u102 102),Z1307,Z1307⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),(R (R Z7230 u18 18) u82 82),(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,(R u126 Z3222 126)⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z4606 u102 102),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1514,(R (R Z5608 u36 36) u102 102),Z1514,Z1514⟩,⟨Z2541,(R (R Z7501 u24 24) u88 88),Z2541,Z2541⟩,Z3528⟩,⟨⟨(R u79 Z660 79),(R Z5138 u36 36),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5812 u102 102),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2750,Z7744,Z2750,Z2750⟩,Z3799⟩,⟨⟨Z1023,(R (R Z5268 u36 36) u102 102),Z1023,Z1023⟩,⟨Z2084,(R (R Z7083 u24 24) u88 88),Z2084,Z2084⟩,(R u126 Z2992 126),Z4238⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4488,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1393 u95 95),Z5462,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2347 u111 111),(R (R Z7255 u18 18) u82 82),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z434 65),Z4664,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u95 95),(R Z5711 u36 36),(R (R (R Z1653 u80 80) u88 88) u95 95),(R (R (R Z1653 u80 80) u88 88) u95 95)⟩,⟨(R u49 Z2610 49),(R (R Z7548 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3617⟩,⟨⟨Z715,(R Z5161 u102 102),Z715,Z715⟩,⟨Z1929,(R (R Z6910 u18 18) u82 82),Z1929,Z1929⟩,⟨(R u63 Z2814 63),Z7807,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3864⟩,⟨⟨Z1072,Z5292,Z1072,Z1072⟩,⟨(R u44 Z2137 44),Z7151,(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R u127 Z3056 127),Z4290⟩⟩,⟨⟨⟨(R (R (R u4 Z162 4) u8 8) u12 12),Z4528,(R (R (R u4 Z162 4) u8 8) u12 12),(R (R (R u4 Z162 4) u8 8) u12 12)⟩,⟨(R u76 Z1437 76),(R Z5540 u90 90),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u126 Z2386 126),(R (R Z7274 u18 18) u82 82),(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u76 Z498 76),Z4714,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R Z1736 u36 36),Z5740,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2678,Z7611,Z2678,Z2678⟩,Z3671⟩,⟨⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R Z5194 u90 90),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨Z1948,Z6986,Z1948,Z1948⟩,(R Z2884 u24 24),(R Z4136 u90 90)⟩,⟨⟨(R Z1127 u82 82),(R Z5332 u90 90),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2155,(R (R Z7192 u18 18) u82 82),Z2155,Z2155⟩,(R Z3118 u108 108),Z4338⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4566 u36 36),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1492,(R Z5566 u90 90),Z1492,Z1492⟩,⟨(R u49 Z2524 49),(R (R Z7316 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3403⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),Z5095,(R (R u76 (R Z612 u68 68) 76) u80 80),(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨Z1800,(R Z5772 u36 36),Z1800,Z1800⟩,⟨Z2695,Z7693,Z2695,Z2695⟩,Z3729⟩,⟨⟨Z963,(R Z5223 u90 90),Z963,Z963⟩,⟨(R Z2029 u111 111),Z7020,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u49 Z2932 49),Z4178⟩,⟨⟨Z1238,(R Z5363 u36 36),Z1238,Z1238⟩,⟨(R Z2188 u108 108),(R (R (R (R Z7212 u18 18) u24 24) u82 82) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 Z3165 127),(R (R Z4388 u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4452,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1355,Z5399,Z1355,Z1355⟩,⟨(R Z2317 u47 47),(R (R Z7238 u18 18) u82 82),(R Z2317 u47 47),(R Z2317 u47 47)⟩,(R u126 Z3226 126)⟩,⟨⟨(R u79 Z343 79),(R Z4612 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u126 Z1536 126),Z5647,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u49 Z2546 49),(R (R Z7521 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3566⟩,⟨⟨Z685,Z5144,Z685,Z685⟩,⟨Z1893,Z5843,Z1893,Z1893⟩,⟨Z2763,Z7755,Z2763,Z2763⟩,Z3828⟩,⟨⟨Z1046,(R Z5272 u36 36),Z1046,Z1046⟩,⟨Z2108,(R (R Z7089 u24 24) u88 88),Z2108,Z2108⟩,(R u126 Z3003 126),Z4246⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4498,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1398,Z5488,Z1398,Z1398⟩,⟨Z2352,(R (R Z7259 u18 18) u82 82),Z2352,Z2352⟩,Z3264⟩,⟨⟨(R u65 Z446 65),Z4678,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1659,(R Z5718 u102 102),Z1659,Z1659⟩,⟨(R u113 Z2624 113),(R (R Z7562 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3632⟩,⟨⟨(R Z719 u80 80),Z5170,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1933,Z6919,Z1933,Z1933⟩,⟨(R u127 Z2837 127),Z7842,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3880⟩,⟨⟨Z1084,Z5299,Z1084,Z1084⟩,⟨Z2141,(R (R Z7176 u18 18) u82 82),Z2141,Z2141⟩,(R u127 Z3063 127),Z4298⟩⟩,⟨⟨⟨(R (R (R (R u4 Z166 4) u8 8) u12 12) u36 36),Z4536,(R (R (R (R u4 Z166 4) u8 8) u12 12) u36 36),(R (R (R (R u4 Z166 4) u8 8) u12 12) u36 36)⟩,⟨Z1447,(R (R Z5545 u36 36) u90 90),Z1447,Z1447⟩,⟨Z2454,(R (R Z7280 u18 18) u82 82),Z2454,Z2454⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z524 15),(R Z5059 u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1759 u102 102),(R (R Z5754 u36 36) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2682,Z7617,Z2682,Z2682⟩,Z3682⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5198 u36 36),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1990,Z6994,Z1990,Z1990⟩,Z2896,Z4144⟩,⟨⟨Z1142,(R Z5336 u90 90),Z1142,Z1142⟩,⟨Z2169,(R (R Z7198 u18 18) u82 82),Z2169,Z2169⟩,(R Z3122 u108 108),Z4346⟩⟩,⟨⟨⟨Z264,(R Z4576 u36 36),Z264,Z264⟩,⟨(R Z1496 u95 95),(R Z5570 u90 90),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2528 113),(R (R Z7403 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3452⟩,⟨⟨(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),(R (R Z5105 u36 36) u90 90),(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108)⟩,⟨Z1813,(R Z5783 u36 36),Z1813,Z1813⟩,⟨Z2699,Z7704,Z2699,Z2699⟩,Z3738⟩,⟨⟨Z967,(R Z5227 u90 90),Z967,Z967⟩,⟨Z2038,(R (R (R (R Z7039 u18 18) u24 24) u82 82) u88 88),Z2038,Z2038⟩,(R u113 Z2947 113),Z4194⟩,⟨⟨(R Z1283 u90 90),Z5369,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2198 44),(R (R Z7216 u18 18) u82 82),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u126 Z3210 126),(R Z4398 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4460,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1369,Z5406,Z1369,Z1369⟩,⟨Z2330,(R (R Z7246 u18 18) u82 82),Z2330,Z2330⟩,(R u63 Z3232 63)⟩,⟨⟨(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),Z4634,(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88)⟩,⟨(R Z1547 u90 90),Z5659,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2569 113),(R (R Z7529 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3579⟩,⟨⟨Z694,(R Z5150 u36 36),Z694,Z694⟩,⟨(R Z1918 u102 102),Z5864,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2772,Z7765,Z2772,Z2772⟩,Z3832⟩,⟨⟨Z1053,(R Z5277 u102 102),Z1053,Z1053⟩,⟨Z2116,Z7099,Z2116,Z2116⟩,Z3018,(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4508,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1405,(R (R Z5522 u36 36) u90 90),Z1405,Z1405⟩,⟨Z2359,(R (R Z7264 u18 18) u82 82),Z2359,Z2359⟩,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z452 65),Z4688,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5723 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),Z7588,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3639⟩,⟨⟨(R u15 Z726 15),Z5178,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1937,(R (R Z6949 u24 24) u88 88),Z1937,Z1937⟩,(R u127 Z2847 127),Z3886⟩,⟨⟨(R (R Z1098 u18 18) u24 24),(R Z5313 u90 90),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u44 Z2147 44),(R (R Z7181 u18 18) u82 82),(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u44 Z3087 44),Z4306⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4544,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1470 u31 31),(R (R Z5549 u36 36) u90 90),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u111 111),(R (R Z7290 u18 18) u82 82),(R (R (R Z2503 u80 80) u108 108) u111 111),(R (R (R Z2503 u80 80) u108 108) u111 111)⟩,Z3325⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5076,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1763 u102 102),(R (R Z5758 u36 36) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2686,Z7629,Z2686,Z2686⟩,Z3688⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5202,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2004,Z7000,Z2004,Z2004⟩,(R Z2907 u88 88),(R Z4154 u102 102)⟩,⟨⟨Z1171,(R Z5343 u102 102),Z1171,Z1171⟩,⟨Z2179,(R (R (R (R Z7203 u18 18) u24 24) u82 82) u88 88),Z2179,Z2179⟩,(R u63 Z3140 63),Z4356⟩⟩,⟨⟨⟨(R u72 Z276 72),(R Z4590 u102 102),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1501,(R Z5577 u90 90),Z1501,Z1501⟩,⟨(R u113 Z2532 113),Z7438,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3460⟩,⟨⟨(R u15 Z622 15),(R Z5110 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1845,(R Z5797 u102 102),Z1845,Z1845⟩,⟨(R u113 Z2731 113),Z7722,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3760⟩,⟨⟨Z979,(R Z5233 u90 90),Z979,Z979⟩,⟨(R u72 Z2065 72),(R (R Z7044 u18 18) u82 82),(R u72 Z2065 72),(R u72 Z2065 72)⟩,(R u113 Z2956 113),Z4210⟩,⟨⟨Z1289,(R Z5375 u36 36),Z1289,Z1289⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z7220 u18 18) u82 82),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R u126 Z3214 126),(R Z4408 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4424,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1300,(R Z5380 u36 36),Z1300,Z1300⟩,⟨(R u44 Z2248 44),(R (R Z7226 u18 18) u82 82),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u126 Z3219 126)⟩,⟨⟨Z300,(R Z4602 u102 102),Z300,Z300⟩,⟨Z1508,(R Z5598 u36 36),Z1508,Z1508⟩,⟨(R u113 Z2537 113),(R (R Z7494 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3517⟩,⟨⟨(R u79 Z656 79),(R Z5129 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5807 u102 102),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2743 113),Z7740,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3773⟩,⟨⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z5258 u36 36),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R u72 Z2076 72),(R (R Z7051 u18 18) u82 82),(R u72 Z2076 72),(R u72 Z2076 72)⟩,(R Z2986 u62 62),Z4230⟩⟩,⟨⟨⟨Z35,(R Z4478 u102 102),Z35,Z35⟩,⟨(R Z1388 u95 95),(R Z5429 u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2343 u111 111),(R (R Z7251 u18 18) u82 82),(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u1 Z415 1),Z4656,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1630 u24 24) u31 31),Z5702,(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R Z2593 u82 82),(R (R Z7542 u24 24) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3614⟩,⟨⟨Z705,(R Z5158 u102 102),Z705,Z705⟩,⟨Z1926,(R (R Z6907 u18 18) u82 82),Z1926,Z1926⟩,⟨(R u126 Z2797 126),Z7801,(R u126 Z2797 126),(R u126 Z2797 126)⟩,Z3858⟩,⟨⟨Z1065,(R Z5283 u102 102),Z1065,Z1065⟩,⟨Z2134,Z7131,Z2134,Z2134⟩,(R u127 Z3049 127),Z4282⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4522,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u76 Z1428 76),(R Z5536 u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u126 Z2380 126),(R (R Z7270 u18 18) u82 82),(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u76 Z486 76),Z4704,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1712,Z5733,Z1712,Z1712⟩,⟨(R Z2671 u36 36),Z7605,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3651⟩,⟨⟨(R u79 Z747 79),Z5187,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1943,Z6982,Z1943,Z1943⟩,Z2859,Z4130⟩,⟨⟨(R (R Z1123 u82 82) u88 88),(R Z5329 u90 90),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u44 Z2152 44),(R (R Z7189 u18 18) u82 82),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3110,Z4328⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4561 u36 36),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1482,(R (R Z5557 u90 90) u102 102),Z1482,Z1482⟩,⟨(R u49 Z2515 49),(R (R Z7309 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3355⟩,⟨⟨(R u79 Z556 79),Z5084,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1789 u36 36),(R Z5768 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2692,Z7688,Z2692,Z2692⟩,Z3703⟩,⟨⟨Z950,(R Z5208 u90 90),Z950,Z950⟩,⟨(R Z2025 u111 111),Z7012,(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z2912,Z4172⟩,⟨⟨(R (R Z1180 u88 88) u95 95),Z5356,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R Z2184 u108 108),(R (R (R (R Z7208 u18 18) u24 24) u82 82) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3162 127),(R Z4378 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4434 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1311,(R Z5387 u102 102),Z1311,Z1311⟩,⟨Z2295,(R (R Z7235 u18 18) u82 82),Z2295,Z2295⟩,(R u126 Z3223 126)⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R Z4607 u102 102),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1517,(R Z5610 u36 36),Z1517,Z1517⟩,⟨(R u49 Z2542 49),(R (R Z7511 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3536⟩,⟨⟨Z669,(R Z5139 u102 102),Z669,Z669⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5814 u102 102),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2753,Z7746,Z2753,Z2753⟩,Z3800⟩,⟨⟨Z1025,(R Z5269 u36 36),Z1025,Z1025⟩,⟨Z2104,(R (R Z7084 u24 24) u88 88),Z2104,Z2104⟩,Z2994,Z4240⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4490,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1394,(R (R Z5464 u36 36) u102 102),Z1394,Z1394⟩,⟨Z2348,(R (R Z7256 u18 18) u82 82),Z2348,Z2348⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z437 65),Z4668,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1655 u80 80) u95 95),(R Z5713 u36 36),(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,⟨(R u113 Z2621 113),(R (R Z7550 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3618⟩,⟨⟨Z716,(R Z5163 u102 102),Z716,Z716⟩,⟨Z1930,(R (R Z6911 u18 18) u82 82),Z1930,Z1930⟩,⟨(R u63 Z2815 63),Z7813,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3866⟩,⟨⟨Z1074,Z5294,Z1074,Z1074⟩,⟨(R u44 Z2138 44),Z7159,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u127 Z3057 127),Z4292⟩⟩,⟨⟨⟨(R (R (R (R u4 Z163 4) u8 8) u12 12) u36 36),Z4530,(R (R (R (R u4 Z163 4) u8 8) u12 12) u36 36),(R (R (R (R u4 Z163 4) u8 8) u12 12) u36 36)⟩,⟨(R u76 Z1439 76),(R (R (R Z5542 u36 36) u90 90) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2390 126),(R (R Z7276 u18 18) u82 82),(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u76 Z500 76),Z4716,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1737,Z5743,Z1737,Z1737⟩,⟨Z2679,Z7612,Z2679,Z2679⟩,Z3672⟩,⟨⟨(R u15 Z761 15),Z5195,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1950,Z6990,Z1950,Z1950⟩,Z2886,Z4138⟩,⟨⟨(R (R Z1128 u82 82) u88 88),(R Z5333 u90 90),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2156,(R (R Z7193 u18 18) u82 82),Z2156,Z2156⟩,Z3119,Z4340⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4568 u36 36),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1493,(R Z5567 u90 90),Z1493,Z1493⟩,⟨(R u113 Z2525 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3418⟩,⟨⟨(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),Z5100,(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108)⟩,⟨Z1801,(R Z5775 u36 36),Z1801,Z1801⟩,⟨Z2696,Z7695,Z2696,Z2696⟩,Z3730⟩,⟨⟨Z964,(R Z5224 u90 90),Z964,Z964⟩,⟨Z2030,Z7025,Z2030,Z2030⟩,(R u113 Z2940 113),Z4180⟩,⟨⟨Z1239,(R Z5364 u102 102),Z1239,Z1239⟩,⟨Z2189,(R (R (R (R Z7213 u18 18) u24 24) u82 82) u88 88),Z2189,Z2189⟩,(R u127 Z3166 127),(R Z4392 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4454,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1356,Z5401,Z1356,Z1356⟩,⟨(R Z2319 u47 47),(R (R Z7239 u18 18) u82 82),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u126 Z3227 126)⟩,⟨⟨(R u79 Z344 79),(R Z4616 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u126 Z1541 126),(R Z5653 u36 36),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u49 Z2547 49),(R (R Z7523 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3572⟩,⟨⟨Z688,Z5146,Z688,Z688⟩,⟨Z1894,Z5847,Z1894,Z1894⟩,⟨Z2765,Z7757,Z2765,Z2765⟩,Z3829⟩,⟨⟨Z1048,(R Z5273 u36 36),Z1048,Z1048⟩,⟨Z2110,(R (R Z7091 u24 24) u88 88),Z2110,Z2110⟩,Z3005,Z4248⟩⟩,⟨⟨⟨Z88,Z4500,Z88,Z88⟩,⟨Z1399,Z5490,Z1399,Z1399⟩,⟨Z2353,(R (R Z7261 u18 18) u82 82),Z2353,Z2353⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z447 65),Z4680,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5719 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),(R (R Z7563 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3633⟩,⟨⟨(R Z720 u80 80),Z5173,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1934,(R (R Z6932 u24 24) u88 88),Z1934,Z1934⟩,(R u127 Z2840 127),Z3881⟩,⟨⟨Z1085,Z5301,Z1085,Z1085⟩,⟨Z2144,(R (R Z7177 u18 18) u82 82),Z2144,Z2144⟩,Z3068,Z4299⟩⟩,⟨⟨⟨(R (R (R (R u4 Z167 4) u8 8) u12 12) u36 36),Z4538,(R (R (R (R u4 Z167 4) u8 8) u12 12) u36 36),(R (R (R (R u4 Z167 4) u8 8) u12 12) u36 36)⟩,⟨Z1454,(R (R Z5546 u36 36) u90 90),Z1454,Z1454⟩,⟨(R Z2478 u47 47),(R (R Z7281 u18 18) u82 82),(R Z2478 u47 47),(R Z2478 u47 47)⟩,Z3317⟩,⟨⟨(R u15 Z531 15),(R Z5063 u36 36),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1760 u102 102),(R (R Z5755 u36 36) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2683,Z7619,Z2683,Z2683⟩,Z3683⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5199 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1998 u47 47),Z6995,(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z2897,Z4146⟩,⟨⟨(R (R Z1153 u24 24) u31 31),(R Z5338 u90 90),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2170,(R (R Z7199 u18 18) u82 82),Z2170,Z2170⟩,(R Z3123 u108 108),Z4348⟩⟩,⟨⟨⟨Z265,(R Z4580 u36 36),Z265,Z265⟩,⟨(R Z1497 u95 95),(R Z5572 u90 90),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2529 113),(R (R Z7407 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3454⟩,⟨⟨(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108),(R (R Z5106 u90 90) u102 102),(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108)⟩,⟨Z1814,(R Z5784 u36 36),Z1814,Z1814⟩,⟨(R u49 Z2707 49),Z7706,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3756⟩,⟨⟨Z969,(R Z5230 u90 90),Z969,Z969⟩,⟨Z2044,(R (R Z7040 u18 18) u82 82),Z2044,Z2044⟩,(R u113 Z2952 113),(R Z4198 u90 90)⟩,⟨⟨(R Z1285 u90 90),Z5371,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2229,(R (R Z7217 u18 18) u82 82),Z2229,Z2229⟩,(R u126 Z3211 126),(R Z4400 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4464,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1375,Z5408,Z1375,Z1375⟩,⟨Z2331,(R (R Z7247 u18 18) u82 82),Z2331,Z2331⟩,(R u63 Z3234 63)⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z4636,(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1606,Z5661,Z1606,Z1606⟩,⟨(R u113 Z2570 113),(R (R Z7530 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3589⟩,⟨⟨Z695,(R Z5152 u36 36),Z695,Z695⟩,⟨(R Z1919 u102 102),Z5869,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 Z2781 126),Z7768,(R u126 Z2781 126),(R u126 Z2781 126)⟩,Z3842⟩,⟨⟨Z1057,(R Z5278 u102 102),Z1057,Z1057⟩,⟨Z2125,Z7100,Z2125,Z2125⟩,(R u63 Z3024 63),Z4266⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4514 u36 36),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1407,(R Z5530 u90 90),Z1407,Z1407⟩,⟨Z2361,(R (R Z7265 u18 18) u82 82),Z2361,Z2361⟩,(R u63 Z3273 63)⟩,⟨⟨Z459,Z4694,Z459,Z459⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5725,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),Z7591,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3641⟩,⟨⟨(R u15 Z728 15),Z5180,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1938,(R (R Z6951 u24 24) u88 88),Z1938,Z1938⟩,(R u127 Z2849 127),Z3930⟩,⟨⟨Z1110,(R Z5317 u36 36),Z1110,Z1110⟩,⟨(R u44 Z2148 44),(R (R Z7185 u18 18) u82 82),(R u44 Z2148 44),(R u44 Z2148 44)⟩,(R u44 Z3091 44),(R Z4314 u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4546,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1471 u31 31),(R (R Z5552 u90 90) u102 102),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R Z2504 u80 80) u111 111),(R (R Z7291 u18 18) u82 82),(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,Z3327⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5078 u36 36),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1765,(R (R Z5759 u36 36) u102 102),Z1765,Z1765⟩,⟨Z2687,Z7640,Z2687,Z2687⟩,Z3690⟩,⟨⟨Z917,Z5203,Z917,Z917⟩,⟨Z2006,Z7001,Z2006,Z2006⟩,(R Z2908 u88 88),(R Z4156 u102 102)⟩,⟨⟨Z1174,Z5348,Z1174,Z1174⟩,⟨Z2180,(R (R (R (R Z7204 u18 18) u24 24) u82 82) u88 88),Z2180,Z2180⟩,(R u127 (R u126 Z3151 126) 127),Z4358⟩⟩,⟨⟨⟨(R u72 Z284 72),(R Z4592 u102 102),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1502,(R Z5579 u90 90),Z1502,Z1502⟩,⟨(R u113 Z2533 113),Z7464,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3462⟩,⟨⟨(R u15 Z634 15),(R Z5111 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1847,(R Z5798 u102 102),Z1847,Z1847⟩,⟨(R u113 Z2732 113),Z7728,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3761⟩,⟨⟨(R u4 Z980 4),Z5236,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u72 Z2066 72),(R (R Z7045 u18 18) u82 82),(R u72 Z2066 72),(R u72 Z2066 72)⟩,(R u113 Z2958 113),(R Z4214 u36 36)⟩,⟨⟨Z1292,(R Z5376 u36 36),Z1292,Z1292⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z7221 u18 18) u82 82),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R u126 Z3215 126),(R Z4410 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4426,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1301,(R Z5383 u102 102),Z1301,Z1301⟩,⟨(R u44 Z2254 44),(R (R Z7227 u18 18) u82 82),(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u126 Z3220 126)⟩,⟨⟨(R u15 Z320 15),(R Z4604 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1511,Z5604,Z1511,Z1511⟩,⟨(R u113 Z2538 113),(R (R Z7495 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3524⟩,⟨⟨(R u79 Z657 79),Z5134,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1867 u68 68),(R Z5809 u102 102),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2744 113),Z7741,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3774⟩,⟨⟨(R (R Z1021 u68 68) u88 88),(R Z5259 u102 102),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R Z2077 u102 102),(R (R Z7052 u18 18) u82 82),(R Z2077 u102 102),(R Z2077 u102 102)⟩,Z2989,Z4232⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4482,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1390 u95 95),Z5457,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2344 u111 111),(R (R Z7253 u18 18) u82 82),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u1 Z426 1),Z4658,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1631 u24 24) u31 31),(R (R Z5708 u36 36) u102 102),(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,⟨(R u49 Z2597 49),(R (R Z7544 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3615⟩,⟨⟨Z706,(R Z5159 u102 102),Z706,Z706⟩,⟨Z1927,(R (R Z6908 u18 18) u82 82),Z1927,Z1927⟩,⟨(R Z2802 u102 102),Z7804,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3860⟩,⟨⟨Z1070,Z5288,Z1070,Z1070⟩,⟨Z2135,Z7133,Z2135,Z2135⟩,(R u127 Z3050 127),Z4286⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4524,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1429,(R Z5538 u90 90),Z1429,Z1429⟩,⟨Z2381,(R (R Z7271 u18 18) u82 82),Z2381,Z2381⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u76 Z489 76),Z4710,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1734 u36 36),Z5734,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2672 u36 36),Z7606,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3661⟩,⟨⟨(R u79 Z748 79),Z5188,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1944,Z6983,Z1944,Z1944⟩,Z2880,Z4132⟩,⟨⟨(R (R Z1124 u82 82) u88 88),(R (R Z5330 u36 36) u90 90),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2153,(R (R Z7190 u18 18) u82 82),Z2153,Z2153⟩,Z3112,(R Z4330 u36 36)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4562 u36 36),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1483,(R Z5562 u90 90),Z1483,Z1483⟩,⟨(R u49 Z2518 49),(R (R Z7311 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3357⟩,⟨⟨(R u79 Z557 79),Z5086,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1798,(R Z5770 u36 36),Z1798,Z1798⟩,⟨Z2693,Z7689,Z2693,Z2693⟩,Z3704⟩,⟨⟨Z953,(R Z5212 u36 36),Z953,Z953⟩,⟨(R Z2027 u111 111),Z7014,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u49 Z2920 49),Z4174⟩,⟨⟨Z1235,Z5359,Z1235,Z1235⟩,⟨(R Z2185 u108 108),(R (R (R (R Z7209 u18 18) u24 24) u82 82) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 Z3163 127),(R Z4380 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4444,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1314 u18 18),(R Z5388 u102 102),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2300,(R (R Z7236 u18 18) u82 82),Z2300,Z2300⟩,(R u126 Z3224 126)⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R Z4608 u102 102),(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨(R u126 Z1530 126),(R Z5615 u36 36),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u49 Z2543 49),(R (R Z7514 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3538⟩,⟨⟨Z671,Z5141,Z671,Z671⟩,⟨Z1871,Z5819,Z1871,Z1871⟩,⟨Z2756,Z7752,Z2756,Z2756⟩,Z3823⟩,⟨⟨Z1044,(R Z5270 u36 36),Z1044,Z1044⟩,⟨Z2105,(R (R Z7085 u24 24) u88 88),Z2105,Z2105⟩,(R u126 Z2997 126),Z4242⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4492,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1395,(R Z5466 u36 36),Z1395,Z1395⟩,⟨Z2349,(R (R Z7257 u18 18) u82 82),Z2349,Z2349⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z440 65),Z4674,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u95 95),(R Z5715 u36 36),(R (R (R Z1656 u80 80) u88 88) u95 95),(R (R (R Z1656 u80 80) u88 88) u95 95)⟩,⟨(R u113 Z2622 113),(R (R Z7555 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3619⟩,⟨⟨Z717,Z5165,Z717,Z717⟩,⟨Z1931,(R (R Z6915 u18 18) u82 82),Z1931,Z1931⟩,⟨(R u63 Z2826 63),Z7832,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3868⟩,⟨⟨Z1075,Z5296,Z1075,Z1075⟩,⟨(R u44 Z2139 44),(R (R Z7173 u18 18) u82 82),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u127 Z3061 127),Z4294⟩⟩,⟨⟨⟨(R (R (R u4 Z164 4) u8 8) u36 36),Z4532,(R (R (R u4 Z164 4) u8 8) u36 36),(R (R (R u4 Z164 4) u8 8) u36 36)⟩,⟨(R u76 Z1440 76),(R (R Z5543 u36 36) u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u126 Z2393 126),(R (R Z7277 u18 18) u82 82),(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R u127 Z3298 127)⟩,⟨⟨(R Z510 u90 90),Z4724,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1752,Z5747,Z1752,Z1752⟩,⟨Z2680,Z7614,Z2680,Z2680⟩,Z3675⟩,⟨⟨(R u15 Z762 15),Z5196,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1977,Z6992,Z1977,Z1977⟩,Z2888,Z4140⟩,⟨⟨Z1129,(R Z5334 u90 90),Z1129,Z1129⟩,⟨Z2167,(R (R Z7195 u18 18) u82 82),Z2167,Z2167⟩,(R Z3120 u108 108),Z4342⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4572 u36 36),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1494 u95 95),(R Z5568 u90 90),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2526 113),(R (R Z7400 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3420⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R Z5103 u90 90),(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1809,(R Z5777 u36 36),Z1809,Z1809⟩,⟨Z2697,Z7697,Z2697,Z2697⟩,Z3733⟩,⟨⟨Z965,(R (R Z5225 u36 36) u90 90),Z965,Z965⟩,⟨Z2032,Z7026,Z2032,Z2032⟩,(R u113 Z2943 113),Z4184⟩,⟨⟨Z1274,Z5366,Z1274,Z1274⟩,⟨(R u44 Z2191 44),(R (R (R (R Z7214 u18 18) u24 24) u82 82) u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u126 Z3208 126),(R Z4394 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4456,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1364 u31 31),Z5404,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2326,(R (R Z7240 u18 18) u82 82),Z2326,Z2326⟩,(R u126 Z3228 126)⟩,⟨⟨(R u79 Z346 79),Z4624,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u126 Z1542 126),(R Z5654 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u49 Z2549 49),(R (R Z7524 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3575⟩,⟨⟨Z692,(R (R Z5148 u36 36) u102 102),Z692,Z692⟩,⟨Z1896,Z5854,Z1896,Z1896⟩,⟨Z2766,Z7758,Z2766,Z2766⟩,Z3830⟩,⟨⟨Z1051,(R Z5274 u36 36),Z1051,Z1051⟩,⟨Z2112,(R (R Z7094 u24 24) u88 88),Z2112,Z2112⟩,(R u126 Z3008 126),Z4254⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4502,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1401,(R Z5510 u90 90),Z1401,Z1401⟩,⟨Z2355,(R (R Z7262 u18 18) u82 82),Z2355,Z2355⟩,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z449 65),Z4682,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5721 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),Z7567,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3635⟩,⟨⟨(R Z721 u80 80),Z5174,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1935,Z6939,Z1935,Z1935⟩,(R u127 Z2841 127),Z3882⟩,⟨⟨Z1086,Z5307,Z1086,Z1086⟩,⟨Z2145,(R (R Z7179 u18 18) u82 82),Z2145,Z2145⟩,Z3071,Z4300⟩⟩,⟨⟨⟨Z194,Z4540,Z194,Z194⟩,⟨Z1464,(R (R Z5547 u36 36) u90 90),Z1464,Z1464⟩,⟨Z2494,(R (R Z7282 u18 18) u82 82),Z2494,Z2494⟩,Z3320⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5064 u102 102),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1761 u102 102),(R (R Z5756 u36 36) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2684,Z7622,Z2684,Z2684⟩,Z3684⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5200,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2001 u47 47),Z6997,(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z2899,Z4148⟩,⟨⟨(R (R Z1154 u24 24) u31 31),Z5341,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2171,(R (R Z7201 u18 18) u82 82),Z2171,Z2171⟩,Z3124,Z4350⟩⟩,⟨⟨⟨Z267,(R Z4582 u36 36),Z267,Z267⟩,⟨(R Z1499 u95 95),(R Z5573 u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2530 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3456⟩,⟨⟨Z618,(R Z5108 u90 90),Z618,Z618⟩,⟨Z1815,(R Z5786 u36 36),Z1815,Z1815⟩,⟨(R u49 Z2719 49),Z7708,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3758⟩,⟨⟨Z970,(R Z5231 u90 90),Z970,Z970⟩,⟨(R (R Z2053 u8 8) u36 36),(R (R Z7042 u18 18) u82 82),(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,(R u113 Z2953 113),Z4202⟩,⟨⟨(R Z1286 u90 90),(R (R Z5373 u36 36) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7218 u18 18) u82 82),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R u126 Z3212 126),(R Z4404 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4470,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1376,Z5412,Z1376,Z1376⟩,⟨Z2339,(R (R Z7248 u18 18) u82 82),Z2339,Z2339⟩,(R u63 Z3238 63)⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4644,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R (R Z1627 u24 24) u31 31),(R (R Z5663 u36 36) u102 102),(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,⟨(R u113 Z2572 113),(R (R Z7532 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3591⟩,⟨⟨Z702,(R Z5153 u36 36),Z702,Z702⟩,⟨(R Z1920 u102 102),(R (R Z6887 u24 24) u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u126 Z2788 126),Z7772,(R u126 Z2788 126),(R u126 Z2788 126)⟩,Z3847⟩,⟨⟨Z1058,(R Z5279 u102 102),Z1058,Z1058⟩,⟨Z2128,Z7118,Z2128,Z2128⟩,(R u63 Z3025 63),Z4270⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4516 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1409,(R (R Z5532 u36 36) u90 90),Z1409,Z1409⟩,⟨Z2363,(R (R Z7266 u18 18) u82 82),Z2363,Z2363⟩,(R u63 Z3274 63)⟩,⟨⟨Z478,Z4696,Z478,Z478⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5728,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,Z7597,Z2647,Z2647⟩,Z3644⟩,⟨⟨(R u15 Z731 15),Z5183,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1940,(R (R Z6955 u24 24) u88 88),Z1940,Z1940⟩,(R u127 Z2850 127),Z4122⟩,⟨⟨Z1111,(R Z5318 u102 102),Z1111,Z1111⟩,⟨(R u44 Z2149 44),(R (R Z7186 u18 18) u82 82),(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3093,Z4318⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4554 u36 36) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1478,(R (R Z5553 u90 90) u102 102),Z1478,Z1478⟩,⟨(R (R (R Z2505 u80 80) u108 108) u111 111),(R (R Z7292 u18 18) u82 82),(R (R (R Z2505 u80 80) u108 108) u111 111),(R (R (R Z2505 u80 80) u108 108) u111 111)⟩,Z3328⟩,⟨⟨(R u79 Z550 79),(R Z5079 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1783,(R Z5761 u36 36),Z1783,Z1783⟩,⟨Z2689,Z7642,Z2689,Z2689⟩,Z3691⟩,⟨⟨Z922,Z5204,Z922,Z922⟩,⟨Z2007,Z7007,Z2007,Z2007⟩,(R Z2909 u88 88),Z4160⟩,⟨⟨(R (R Z1176 u88 88) u95 95),Z5350,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2181,(R (R (R (R Z7205 u18 18) u24 24) u82 82) u88 88),Z2181,Z2181⟩,(R u127 (R u126 Z3152 126) 127),Z4362⟩⟩,⟨⟨⟨(R u72 Z285 72),(R Z4593 u102 102),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1503,(R Z5581 u90 90),Z1503,Z1503⟩,⟨(R u113 Z2534 113),(R (R Z7490 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3465⟩,⟨⟨(R u79 Z646 79),(R Z5113 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1850,(R Z5802 u102 102),Z1850,Z1850⟩,⟨(R u113 Z2733 113),Z7731,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3762⟩,⟨⟨(R u4 Z990 4),(R Z5237 u36 36),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2073,(R (R Z7046 u18 18) u82 82),Z2073,Z2073⟩,Z2961,(R Z4216 u36 36)⟩,⟨⟨Z1294,(R Z5377 u36 36),Z1294,Z1294⟩,⟨(R Z2241 u111 111),(R (R Z7223 u18 18) u82 82),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u126 Z3216 126),(R Z4412 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22455 ok22455)
