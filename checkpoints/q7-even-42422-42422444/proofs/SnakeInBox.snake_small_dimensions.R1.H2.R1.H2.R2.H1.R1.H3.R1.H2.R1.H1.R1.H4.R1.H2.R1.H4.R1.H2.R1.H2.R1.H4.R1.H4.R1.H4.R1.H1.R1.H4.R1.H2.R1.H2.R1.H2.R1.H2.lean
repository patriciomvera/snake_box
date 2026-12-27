import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s33446 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864774700399067160) (lf 90117) (lf 90117)) (node (lf 8117414157133615939732) (lf 7822338320538517733428) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11732417495893667069982) (lf 6051162634893771505672) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1603336999258325028) (lf 747687704002871332) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 352267) (lf 128651921129578) (lf 352267) (lf 352267)) (node (lf 10847144907794593103878) (lf 102262635036730) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 5903624713299868942348) (lf 1630279) (lf 1630279)) (node (lf 16510599358) (lf 891813888671662136) (lf 16510599358) (lf 16510599358))) (node (node (lf 46731190542357) (lf 1053925883742339096) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449600047) (lf 6845890632) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 7305604288900155785236) (lf 14966972619) (lf 14966972619)) (lf 3211559)) (node (node (lf 31338296188937) (lf 819749698234925100) (lf 31338296188937) (lf 31338296188937)) (node (lf 135802505322647) (lf 1103483072902791176) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882121) (lf 891795194289455126) (lf 66526426882121) (lf 66526426882121)) (lf 3490133))) (node (node (node (lf 1204359) (lf 963864887317676076) (lf 1204359) (lf 1204359)) (node (lf 35736342732825) (lf 98964100350004) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592289) (lf 666607519023661064) (lf 4362592289) (lf 4362592289)) (node (lf 15772237994) (lf 7305676356389798494246) (lf 15772237994) (lf 15772237994))) (node (node (lf 774704907479523460) (lf 7084360455804573614104) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1515657) (lf 963875879145504832) (lf 1515657) (lf 1515657)) (node (lf 48933166948361) (lf 675616913140924428) (lf 48933166948361) (lf 48933166948361)) (lf 3178761)) (node (node (lf 99516071190661) (lf 8633895967397272535068) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282405043) (lf 1053954470105055308) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 6272640663966070390804) (lf 14430134419) (lf 14430134419)) (lf 3244337)) (node (node (lf 720660063086346376) (lf 8633995055385167888428) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 66524816023605) (lf 1103489670912180246) (lf 66524816023605) (lf 66524816023605)) (node (lf 52232909840411) (lf 7305649328194964455450) (lf 52232909840411) (lf 52232909840411)) (lf 3277151))) (node (node (node (lf 9463472261) (lf 102263642062906) (lf 9463472261) (lf 9463472261)) (node (lf 1335331) (lf 864791190858891318) (lf 1335331) (lf 1335331)) (node (lf 5033730115) (lf 7305631303900850290696) (lf 5033730115) (lf 5033730115)) (node (lf 2007267) (lf 8191246172719034187814) (lf 2007267) (lf 2007267))) (node (node (lf 1695919) (lf 7822284261949826400280) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 954868682172563520) (lf 129205167055019) (lf 129205167055019)) (node (lf 981897982156300482) (lf 7453223273088327909388) (lf 981897982156300482) (lf 981897982156300482)) (lf 3326223)) (node (node (lf 47832446984211) (lf 918820092333621276) (lf 47832446984211) (lf 47832446984211)) (node (lf 1387139475112755220) (lf 1053958869091172436) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1098999269653364884) (lf 7305739396888977145876) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3506491)) (node (node (lf 120409073868947) (lf 94566053871660) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 1103489671851704356) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 7231862355198526914592) (lf 14832853205) (lf 14832853205)) (lf 3391851))) (node (node (node (lf 1122439) (lf 981902375571374166) (lf 1122439) (lf 1122439)) (node (lf 55528357404707) (lf 963870383869182006) (lf 55528357404707) (lf 55528357404707)) (node (lf 55531042021443) (lf 74772696662024) (lf 55531042021443) (lf 55531042021443)) (node (lf 7986798679) (lf 101160975794224) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 918817894920978456) (lf 1543675923) (lf 1543675923)) (node (lf 103915460010125) (lf 105561170149440) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 882782498684698636) (lf 121509793849485) (lf 121509793849485)) (lf 3195163)) (node (node (lf 18143619768341) (lf 1053928081826021404) (lf 18143619768341) (lf 18143619768341)) (node (lf 31339772698647) (lf 6845923424) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 7305631311597431685142) (lf 135804653068487) (lf 135804653068487)) (lf 3408201)) (node (node (lf 88521223397517) (lf 864790089333997620) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953559227) (lf 1103489673193881656) (lf 12953559227) (lf 12953559227)) (node (lf 14967038159) (lf 7305739403486046912544) (lf 14967038159) (lf 14967038159)) (lf 3408249)))) (node (node (node (node (lf 155655) (lf 83571944194072) (lf 155655) (lf 155655)) (node (lf 2214846491) (lf 954862083492184116) (lf 2214846491) (lf 2214846491)) (node (lf 12953575607) (lf 7305541231908302716936) (lf 12953575607) (lf 12953575607)) (node (lf 61029808365607) (lf 765702102512386084) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 80999653353768227677749252) (lf 7084252369413516525592) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282290339) (lf 954865382027067450) (lf 12282290339) (lf 12282290339)) (node (lf 98530627489893313900199942) (lf 666609713886167052) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 991297) (lf 882809986475393086) (lf 991297) (lf 991297))) (node (node (lf 83417800140907063963435012) (lf 774704904257503260) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 104465350082726) (lf 128649974825032) (lf 104465350082726) (lf 104465350082726)) (node (lf 13826097296) (lf 720657307461222420) (lf 13826097296) (lf 13826097296)) (lf 3326247)) (node (node (lf 84628054252200188107210772) (lf 837764096744439852) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9076653869361651925142) (lf 1103463281961631756) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 7305766419586253045782) (lf 66526963769429) (lf 66526963769429)) (lf 3424599))) (node (node (node (lf 1597587) (lf 819754097288069172) (lf 1597587) (lf 1597587)) (node (lf 87045020344130017658339344) (lf 98964100399156) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4362477601) (lf 6789077433839769534472) (lf 4362477601) (lf 4362477601)) (node (lf 61030076833839) (lf 7010591501604692099110) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 918828892453707908) (lf 810731502521712664) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 58827831877675) (lf 105561169920064) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979623499) (lf 6789095450437302304780) (lf 58829979623499) (lf 58829979623499)) (lf 3293449)) (node (node (lf 117108525670533) (lf 837755299309240348) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550856883) (lf 1053954471044661324) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 7453232284685629177876) (lf 1744981) (lf 1744981)) (lf 3391797)) (node (node (lf 828750302635262088) (lf 954857685445673004) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11511308769138242404376) (lf 134700509888538) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1558295504352788506) (lf 7305676349792728727578) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490145))) (node (node (node (lf 10000375941) (lf 105559559241739) (lf 10000375941) (lf 10000375941)) (node (lf 11208532131) (lf 100062001168438) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 738665108900970504) (lf 13624713411) (lf 13624713411)) (node (lf 2023635) (lf 828755793683021866) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 864774698184474648) (lf 2214731789) (lf 2214731789)) (node (lf 1053944579064430763) (lf 8634040102376557953088) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1053962173398212802) (lf 7453232280287582666764) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 3277077)) (node (node (lf 84023517546408279848181766) (lf 954848889352650780) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 103915996995733) (lf 117654590062678) (lf 103915996995733) (lf 103915996995733)) (node (lf 1761367) (lf 855765298966937620) (lf 1761367) (lf 1761367)) (lf 3309887)) (node (node (lf 981886983818403986) (lf 7084369478396991160372) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1414162721943142426) (lf 134701181157412) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832803997) (lf 7305658338692754096160) (lf 14832803997) (lf 14832803997)) (lf 3539307))) (node (node (node (lf 1122313) (lf 117655797940235) (lf 1122313) (lf 1122313)) (node (lf 10773132750418740527108) (lf 100062404018230) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042086981) (lf 7453313342881852227592) (lf 55531042086981) (lf 55531042086981)) (node (lf 2023607) (lf 107758045659184) (lf 2023607) (lf 2023607))) (node (node (lf 10134659219) (lf 954846691940007960) (lf 10134659219) (lf 10134659219)) (node (lf 846771849111306380) (lf 112156629106760) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990904631520952460) (lf 6124994653782087483412) (lf 990904631520952460) (lf 990904631520952460)) (lf 3375389)) (node (node (lf 18143619768329) (lf 1053928082765594652) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107957927) (lf 8053899360) (lf 101717107957927) (lf 101717107957927)) (node (lf 999917328870719638) (lf 738672805482364950) (lf 999917328870719638) (lf 999917328870719638)) (lf 3195211)) (node (node (lf 121506572230805) (lf 8043645206227906461748) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953559221) (lf 134702523334712) (lf 12953559221) (lf 12953559221)) (node (lf 6510288929) (lf 855771896036704288) (lf 6510288929) (lf 6510288929)) (lf 3506553)))) (node (node (node (node (lf 286739) (lf 774704906874748956) (lf 286739) (lf 286739)) (node (lf 2080595991) (lf 963869283015376948) (lf 2080595991) (lf 2080595991)) (node (lf 12819325103) (lf 5682263782215928414216) (lf 12819325103) (lf 12819325103)) (node (lf 13208400238163494748198) (lf 90165859450916) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 81000834017453136196747268) (lf 702645112806801432) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11208532105) (lf 981886981401952314) (lf 11208532105) (lf 11208532105)) (node (lf 963883583311200390) (lf 7305577262904345001996) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 3195139) (lf 999907975236354118) (lf 3195139) (lf 3195139))) (node (node (lf 99516071190675) (lf 7084360458003596869660) (lf 99516071190675) (lf 99516071190675)) (node (lf 1369121227842879504) (lf 954875277631717452) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6107619411) (lf 7453205263087864905748) (lf 6107619411) (lf 6107619411)) (lf 3309867)) (node (node (lf 101715094462613) (lf 864785692898099244) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515577) (lf 1103464382010146836) (lf 1515577) (lf 1515577)) (node (lf 66526426865689) (lf 891795195497594902) (lf 66526426865689) (lf 66526426865689)) (lf 3277145))) (node (node (node (lf 872488965) (lf 98965107179572) (lf 872488965) (lf 872488965)) (node (lf 106113677893785) (lf 837769594302578742) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557171361) (lf 675614716802023432) (lf 106115557171361) (lf 106115557171361)) (node (lf 974947) (lf 828753596807315494) (lf 974947) (lf 974947))) (node (node (lf 385055) (lf 819738701508034584) (lf 385055) (lf 385055)) (node (lf 90068884532267569981440010) (lf 8633995066380284166208) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410416455883) (lf 693631314334793740) (lf 120410416455883) (lf 120410416455883)) (lf 3244301)) (node (node (lf 7822122132367603810436) (lf 864776896805077020) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550824083) (lf 981901275053113428) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522516036) (lf 7231889370199221420052) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3522869)) (node (node (lf 50031738724379) (lf 963864884700430380) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526455) (lf 1103490771094913056) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066955) (lf 7231952423892539605018) (lf 122610245066955) (lf 122610245066955)) (lf 3424613))) (node (node (node (lf 13221666949) (lf 117656804573256) (lf 13221666949) (lf 13221666949)) (node (lf 11476983971) (lf 918834385984782390) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 7305658325498614562824) (lf 14161600707) (lf 14161600707)) (node (lf 1728691) (lf 828755795830571050) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 963853888912949272) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131685) (lf 8634058116775067467840) (lf 26941055131685) (lf 26941055131685)) (node (lf 182524098199564) (lf 891789696731316236) (lf 182524098199564) (lf 182524098199564)) (lf 3227927)) (node (node (lf 118209782161559) (lf 954848890963263516) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424759972) (lf 117655798071382) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 882786898207604756) (lf 48934106488855) (lf 48934106488855)) (lf 3293509)) (node (node (lf 18143888236557) (lf 819754094670823476) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276715) (lf 134701315194918) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034775) (lf 7453250305681208459296) (lf 53332690034775) (lf 53332690034775)) (lf 3359091))) (node (node (node (lf 9740205138888510980100) (lf 9060515936) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611185285) (lf 100063612010550) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289283) (lf 7305766411889671651336) (lf 117111747289283) (lf 117111747289283)) (node (lf 1693419988264353848) (lf 7382695984) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 10403111059) (lf 981868288362102808) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 116554944118856) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 7231799298206673846292) (lf 7449731147) (lf 7449731147)) (lf 3490077)) (node (node (lf 48929945346057) (lf 810742497637990444) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107859607) (lf 128650914381926) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 7305649325995941199894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375437)) (node (node (lf 103914654638229) (lf 864790092555223092) (lf 103914654638229) (lf 103914654638229)) (node (lf 12685058205) (lf 134703328460868) (lf 12685058205) (lf 12685058205)) (node (lf 7181475939) (lf 7453376406470775062560) (lf 7181475939) (lf 7181475939)) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 85770967482396) (lf 1106053) (lf 1106053)) (node (lf 6375596055) (lf 981883682867068980) (lf 6375596055) (lf 6375596055)) (node (lf 35738356228145) (lf 7010429355525432049672) (lf 35738356228145) (lf 35738356228145)) (node (lf 1630361895557480490) (lf 7305766427282834440228) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112710479126669) (lf 774702705502683160) (lf 112710479126669) (lf 112710479126669)) (node (lf 1368201) (lf 102262635266106) (lf 1368201) (lf 1368201)) (node (lf 963883583311200390) (lf 666609718046916620) (lf 963883583311200390) (lf 963883583311200390)) (lf 3260675)) (node (node (lf 117110136283283) (lf 810733702887145500) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421747) (lf 981896875798642764) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 738671705970737172) (lf 14295916739) (lf 14295916739)) (lf 3457325)) (node (node (lf 88520954912905) (lf 94564443029548) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737953558553) (lf 1103490770289606676) (lf 35737953558553) (lf 35737953558553)) (node (lf 66526426767385) (lf 6789122479731647971354) (lf 66526426767385) (lf 66526426767385)) (lf 3490139))) (node (node (node (lf 1409392645) (lf 100064618807350) (lf 1409392645) (lf 1409392645)) (node (lf 88521156264080) (lf 7896071254737473241142) (lf 88521156264080) (lf 88521156264080)) (node (lf 106115624272032) (lf 7305604282303086018568) (lf 106115624272032) (lf 106115624272032)) (node (lf 811059) (lf 7305793449980110340134) (lf 811059) (lf 811059))) (node (node (lf 1433745) (lf 837753100285984792) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 954868680561950784) (lf 129204227498147) (lf 129204227498147)) (node (lf 129207314784459) (lf 7305631306099873546252) (lf 129207314784459) (lf 129207314784459)) (lf 3211535)) (node (node (lf 7822230220957885309060) (lf 864776898415689756) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1387139475112869924) (lf 116556286394452) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 121510330785941) (lf 909808493555744788) (lf 121510330785941) (lf 121510330785941)) (lf 3359035)) (node (node (lf 85232590957989897410068490) (lf 94564711661612) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115288703129) (lf 1103473179177041956) (lf 106115288703129) (lf 106115288703129)) (node (lf 999920078253867162) (lf 7305793443383040573466) (lf 999920078253867162) (lf 999920078253867162)) (lf 3359079))) (node (node (node (lf 73735) (lf 981901276059746388) (lf 73735) (lf 73735)) (node (lf 15235113123) (lf 954863184614424630) (lf 15235113123) (lf 15235113123)) (node (lf 8338874188302428700867) (lf 7305676339897124077576) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2023543) (lf 891806190613872682) (lf 2023543) (lf 2023543))) (node (node (lf 10805715081) (lf 83570937364504) (lf 10805715081) (lf 10805715081)) (node (lf 1351106279510458404) (lf 1053947873035288640) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14832738507) (lf 828739303156154380) (lf 14832738507) (lf 14832738507)) (lf 3408153)) (node (node (lf 7896026202252887867526) (lf 85768618639388) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857885867424645268) (lf 119854821310554) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511405016791359471638) (lf 81371243151380) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3260743)) (node (node (lf 1279039888305635340) (lf 7084387492795500675124) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 855787295844221082) (lf 134703328297008) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12913148743045081579550) (lf 891800691847594016) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3506547))) (node (node (node (lf 10268844169) (lf 8053850123) (lf 10268844169) (lf 10268844169)) (node (lf 1368103) (lf 864793389479493690) (lf 1368103) (lf 1368103)) (node (lf 112163408068740) (lf 999873890375893000) (lf 112163408068740) (lf 112163408068740)) (node (lf 16376365244) (lf 882806687940509752) (lf 16376365244) (lf 16376365244))) (node (node (lf 14161240211) (lf 83570937561112) (lf 14161240211) (lf 14161240211)) (node (lf 4228243499) (lf 117655797940296) (lf 4228243499) (lf 4228243499)) (node (lf 1695947) (lf 6125012668180596998164) (lf 1695947) (lf 1695947)) (lf 3244321)) (node (node (lf 48930482233365) (lf 7822239236948668891180) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015642841239) (lf 1103469878763061256) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106603545) (lf 747680007421476886) (lf 48934106603545) (lf 48934106603545)) (lf 3375445)) (node (node (lf 103914386137229) (lf 98962489540660) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738356244535) (lf 16442572888) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772442787) (lf 6789149506826970382372) (lf 15772442787) (lf 15772442787)) (lf 117656804573195))))) (node (node (node (node (node (lf 155653) (lf 83571943997464) (lf 155653) (lf 155653)) (node (lf 8117414157133615939724) (lf 918833286473154612) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691405495) (lf 6272523563778688778248) (lf 106115691405495) (lf 106115691405495)) (node (lf 1603336999258325028) (lf 6789167521225479897124) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 614411) (lf 128650914381835) (lf 614411) (lf 614411)) (node (lf 10847144912193109417990) (lf 918836585008037946) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 47833655337027) (lf 6051198665889813790732) (lf 47833655337027) (lf 47833655337027)) (node (lf 1818814) (lf 909828285704781880) (lf 1818814) (lf 1818814))) (node (node (lf 46732801155093) (lf 6715389547731715719196) (lf 46732801155093) (lf 46732801155093)) (node (lf 11745452199) (lf 128649974775880) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 693635712381304852) (lf 14966972615) (lf 14966972615)) (lf 3227943)) (node (node (lf 48930482233353) (lf 7084387488397454164012) (lf 48930482233353) (lf 48930482233353)) (node (lf 135801968320663) (lf 1103489669972656136) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106505241) (lf 82469278056470) (lf 48934106505241) (lf 48934106505241)) (lf 3539285))) (node (node (node (lf 1335431) (lf 1053936879865249836) (lf 1335431) (lf 1335431)) (node (lf 53328528777241) (lf 1053941275965554740) (lf 53328528777241) (lf 53328528777241)) (node (lf 35737953509409) (lf 5903633718300100444168) (lf 35737953509409) (lf 35737953509409)) (node (lf 129207784521898) (lf 828753594659766310) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 918820095555379332) (lf 810731500642664472) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101166211170440) (lf 105559559307328) (lf 101166211170440) (lf 101166211170440)) (node (lf 1477229061188665412) (lf 7305586270103599759372) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 3211529)) (node (node (lf 117108257235077) (lf 819740902141902876) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550840499) (lf 112158239883340) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 747678905225494548) (lf 14698569923) (lf 14698569923)) (lf 3260721)) (node (node (lf 828750302635278484) (lf 918828890037256236) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 66524279119897) (lf 1103490770423824406) (lf 66524279119897) (lf 66524279119897)) (node (lf 1558297154224275530) (lf 6789149501329412243482) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 102262634921995) (lf 10000343173) (lf 10000343173)) (node (lf 2617548835) (lf 8633941017687197483062) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 7453205256490795139080) (lf 5033746499) (lf 5033746499)) (node (lf 2007251) (lf 891803993067012134) (lf 2007251) (lf 2007251))) (node (node (lf 113261375783046) (lf 7896071238244798824472) (lf 113261375783046) (lf 113261375783046)) (node (lf 129205167022243) (lf 8043744292016778559552) (lf 129205167022243) (lf 129205167022243)) (node (lf 1053955576194228418) (lf 738667310608580620) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 3178773)) (node (node (lf 84022336846697872777953286) (lf 8633995046589074866204) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916265447603) (lf 981902372954128470) (lf 103916265447603) (lf 103916265447603)) (node (lf 1098995421161226388) (lf 7453313349478921994260) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3522875)) (node (node (lf 102265051635858) (lf 1053936877919060012) (lf 102265051635858) (lf 102265051635858)) (node (lf 34638576050203) (lf 1103490771363348516) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 7305649331493499338784) (lf 14832853197) (lf 14832853197)) (lf 3441003))) (node (node (node (lf 1237127) (lf 117656804655190) (lf 1237127) (lf 1237127)) (node (lf 55528894275619) (lf 981884780768084022) (lf 55528894275619) (lf 55528894275619)) (node (lf 46734412161093) (lf 7010591485112017682440) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798647) (lf 891817184522125360) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 7896161310237346398232) (lf 1812111379) (lf 1812111379)) (node (lf 103365704237220) (lf 1053947873035337792) (lf 103365704237220) (lf 103365704237220)) (node (lf 14832738501) (lf 891789697939456012) (lf 14832738501) (lf 14832738501)) (lf 3244315)) (node (node (lf 13745439023113) (lf 85769960849436) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307581975) (lf 128649974808672) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 720658409657204758) (lf 122609976533143) (lf 122609976533143)) (lf 3457353)) (node (node (lf 103914654638235) (lf 7527136372163099492404) (lf 103914654638235) (lf 103914654638235)) (node (lf 12685107381) (lf 1103490772705525816) (lf 12685107381) (lf 12685107381)) (node (lf 122610177982670) (lf 7453313356075991760928) (lf 122610177982670) (lf 122610177982670)) (lf 3424633)))) (node (node (node (node (lf 155659) (lf 83571944243224) (lf 155659) (lf 155659)) (node (lf 2214846487) (lf 954862083760619572) (lf 2214846487) (lf 2214846487)) (node (lf 12953575599) (lf 7453115184498247565320) (lf 12953575599) (lf 12953575599)) (node (lf 65428391780423) (lf 882795691481890852) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 81000833945388945089052676) (lf 702645111196188696) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282355879) (lf 954865383637680186) (lf 12282355879) (lf 12282355879)) (node (lf 98531217785703672605851654) (lf 6789068428839538032652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 794689) (lf 891817185730150462) (lf 794689) (lf 794689))) (node (node (lf 83418980732527781374738436) (lf 8633850931400998748188) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416605713) (lf 8053899336) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728595) (lf 6789122476433113088020) (lf 1728595) (lf 1728595)) (lf 3162411)) (node (node (lf 84628054252200188107194376) (lf 7822284272944942678060) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9076626847213796245654) (lf 1103483073171226636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332377) (lf 855766398478565398) (lf 53332287332377) (lf 53332287332377)) (lf 3490135))) (node (node (node (lf 1597603) (lf 864790093561856052) (lf 1597603) (lf 1597603)) (node (lf 87046200935750735069642768) (lf 1053941276905127988) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691421881) (lf 7010438362724686807048) (lf 106115691421881) (lf 106115691421881)) (node (lf 13503516619794991923246) (lf 7231952430489609371686) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 253969) (lf 810731503863889944) (lf 253969) (lf 253969)) (node (lf 90067113590792198824411146) (lf 7822338327135587500096) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99739700883462732043010058) (lf 7231817308207136849932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3326217)) (node (node (lf 117110136348821) (lf 837755300651417628) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388643) (lf 963886874932985940) (lf 12282388643) (lf 12282388643)) (node (lf 48933972369477) (lf 747678909386244116) (lf 48933972369477) (lf 48933972369477)) (lf 3424565)) (node (node (lf 1269787) (lf 954857685714108460) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 1103473178908606496) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610379350219) (lf 7453250302382673575962) (lf 122610379350219) (lf 122610379350219)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 105561169854471) (lf 11074117765) (lf 11074117765)) (node (lf 11476967587) (lf 100062269603894) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 7231862342004387381256) (lf 14161584323) (lf 14161584323)) (node (lf 2023603) (lf 891806189405732906) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 8633941001194523066392) (lf 3288473613) (lf 3288473613)) (node (lf 1053944578930204834) (lf 963875881427320896) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1679437) (lf 6789167508031340363788) (lf 1679437) (lf 1679437)) (lf 3293461)) (node (node (lf 84023517546408279781031942) (lf 954848889621086236) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 99517816152213) (lf 1053959967663194198) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106587159) (lf 7305793440084505690132) (lf 48934106587159) (lf 48934106587159)) (lf 3350935)) (node (node (lf 119859250946194) (lf 7527091336166825705524) (lf 119859250946194) (lf 119859250946194)) (node (lf 105016045559979) (lf 1103483074916057126) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832738461) (lf 747685504979615776) (lf 14832738461) (lf 14832738461)) (lf 3285391))) (node (node (node (lf 40133852209157) (lf 119855828107354) (lf 40133852209157) (lf 40133852209157)) (node (lf 11611185315) (lf 1053942375477149750) (lf 11611185315) (lf 11611185315)) (node (lf 55531042021381) (lf 828737104132898824) (lf 55531042021381) (lf 55531042021381)) (node (lf 16577650871) (lf 909835981346619440) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 963853889584152600) (lf 10403094675) (lf 10403094675)) (node (lf 103365704188044) (lf 112158239719496) (lf 103365704188044) (lf 103365704188044)) (node (lf 1695823) (lf 6272568606372032331796) (lf 1695823) (lf 1695823)) (lf 3391773)) (node (node (lf 31338296188951) (lf 6715425585324827770924) (lf 31338296188951) (lf 31338296188951)) (node (lf 101717107957911) (lf 128650914381920) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951382) (lf 6789140491931134230550) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3244363)) (node (node (lf 103914386186381) (lf 864790090944610356) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559213) (lf 1103489673596534846) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457315872) (lf 7305793446681575456800) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3539321)))) (node (node (node (node (lf 548883) (lf 819740903148535836) (lf 548883) (lf 548883)) (node (lf 4228112411) (lf 963869284357554228) (lf 4228112411) (lf 4228112411)) (node (lf 12819292335) (lf 5903624711100845686792) (lf 12819292335) (lf 12819292335)) (node (lf 1925227) (lf 7010591500505180471332) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720901) (lf 7084324427007554584600) (lf 86321394720901) (lf 86321394720901)) (node (lf 1368229) (lf 102261293056058) (lf 1368229) (lf 1368229)) (node (lf 113263053914246) (lf 7453151215494289850380) (lf 113263053914246) (lf 113263053914246)) (node (lf 3219847) (lf 108859033845830) (lf 3219847) (lf 3219847))) (node (node (lf 117108257235091) (lf 7822230220953321111580) (lf 117108257235091) (lf 117108257235091)) (node (lf 11215908654132681342992) (lf 8634031101774372962380) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839151123) (lf 720657310145576980) (lf 5839151123) (lf 5839151123)) (lf 3326251)) (node (node (lf 88520954929289) (lf 8633941012189639344172) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737953558581) (lf 1103472078591655956) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526963769417) (lf 8191246163922941165590) (lf 66526963769417) (lf 66526963769417)) (lf 3359067))) (node (node (node (lf 1409359877) (lf 98964099989515) (lf 1409359877) (lf 1409359877)) (node (lf 106113677893777) (lf 864791188845625398) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115624304824) (lf 5903651732698609958920) (lf 106115624304824) (lf 106115624304824)) (node (lf 974931) (lf 8191183122324250886182) (lf 974931) (lf 974931))) (node (node (lf 647199) (lf 819738701776470040) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 918839885153534016) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206509478091) (lf 6272613637970259607564) (lf 129206509478091) (lf 129206509478091)) (lf 3260685)) (node (node (lf 7822230220957885309074) (lf 864776897073512476) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 6863008549520194945170) (lf 116554944217172) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1531272257522515988) (lf 765693306419363860) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3359031)) (node (node (lf 50031738740763) (lf 963864886311043116) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115288719513) (lf 1103492970118201376) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610245066907) (lf 7305739400187512029210) (lf 122610245066907) (lf 122610245066907)) (lf 3457381))) (node (node (node (lf 13221798021) (lf 9060483144) (lf 13221798021) (lf 13221798021)) (node (lf 12013854883) (lf 918834387595395126) (lf 12013854883) (lf 12013854883)) (node (lf 15235342531) (lf 747672310840082440) (lf 15235342531) (lf 15235342531)) (node (lf 1108019663920054450) (lf 7305766430581369323562) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 9731940489) (lf 83569326751768) (lf 9731940489) (lf 9731940489)) (node (lf 26941055131661) (lf 981890279936835648) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495237412451287052) (lf 76971719917580) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3277079)) (node (node (lf 118209782145171) (lf 963856088607408156) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424759956) (lf 1053959968602800214) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641372183) (lf 891794095985967124) (lf 52232641372183) (lf 52232641372183)) (lf 3162439)) (node (node (lf 15944730714125) (lf 819754094939258932) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276699) (lf 1103483075184492586) (lf 105015911276699) (lf 105015911276699)) (node (lf 105784551419033653416149022) (lf 765699903489130528) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391859))) (node (node (node (lf 9740205143286557491204) (lf 6711672843) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12148056197) (lf 100063612026934) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289221) (lf 855758701897170952) (lf 117111747289221) (lf 117111747289221)) (node (lf 2007261) (lf 7305766438277950718008) (lf 2007261) (lf 2007261))) (node (node (lf 12013723795) (lf 981868289704280088) (lf 12013723795) (lf 12013723795)) (node (lf 4228259887) (lf 1053958868151468104) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 7453160227091591118868) (lf 6375989319) (lf 6375989319)) (lf 3522845)) (node (node (lf 48932092846103) (lf 8633886968994110799916) (lf 48932092846103) (lf 48932092846103)) (node (lf 135802102669479) (lf 1103458883646619656) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 738672808166719510) (lf 53332287348821) (lf 53332287348821)) (lf 3440973)) (node (node (lf 121506840682645) (lf 918833285130944564) (lf 121506840682645) (lf 121506840682645)) (node (lf 12684992669) (lf 134703328641092) (lf 12684992669) (lf 12684992669)) (node (lf 6778806339) (lf 891800693055733792) (lf 6778806339) (lf 6778806339)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 85769960259591) (lf 1204357) (lf 1204357)) (node (lf 6375858207) (lf 98962758172724) (lf 6375858207) (lf 6375858207)) (node (lf 35738356228129) (lf 7231790284410349322248) (lf 35738356228129) (lf 35738356228129)) (node (lf 129207851638955) (lf 882795692824231972) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112711552868493) (lf 774702706844860440) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416491657) (lf 102262635282490) (lf 12416491657) (lf 12416491657)) (node (lf 48933166964805) (lf 5903633720499123699724) (lf 48933166964805) (lf 48933166964805)) (lf 3293443)) (node (node (lf 86321931657349) (lf 7084369465202851627036) (lf 86321931657349) (lf 86321931657349)) (node (lf 3959857203) (lf 981896877006602316) (lf 3959857203) (lf 3959857203)) (node (lf 14295916691) (lf 7231862348601457147924) (lf 14295916691) (lf 14295916691)) (lf 3522861)) (node (node (lf 101715631349909) (lf 94566053642284) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524816023607) (lf 134700107235348) (lf 66524816023607) (lf 66524816023607)) (node (lf 103971162662587912732344344) (lf 7231844337501482516506) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3539291))) (node (node (node (lf 2483134469) (lf 100063611633675) (lf 2483134469) (lf 2483134469)) (node (lf 105563922071704) (lf 8043645207327418089526) (lf 105563922071704) (lf 105563922071704)) (node (lf 106115490054304) (lf 693629115311538184) (lf 106115490054304) (lf 106115490054304)) (node (lf 679987) (lf 882796792335859750) (lf 679987) (lf 679987))) (node (node (lf 1695889) (lf 837753101628162072) (lf 1695889) (lf 1695889)) (node (lf 129205167038635) (lf 954868680830386240) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206509461699) (lf 7453205258689818394636) (lf 129206509461699) (lf 129206509461699)) (lf 3244303)) (node (node (lf 1237015) (lf 85768350007324) (lf 1237015) (lf 1237015)) (node (lf 1387139475112869908) (lf 116556286427220) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 117112149942421) (lf 81369766428692) (lf 117112149942421) (lf 117112149942421)) (lf 3391803)) (node (node (lf 102814874558611) (lf 94564845879340) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416622745) (lf 1103475378200330276) (lf 12416622745) (lf 12416622745)) (node (lf 999920078253801626) (lf 882790195266093082) (lf 999920078253801626) (lf 999920078253801626)) (lf 3408231))) (node (node (node (lf 188423) (lf 116557293027412) (lf 188423) (lf 188423)) (node (lf 8338730055520019054755) (lf 963870382258569270) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 765686709349597192) (lf 1613893) (lf 1613893)) (node (lf 8121147495) (lf 909820589123387434) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187977) (lf 7822338305145354944536) (lf 1187977) (lf 1187977)) (node (lf 1351104630041640972) (lf 105561170116672) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13758980237) (lf 7305766414088694906892) (lf 13758980237) (lf 13758980237)) (lf 3424537)) (node (node (lf 963870386017198214) (lf 85768752857116) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1499191) (lf 1053962166686498906) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 7305604289999667413014) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3293511)) (node (node (lf 1279038238836817932) (lf 837768493180338228) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 855787295844155546) (lf 134703462531120) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245099727) (lf 87966836195360) (lf 122610245099727) (lf 122610245099727)) (lf 3539315))) (node (node (node (lf 684626317392527492) (lf 9060679780) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 30239724199971) (lf 8633941019886220738618) (lf 30239724199971) (lf 30239724199971)) (node (lf 116561454579844) (lf 74774173384712) (lf 116561454579844) (lf 116561454579844)) (node (lf 16577716415) (lf 882806689416904760) (lf 16577716415) (lf 16577716415))) (node (node (lf 7748434236364146507923) (lf 1053925882802765848) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468971) (lf 119853210615880) (lf 7449468971) (lf 7449468971)) (node (lf 1695943) (lf 693635709696950292) (lf 1695943) (lf 1695943)) (lf 3277089)) (node (node (lf 31337759285257) (lf 7896026213243641315372) (lf 31337759285257) (lf 31337759285257)) (node (lf 100617327796375) (lf 1103472077786349576) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348809) (lf 765694403246637078) (lf 53332287348809) (lf 53332287348809)) (lf 3391829)) (node (node (lf 121506572181645) (lf 98962757976116) (lf 121506572181645) (lf 121506572181645)) (node (lf 34638576148527) (lf 5460866824533992112136) (lf 34638576148527) (lf 34638576148527)) (node (lf 128658095751330) (lf 7010510435711887654948) (lf 128658095751330) (lf 128658095751330)) (lf 9060679691))))) (node (node (node (node (node (lf 286725) (lf 954846692946640920) (lf 286725) (lf 286725)) (node (lf 8117414155484147122316) (lf 8633995059783214399540) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691405487) (lf 630578717843881992) (lf 106115691405487) (lf 106115691405487)) (node (lf 195719848296484) (lf 7305676355290286866468) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1155085) (lf 6641530511643681980440) (lf 1155085) (lf 1155085)) (node (lf 88859811120685952352403462) (lf 918836586618650682) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630151028807) (lf 6124985642184786214924) (lf 56630151028807) (lf 56630151028807)) (node (lf 16510599358) (lf 101162452451384) (lf 16510599358) (lf 16510599358))) (node (node (lf 29139004465157) (lf 7084324429206577840156) (lf 29139004465157) (lf 29139004465157)) (node (lf 12819226795) (lf 8053850184) (lf 12819226795) (lf 12819226795)) (node (lf 1695949) (lf 6125039689778361270292) (lf 1695949) (lf 1695949)) (lf 3260711)) (node (node (lf 48932092911641) (lf 7822257251347178405932) (lf 48932092911641) (lf 48932092911641)) (node (lf 7010591510958326464662) (lf 1103490769484300296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882073) (lf 7305739397988488773654) (lf 66526426882073) (lf 66526426882073)) (lf 3359063))) (node (node (node (lf 1597575) (lf 94567060668460) (lf 1597575) (lf 1597575)) (node (lf 53330676293661) (lf 98964100382772) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362543153) (lf 6272568599774962565128) (lf 4362543153) (lf 4362543153)) (node (lf 129207784521898) (lf 891803990382477350) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 918828891648401540) (lf 7527082313574408159256) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1400875) (lf 105559827742784) (lf 1400875) (lf 1400875)) (node (lf 1477229061188648968) (lf 675616915825278988) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 3227913)) (node (node (lf 117110136316053) (lf 7084387479601361141788) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170915) (lf 112158239916108) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 6789149498030877360148) (lf 14698569875) (lf 14698569875)) (lf 3309873)) (node (node (lf 828746454143238280) (lf 7896161321232462676012) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 66524816023577) (lf 134700241453078) (lf 66524816023577) (lf 66524816023577)) (node (lf 1558297154224275482) (lf 7305658335394219212826) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3375457))) (node (node (node (lf 11074084997) (lf 963875882433953856) (lf 11074084997) (lf 11074084997)) (node (lf 2885984291) (lf 864791192066850870) (lf 2885984291) (lf 2885984291)) (node (lf 5570650179) (lf 720650713075810312) (lf 5570650179) (lf 5570650179)) (node (lf 2007219) (lf 909818390100131878) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 864774697781821464) (lf 1187857) (lf 1187857)) (node (lf 837765199746654370) (lf 963875879816708160) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1053962173398221003) (lf 6789149493632830849036) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 3195157)) (node (node (lf 84023517438318590189256710) (lf 918820093944234012) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973740181) (lf 981902374564741206) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002017000365523092) (lf 828743701202665492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162431)) (node (node (lf 119857237680274) (lf 94566053888044) (lf 119857237680274) (lf 119857237680274)) (node (lf 1414164371814629418) (lf 1103492970386636836) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853149) (lf 738678305724858400) (lf 14832853149) (lf 14832853149)) (lf 3457387))) (node (node (node (lf 1368199) (lf 117656804704342) (lf 1368199) (lf 1368199)) (node (lf 55528894341157) (lf 981884782378696758) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505183301) (lf 7231952413996934955016) (lf 55530505183301) (lf 55530505183301)) (node (lf 7986667575) (lf 104459510726704) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 954846690329395224) (lf 1812127763) (lf 1812127763)) (node (lf 95119165653132) (lf 105561170165824) (lf 95119165653132) (lf 95119165653132)) (node (lf 13758931085) (lf 909804096448970764) (lf 13758931085) (lf 13758931085)) (lf 3277083)) (node (node (lf 31337759301653) (lf 1053928081826037788) (lf 31337759301653) (lf 31337759301653)) (node (lf 93696104730989123407855638) (lf 8053882976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068439) (lf 6125057705276382412822) (lf 135804653068439) (lf 135804653068439)) (lf 3490121)) (node (node (lf 86322065875085) (lf 7822284277342989189172) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107373) (lf 1103492971728814136) (lf 12685107373) (lf 12685107373)) (node (lf 53332690018337) (lf 828750298272432160) (lf 53332690018337) (lf 53332690018337)) (lf 3449251)))) (node (node (node (node (lf 286731) (lf 83571944390680) (lf 286731) (lf 286731)) (node (lf 4228128799) (lf 954862085102796852) (lf 4228128799) (lf 4228128799)) (node (lf 105015911309487) (lf 630578720528236552) (lf 105015911309487) (lf 105015911309487)) (node (lf 61029808136231) (lf 891802890870849572) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000834017446539126980612) (lf 702645111464624152) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 819750800901554310) (lf 963872581281824826) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821732469624815622) (lf 7010429357724455305228) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 3162371) (lf 891820484265033796) (lf 3162371) (lf 3162371))) (node (node (lf 83418980840614172431630340) (lf 774704905868115996) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11215908654132681342992) (lf 128650914381896) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839167571) (lf 7231844334202947633172) (lf 5839167571) (lf 5839167571)) (lf 3195179)) (node (node (lf 88520954929301) (lf 7896071249239915102252) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361651826838) (lf 1103490769752735756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865737) (lf 7305793441184017317910) (lf 66526426865737) (lf 66526426865737)) (lf 3178841))) (node (node (node (lf 873787397950718084) (lf 98965106982964) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 87046201075363972919787536) (lf 837769592691966006) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691421857) (lf 7231799291609604079624) (lf 106115691421857) (lf 106115691421857)) (node (lf 1648378493358686254) (lf 7305739406784581795878) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 647185) (lf 7084369463003828371480) (lf 647185) (lf 647185)) (node (lf 90068884478223274941366282) (lf 918839883542921280) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 7305604284502109274124) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3178765)) (node (node (lf 117110136283269) (lf 7527136358968959959068) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388627) (lf 963886876543598676) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 765693303735009300) (lf 46734814781461) (lf 46734814781461)) (lf 3473717)) (node (node (lf 32437673631771) (lf 954857685848326188) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416639157) (lf 1103475377931894816) (lf 12416639157) (lf 12416639157)) (node (lf 122610379350171) (lf 765696604954247194) (lf 122610379350171) (lf 122610379350171)) (lf 3375461))) (node (node (node (lf 13221601413) (lf 105562176946240) (lf 13221601413) (lf 13221601413)) (node (lf 12013838499) (lf 100063611781174) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 738665111585325064) (lf 15235326147) (lf 15235326147)) (node (lf 1859795) (lf 93464394334250) (lf 1859795) (lf 1859795))) (node (node (lf 2214731785) (lf 864774699392434200) (lf 2214731785) (lf 2214731785)) (node (lf 1053944579064422562) (lf 981890278326222912) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 42336231399437) (lf 765688908372852748) (lf 42336231399437) (lf 42336231399437)) (lf 3162391)) (node (node (lf 100615582834835) (lf 954848889755303964) (lf 100615582834835) (lf 100615582834835)) (node (lf 103916265447573) (lf 117655798022230) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232775721031) (lf 7453367392674450538516) (lf 52232775721031) (lf 52232775721031)) (lf 3547567)) (node (node (lf 1286173) (lf 7822239241346715402292) (lf 1286173) (lf 1286173)) (node (lf 105016045559963) (lf 1103489671985922086) (lf 105016045559963) (lf 105016045559963)) (node (lf 995415378645057692) (lf 6789167519026456641568) (lf 995415378645057692) (lf 995415378645057692)) (lf 3309935))) (node (node (node (lf 9739988966106397196292) (lf 119854821228555) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148056227) (lf 100063611977782) (lf 12148056227) (lf 12148056227)) (node (lf 97926090784102505085681668) (lf 828737105609293832) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121147449) (lf 108857557303344) (lf 8121147449) (lf 8121147449))) (node (node (lf 12013707411) (lf 963853889852588056) (lf 12013707411) (lf 12013707411)) (node (lf 1433647) (lf 963886874261880904) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 6789077440436839301140) (lf 5302214727) (lf 5302214727)) (lf 3440925)) (node (node (lf 48930482233367) (lf 7084360466799689891884) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015777091751) (lf 8053899364) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108003719927611542) (lf 7010501420816051503126) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3293515)) (node (node (lf 121506572230797) (lf 864790091213045812) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953559197) (lf 1103490773510832196) (lf 12953559197) (lf 12953559197)) (node (lf 1859683) (lf 7453367399271520305184) (lf 1859683) (lf 1859683)) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 954848891969896476) (lf 548899) (lf 548899)) (node (lf 6375596059) (lf 981883681256456244) (lf 6375596059) (lf 6375596059)) (node (lf 864796144299327662) (lf 6124985639985762959368) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 61030076604459) (lf 7453313358275015016484) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95117487743109) (lf 7822194189957278826520) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416508041) (lf 1053944574500405306) (lf 12416508041) (lf 12416508041)) (node (lf 117661100425350) (lf 666609716570521612) (lf 117661100425350) (lf 117661100425350)) (lf 3227907)) (node (node (lf 99516339626131) (lf 810733701276532764) (lf 99516339626131) (lf 99516339626131)) (node (lf 1369129474381430800) (lf 954875279242330188) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14430150867) (lf 720657311621971988) (lf 14430150867) (lf 14430150867)) (lf 3375405)) (node (node (lf 101715631349911) (lf 864785694508711980) (lf 101715631349911) (lf 101715631349911)) (node (lf 31339772813337) (lf 1103483073708097556) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287234073) (lf 82470754779158) (lf 53332287234073) (lf 53332287234073)) (lf 3440987))) (node (node (node (lf 2483101701) (lf 954863185621057590) (lf 2483101701) (lf 2483101701)) (node (lf 106113677861009) (lf 7527136373262611120182) (lf 106113677861009) (lf 106113677861009)) (node (lf 869299194305118368) (lf 6272586614173472079880) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 974899) (lf 828753598283710502) (lf 974899) (lf 974899))) (node (node (lf 81605370723245044590002182) (lf 819738703118647320) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204361732267) (lf 7896161332227578953792) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410282221763) (lf 6789122472035066576908) (lf 120410282221763) (lf 120410282221763)) (lf 3293453)) (node (node (lf 7822230218758660702340) (lf 864776897207730204) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1482805) (lf 116555078434900) (lf 1482805) (lf 1482805)) (node (lf 1531270608053633044) (lf 882786895388868628) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178809)) (node (node (lf 85231410240267290920763402) (lf 981879283209945132) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416639129) (lf 134700912541728) (lf 12416639129) (lf 12416639129)) (node (lf 122610245001371) (lf 7453313352777456877594) (lf 122610245001371) (lf 122610245001371)) (lf 3506533))) (node (node (node (lf 7231862348606289805445) (lf 9060679752) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15235080355) (lf 7896161326730020814902) (lf 15235080355) (lf 15235080355)) (node (lf 14161633475) (lf 765686706665242632) (lf 14161633475) (lf 14161633475)) (node (lf 2007253) (lf 7305793452179133595690) (lf 2007253) (lf 2007253))) (node (node (lf 10805715085) (lf 83569595187224) (lf 10805715085) (lf 10805715085)) (node (lf 24741897609229) (lf 105559827939392) (lf 24741897609229) (lf 24741897609229)) (node (lf 182524098150412) (lf 7231952416195958210572) (lf 182524098150412) (lf 182524098150412)) (lf 3293463)) (node (node (lf 819738705199775878) (lf 963856090218020892) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9002839869819446395028) (lf 119853479100506) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 909808494495481876) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211591)) (node (node (lf 18143888187405) (lf 819754095073476660) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911211163) (lf 134701583630378) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913153249393756454942) (lf 828750296124882976) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3424627))) (node (node (node (lf 9740205143287027277830) (lf 9060532320) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 99517413499013) (lf 1053942376416755766) (lf 99517413499013) (lf 99517413499013)) (node (lf 116561924366530) (lf 882780299661443080) (lf 116561924366530) (lf 116561924366530)) (node (lf 2007229) (lf 855785090176237624) (lf 2007229) (lf 2007229))) (node (node (lf 14161207443) (lf 83569595383832) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 116556286296136) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 675621313871790100) (lf 7449731143) (lf 7449731143)) (lf 3178785)) (node (node (lf 18143619751945) (lf 810742498980167724) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802102669463) (lf 1103463281693196296) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 6789149499130388987926) (lf 48934106603593) (lf 48934106603593)) (lf 3457357)) (node (node (lf 103914654638221) (lf 954862082686779444) (lf 103914654638221) (lf 103914654638221)) (node (lf 7084401006900703232156) (lf 134703462678598) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7181492323) (lf 909815091565248544) (lf 7181492323) (lf 7181492323)) (lf 83571943604235)))) (node (node (node (node (lf 1335429) (lf 85770967646236) (lf 1335429) (lf 1335429)) (node (lf 1318945) (lf 98962892390452) (lf 1318945) (lf 1318945)) (node (lf 4362592313) (lf 7305577260705321746440) (lf 4362592313) (lf 4362592313)) (node (lf 15772434634) (lf 891802892078989348) (lf 15772434634) (lf 15772434634))) (node (node (lf 112710479093893) (lf 6715425574329711493144) (lf 112710479093893) (lf 112710479093893)) (node (lf 1515685) (lf 1053944575440011322) (lf 1515685) (lf 1515685)) (node (lf 40136939708425) (lf 6051207673089068548108) (lf 40136939708425) (lf 40136939708425)) (lf 3318163)) (node (node (lf 99516339658901) (lf 7822239228152575868956) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959873587) (lf 112156897706060) (lf 3959873587) (lf 3959873587)) (node (lf 14698602707) (lf 7305649324896429572116) (lf 14698602707) (lf 14698602707)) (lf 3178801)) (node (node (lf 101715631349897) (lf 7822338316140471222316) (lf 101715631349897) (lf 101715631349897)) (node (lf 66524279136281) (lf 1103472078725873686) (lf 66524279136281) (lf 66524279136281)) (node (lf 103972048106303450790821912) (lf 7305631313796454940698) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3162463))) (node (node (node (lf 2483200005) (lf 954865384644313146) (lf 2483200005) (lf 2483200005)) (node (lf 105563922071696) (lf 864791190456238134) (lf 105563922071696) (lf 105563922071696)) (node (lf 1597507) (lf 6789122469836043321352) (lf 1597507) (lf 1597507)) (node (lf 1666396739890462770) (lf 7453376409769309945894) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433735) (lf 864774696171208728) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 954868680964603968) (lf 102816082649251) (lf 102816082649251)) (node (lf 129207314800843) (lf 720652912099065868) (lf 129207314800843) (lf 129207314800843)) (lf 3260687)) (node (node (lf 30238650343447) (lf 85768618442780) (lf 30238650343447) (lf 30238650343447)) (node (lf 11363446580124630417428) (lf 1053958868151615572) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 121510330671253) (lf 81371242823700) (lf 121510330671253) (lf 121510330671253)) (lf 3440955)) (node (node (lf 120407060603027) (lf 1053936877919010860) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526425) (lf 134701180649508) (lf 12953526425) (lf 12953526425)) (node (lf 990912328639266970) (lf 7453376403172240179226) (lf 990912328639266970) (lf 990912328639266970)) (lf 3457383))) (node (node (node (lf 319495) (lf 116557293224020) (lf 319495) (lf 319495)) (node (lf 1351717) (lf 963870382527004726) (lf 1351717) (lf 1351717)) (node (lf 46734143692867) (lf 828737101985349640) (lf 46734143692867) (lf 46734143692867)) (node (lf 8121147479) (lf 882806686598234160) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319057) (lf 918817893310365720) (lf 1319057) (lf 1319057)) (node (lf 103915460059301) (lf 105559962189888) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849541) (lf 855760900920426508) (lf 121509793849541) (lf 121509793849541)) (lf 3522841)) (node (node (lf 963870385950048390) (lf 1053928081825988636) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638441930791) (lf 119854821326938) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976631495) (lf 693636811892932630) (lf 122609976631495) (lf 122609976631495)) (lf 3342663)) (node (node (lf 1279039888305586188) (lf 837768493448773684) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 846779546229620890) (lf 16442392624) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14967070935) (lf 7010591498306157215776) (lf 14967070935) (lf 14967070935)) (lf 3252619))) (node (node (node (lf 106507) (lf 8053882891) (lf 106507) (lf 106507)) (node (lf 56628540203047) (lf 864793391090106426) (lf 56628540203047) (lf 56628540203047)) (node (lf 954875284410613892) (lf 5534689831825006821388) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2015454) (lf 891813887195267128) (lf 2015454) (lf 2015454))) (node (node (lf 1220629) (lf 83570937593880) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 119854821228616) (lf 4228243495) (lf 4228243495)) (node (lf 1827023) (lf 6789095454835348815892) (lf 1827023) (lf 1827023)) (lf 3227941)) (node (node (lf 48929945329673) (lf 8043600165833586163756) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642742935) (lf 1103473177297993736) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769431) (lf 7305676347593705472022) (lf 66526963769431) (lf 66526963769431)) (lf 3424597)) (node (node (lf 6936696433977169445004) (lf 98962892193844) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 96111964126363120197550110) (lf 5682227753418909384712) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 195719848542276) (lf 7231871364596804927524) (lf 195719848542276) (lf 195719848542276)) (lf 810731504870522904))))) (node (node (node (node (node (lf 548869) (lf 963853892201398296) (lf 548869) (lf 548869)) (node (lf 8117414157133615890572) (lf 918833288083767348) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953575611) (lf 6789032397843495747592) (lf 12953575611) (lf 12953575611)) (node (lf 61029808365639) (lf 7453250307880231714852) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 42334217805837) (lf 6715317487938654404632) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745419427) (lf 7896161328929044070458) (lf 11745419427) (lf 11745419427)) (node (lf 56630687899719) (lf 6272559594774731063308) (lf 56630687899719) (lf 56630687899719)) (node (lf 991329) (lf 7305793463174249873470) (lf 991329) (lf 991329))) (node (node (lf 46732801187861) (lf 7822194192156302082076) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 8053882952) (lf 12819226791) (lf 12819226791)) (node (lf 1679505) (lf 6272613642368306118676) (lf 1679505) (lf 1679505)) (lf 3309863)) (node (node (lf 48932092846089) (lf 837764095133827116) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076653869361651925158) (lf 134699301928968) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 828744800714293270) (lf 53332287332425) (lf 53332287332425)) (lf 3408215))) (node (node (node (lf 1335443) (lf 94566053412875) (lf 1335443) (lf 1335443)) (node (lf 53330676293657) (lf 1053941275965571124) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362543137) (lf 675614714117668872) (lf 4362543137) (lf 4362543137)) (node (lf 61030076833871) (lf 91265371078694) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 918828892453732493) (lf 810731502253277208) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 58827026571307) (lf 1053947873035092032) (lf 58827026571307) (lf 58827026571307)) (node (lf 1663051) (lf 5903651734897633214476) (lf 1663051) (lf 1663051)) (lf 3260681)) (node (node (lf 99516339626117) (lf 837755299040804892) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 112158239932492) (lf 12148170899) (lf 12148170899)) (node (lf 8043744303020015894674) (lf 7231871355800711905300) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3375413)) (node (node (lf 828750302635278472) (lf 8043735273822407524396) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11511056563710617616408) (lf 1103472078994309146) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1558297154224209946) (lf 6789167515727921758234) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3440993))) (node (node (node (lf 13221568645) (lf 105562176749632) (lf 13221568645) (lf 13221568645)) (node (lf 2886000675) (lf 954863182198407222) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 6272631650169745866760) (lf 13356277955) (lf 13356277955)) (node (lf 2023651) (lf 91266847801382) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 864774698050256920) (lf 1140957193) (lf 1140957193)) (node (lf 1053937981860438178) (lf 963875880085143616) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1053962173263995074) (lf 7305658327697637818380) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 3227925)) (node (node (lf 84023517546404981246148614) (lf 7896161312436369653788) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103915996995749) (lf 117654455844950) (lf 103915996995749) (lf 103915996995749)) (node (lf 1098999269653250196) (lf 828743702679060500) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3277119)) (node (node (lf 119859250954395) (lf 1053936878858616876) (lf 119859250954395) (lf 119859250954395)) (node (lf 1414164371814629402) (lf 134701180977188) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832804045) (lf 6789149504627947126816) (lf 14832804045) (lf 14832804045)) (lf 3506539))) (node (node (node (lf 1630343) (lf 117656804851798) (lf 1630343) (lf 1630343)) (node (lf 55528357404677) (lf 100062269800502) (lf 55528357404677) (lf 55528357404677)) (node (lf 55531042054213) (lf 7305739390291907379208) (lf 55531042054213) (lf 55531042054213)) (node (lf 2023639) (lf 891820483057057840) (lf 2023639) (lf 2023639))) (node (node (lf 5570224147) (lf 954846690597830680) (lf 5570224147) (lf 5570224147)) (node (lf 103365704237196) (lf 1053947873974894656) (lf 103365704237196) (lf 103365704237196)) (node (lf 14832738445) (lf 5903633724897170210836) (lf 14832738445) (lf 14832738445)) (lf 3293467)) (node (node (lf 48929945346069) (lf 85769960865820) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015777091763) (lf 128649974825056) (lf 105015777091763) (lf 105015777091763)) (node (lf 1108007568553951430) (lf 6272631657866327261206) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3162443)) (node (node (lf 103914386186389) (lf 7896071253637961613364) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107357) (lf 134702523154488) (lf 12685107357) (lf 12685107357)) (node (lf 6510338081) (lf 7305766425083811184672) (lf 6510338081) (lf 6510338081)) (lf 3473785)))) (node (node (node (node (lf 548875) (lf 83570936971275) (lf 548875) (lf 548875)) (node (lf 6375612447) (lf 963869282746941492) (lf 6375612447) (lf 6375612447)) (node (lf 12819325111) (lf 5534689829625983565832) (lf 12819325111) (lf 12819325111)) (node (lf 13208400242012121219110) (lf 909817289648767012) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 81000834017453136398098442) (lf 702645111598841880) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12416508069) (lf 963872582892437562) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821735768159698950) (lf 7231790286609372577804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 3187075) (lf 107759522218052) (lf 3187075) (lf 3187075))) (node (node (lf 86321931657363) (lf 6715425576528734748700) (lf 86321931657363) (lf 86321931657363)) (node (lf 1369129474381430828) (lf 7896161338824648720460) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6107603027) (lf 7305631310497920057364) (lf 6107603027) (lf 6107603027)) (lf 3244331)) (node (node (lf 84122774184073) (lf 8043645201829859950636) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 134699570364428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972287513) (lf 882787996242837526) (lf 48933972287513) (lf 48933972287513)) (lf 3227993))) (node (node (node (lf 1089541) (lf 98964099989511) (lf 1089541) (lf 1089541)) (node (lf 88521223381137) (lf 837769592960401462) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115691389089) (lf 7305586267904576503816) (lf 106115691389089) (lf 106115691389089)) (node (lf 13503516619794991923246) (lf 7453313359374526644262) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 253963) (lf 819738699897421848) (lf 253963) (lf 253963)) (node (lf 90068884532267570048622602) (lf 918839883811356736) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385788735498) (lf 7453178237092054122508) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3195149)) (node (node (lf 6641530511650192507012) (lf 7822284264148849655836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550824099) (lf 981901273442500692) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 6789167512429386874900) (lf 48933972254741) (lf 48933972254741)) (lf 3506485)) (node (node (lf 32437539397651) (lf 954857687056285740) (lf 32437539397651) (lf 32437539397651)) (node (lf 101717107974297) (lf 1103489671583268896) (lf 101717107974297) (lf 101717107974297)) (node (lf 121510733373595) (lf 891797393312710682) (lf 121510733373595) (lf 121510733373595)) (lf 3391845))) (node (node (node (lf 11074183301) (lf 105561169854475) (lf 11074183301) (lf 11074183301)) (node (lf 15235063971) (lf 7822338321638029361206) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 6789149491433807593480) (lf 13624729795) (lf 13624729795)) (node (lf 1859763) (lf 7305739408983605051434) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 954846689523990552) (lf 3288473609) (lf 3288473609)) (node (lf 1417261) (lf 981890278594658368) (lf 1417261) (lf 1417261)) (node (lf 182524098199620) (lf 828739301008605196) (lf 182524098199620) (lf 182524098199620)) (lf 3211543)) (node (node (lf 118207768879251) (lf 8634031075386093895708) (lf 118207768879251) (lf 118207768879251)) (node (lf 103915996881045) (lf 117655798054998) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775720983) (lf 882786896731209748) (lf 52232775720983) (lf 52232775720983)) (lf 3227973)) (node (node (lf 18143888236565) (lf 8043600170231632674868) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916399583387) (lf 1103490771497566246) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 7305676353091263610912) (lf 1826911) (lf 1826911)) (lf 3482023))) (node (node (node (lf 79791760533807327459983364) (lf 6711672839) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12148121765) (lf 100062404050998) (lf 12148121765) (lf 12148121765)) (node (lf 97926681115943859833552900) (lf 7231979435594699227144) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8120901689) (lf 111056580591664) (lf 8120901689) (lf 8120901689))) (node (node (lf 14161191059) (lf 963853891194765336) (lf 14161191059) (lf 14161191059)) (node (lf 3288719403) (lf 116554675683400) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 7010438369321756573716) (lf 6375989323) (lf 6375989323)) (lf 3473693)) (node (node (lf 31337759301641) (lf 810742497369554988) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015777091735) (lf 128650914381924) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568553853078) (lf 7231862349700968775702) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3342667)) (node (node (lf 88521223348365) (lf 864790091347263540) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685058221) (lf 1103492972534120516) (lf 12685058221) (lf 12685058221)) (node (lf 6913040483) (lf 882793493800976416) (lf 6913040483) (lf 6913040483)) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963856091224653852) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228112407) (lf 981883681524891700) (lf 4228112407) (lf 4228112407)) (node (lf 1581121) (lf 6789068426640514777096) (lf 1581121) (lf 1581121)) (node (lf 1630363545429098538) (lf 828752497295687716) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 95118293082253) (lf 774702705234247704) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515687) (lf 102262635233338) (lf 1515687) (lf 1515687)) (node (lf 117661570228358) (lf 8191020978444014092300) (lf 117661570228358) (lf 117661570228358)) (lf 3252619)) (node (node (lf 117108525670547) (lf 810733701544968220) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 963882478497087564) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 6272631656766815633428) (lf 14698586323) (lf 14698586323)) (lf 3440941)) (node (node (lf 101715094462601) (lf 954857684640268332) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524279136309) (lf 1103489670777962516) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769369) (lf 6125039693076896153626) (lf 66526963769369) (lf 66526963769369)) (lf 3473755))) (node (node (node (lf 4630585349) (lf 100064618610742) (lf 4630585349) (lf 4630585349)) (node (lf 864779649611399312) (lf 7822284278442500816950) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 106115624304800) (lf 6789095448238279049224) (lf 106115624304800) (lf 106115624304800)) (node (lf 811091) (lf 855775194571587622) (lf 811091) (lf 811091))) (node (node (lf 1187975) (lf 7084387477402337886232) (lf 1187975) (lf 1187975)) (node (lf 102815948431523) (lf 8043735284817523802176) (lf 102815948431523) (lf 102815948431523)) (node (lf 129206375243971) (lf 7231844329804901122060) (lf 129206375243971) (lf 129206375243971)) (lf 3162383)) (node (node (lf 7822230220957683957892) (lf 8633941003393546321948) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339638464533) (lf 1053958868151566420) (lf 31339638464533) (lf 31339638464533)) (node (lf 1531272257522401300) (lf 891794094777827348) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3277113)) (node (node (lf 85232590831888008332066826) (lf 981879284820557868) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526453) (lf 134700912721952) (lf 12953526453) (lf 12953526453)) (node (lf 999920078253867210) (lf 855768597501820954) (lf 999920078253867210) (lf 999920078253867210)) (lf 3539301))) (node (node (node (lf 1105927) (lf 963886877550231636) (lf 1105927) (lf 1105927)) (node (lf 12013887651) (lf 954863183003811894) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 6789167505832317108232) (lf 15235375299) (lf 15235375299)) (node (lf 2007221) (lf 882798991359115306) (lf 2007221) (lf 2007221))) (node (node (lf 1187981) (lf 1053925882802536472) (lf 1187981) (lf 1187981)) (node (lf 26941055082509) (lf 105559962157120) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980293) (lf 7305739392490930634764) (lf 13758980293) (lf 13758980293)) (lf 3326231)) (node (node (lf 963853893275631750) (lf 981870488727535644) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857884217955877012) (lf 119854821277786) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151126) (lf 909808495971876884) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227975)) (node (node (lf 1279039888305635348) (lf 819754096281436212) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 855787295844221098) (lf 134702522892336) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12913153249393488019486) (lf 882793492458635296) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3473779))) (node (node (node (lf 10268778629) (lf 9060679776) (lf 10268778629) (lf 10268778629)) (node (lf 810742502000967812) (lf 7822284280641524072506) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 954875284410613892) (lf 891787498916200456) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1810621) (lf 7305793459875714990136) (lf 1810621) (lf 1810621))) (node (node (lf 12013756563) (lf 83569729601560) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 117654187327560) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 675621315348185108) (lf 7449862223) (lf 7449862223)) (lf 3211553)) (node (node (lf 31338296188949) (lf 6863008545114027376684) (lf 31338296188949) (lf 31338296188949)) (node (lf 105015642841255) (lf 1103464381204840456) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882133) (lf 7305658333195195957270) (lf 66526426882133) (lf 66526426882133)) (lf 3490125)) (node (node (lf 121506840682637) (lf 963869282075738164) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564735) (lf 134703731114058) (lf 1564735) (lf 1564735)) (node (lf 15772442819) (lf 87968312918048) (lf 15772442819) (lf 15772442819)) (lf 112159246352395)))) (node (node (node (node (lf 1597573) (lf 85769960259595) (lf 1597573) (lf 1597573)) (node (lf 35736342749213) (lf 1053941275965521972) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356162593) (lf 666607517547266056) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772434602) (lf 6789167522324991524902) (lf 15772434602) (lf 15772434602))) (node (node (lf 112711552966797) (lf 6862999526919656341528) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351817) (lf 954868679756546112) (lf 1351817) (lf 1351817)) (node (lf 48933166964745) (lf 6272568601973985820684) (lf 48933166964745) (lf 48933166964745)) (lf 3383707)) (node (node (lf 117108525703317) (lf 819740900531290140) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691405347) (lf 112157031923788) (lf 3691405347) (lf 3691405347)) (node (lf 14430134467) (lf 7453223277486374420500) (lf 14430134467) (lf 14430134467)) (lf 3211569)) (node (node (lf 6789122479188201341064) (lf 918828888426643500) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737953542169) (lf 1103483073842315286) (lf 35737953542169) (lf 35737953542169)) (node (lf 1794139) (lf 720660608680460314) (lf 1794139) (lf 1794139)) (lf 3211615))) (node (node (node (lf 4630683653) (lf 963872583899070522) (lf 4630683653) (lf 4630683653)) (node (lf 105563922038928) (lf 864791190724673590) (lf 105563922038928) (lf 105563922038928)) (node (lf 4765294659) (lf 7231844327605877866504) (lf 4765294659) (lf 4765294659)) (node (lf 2023669) (lf 891803991590617126) (lf 2023669) (lf 2023669))) (node (node (lf 1695879) (lf 7527136356769936703512) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 8634031095177303195712) (lf 129204361715875) (lf 129204361715875)) (node (lf 129207314768067) (lf 7305649320498383061004) (lf 129207314768067) (lf 129207314768067)) (lf 3293455)) (node (node (lf 47832447000599) (lf 85769960620060) (lf 47832447000599) (lf 47832447000599)) (node (lf 1387137825643986964) (lf 116556286443604) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1098999269653364932) (lf 7231952420594004721684) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3473723)) (node (node (lf 120409073885339) (lf 94566053838892) (lf 120409073885339) (lf 120409073885339)) (node (lf 864792845495992472) (lf 1103483074781839396) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 999919527894007962) (lf 891797394520850458) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359083))) (node (node (node (lf 581639) (lf 116556286296075) (lf 581639) (lf 581639)) (node (lf 29140078338083) (lf 963870382661222454) (lf 29140078338083) (lf 29140078338083)) (node (lf 55530236715075) (lf 891787497708060680) (lf 55530236715075) (lf 55530236715075)) (node (lf 8121147447) (lf 891813885987192880) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 8633995044390051610648) (lf 1204243) (lf 1204243)) (node (lf 103915460059277) (lf 1053947873035321408) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713566560397) (lf 7305793435686459179020) (lf 112713566560397) (lf 112713566560397)) (lf 3162395)) (node (node (lf 1253401) (lf 85769960816668) (lf 1253401) (lf 1253401)) (node (lf 34638441930775) (lf 1053962167626055770) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609976631447) (lf 6789122477532624715798) (lf 122609976631447) (lf 122609976631447)) (lf 3375433)) (node (node (lf 88521223397525) (lf 837768494790950964) (lf 88521223397525) (lf 88521223397525)) (node (lf 855786745484361882) (lf 1103486374658949176) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967070927) (lf 7231952427191074488352) (lf 14967070927) (lf 14967070927)) (lf 3375481))) (node (node (node (lf 221195) (lf 9060679782) (lf 221195) (lf 221195)) (node (lf 10846928735012479320070) (lf 102261024423994) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 116561924366468) (lf 5682263784414951669772) (lf 116561924366468) (lf 116561924366468)) (node (lf 2015422) (lf 8191246182614638837816) (lf 2015422) (lf 2015422))) (node (node (lf 29139004497941) (lf 83570937610264) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 6711672904) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 7231817312605183361044) (lf 13893198023) (lf 13893198023)) (lf 3162407)) (node (node (lf 48932092846101) (lf 819749696624312364) (lf 48932092846101) (lf 48932092846101)) (node (lf 135802505322663) (lf 134699301601288) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348761) (lf 765694405930991638) (lf 53332287348761) (lf 53332287348761)) (lf 3473749)) (node (node (lf 8117288054694580748428) (lf 98964100153396) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11732417495893935505438) (lf 5903588682303826657288) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 195719848542244) (lf 7305658340891777351716) (lf 195719848542244) (lf 195719848542244)) (lf 819738704125280280))))))
set_option maxRecDepth 524288 in
private def p33446 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c24b4f9f83223efa76cc6571db1124622784909d3f019474f4f9d81023e7a385c70b055910a610484291f393fde0c1822a9f573eac0364f6780c606347b34ff580fe038c0e781b49fe717dc0164ff181d2055603181549f3b033c0ba81cf1f563e72352c6a50fba3fbe39083149fdb0b6c39687198f9e1c627f5c0cf1f393e1e1f582e283ff018c0c9815483fb07fc33b81fc8e471c8c18a431385e60344189470d9f0e1c327d9c2cf06210c4e20f83128933019c24c4f9f9f3e0ab23a4c7a30e911dbe33b84328e971d2c3b746df8fda1b7a7aac2f101963d541698fb29fd301f406582d7007602227f3c0e102c2050a7f2c0eb00593f8e0c7856c8d7b011c75d428180ba0a0205ac6bd01693f8627d80c29fbf13f40614f799ef20232364c7cb0d913f7620f82289fb71d4c3504fd988863f2a7bfcf7f01693e0617b8f548ed31d543abc7ef0ed11aee05a8f8102891ade05a86b70d761fb43ee86a10eae01bc00384889faf0d8c7b24fd5806202327e9cfa90e1d3f4628380c28d831b0405a4fcf816a1adc3f686a100e13f3602c816902893f2e30a84ae9f6f05a47db4fc98d6e02d27accf5905011f4e3f887d30c793f1e12582ea9f670224383cfb30e0d3f0e02c8fc29f8b3ea4390407580b201d27e1c03500d93f060b480cd05e23d927c6c41f06293d9602c8f8d0f461c1c13f8011000a3d927c6c0590d521b547c64f7f9efe0a0a3a3c7cb0e8d3da600b80b51ed21a42388c7a30e211d3e3ee874e9f7f03a41b7475d8e961d727a3cf471f5d3de67bc80b48d731ae405a4f6b878602d47b581b49f573eac1144fbd9f521ac2155c3c305553eee28885d10b493ee604082aa8e771fc439d4fb780b20334105822902861b4437c4fb58e223ece3d186b48fc71f943f146bf8d7e02d23bdc7f10ef53ec618d833a9ddf0c6c1e3470b8e163bbc1864faf86360ce2362c6c50fde1a8a34ec0d30d390dbe031836f02a93e8618d8fa09f5b1fb438547038fba1c0a7d5c6f91f531f743524f9d80ba3e727d3c16904513e9602d80b51f02052a7d1c71d06293e8619c8f3b078d1ce63f987389f3f1c347c383109dc3010c7704f9d806601b2357c7ef0d5d3d467a883109f3717fc7aec63d1eba1eb27ccc7ef0e193dfe7bf87029f1f01747c74f978412074405a808b1ef31adc3f686ac8dff032c16b83108d3b0104050468f8dfe1c1c347869d0d421d6c7bc4f958d7602d27bccf7900e13e4e3ee87569f231c1c3d1875a9f1f091c1404f8d80da000c0a14f8b81120c347c4c6af1f0f1fbc38f4f8589f2030a7c1cf8101693df67be80b48da31f743684f818da23dfe3ee86ba9efb1af476e81429ef70c4c392c69d0e493de6003848a8d9b1fb4366469380b61a4a7bbc05b006a03340b48f7580da3d3e05a8f4f0d411b963e586e49ec33d8437f4f738422050a7b8c42306193dbe3f686fe8dc31fbc3704f6d84960b323a9c7ed0ea53dae3708f698fde1ae234bc6f504551a4e07280b50d6e1ae435d868f0d261a5c37a86e10da208ac0db85d102893d9e07481548da71b4c3e587049ecb050c0368f638d9a3d863f686a09ebf1fbc3624f5d8fe61f427adc69d0e0d1f063f887c09eb31c1c05a869d0d7d3d5e18282c89eab091c13f4f5381e2072a7a8c0b50e3a3d3e3f686b69e773cec39c425584a609543294f4d80f2069a7a5c15107153d260d881d69e8f1f84394c7f10e513d0632b8f409e8b037411e4f438cc2121c2aa4f4186420d4a79fc24d00591cce3f987329e7b195428a85c9023e150279dc7f30e4d3ce632a8323024a0d4a79bc50f0a653cd62e186789e6715ec2438e929e6304fc1b247d58faa18f2797c6ed0efb1f943be47938f261fcc374469f8d3e1e4c2d14f2d8b4a0f1c795c7990f561d02794c7791e4f1fcc3c94f2583620f22791c5a51e4318f43ca87e50fa93c7e2aa87790f0b1fcc3c24f1d9e2a194a78dc33b1e331bb4395c7e50e553c5e28885a49e2b009c01485fa9e2719942bf813f0aad3c463208eae9e1f0fb433c4f0d860a0b12785c303058d3c262ba8f078a1a14c2782c01b005211da781cce105ae39a2780c3d907ba3bfe1258efd860a0b1a77dc40707b115762b1855d01f53be61a580ed025d15be227856e9def13fc22784c89deb195c1db83e906a13bce074812e9de30c4437f8eef8fda1c72776c3e507b93b5605d8ed49dd7199c2b64ee98a06158c2f14ee785e60c4c1ff871d0e8b1fb43a24ee587d619e2771c0bb04713b562f18ed50ad9124e03384929dc3018406c819900f53b7e3ac8edd8f961b4a76dc06709fe124a76cc3e306460d4276bc5650cd2057276ac6670bc53b4e05f802c849b093412786528923019c27f84909da303bc2934ecf8c8e19342b54ecd89fa178a765c66716993b2606c819304711e763f6879c9d8f03a40984ec5816e08f2761c99507ca29f22b7c4ff098115a62b786490ad13ae62248eb89d8313ec75fc067088e124a75ec06109f6124a75dc06101b601ea75cc4d71d6f13e42604eb58c863ace2e58eb187e619e2757c3ed1d5b172c33c4eab84a20b12754c7e10f5f1fc43d74ea7895216a2752c0f903893a8e28c851b00593a8618e83f907893a7e128830305193a762e88e9b8a22168a74cc57b1d292a86550857d0b022a8a550caa10b262b1274bc57d0b02292274ac4870945) (ReplayFast.packedGroup 6 0x1aee02d86baa2070b4c1238fb8a203014c01650ff87d6026c17350fd888210fc735470d85de0c343868fb8a1f70bbc12282d1055943e6078815ca1ef140c24b4f8384163e0c0a450f586420fc41a950f387aa43c61828414a1df0f5478650ed83e619e2875c40306520f5a874ce3106be35e2873c5ef0bfd439628685730a653e6e2f78f9aa1c704741a950e1824a0ee41a950df8a3a16e209cc0eb038504ce09c801b0265437628b853ea16b1eac3e1447fa16a134a23ac475003e11fa86dc0d7014943663988338a1af170428b8540a1ab18e42fe50d38ef61ebc2fe86370a61434628b8544a19f0ee41ac50cd8a2a150a865c7c50c31432628a8540a18f0fa433c50c586420d52861c3e906a543063df8714a17f3cec7d850bd8cd605441c450bb85763bb285cc77d0e7942de2e290b0a16b1efc3b850b38cd605442b550b1837e16e2857c07f0106423428790ad8f2a1df429950ab8a2e16da854c3e50cf1429e0958356a14b041c0ed50a3843a0762850c3cd0cf1427e39c86e8a13b0aec30f509b86360f2284cc24b058d425e04180812121425633d83d8a12708940ec50918be21862847c12b0a81423628785a8a11701743ad8f931eb63e540068280a113020c2788766a10f035406150858b8616f2841c04d014542062458fdb00e141fe06e8fdea0fb0754044507b85e6107c1fe507985e6107c35f874907f932ee7ed806e9887310c73684a11ccd310e24e849f1cd1302e6058c43018e32ea605c0cd0192302a83bc041014541d628e85b6a0e703c40e14ea58b663a92838c6670cfd41be1af8142a0db06440aa506b883e08347d55069842e0d8c0a14fd3819e0bdc1238fd2a0cf11f42e08540a0cb06a40aa5063888e158c81550618386071c07c85b69f3b0b447ce4ff38bf23fca82fc511200a156282ec5fb0ca5416e2e48678a0b319a433e505788a611443294f6b81020be47b5505587e20d42829c4e703ee028a828c44b08ed413e27d8492a09b145429f504b8f621e542d150498a1e168a823c1911fe13d861218fc31ec209fa822c32106a1410e7de808aa08306440974237832a08da81fc5ef0c0540f6063803100d940ee17d8f94a07303042845037887e122281ac0e902b940ce115808b0d5e1bda818c44b08f540be2818563092d40b636386b0a057140c24c5009a0123e02814c6df036d3f367d486c70da23f34037502786360f12812c35b0829408e2e38540a04313ec284501f81ae07ec27380a2a03b00ac23c4fa19f42042280dc1450d9a1b0a80cc55302951a5e3b38696a02f1d0c31e5015822a09b401650138a5e042a364c6c90d310ac61238f6f1f5a09fc158835b078210527e9c2d300623f4a808c5c70cf1403e1268276a01b1a6c393500b8cce19f2804c7050e6e0e9a803c02701e60d4c13b4f7386c23e043698f72a00b1e2c3eb50038d9a3dca800c0e504121ac435686b30da21b7c37d8143036a08a41ad8fff8782105c20a4ffd8d4a01b27f3cfa900d93f6606b84e501493f56223847a9fa70ab47e9806c8e17020416882450e153f36085857502893f2e06e82388d6b022435a872506213e7617782451f393f260fa81f70cf1112e226844b0ca53f061788f97819600ec16b8f7e9f1b0374284438d82d23dca1c2c3850c960e327c5cf9109151a4e10a86928e170bbc3854f7f80fa3e2a7aac07d1ea93de603e8f789eb301747ac4f7780ba3dfa76dc0c91f2d1a3e02f868e9daf082c7bb47f3889e3b6a155c08105551fc61798f8c8fdf020c7e547ed81063f623f2c4f70bb11f762e582388fb7172411c47d984163f9a3eac20b1f991f3e1058fc08f9b01f47ea47cb80c63b5a038c05900e101b602c806c80e70164039406f80b201ba0dac07f036909fe02e827e811b01f4046409180fa0242156c081055906de03f81b6837301fc0dc448d80be1232245c05f0915022603e8088895b020c256448980be1222247c05f091d0a1602e828485070174141414b80b6052a0a2c05b0289051e02d81468293016c0a4414380b6050a255c0830955022e03e808a811f01f404742b181020ac2257c083095d0abe04082ae8f631f943ea47898fca1e2236dc7e50db51eae3f287b08dd71fc437546958fba1a523c7c7dd0f1d1bf63ee86fc8d8f1f7436347678fda3f22346c7ed0d191d363f687668e871d343a147318e9a1cc238dc74d0e351bce3a686f28dbb1d3436e47a98f561ea23ccc7ab0f311e2e3d5878a8f031eac3c047778f561dda3b2c7ab0ec91bc63d586f08f8b1f3c3e247bd8f9e1ef23bac7cf0ee91d8e3e787628f671f3c3d9469b8fe61a6a3dfc7f30f7d1ee63f987b88f471e8c3e647a18f961e823c8c7cb0f211cde3e587368df71f2c37d46918fde1a4231ec7db0c791f5e3ec863c8fa31f5c31e469b8fa218f200bc69b002d1a6634c80168d2b1a5400b46918d22005a346c68d002d3eae06680591f553fee1e1821305f20ff27fcc0590412033c0ba8033039e3eaa7fac40705993e0602e8f809ee7039402d8f729f7f08247fa4f3987c63ce277cc04f1df10d5632b835486af195c1ab428d80ca0a322a0c6550a81056e031815a82bb018c0ae407b80c201ea0acc06302b1055e03181568a8f19542a345438caa150a29fc6550a7d151632a854486a7195c1a943598cae0d621a8c65706a112560338494892f)) (q (ReplayFast.packedGroup 6 0x348c6748d29190a033c88684ed0062208c16783f307d63de40e1823d0422082c6cb482380ca34ac69480bd00460b143108d2105a618544114ceb816e0194031805707ce0f941f0823d181634146918ce91a523214066820b221a020c27680311ef23b6c1698cf9079e3482605c06300ae302c67b8d3d1a2a355c64c80cf05e205a4105808309da00c47ba4c0b80c6018402b84f519d6302c6888cf31a72324c0b4820b00fa00c46a04ceb8c1a0bfc27a80bd00c6015c011808308860aac3098615058e33ac6438d2d1a0e00c40638169041635060368fa90dcd34fe05f80bd016e019c0328023242635045ca8d250a1212742658d3f09ae138c6a186791a8e13b422182ff0c1a0aac30986151a5e0b341f282c6a427484c05f80bd016e019c0328023242a2f9c7188e7d093a142473c84cb1d0a135c271867909ea0bfc3068e8303e2110c7a282ab07c2184c30a82cd1ca148562c985870af621746198866a427018c90985951b0e05a46f2521380c601840d3920283f307e40504d1d853a3472908c0311fce022a816c1d5205936769088d9d03a632e2908c1d5039e32b2907c679039a07d40458ce2a41b18ec31a8554a41705a467a520980ce018c6b081631a1d481e2e18c7aa40b12e430e52038d0e2032900cc3308f547fe28b85e2a397090c8e551ef888612aa63dc021038a46c40e5462d80ca0184629805718f6371417f862c9867199c8f74c11904a20c4132887a97ff1a1c345884c97fb2ff46098bfb03a230425fecbfd17fe074c6194bfd83aa073c5fe51fd84ca1812816c08b205a042a840c015000a42028fdc5ef0bf947e61f5843aa3ef040c29b4851a3ee15cc2c38850a3ef214c2ba8862a3eb403419c51f3a1b2439a6e2c06700c231ec3068c76989b35cc62681691b8947c6032806300c2314c6bc81691b95200e40191f110c6165442851f18afe160c42948039012200c2bd8806a3df019c03185150ad947b66118173187947ae0b58c0ea3d3058461451e7a3ce06040b4817519d9479e8f38d0b02de339a8f3c16302f6357a0a5c2850da6052a8f2c0bf016e3cd428451e3816e478611f83ed047139fe05b823f04720fb405f8e418a121f7433c4d9380ce01940318e7f1b260d8472051df8e520cea8eec3e30cf13ab61f88eaca3b7101c1f08436a3b3171433c51d782063ec4397878122a147568a28fb0a3a70194031840f06520e3a400c68b10012116431868b1089401633090051e854746032806308120e128e7c10321c941ee106907aa39b19ac82b51cb85e23d62347c68f05014726326865104b5471e1f283d8a38b171410351c3887e126c24451c1848646fe17f8280a37b172429f51bb8082034c03d51b9803e00940158ea30a853b4e7698492910b224444483a1110946de26f91b5889213027dac0e303a606da3b6c6690cfd1b9e17a80cb1f291ace2d981ca855712b431587a30ed906d61e182d3055606d400180111f690aae37386e50e221acc1558005011146ce05080a523630f9c75641b98b4206e27dac2ef1f6946be28f91ad88ae194a8d5c18d02ad46a60f38138a34f03ac0e551a58f8a1e5a8d1c7bf0e4d43ae1f090ea8fd71cc43f58670a34346848d1888d0206252a8d1c0ff020e239a8d0c8a9122e04045054f23863a06c479147938f260762740c0871d01467e1f08678a33b14543358652867b119c29b877f0f061ecc39886030c720cf28cdc467233317c42fe51978cd615aa319c6330c6a45228cac3af21e9464e33484090d01464628e85b70fe615c28c7c4650bf9463623390d2a31718dc2968602a31317bc2fe9187899e46163bb87b4a30719ac2b350d58e561eac86a833aa3030c9c08c8356a2ff0fcc04f82e69d03077479785349cf701340544c6d9cf631b424e8e80a2fb313c715849d1c5945ee70f8e2f0c2a38d28bcc25d0bfd45de2f885ff21b343643db517588b6150a6fdc35f1bf545ce0809150a2e30fdc33f516f8f561cf28b6c3e906a145ae2e28202a2d303f429a516788d245963eb91638f0214c28b0c7810fad33f66858cfd03a2322a8afc5ff22bb1ecc396515b863203fc19d515986320cea316c62d0f461afa7d1d0891f45455e2f885fea2ab12a42d151538b163cda8a1c5c122853cc63328f30a2a314342bc8532a29f17c4154914d895218628a5c50f0b16040c8a4c533228f0cec8a2c7310f05450e28b85bca2830aa42548daaa27f173c340513d8f6617f266ecd4903a63372863c657218d44ee28e85bca2730fb489bc231086944d633b843aa267074c65e51318a3a17742df4f639ec6050a897c04d014944b60a885150a7e44ae2b5856d2253140c75f51278e720f1212bc25704b2194a892c65304b20f72891d0db07e6028a3b4c4ed0886123c3b484aea2430174121868ca23f13c4221860d091d447626184c90b86437a88dc0cb01a22ffa134c24304d144661ea81c2a22f092c1624561808a01ea229c51f0ac2114c329510f80c6443a858c51d2161423e28a908ea22b17c43014cbb997612226accd330c2a3562889cc9502e231f2888c16302fa360a887c0670ad1443617882f51a553e7630a8f9c9f6b0b4c7da510b809e04d27dac0891f6a3ee2657c4a9195d442630a84ac9fcf3f9c35851079c4e391c06784f10d75404e01f9012a20b0c1406146c5894214bc03786c50215) (ReplayFast.packedGroup 6 0x1052349c35b1eed07c6121827e836b0aa475040e7817e02dc0da80e703e21a4c27185088d27019c03082b183f2319c2508e7683f3127c24d8c6483e3039c0da806700c235146358e7d19d2127473c40e7836a039c2e7910f017e02dc28484e30b8e07c4158806700c2307c6a9849d1a9d07c60da80bf016e1424339867723ca31ec27385cb0b8e138c26580e70b9e443c0318061004200640f88c0b026e057c1dc82b103f221142a98c31093a363a158c8511a22215a0fcc06700c231dc6f98ce31b7e033460a41f1816e07cc0cd8238836b039c40188650b9e443c05e806700ca018c62081b51aa639b45fa8d911c7e3a4c06782f10cf2086427b81f11be605a43e78fd706b63a2c215841507ca0f2c1e681f91cb236fc671808103a21a4a0dac5cf221e310405f80b70a1202f403180210032008c24e8d210cf21c7c0f8834d0562033c3fc8cf902be01ac694812f03f20f9c16288211ac632946bf82d3036920862e7910f0aa605a44108cbd05a6374a3fcc4f30b9e443c03280631af2391c6e58553053a0bd43fc8ed71c0133e6067849d0996173c887806300ae34d46b18d8f041e0a742728d73194a00d467c4d3589e6015c10c85530ff234ca158c49d1bb60a741584d33819e0bc43b386bb0d42000c0364c419a6230762bd858110ed219640180e70b9e443c033806310ca127c6c2854f1a6121962e7910f00ce01940318e7d1b0e38c474285530c1a2192401c0e70b9e443c03380611006319c69a8c6a9007307407385cf221e34cc401819b188234d62a68d309883019c0318061188134ce2e7910f00ce018c0308c771862154c030806518a637144324c1d81ce173c887806700c6018460e8c0f183e154c698c8630b26219a620cc2f1882153c2f288629a572fd42508bec9a53008400c83ef07e604ba408c2471eb106d603181f9194a01946bc82f1017a015c01191a9058a35746bf820903a23d540da881106b6362c1f684149a4f09941a08d23a2ba1812690ccf317e1347617b8f8e9a37136c2604d158cd644b2688c5810aea2172684c0cf00ce01946ff8cc7006a0b5c7f387cc9a0f085c7eb41f18336008400c834d03e204ba682c2d71ea133ee009848e99f30bc412182d719f107e605b801903f133e67bc808d090a1ac4381828099e7009400c865508f533a6012801909c614f423b48238cd2474a073ccf31046039c43a848719d133ce073887700c2216c2c68cf319f633e463a4cfb804a006423d4cf381ce21dc42d858d1046009400c847b0db712740328e3b0db63a3a411c0e710ee019c4118cf310b616347468cf988ce21c267bc68910ed33ce41180bf016e019c6798e910a12171c29f851523fd208e012801908f6039c41188771842138c22d80670caa33cc73e84a30ec21d8c33c87290fce0d34338882d0c6a0cea679c0e710ee16046744cf18e524562674cc3310c5308605f80b70a11304627291230cf1208e073882300c2019c60e80bf016e21dc284887110ea3044250858d0b02352c42d886309c64322608c8770cb619c43f387df0ec61e14251845b08ce216c2e385450a1614547a188629047304424f849d01ce208c032871f1a8e1b6c6924c1583a24842608c0e700c2019460a8c210db7183443a46078ce2062e34d87de81cf01840739215183e039c303921500c217ac3d386db0316480c635819b1889189e32686470ad9181e05f80b701ce142403080210032189c60586550b8e19e4608812f069a0fa463585930c0d30461f68bfe9817008400c813502621fee32b8eac8c4f018c030821d034e182e1de8bfe8c0f2074112884c81cf1a1c07342b180ca018c7138e691ce2360c70884d709ea0bfc73780831dad039e158849f093a302c69f8025003221fc24380e710ce480474740e789ea1fec24f849d017e02dc03284870c1a181c3058bd11c76142427184d70cf2389c722834d05ea20c4073880d23c647c2073c0651c4e033c0318d7900ae057c0cd8dcb04163e0c883831901ce403419d42b1a42a34fc60580b700ce2fd47498e6d0d0e21fc14e8e1d056237cc0cd823923c643b2158c03500ce019471f87fb019e0bfc0318d91017a05a410587cf1dae20347eb806d06b6189c1de83bb1d161a8444082b11822105415d8e58981734fc05f80b7181633a42844ceb8b8e4322674c0671a6e33a412e868719d619dc2738c9105d60b5c4124ceb80ce1a1c5cc867917fe0fac8638c1099d3019c68e4c0b9a7e127424f871f1047009400c865508f62e5a38fc0bf016e142426580651046349c6a88d3509ea033c6058ce91a9a136426d8679233e323c1f3807d1d8a1c7c16b829d1a3533a60328d270c1a0bfc27a806319e202fc05b8509099602f402b80210046020c22182ab0c26185469882c7059e0f947a8867923ca08442e581c519fd302e0328d271aa2183417f84f5099602f40118c0b1a9a110c15586130c2a0b346984c0b80ca349c69a80cf1aa20bfc26580bd0046136426d8679191e01f467482c51a620b4c7c787070f99208e26584d709ca138c33c8ceb1046355467580bd0046020c2768ce9058a302c8f1815f1a7632546ac8fd31a6533a605b805700420b3c1f983eb038608f438f8d09191234f467d803105fe3b6a38fc06300ae033c1788f5106221c7c35787cd1902082c63e4823816e019403180570042))) (q (q (ReplayFast.packedGroup 6 0x19e23ecc4db014511760308b8703f2039c05b815f02c2311411f843104f702fc05b8e4083f3039c03081f904f6058c0b38c6a84f7042c03180611852127c6c341f980c21174085827b03f231aa13dc0e700c2018c22e8c2901c201946278b810216015c38f8c070072308426584d709c631a4276844304f630f440186cf20d21f646318211186e205e4328678900701940308c4f017a015c01187570d5e205c2568c570c260b1c167808d019631723ecc45d00c2039c0318c29021603840a2855118d509ee01c807d01c2082c40380c90d621ab436886950ece09ec0a1471f817e02dc37ec4e50a11117622e80cd019e031c085849d1cba333c37e8dd488bb039c019806d0e3e1f64679806101ce03f4031845c8fb31a8436686a301ce00cc085849f01fa0194031806100ae067c3fa8de51b0e38c441087d90416038474184ed0886200c348483d8432154c0a2480384f61d9a38fc10b093a127c73c42df8d12211a085c0e700c6019c16f8be30216018407e845d834a39fa16fc10b1006039c03180250032117438f911108f2019c37e8cd1018e00cc26582df0d4601b216fc0c700ce018c6c080651c4a00cc01086af0116023414e81cd03a638346d782d505be392c7b0911906c6398a38fc45d0216039c40186fd0e3d208601280191033135c75c87f7a1ae11da38fc819004a006423c84e3099603840b180cf19e600cc03380bd00da1a8435186cd0d5e0a7468482f120d21fdc66d8cbf085e3d847a2835b0e3e19e23fbc0670046022c04681d30ff20b3c16987f71b4243bc7024819819e00cc03380631b2205f403686a30d5e1bf465188190996023416b829d1ae12066012801908f11bf667980b70032414c608426985ae090c1788f97102a105c35886fd0e0609a413f833506b60efa40ac2d701111fde03380631ae23864070906888bb042c40180e700ce34ac22e842f0862019c05f80b700ca018c33c85090b9608e40af8c43019e20542508d8d1c721fdc7434815819e019c03280631b2238fc74587f785e2341a22ec03300ce01940318c43019e34ac22e8d911c7e058c7f586a30d5e019c05f80b70a123b1426581eb241d1176067803300ce02fc05b806502fa128471c8feb0d461abc2848ec5099607ac0e68679011607d466f41eb816e172c11e410b80ce07ac6ec80e700ce018c0f58d6101c201946e48de101fa200c90480211fd60bc43508fad0d9a41a46f3810b039a117465c8d9d2232070c6e783c122051176073880303d6019c6f0810b039a03f490480651b923fac354872505e2033c05b80191f660282085c06700c6358407080fd241201946e48feb0d421a8c7af86af019e00cc0858529102a37ac231845d011632e414e8dc32242020c3fb84db1be120560338025003211dc26584e5011632e21e6c20b1f550b8610f830c85bf019c01082f105fa0bdc73191191c9508a667b884683d7200c07380bf016e019c0328063004208a41058209041a35dc6ad8d8905c20f340e181eb0a12132c16f42e18452082c03180670412356c0318067174602fc05b8509240e19e2114c80301ce05d40668033017e02dc03380210a12132c11482e1104220f433c85c70b96170c27181c51b3a205440c80bd00ce018c66f8d8d1b72201c07090010d623a1c3689068907b03f403380630ce633cc5d18bed171a081c07081d5205a20662338818904302fc05b850900ce13942738d2b0cf10b8605f80b70a12200c03380e700ca2f3c1708cc70853139c33c42e180c6019c0328d7701c202fc05b8509099605d4066803303aa201c3588fcd1c7d08a605f80b70a12132c40180e702ea019c032822905be38b4712829d1a110b7e0ba80cd006602f4033806300ae01b435086a30d521b3436f86af0e4a201c6518cd10fb21fc4178831506b6336c20b8415079a0f047df8cac845302fc05b85091006039c0ba80cd0066006401184e509b60b7c03686a10d4e1aa437d8725045210a417080a107e209da214c0cd0066019c0328057104210a471e8e4305ea4222214c675019a02f405b801900460bc418882cf014246cc0f582c5085120860338e6b01062082214c41702ea0334033841f05e20c4421482f1017a019c1688f61204a394a214c4291b412086033806500c638946c08e671c1a038487e912085bf02dc0e680190142073c0ba80cd0066019c032806300ae008416f82e107ca070c6de8da11b5236e46d28d5b08823f0c07088170d45200e033806101ce20844018c76900f075440348178102091c34848078192022a401c803100b161c2c68876900701840338063185e059c07e802118be200c6048817187207140f681e1034220148648806902f01840338063185e059c07e8c5f100630245c280b70032305405180a1102e139c41e8861036242a441f483d99d621640d890a91079205e40b8ceb10293056030806700c630bc0b38803181203f460a81a1100a201c2e490c8982b01840338b851f91200e030806700c630bc07088031872084480d8c14900700e4030806700c630bc070806518a200840e281cb039a042c36186c70d9a1ac4834814518e202ac1ea80891006316262fd0d7183b216c2c9885c982b00e40e9810a98171b1c37148658042078c1e681c290a300e4064902c904301840338c1d18ed200e1698c5e8ff30b5c046471f87ce) (ReplayFast.packedGroup 6 0x1a2c570909108d21f1c3bb84ce9f672acc7d5c68b16453e5e34486871cde2b544988a3d155a42442348107072e43543e14f8f87ee1a0a7c1c4071a621a042d78f7f8c9632e27b8c4691e0d3dae22784ff098536962e281bf1b4934fe69f83e509b60b9a62bcc570d013d562bb89529ea315dc5a54f2987d610da785cf2f21c93bee2e384d709f214fc28c851709913b6e33386529d8b3ec419d8319145d3ad6112822111e93ab61f582ea9ae735cc49948d591aa2bfc2cc88f491ab164c2cb88d49d5714fc2a084491fc9389e1d883849bab03ac0974d3f9a7e37547134e919e560f2273fcd5d1b2939de573868b16d539be7378e718d0e1a244f54e6f94421a2c4f84e6d8052007c09a4e6b87420e5c51f4e4781fa0cea012c0251c8d399e28f802c9cc714dc29883372315394e11781349c8f02fc2644e45881e38f2721c0dd0405390631f867c9c7b19a43424e398f021ed2713c683060a0b340158505099138962c4858d160538761c48e1981e20712706c7e10e521dec19d863b0a65354e2c58d529c0315f42c98aec9b8b17c46e2919a9bff143c8468f290a6137c66f3867c9bd717bc5b34de78c7e19e26ecd0cb0f2d37561598505099200947e84da98c8a471a69fcda91a7d370e60e81a69b6f013c1754da99b6e170c6d44db7896a370c04f83f3037a3f1c6a08db69b3f367c56c4dcfa136372679d8fae9b8b42d430c4dc38b8606fc6d4ceb50b7134fe69f8da89b7b1ec43e186189b5312c42e185b90c9236a46de4dbf88ce3c226dec681060a0b340118db98a0e44126dbc2cd017a00b26d7c68b0d122daa6d4c5c31b4b16e432190a89b430c643d84d57872645626a1c39722b134fe2588d431aae34fc3414d9f87422daa6cbc05305d5365659c8689157136463448ad89b1b040c083888a9b131d0c1e44d818b0e162449f4d7f8b0e16245834d778b0e16245864d738446231a6b0c22503ad357634586871581356e1288303059935663c090e49aaf02e41668027038535562c385890ae62be26a9c5870ae623426a8c4871be5352e34388e89a8f1a1c4554d438b860f941ea8d309a8309c41754d3f860a446401080c29a7b0ef411c4d3780ae1a1c42a4d358b1215cc5094d318cf218fc3404d2b8b0e16244ff4d298b12162c45542ab89e20aaa690c05320cd344613990149a13084c7b54d0781d2401a67cc0cb1efd200e068880299ef147485946e780fa1b9a679c465231133a60668ff699c703447b84ba38cba2e8a3fcc03b0ff106e610a81b899bf19548ce4cdd807241f266dc21720dd1fc606887f08fdf13c43f747ed89da1fb23f2c21b0fc931062e08c4099a30fc487148078072201a667c0cf223533261f490e0998f035c8914cbf8b8a42c265dc0d520a51f3606387cc99730f8477d4c2f864630ba656c11d2329328e024901e98f70c0c7554c798c9219fa63bc04b04ed31a626284c30a2e11242a24c678c1a1a3a632c4f90985318e0df85b90ca20f7262fc07f0102426a62dd1050cfd315e32583d698a3099416d4c41837e216261dc329070d30e60819150986710243b64c2f87c60f5a35bc6b70002003c65d4c2186c207c260ec15b206a06a260ac0d7014d0c4e16883128d1f42043474c118cce14742ee85669813177486f489f874a0e8444f4bcf88d244525d1c5770a1a15625c6ccdd1b6d09ee13d91331b3d05fe0bf8c0e93c32e344f083a311792e361d083a5114524f64fd8af1020e24f25c2cb3f08d22c9a359c0f90d651b4e369814890cb090c17e827e90c7034c83b4861808603a40c7813090b3145c2dc4857888e1252423c2511e15211617e835d1eed20fe82c8414906b03c41b748218bee12dc30e481781d20dac8364815902a2ae42bb8ada902b15cc2be8ac090270924146480b85760b8a38fcc1f02de33d2383c07f01ca08447b441f98af215fc2c28b3883c7011c03d410b8216216c2be8856821716242bb886281cf18348df4057817e02dc032806301ce042c0fc805703c6127c019849d1af2363c38f8ca51b06031c28484cb1b2a183414e8d730ff21c1c8e041e380c6018407e8c31093630b40f18c40900b172c103480383aa20523fac5c70a891b6e0f080a28d33143c298462d84ba1812305c5b50389120e10580d10d7511761ad90f285bf01f40418cc884f707540e78cb080af09ec43b805701ce058c0fc860b101909ee0858057093e127469080e702c607e407e80bf016e018c03085090d0e202436d81a109c619e421882de83c7009400c81e3186611da02bc0e700ae042c2a880fd017e02dc2848d3103c733ac4028c1c80af039c08580fd00c6018422e80570342078c242880a83c7117403080e701fa018c02b81a10fea078c62241eb899614220f1c20b00c23184068862c80af01845c3806518a607e407380bf016e142402b842f086231cc13d867906c60ecc1dc82310b8e20d440981071051015e05f80b701ce117428484cb00c2038411e81eb039a200c606803900ae15240f186cf0d5e022c0658c6083c701845c3806518a641a40a28c730422205c61d405780c2042c05b80e708ba08f405f850903d6200c606807d00722e1c0328c5301c202f402b8023104231e4766859f0cf2078c1f983e718760b141088fb518b61b8c37282470da21a6424181449043042c2a98844900701845c381f583ea)) (q (ReplayFast.packedGroup 6 0x14c426787758eea1dfa922c5cf23a5490e28785a4a483080410280d5014948fe2878ea6a47b103c3b6523b8bba32fa91cc3a1146d48ce919919ca46f16242c6859111a548d64f5839b13a148ce2c5858f160948c65368587149948a69148ab8a45f2d5c2878b38a45b14d459c4d2b9a5627fc5108587141934ae9168d2b0b2627d2916c9f90b1a2822914c593153d481e52b858d149127864f089ff11b20e7c554519d91f223642c388e8913b480c44e88a1073622aa4e6ca0d13ca0e6c4e64e01a33a48026aad2071aaa3804914522ba42a0f5a907c02304b60af40615207a41e481c915520f96562ce42c08aeea40f15dc2c68af6a407480c9079206a4572c142ba8b4ca4532cb42bd8af4a44f15f44fb52118b4606ac908522587ee10e2911ca1514063a9c50f5221a42a0f62908c5cf242123462cb857d0b26234290fc3e7242a00b490ec1bb1df947961f391950376479290dd21b0b0a166457b521b91a6160447551e587ce055c8f252198176178a90bc9b71f7626ca90ac32f066200b2909c65f0cba28e277bcef70ae148467bf91d2a41f0e849074435880e10d2907c393073e22d2903d207148948261fb8680a40f0e544665203872e0e8c1d088aca40329b41c98adaa3ff101c33f51f18cba197c52d51e58652103c3349123071d478e06085e2a3a7101c34051bf90aa20e4406839500ad46ce22484c2a35b0e5c1d188b0a35308cc21b5053823e414a723c50b0c76391c2a251a383563a9a8cec397074228f2497c40321d619ac1d8892ea32b0ca420783d8a3170ca420783d68f131e543c48f12a313112426345558aaa458e3c48794a2a3077c0e2457182aa15c28a3c22303ad44ce8ae90e6993704fc64d496d8b824372012c96d004a2f3a4a5c94b15b544b65ab868b15a5009677d8024a247211c1eb4efd87ba3bf41ec5121872e0e8c459511b8caa171c8cf50e18b022d1a78dc72b0f560cfc870860283b70c6407f83951e36076a754cea90ce144462e085170a7e435c887c44900a211e2883c68b12bd440e1138890a1fb116c29f50ed872626024b6c0250b8225b2871c68713d5438622d80fd0a89437e02990d9809e151286ac689157d434e28889a4a1971a2c59c50b5863247d2858c50f210141f683e9198a1431434840c467233641f68b187b4a0ef11a4502506f8a1e41a62868b4492cb2d943e8c68b15c100963e890690a0a00944b28682a0db1a1c3448ad4a0d31f445e7c4f90989241e3ba87c5179e241c26950538462081a80ac1030a653fae287858708ce14c27c1c05308f5394e23490d29be3009c1634d4381aa028269fd1a306712c86344868713212ac615290909557163c19e4a27a28e14da502c107200244524c9cfeb0f6926361de843a8fa31f442e1896c92e70c64331869a92db1a0c33e86490c7e42842dc496588223f424a7c319067125362c685891275252e536892d137d250e04c82031ca60812497c847187524762338536922702140ee490ba28e30e236ec13f0f061b740c4490785aa42423e8cd3f1c8a28144b987d11216241c4a7894d123a24bc4a5891304ca17d4490d15f12c1242e69f87d11216281472284a712422aec4c58aab146e0994043831912861cb419c83971581248672284a70d12248458a868b1352099404389430e5a295c4b0c31907260ce24a1c77509a124b618c839304ca0ce2490c68b1665242e50287d113ca1a2c50447d19a7e25cc5028e4512da26343e88943121625944908961126e11a413285ef06320e4c86c86028fa325cc5028e45125a24e42538e45140a25cc496868b132617c44a28469144e19f432c86671246255418c850d0fa1264e4b98958925b1a244998905125a414c48d498d92e62814488868b122925ce2e283e71be125b65028d3f094e25b44b9898d1562264c56f8ae308d2099404385ef1447134c8c28602931b129c72281070d162d8c5908469137a021c269877314d61cac6ab49739a7e25b40838a051c8a3dac2538d4312e6288c5598469144e1cb43bf85350c761434608833f04ca2632511ce451ed6129c5118469144e1cb43bf85350c761434608833b067e0e4c132897a944f1dd42674a23940a3eca4b9cd3f1c8a28144b68d4315c239145028d3f12da350c80a496d940a129c4b68972940b0f847c14973940a25cc5118a2708d2021c2f784d30ee61eac2fe496d894e41a4836846912da021c833496d92da1a2c4b7506d93c61a2c501506993da1a2c50d506789a646148cc5059809602a2829c26506320e5c86c8bce98c717141f38c62a00f11548d64fe794e20e4c5704fb58c8619e27cbc6490b71369602580a29a7f0f947f383e51a7e3e5c7da83e51b4a39147c18e6f200e40b67df901f8d0e1a244985007820e350c7d99015148a0c645709007179e406e8ae833ea02b041c3458b6914da17d4331831907264564393869b0a1a3b2c33e4d43820e1a1c3448a3d15ae0c6432f8d430bea1c9c34d850d20162b12800c7b50f6e1cc43c09001067d401e12e82e2a00318ec29a4ff781ae028a7f5c7810a6d3e5e7cb83e51fcf3e0c73f4fe5941a3f5e3438a089fa7115c2fd4fb59f0639da7cbc2a51a7e36941f284a71c8a3e0c7cb8e779cee36463438d909f2f39bc7cb8fb31f6a041c7dfc95f0d1624e27dacfb515b629b45b28319072642448d1833a9f6b) (q (ReplayFast.packedGroup 6 0x9b47518540920f09b4139802c863f0f5421b414182820c7c4978b631666258450d8c2f1efe06ac0df8b551a62241c5334d318a1e101c1f3865f06322d842fa87b124221e5458e85a50b96173c6984c2f828241b418f496196c60f9c32b832320da3dfc2039267035606fc61788f516aa49cc2c8850f04960d5c07e85330ef23c9c91f91b1163924be343831e920f24bc56c431f82822d9459d8b6f063e28944b28f7f080e06ac0df8b590a1e241c3ca877d24aa23f489c83b316da29c42fa86631b41241e7dd9243249e2d3a18fcb6507ce0c8c4b28f7f080e499c0d581bf185e23f45ac92730b16143c1258ed906ae0eac07e8a7122a64a443bc8b4f1e4e199c92292428283050418f8815880e41c218fc815063e30e418f8961120e20540a0923b1cee1a2473785f1159a0994287923d1bd728f4700865f216930e6344899092c3241c40a814124760c7c191865707ce39dc34485f123622b3493d850f08d24a2c2fe80fd0f5a0d5c79391a31e01241e0a0866723fe0c7c6ca48158282199c33f831f16d626fc203840f15b629b440a8a2104ca258240ac407063e2dac2f88b39028248ec5ab89bf07ce195c8d8927b095211a440a81ab211a1e543cb87ab120d2056191922f16d60f7478082a506ae186407e87c30efa48b218fc687028241c4203814124760c7c896868b0a1e101c5739285155111ae345899488c3178433e431f8282199c8ff8d5c828320547bf81bf15b2050418f846123e2483c2358b4b1362283c52d8b430be2099418c83970a1e47d2235d20f102a2b640a0846123e20c7c2bb850d08d63bd45358deb18713bd640a8141063e1184907846b0a1a15dc56c91f10be230e483e8467149130e618c83970c0d2cbe3ef867088d714342bb8a1f20fa119c4fc4461863e20547bf81bf02822b642038b6b137e2d349178a6d0be2199477a8a2104ca0c643eb869b0f021c9c61c8339249623e218fc8151efe06fc0a08ad9166e2ce44d48b2b165e295c2f891f10a22483c504826506320e5c8fa4141902a2b647bf81bf0356101c0e68687063e483c0a08461168a2d4c4d98a610a1e17c41329289063223bc5a891390cc60e448fa44619efe06fc0d58461138e2d7c53a82651f764a243ca89010e56494a230c50d0ae617c423085d11f76497c3ca846725522932230c50d14ca199418c916508ce2bf218fc687165a2d045988a590be214447dd92930f2a44e495483b91fc905065098a19106620bc51589d71a6a14342e88fbb0be21994948925f22c61e54230846b02821df43d8831f21c9483e40a8ef59efe06fc2038323185e49cc1258ef495b3101c1f3866923ca0ecc8914ab1a5521e5240acab1102a39dc6ca8e6f0be248f47008ad90d1247c44c88ac5147a099428690b495b32d34286894394da4ad44a54815956235745ff8e770d0e1a2c73785f1159620542868ad915a648f4522831925524a943ca84a91f763ecc0d5894295b314341f381bf15b246545598a4508d20c643329164928746c4322921d0b960f9c1ee83d91dfa00744a1850522092b668d88645037e171494a83e7243a3c041ee8efd108e007412c8943241d2ac61f3865706464b3c9698e77236249ec6ca8ad90d122d5c5a68ab10af223e4959c3bb19a12b6656c8ac5102a4aca951c7af0ef6455c9518532a5a74b3c191865707ce3574343868b23622b4c5658ae71566205455852918cca04fc9485293965a2cc447481f925254b461cd839911d14b3e1f385c5259b195c33c52cb894e4242964c72d0f6643f488a52c78cca0c643eb52c58a1643f2961d1a901854b0625492a48eeb1dd426a52bf8a22458a95ed15d22294aee23492baa2c7458c2d252bb88ce2ba295cce3922294a96332851125491a7e34f87aca2c3458429a4aab82062aaa891c329224630ea90ec3e7004e487295bc69b0f5a455a95ac66506324032959cacd15622ab2958c09d10094abe2339164a55b0c641ca810306754aae18c92a90a163c6a954c3190cca1ec2953c7650f694a967908e9ca54703f412e8356a5431724826529f88b6180a94ec5f10c2d44968928efca537391c3e9496192c245748ab529984ca45da94bc7290db14a562ef84b10b754a4e09f86650a224a462e88fbb22c7458c2ab528f8a02178a946c02b0a4d4a2e29a8e3923314a2618c83952295497e92f92429bff09944a744a58f6a1d942524ab1895211a434c8dff0efe06ac3e28ab107b94a1e2258478a50b161c84047898a2217443c48fbaa507415c24c528188d21a6493fce390c0949f6234907ca4f73ecc3448aaca2930c642879148a4f3012409a52778cc22bb6286916491c7238c576857f119d23ae4758af70af2234a93ac59515e949ce2038c2f058e49c6060926fa0e249b62f18682a4d703d40ac52698a3e3b6a933c3b919a1499628084c4a4c73d7c3aa52619e4e1692475c5750b1e23aa471c57b0b2a238a92fc7950efa1a6292ed24124b701341024f138a221744789490b8206242a89bc39107ee44da92cc50109851b262318f08863f0c7c3648108a4af0e7445352558206454a7bfcf7f23fd494e18c83e712c20ce45738391080e44da89fd13f0b4949462e7867ca49f173c926c66723a5492e1c89138a49308c44c65247877a44e2908c4a90f621e5490844cf8a1e12a42c38463099d48469088ea6899f) (ReplayFast.packedGroup 6 0x58c6224dbb9bde31d47348d4f1ff236ea95cc30505994ade5158974a56b185415652ab88aa1302903c1570715291e9038593148d4a962818492a53f15a46aa5295829e0682834d2590b79354e61c90691661291e5238a490b1229326a4cd531a91486e070820b0d753b4e2238ed291a3234490d529387164a4607a86529457277c1548a2aa4f704540164997933216244cb5275864a0c9c0165265865649927ecc04d1fb149ce4cd89bf0b0e26ba933c14f033d485e28e9216a4cb0cb4016525f89fa1422919d233119e165c57752338b2216244694d3380ba34ca5a1d233233a49d459c45318a621a642868b42a4ab04ac1ac52538cd614841968652a49f1724751802d022e1502925c1cb04093d2e3358f4aa48b05441c2523f823a0d6291dc651070d48c69188a58a45348a45548ac10b0e2b6a914d2290b1a16245514d539aa6362a91cce751cc2107c6f2522d8832106c6ed4d5382c631ca471cd5311c51ade02f86b6a4474b4452c40ed81da03bc329521f845e030a90ec5cb09d1485e2e285b6a4230c6c18c8a2ca41f025c10152018a4a16e28fac405018547961f991a5812e0b9a8d1d239072e2732691cd230671462e0aa856ca2c7290c465813f15914486754918ea1b3116c8cc49c98be2463a44ec89d074a0e744e450d3837e16f285ac9c504ca28a280dd203113a27c41cc89d69e07015c42a4ef78fc219c277ac3b708753a9e18c92989d07241c1a84ac38a1e14345614d7188d235c219ec1030679385695c86989bd73c0c70d4dd9863245926d0c5f104ca0c6495b4d7188ce2baa698c50f21a530e6287851116591f1e208867e8f2f17242a0431f91ea16145a34141863e1f1c5b18b6507ce050432a906d1efe101c8d891ff035606fc58e864b0cce2d845aa84a907ae2d1c2fa82a50a221e5a4a5d1a51d4d1f1e18f87c70d0e2dba454d12113a60e7445449438afa250a3e3c6870f8d250e2cb88ec8f8f0c7c0a086550f8e28944b28f7f037e46c48ff8b59164a199c3348b6d09522d3c53885f5125f0c6495247c782820c7c1f3832302560d5c78081bf1a62259218fc31f0c9635c43e3831f062e19440a085c9125e250c2a0853f01fa047c22d894b1046225c2cc899892870c7c32591ff128530be95e8338928724bc344894b128605042f887c7063e0ca419183310c9619143288e0113222b348d8826524f630bc2548f3d102a0efc741494b863e0c8c32591ff1cdd250e49781410f8e06fc7bf894b128630e24a5c31f064606fc7bf8e6e925f0c7c32591ff0f8e36845ab831f064628844df8265028217241948331065e192c32286512402252c497872d23623cf43d98b23102a0efc88a84a91c2a116c86c82769b431f1c18f8323144226fc0a081bf1efe250a3e3c7c7063e192c6b8d1ff1ced31063438a2a9047099480d9114902b499477b47c78d0e310440a814118823cf418f8329062e19444119203216a1f1a69fc4651f65310618f8c410c9647fa620c1410be20c7c1948645062e208c3458acb132a29148d88fb312864b048964943863e19442e4831704ca0ca41f38c41037e16f42ef8943023e480c3e349438b92151410284df18d11f1e2e487c690470c7c1918e6e8f8f4b2419c47979bb23a9a18fc141063e17241f38407197231e421b81df0a810c7e73b81411b421f1c18f85c90caa0f9c2f889430d12264456691b104ca49ec2548c2f0a2a199c41191251c021e5a617c689159a48f456285111bd5250e0a08da10f8e0c7c2e4865507ce26fc1328b5723622c8c254892f0a2a199c411912524021e5e0d58796925f2d5c2f88b4d247a14444a147c7863e0f9c0a087c7143e39dc09583571b4234c23e3c1410b921954497831f07ce17c46178e6f080e32e48d883d7035606fc50182a5142a12a430c87c30f8e1eac3cc85fd258a488a617c5f10b921954344831f07ce04ac1ab90d70a82097428585ff0f5a3c9c1f38f01035634c456691b11d4e49ea56cc39108652ac62388544925f0c7c510831f07ce050409583570b9221dc497431f8d0e0c7a4b0c3b10865208e4118cdf0a2a3cf42e486550cd60f9c8c5896104b204a429f844b243d26962be858913490c7e18f8815247a050418f85151e7a35c42e48655185e0f9c73792031cee1a2c33391b1132a44947d98265035612a43cbc7970f2a49442d347978f561cac1a0833901fa18e494f8544863f3bd456c8ef51ae2167c0a08c2f197206ac8b1831f138e26044d992170be21444558431f83560f9c132879716a629842f884070632446c1eb831f162e0a9411884a911de18641ca8d3e8f2f0f9c7dd87950f2e1cac3e291a314ea494c3c48900a34714442f892a9080e446c1eb8a53054a45328b1c9d714261e24203924711553bd691e8c2f1ae23bd473b50b584ca11aa77ace6f028219542f8868b23622b2c5228fb306324b026b8cef5102a3bd461781411b422d7c2f88b4510d626dc2e483e7216a099465c840715b243e41eb8a65054a211c93892ab058e0c7c3e1824b046208cc30b88f3018604fc3418d650a0635c43068b5ca2a7103c3349122a2732b4c1c98a64a16b05046d08a189deb05048968da1837e0f9c1ec86550a2e310433d9124985f05041f3812b06a60edc6174d31a4e6101c12583d6985f0f9c09583570b922ffc49749618b9243248f2492f84e6))))) (q (q (q (ReplayFast.packedGroup 6 0x4d0e028853e9e3f3c1c2868f1ea68314448aa4ca985760f6c1eb864f01ee182c3114889911232a40e98d989de30b5c0658ef0a67f136c02490daa67b17242a25045875a411299dc6750ce60802444c1d51951221e44488910736221a99cc6570ca54be61f68432a477192491d4c6789ea319a7c5c55125f1366e27d84969b07171c2a34cb78c761562655ccab03a6073c65b4cab995607546cd4d019a023242681cc951a0607446894d019a1e07446804ca9996a073c6544c61893610fc12384f51f1505ae6308d8302da05ac6354d8398c230a40c28c3098c3060c0c081691b0d309e613818302d2360a613cc2702da3182660c4a91981121602f84850ecd4cde013812ea66b00c404440e581ca0512999c0ed025d4cc61f68202a65f095c162532d8a0246d2995c2571e193f167e2830ca08303a48205329806201ba993c0f502b946ce27c91b2a64b021c44d532383864c8600d9320a3d70c741e3417782ee08748f391eb1c0d1c3612282d10e191c2e6448c830e16321a990c02908f14c7e01580290666112a6b2c16102d6322a49acd6b06ba3592447c95b111e089c49a531d81e2055a779c0431de54c6e0218134a633036411f5317a116122c98ac00f1eb300547ac531388924962988c4f70c5d4c3e1f58432a61b46ec151530b87d64c261de8432a60f12e4842530581d205628efc10323bd272e9828a350742272a982c39b072e278a981c10722b14c062e08c08a46305440d3522184620fb44c6521780a609da84ad275005a04441a9509387c60d5a80cc12b21e9115e32685b90b7a115c92c4fcf8a021302787c6510c9615aa44acf0f112e162444a4f2b935e26fc2c5889a9e1f165c2c889a89e073a8c29f4e7589f21872739c6770a81364e1f48d929c4314842b64d938756411269bc31d21260fe43748739078d33a62ee921697ff3cac2d2491d80c64884078802c910329cc5728393145121de83f84fb0acd21d606e8f8490e301647e7486b8066038c0e780cd036e48c4037485b8432153c962485989e6470a42ac0db00c23f7a429c4ed08861222426c0e3041206da414c2c9058a096430e481d8bca083c674480d81e2182a362c0330d89200621686788ffb086480c40bd81ae13e426d80a3003e1302011c0bd017e0e443fe865504520064772867d0b82178a00cc06500c20064011827705451ffe2e088588ffb0e443fe805700c601840108019034e069409b823117fd1d863bd87608ffb20dc1c887ff0ffa200441491d1103a20c2400c8370ffe1ff41ce88308fff20043ff8839072a2032400c39100ae474440083a3073e213241bcd3700ad20b61b18e7490573ec48a290e4904b3c640eb40bd817a08a2307c64b0c9206fc85b83e7212909f613e860e903b0e8c1d2882a817b015c34380bc8fff0e5c1d187fe821706c47dd40bd9062199c43388250cce02f43348839105a219c085885d0cb2015c0338065103a38fa416c8670216217403180210032203409a813f020633d240ec50d00ce0ef440e90e50ef21e0c3c287310ab20d8c1b08e731f62101c420481d80c6018407e8107033e08c440e482590fe121c42a48098b923c3a05ecf030cce0e44323863f00ae02fc05e806700ca018c011866910ce215443f8839090e20246c985e30b823b948cf882510820b1430f8881055238841b08d7c901318fc32485cf0ba221ac2e085b90042467c33c83ed0385015e02b883704520ec48e840579012015c429480990ea21dc032806300c20e441cb839d105a2024151825d10e2214c2f785ff0f6a1e040d280fd024a216c2c6891ca5ff193c323838aa5fb0c6c34d52fb81460baa085c549021621742b98876900700e440152f982c24be290ec09f243948fe1f8923e9deb0fa477a50d38b8a434a114cbff0451202e1f2880a8ff3032c3fc4cdd81923372900c5c524014b3e1f192cea35703a48d54269818e09a27e6c1671f993df602d8f7ca0f3083483c486586ba21927c5c60d1f16039a97cc20b25894bde1108f2ea5eb010c03d52f384de0baa978c3ef04de0d42977c1071f614bb61f7867888ef014423b52eb82ba0c9c1a952e99e923c647d852e7853a0baa258c4b10b6d3cbe28781010a663cbc7a452e58cfe4b8e20580c2886b0f8421a52e18d12290a712ce2515e6164c59b52df8e3e351463581631b0d4b7604b82ea9f83398470b8cd91f8238c2732c1530ada4a942b5438f87120a3c1c749cf939e39944f4522d829a0e2a732c3971475273e1d0839b139d034e06980a49bd348b473284231bd14b6e1549026a46b380491a52039a5648a41c98a46a037406c44ed2031139468e8d189cca5b30a2412d52318dc21a8a8f4c4f90a11291e52392309ca3145c28d81ca9c9b081c10180eb2215392619681ca837700b40dd92209c23053c07d4e0f86523d2a704c59716210b6615482d89c0f479c61e91e9182d380e08f90d69983330470782d31c0d334e7248e0305ae332a666ce511cc20b4c66c4cc39986393466982d51c21330e66182d105ae3332661ccc305a63822155c4430c2a18341555201837a480296bc2a907894b5670b8cd905ae3982969ca33073a22f2968c24b05954b3e19183528e3f1c7c0bd816518614b260788154a07302e481c520b889200b260fd2c11a26482c60f52c581c20512960cff9186205d46b14ff982c2) (ReplayFast.packedGroup 6 0x1e742eb539d82be05a47ffc15518f93ee617782d11f8a3ffc7dc539b81ba32029ccc61305994e5e26b8508a72b0f040e681c2a71f0834179876680d30874034839103510be604082f91f29470682b8494a21b05446cd9101833a32427c8c44b220133ee0328b891f8601b4641802f049200dc016844b191d1d6e0c38c9485070df4642422d85e24e4a0f8c4230459067627a8c98828f4e3c0f88c7d19121d6c0af819d19164e4c17a84f50c1a0d8414187050e123b743ae8cfb028d1d6e75d80d903c6323c9c7804519064e4c996860d0eb63d6c8e041f199324e3c06c819303c6323c14f8ebb1906006c14c81ff19123214886835b265a3e440f85393853232129c7c54927224e3c63e53918aa232529c7c19302ae4e3600d8ebaa7174e2464b431185a20c429c4c54d19294e1e9418c90a70b140422a4811810220429c1c60d09ea3e4c381848b002a039a8d9c4d723654de6309862aa6d7086c1098c970b6a31fa38ec3e71009121624281550036325424f8ebb17f5121603f806326d2322c9a68bfb0326320410480db053e13f48828c830532322464382d1190a0bc40688ce31a3a121438e5369832e4d4e5fd934d893e3252996c60d087e13d424750bfa17e3bba91cc3cb07e63c3291bc3f3012e081a919c0c323db13f433e51e7881e19fa5a1cb43176748cc91b85991765278e2c9934c914b22944f183a3073e2aca4f1c9e3074a281a856c5910b2e2cca7d3c8f90d1623327b4c68726a5358e836896488d711ac4df4cfd8d1626fa444c88919f9357e6af8c451bca05bc6b14d5fa3da05c40c38d5e9ad317bc3084ce782e205f40c18ce6994303347d34c9d993a0b541688ca0993b32741698d689e572b0449c810713e1225644a8f2a9bd337a491c48a591c222941d088be9d4301349b94e0793a225fc1328a669b3b035c273925e8b47143c85685a29a3303dc0e148cf81b64bd20bbc52f0936233a0b2d1e71c0e05dc60981651845137626e85ab2659340e28685770a65340628781010a6509ee13d8d0298ab0b541698d189893021c26a4c0585521ce475041af8a2225ca0d6c1ad035e3da2601cd9d1a0130066018c4918020b446024c4985a60b546244c478e723bba601cc03188e0b5c62a4333805600a419952c384de48fa925c0290a46070c842521787e64b0a8d1c3ef04de0b8a8cec5dd20153f6e3438ac49f7b1a1c51e4bdb8caa2f647ea8bda9c4b11a48cc4d818bc24b8a3e6cfbd0f9931866308a0c9a9712cc30e4d29a0e615aa63bc68713a131862348a0698b703840a34be58d162b2a5e2c4d5230a18125dec63906712eee3a9878c832b06545dd8bbd020648dc32a919c80e701cc5e0cfdb10a52ef632b8d291442195c6948591114d2eee32a8bbb177a16542cb8af4977b2eec0ca86551a952eee32a8195167223942cc9232976f3d742fe4bb38b2623925d8c1930ada3552403c6af100d2eb6577810712752eae04d82ea974f139423a4b9d8f2216762cd86870b39273606b84e52105159e2f7897288b3085c962430ba346273452c839315810aae083893e845f041c4aa4195845e03f4339863f0cea195432b86431aaa4da40ca856b0ada4a943f98503005600a422381a101860bb43e385dd0cfe102c0e58305082648a411e850922fe480c1028c7705560a84344937d24e62eec5e28bc1174e2ef45ce8b7b0616020401f8211094221c42788bc88557190430e8655177e2f4c5f28be926fa185471241a183420a840d141958caa355431f8461032a40bc7204195845e19546aa9369018603f431f86430ace36045d9850918b600ac32186551aaa18fc9b480c3029e19045d5845926d6132c17686750cae0aac272819503260b9c90b82a29757030c339863f0cea112425a87c70cfe136c183840b24963d145d88bb7175a2eac6308bae976719546aa9369018619d45d99229077a102c2194bb38c8619546aa863f0ace4da406182ed02a2291c32b8d2b0726177433f8509060a0c1c265937909920aac0ca819317c62e045eb8be91796033c24f8c6685572ec45db8bad17560aac5d94d818caa355407e86730c7e19d410e898d24521f1c2ee8f5304021a2432b86551a5636049c0c95f020e2ce26c0c655044a36044a84d95a6d218fc3218877018508be33a937f017602e405b86550cae34ac914822f243e1a243458d95020e257a9bec6570caa34ac93982651aff2cec6bf8b64845f4df411753778b1a4dda117c0fd0cae195469593811672041c117895ea703195433a937f0d1648a29bfc23513192bc657f8d7f15e14df632a8675131a4dee3449228a6f3190430f53778b262cca9bac0471fa94dce32a8fd4845f19cc33a822f01ae081a9b8c8ab04ca23f29b7c951020624629b6c68b16d14dae183867ea6d318fc321806300ce15b29b3cacb0d162d329b2c8ff020628a29b1c31b26c30aa41e4535f876e10ca82dc65507e6416a22ac4550b6213229aec65507164a4c66f8156a6b70fac9acc40908654d5e2038432a69f0fdc1e2534da69a16349a7501d803a40729aac04901514d4e34488c4a6a3036411c534f8a7e23929a6c58d11a214544724fc59f8a3f0a9a5c515269319ac0a8856ca68f19542e08678a68b19dc1734f038b923c0a069c04101a5410628a90c90a7e014482050b38a2a42ca34fc50f0be211a42fe84a90d3d)) (q (ReplayFast.packedGroup 6 0xd6c0138485190a03e6183828c81ef121464282f9060e001c63e8219032e32442a9823718fe03e407b886501be009c5c484c91f4a02040418c8719260f546ad828d0c360dfc32942f98992323424581971922037c0038c7d062a1ff43688485190a086411b8c7f01ee016c01382f9190e0c0c14686690711122e242829719090c562428c85000e0c5463e448599121c040038c7d0432065c648855310ca100613f83c38c1a3262187c0df22261aea13fd08b262a123a11bcc990992065c64884f5046e3214306800718fa084403f805b10ca1afc3608f5b0eba09fc644848501ce2fec00a8005091e04fc7ba427f832e324427a800718fa0844432807f046e32143068f76846f1324187800718fa08dc1838c8d04fe0c561af8297191508de03f800718fa0844432830f032e324406f8027051a0d6c11b430f832e440213fc1971922001c63e807f0422037c4328237a7223e920dccc7d09161c1202ec36304fd001e64c8c89000e1004648400780ba32140dc8bfb00b203c463f8007060e32341818c870e020c3c05c807f10ca037c27a86bf1a121c940e68315082e107c20c8c81046e322a18ac701062906e60788c7f000e01746428307191a0c0c64383c3191a051c640841f0e021c341488c8280bb1c041878007018203c463f807f005206e464b84f700ba2fec242849319211216380860d23960a7c641405d861e01740788c7f00fe21947ca8f930d7e3d6c2008c910c1a039c7bb8015000a0d6c2478f750a92057c0ad4401800e030405a424790e200dc75f8c8e8373338c02e8701061e001c0788c7f00fe219401486bf0e4a3d6c1238c8d03722fec0a387f1190106e6187805d01e231fc03f88651f2a001c0608029037232449a69382848f03041828c87048e039c0dc8c90861f001c06080f118fe219401480ab042a08241098c97190232340a3830719322fec64281b919224d3463341b98ac61262003c007192212bc05ac0290925001e05a8c931932008425780c3018a001c6468401190a01740788c7f00fe03d443280290c1a13d406e8c8104121afc24287a326f20c3a05acc99004212bc06180c5000e32342008c8500ba03c463f807f10ca037c01384f10aba324430680dd1902082405a86bf090a204437287a3192e321c0dc8d650c5d15762578029093232642788021095e030c0628401190a01740788c7f00fe03cc43285490aba325c10a85a1016a1e842ec448580ba01fc7bb86bf262e0d6c7ad8484895f13242578c8709d6100464280f118fe219427d84fd1922326464b860d042a2042264c4c917f6033c64444c9828e3f1464044af81e231fc9c984f901e231fc03f886509d61004642805d016a1b9406f8027192612bc16683c103724e32257cc93193213ac03f886500ba1b043a586bf0f46184c25785a1192e140c648860d0c5512be27584af088613ec648430f8992130c2e185b8800f03c463f8401190a008464c8007018a030c27d84fd09f2324464b8c930b424e2488f830f0fc9001e64c80f118fe084c2008c8500ba01fc4328ce31f2a3e4c0038549032e32443068f59091d065e014904e800f03c463f807f10ca084c2008c8500ba338c35f87a30052001c64b81970c1a1254648419790ca4c443098684800f100464280f118fe01fc1098ce3005240ac648860d000e2114645400788023214306805d01e231fc03f886504263e547d48f930d26056c0af819726d2001c5fd46938802321430680f118fe01fc43282130d251a160788c7f04260fdc2008c8501e621940138685190e2044671c0f301e200a427b84f5192e32442ae84948d0b0b348e382c688034e641be83830042100406280c30bab13f4342440181e231fc9cc835b06fa32341b88c8b274a324464c805f042601fc4328021004e13d435f80b50e921c943d08401018603746408c8919c6106c83d82cf1ff60f041628c86880313d4109886509f213f46498c970b42100434585d4a74b4e641be838302a600a424c85030d094e66013828ca72708549c6c4fd192d35961e09398852b359414a8bfa90cb219464c4847a38e211c1ef538b8cfa3fbe323861c8507016c02e828318f9003e64282431922039c38487030eba003c116938a801f13d417f860d00ba123c0078fef256b08b464b4fef828e32041078f951f8b03446444f99819a060c0374e9785f64ad2116cc89053e320c74b8c91045a0a641508c85191632640a38c810846090c06880e70e063fba74bc147254a007c1508ebb205e068a432c2f51911122e0a38c8102da3252003c06f000e122a39bc25705991c168898bfa8e0303440678c81028e2fea18ac2f5062911560678fc287fb033c20c82f31f8a0ff416782d1190e0f0463d43a98526320a187c7a10eb107fe30f8454828f051c9c9829f190607fc64682a11916219438287371dba322420c835d04f20ea463e830f19290ea606c84fb032601ec00f8492861f322c646813b02e6085c1c283a91d2e05220ffc4fb03fd0bde167830e83ff07fc0a3cc91028e32620ffc06101b24414643829f1906322417b8243054209e40ff827f0e023e6487d8c990c2a0a163f98c9283ff0d6c6428c8b06c231f40ff81932719052e10b805b06c6052c7ca8fa50e060044142414b801600340a553a3841608349d0cc7d06fa3232188c2ef06214a460799290a73f) (q (ReplayFast.packedGroup 6 0x3c5fd911301ee03146448075082e1a9407b80c5001e2fec03681490002001203ac00d002a31f407b814700ea00120a4c0f7002a31f403ac20b27350016644801518fa03dc06280bb001e2fec02c87671f2a3dd469986a10e0600142a480750502121c24b8c90828f005463e80f7018a003c5fd808100fe02bc6438c7f08ba3d92006cc8901ee03140078bfb00b2005463e8c8d042e00347ca86d10ece1bd40a38c8506c605220a3c147001e2fec0c28035190606e612480f7032f02e41464185828e005463e8c8d042e003c5fd805901ee03140068007030a3dd2006c147191a005463e800f17f60004005800d032e320c0dc86a10d9a3dbc02e8c85051e322c0b78cda837303dc062800f17f6001c036818581ba06120cbc0f7191a4e6c0078bfb00fe31fc000801518fa085c07b80c5000e05a420f906b1f86073435081c30e8a0f041ff4147991a32240cb807f18fe002c1ad801518fa085c07b800f17f6001c06e8c8102d2107c0a18fb70daa07343a48146832f0d6c00a8c7d042e03dc062800f17f601643b38f950dea1b440a4c01518fa085c07b80c5001e2fec02c800701ba3204644838d083e41e463f9395194101c61248f9080d306e400acc95002a1a8407b80c5001e2fec06e8c810306065c03a40158f3a01a400a8c910ac6325c64a854901ee0374640820f0bca0a542eb40159912052464282f100d2152403886a10ea63dbc0f883c3050200542464071801e2fec07b80c5000e01c40aa815f269a01d2038c00f17f632240a48c8500d2152407b80c5016e001c5c4866b048e325c2af8c95093e094c0388075190600dc187824d1f22323a123c2f101ee13cc123820f2735091e07b80c50801052603480f7018a003c5fd800702920554335837106f6322c12386a10eb633ea123cc8902921d14003815506e2322c1be8c8d0526320c64a800f17f60d6c07b818707fa4e8c9cd414982be322407b80c5001e2fec123828f192a320c0a48fc2848f01a40a880f7001e001c06e906480d303dc062800f17f6001c0ae815702be32240348c8506fa0dc41c1837b191a322c17984190d4a33ea034c24719220f0c64482f1001e2fec1238c91000e05740ab910d01ee0314347936901ba322c0348c80848f001c0ae815701ee02ec0078b8901ba06a41ba836b250503de13f8c9109f6019c0078bfb191203dc6428701048e0c4c8828c871d82323c01b82850ed63ea4381806d05063e02142c27f192213ec249843d0606324c64c8067048e0c4c8828c870c2a0a14256831589964082123cc8901ee321417887010606324c041800f17f60a1413f8c9109f6091c0cb8c948627323410b821b18fa40bc64b430f801e2fec003815f030e05541b58c8a860709fc17cc7f319210a1613f8c91193213c4142429589ee3262141c35b000e057c09e8ffe84ff003c5fd934d191203dc64282f1001e2fec3808c67193108b62d681c481ef03dc1818c87060e323464c8c89045a32443f9827f192508b607b8303190e02041838c8d19320bb46448701001e2fec02c84f5045a0a0c64991b30892135c75c861308f24dac02986bf19061c4487d428381ee0c1c6468303190e3264644827f8e02185414b829319161064385422d81ee0c1c6468303190e0bb4644800f17f6323c01b849d0e02003c5fd8297052601c46458c830d5210641688f7a81ef01947c28c93045a03dc648422d80ca3f8207bc06501ee3f7c64b40f7801e2fec9a684ed01063224380800f17f6326417a80f710e200d41d440f7801e2fec0038283043608646468c7d01ee0554350815f00e907c60079352830b4e74640414784fe070a007cc951932003c1508c8b045a325c27b82950a92051c64081850bca32240f8939f0de907c638081f0852b051c640820f2569003e6cd829f1906326414c800e8507086410d93a084ff0f0483d4149851e320c35487250d423eb413f8c8d029231f41b8828282931a847d6827f191a0a3c64186a90e4a1b3405d8b89042e0a0c1ad837306d205242a48551270d0a0e74f8c8701ba0c4c640427f81720a3c64180c506da0a3474f82411f72321a129c035018a01c211bc25306f60a320cbc49f094232447608c8e82970d843e740f79f5a052c07b8c86829713c464482510106001c38082931d3e0df41418c7d0ece084463f911921de48e417540f78c2a322487d83a8800f065c648819d1932065c6488295190a183407b8c9702960be41bf800718fa2194010827f041641fc640414b86fe0a5464281971922001c63e8865046e132464c860d029632341828c871a3a1c243ae911f265a324c75c8c8e846f3264264823718fe03dc64b85b51926167c1bf8295190a065c648800718fa2194306814b0ed2323430a8305190d0a5607b8c97062a0c0c6438c99010221946448701000e31f402d8307191a085c360874b090a3e5436880c101be0c3c640848b0d761f5414a448b8a92178a242c23718fe065c648859f0b6a1fb4649430f800e31f40cb8c912722051c5fd831519121c040038c7d060e323410b8303190e0204432830e86ff065c6488007272231f218ac0f7192e0be40cb8c91000e31f4010907f09fa3204061820b01b62fec0b4939101ee325c11b8c7f032e32440038c7d10ca037c35d86b7010612746498c8f0b6a3ae217cc021018a3f7a07bc2f901ee) (ReplayFast.packedGroup 6 0x106c3408f490b9e498437444218cee33bc21080fd191510865ab81b11f621c9c39787390de23bbc2108f4899df2d5c0d88529020e4bbc68387270e5e29b479387390de219ac6774e678d16179e23083eb15b634741f5846115a611841f58ae107d6118457285ef0cee0fcc2f38939059e3b0c0d88ac11c26199c826845b0bfa1eb439c91711ddd179e709846107e60fac1678e671272041c79b87790f063c9c3798ec303623d242f392429ccf14a41f592289cc717bc9574d61a28a3cda6abc2230b163cba683cd571e76341a677ceef1ac20fdc5ab922f227d322e8648b3888c30fcc1f5901f0d0e1a247338e631c2633bc68e83f307de0f941f58acd036219dc56b865b08c20e8c2cc87ea88c32b5c32d8acd0636231423087eb1c022b5c32d8d151572143c79b87790d3617bc56a47eb8fd63ec2230c66724521454864853f02260724230934b0ada0dc48208c8b1b66127c61b44618cce111c23084929d334d2c89490b29ccf1a1c1f586891545398e1f283eb1c931a1c71cc68914f138763fc8f890dfd384e1f783eb1cdd38262c48f3699df0fac1f983ef19de407c0838e6e99df0fac33b80fd219239fa60ccc1902e233ba607c16d181d34ce014801f026d227e44f8d33073e22ea313d2a50c4d075e9778f1903ad35ee0d8850f17ff2ffc8f54d6b8ade4aac2b64d6980a63f526b3c90f0742248a6b2c26b04e200b26afd2e9166134ce44f89de9a53475479b4c478ef20fdc6234d239a464dbc08080ff1419348e4748891020e22aa68ec3e507e633b2684d10312bd341e1fc91ea9a0b346478e81c299f70c6c8bb4cf78b223822442c88519ee24641d2891099ef22141d1839f12710526233814899db19dc671c51d0bba30243338d289397272c5038ab30726294a35ac1d10d69336e29b91450d7d32a68a2833e9943192c32286510e6d327e079815c993b070c2de44c98226048c01643a98412132217ec3bd0751017617e805c993312d49254c9787ca32a264ac3ed2351324e32d8d6899230fb496e4c8f89da47ba558c5c7156132361dd92c29917063c7794c8987624d6a643c0c7265132160c9931890b7059c42d48598a9a2162426c1cf1099320e2e090aa86f707bc1bd4c818cce118263fc0e11f9906ee1f381ba98fb0cb4949470780b61c1a620c40b24e130a67358fe6982f006c6834c0d82ce3fe25fdc44708a215125dec0d52105273e4e7913914311b6e06a86da977716d49474b89809e3cfa072c21101c9287e1699334845b032c68241e981d607a411646b581961ad23b4c5ef0aee1da2475c1252191238e2ee85c118223dac8554871a54e3a62435ce39052921961cc83f90f4521160808d12902f0fb4408c23308751ff67b691e48fe3310450f47ed8bbe19f2252d18f08ca12923b4c7691e0d1f960d585bc8fab0c5c3e947a3863a3cc23d0d1bb02c91e7633491950652103c70e478f88d23dc43b4d13d0efd1d6e07c8e9f07ad1c7e083853683af041c0eb47118bfe457435f470d8186177c9c5470b8cd2481a384c6791b3a0baa382c26f07de0d641758ca302851c0647188eb15de23942c18b2a8dcb171c29f448b8916327464f46c58ada03a48c546c1827e0dca12dc2c304b51afe18d833e8d6f03e415146b3836208841fc8f49213e47aa349c5ef05291a3e3438998889b1454864853f00a211e4014844d088e15b40c88155102e337a342c3e126ad18be18e87d28c57177467b45d984ca1ebc3948bbd0bfd175e2c384671cc5174e2e785ea8b5f15cc7b8455d9bf2384c1b18d6a82d305a40b68c0c879b05a41e644f382f2404a264c17510d512be0fc85fb1e2a0074097448d8636348a003c4f1000d122e0428c9d1ace0b5c6bd4485803a009c098445d860e105220fc9fb13e611a44fa441981aa029a059c3b922d902b62cd878d0f1e1d4c37c8489016602b4115440189e617942a684891776166a1fec4ef0bca174a1e1c0e30d89080e101804904010ebe05c8414875703bc73343a9846a3d321c6c3eb268d0e0e0248ff686ff03ac0e2437b81aa0dd602480a286e703fc1ca8189252e45621b8d2351c0228821b5c02b10420b2a1b4c4b90c410c4e1ea86b2861f0eec91f430385760f941744249824e092217cc12700050a5623485fc850b11cc3fa428387d2433a140c321075e04841aa4045809e01140d2427f86420ebc7a5427587de09bc8224253875610ca124c275000507e6014801f025d06e60fc81b90b22165c595424789f2136c26241f18a02030a0dcc1f9169a07e42c58b2c833b0ca4724400da5be00340ce8ced02fa30a20cec17102ce305a0c2c2a919a505fe1f683e1038501c6032807082d705ac6af4173863609949b182a918a2074c19f4149820e475429b41478b86050e32b92ec81ef0fc485340af8356426a03ac45b00db097488a4069805a3a8c238933c806b035c050401581d64542007c5c9013a11cc274400d8e3e05cc0c3817e80170fb421b400788824422002c6450cf100064328001000a324c0ce82f8800b13c464c40038646424a000c069029200340028c850002005463e80f7018a003c5fd80591eea000c01a8f7d19060d6c0dc4001802a31f407b80c50172003c5fd800717120204041807f015e00040058c87192631fc036825107aa446435090ef03961b342d78143246e20048124005802a)))) (q (q (ReplayFast.packedGroup 6 0x19043f6867f0cfa187497185b504664cec867933f2661355e00c80c101763d3268ecaeb15f216bc58245b98d0619f432486470cd216e4879861e988f2bac57c8b0b127e19842f78d1c95b30fc433c493d835630222ddd0610b7516967298ef68557097475640b3a02e2a8c7e180b30032355464085071a2102ce6fd8ad91f862a8c6238f6301660aac7e18aa3188e3d8c56c80b3127a45443438999228a27e2059c50f04a6430c583899b127e2c1452681b11aae0c7446c80b3161a17c415483c90e7a1d043d887990cb249442d240b380320ee41f488211ac202cc1a981210222425443d824b0c3d430e1298aff22a206c428789fb063a197c343899921862c0c2f882a9236741f439e83c8a18706c42878d6121863cdc3bc87390d360f242f6911ea18703f408090c30772234a6b0c64b0c9e0c94525c67f1e1a187a4fdc68714910aae583899b13fe0aac1328d60927b27ec49e8d29072e30cc5254ad99bf63f0c55183ed188e3d8c3fd8ad9160a27fc91088d92512444c5264ad987da1fec57f8687133227e4132831b23662c0452491f308122b628d9c65f23530e5c7a3514584ca041c79b877f0f061ecc398833f0c7217fa623d0171f862a8c8a2913f1ec6311c6fd514580320fac6aa8b4319024dfc6884c47988e24fc0d8914513fe041c79b8d290ef20e4439c930f07ee3bba8a2d14511b2355c5824c4787d644ac8a881b10d0e27e40838d290722311a8b0c0191b723b94283850509b24b8c7f9861ca28b0ee48a251518d0e24ea457c3a3072e22ba8a2c019261e47e411a850525c536e600c863f0c8219fc30f8e751b7144fe759863f220645fc1258fd1227b0b3489cc3050cfd3f4600c8eb322fe190473a82b51fa144ae1f78657225310a497950c198a243048484d619ac21afa893c103072a34a285cc1b11a0242e48f5511f854a187a623c9f9175a3cdc6238432a22710244b042e9813e0ba285bc3051052380499548398c4220e430f4fc39f8642da129c3e904a542de575868715d13f0e7b18fc3154541f618e865f0f613f0e7e18dfa95f71a1c57d4fc39f8635c2820c25d1f0d3f0e7e1901795ea1a1c5774fc3986611a42878fc3161629342f7831d0cc62eda7e1cc330a1e3f0c3438b009f8711a42f7865b176e1a1c18e8a488e0b0edc3824aa39f862aa43438aa29fe7191c33f4fc38d161a245824f6394fe2a027b0c01910224b92775c50d20f93a0e013928c9c0319242d8867c9bf72bec3438afc9ae32c1c57fc68715fd29fe3438a7e93ef19842f79016883f27fc4fa89fd083e27ec3b489f6800b0f940024d6d86d20f549834c6387ce476249acaf51ae22c1a43fc65310f700647f942ab85562bd22aec11110cd0926124855c90cf0064741485d803209b448385f71ef921065dd861c907317dc7e748379d863802418c12521ad15ae2ee856a8abb006463190b7056e1492058c0c71ec23f0c0588f62845311c437240bf87aa071a05bc019024e49ea033c06711b20e64526406787360e94457406581d2055a031d29102ad01862ae8dfb126a35b202bce7d1c62183474240239e4e042a00cc0570d0e21ec00c8229106e0e448e8883900ce0194031806105461a1412e884110fe0c7433185ef21ce1eb434d850b1dd608a401188670a1a217409290408033015c3438229106e0e448e880bf016e20c400c82390ff63e32418d1bf1061006611491f91dea0062868c5cd0cf130062e090d0891730046618171091544362cf81b6a21304ac7fd510387e6027c1755101815601ba87ac5511c61433e119920ea157194429290a785860f7284fc05124b5001600290baa1271eb43db87390e361cc40b95041877a4102845d1270f5941ee2328bc5810e2f1283cc5df0ffd41ae043846509a941060308063034933260928cc90ca215042e39040a09f0c1465050418c960fa44c6823524be19f2812c4a71d393ffe18e831b13a13fee2e485469ff304046814fe78caa03b429d8b889fc3199c8954d11a5c641c24d2c9a5136215dc4d44021805200847098d1120893f7e5b182a915253f3633a843a9f8b021c0004fb98e3e041c65445b18b62140495543d787ca0f5a7dbc4a90b453e9675185449f1313242a14ab78a222ada7c0c0290c153df632985258a4a148c0164f7b8102020c72d4f77907e1a0a15cc5f90572187a68cc3e505760b9a369cc7b1eae0e1a07dc52501f5017610b83630da601721e9c3d31a313dd65248a69090e296a7a3cf470ce13dc632a90109edf101c1f083d69d9f00946414dfb86c237ea313c6271d9d3d962c6858913313d7633e8f5b81b6497a7acc37d01f118962fb84bf0c493d3625e870c98ab31540004f49930225d41ca889a9e7f19a41c54f0983fa081c2e281ca9dbf3b7c0724ef387de09bc1ac4ec38a922344582857f11b1399e13291f284a710241294e13875a43d214ac46913260a52700c8d111de2be42ca8b4c9a3b041c286846922c11d862ba8f090ec2128a683ccef0bde3d72677c5ef231d322e15c85f925b11d9603c82a28bcf15ec28885d1200911863da87651d2910861f583f31f7d106e1f984610bce441c2308d1d0bce384c1f283eb0cee399c54b8b57036210841cf8e0111f219ac68a8b39245e041c20d873d0e821df437887990a6a4294846845b099a021425384e91645106e0d88eef07ee) (ReplayFast.packedGroup 6 0xb6e1c691d484a702fc5838aa301662a04582870913361c1449f82530cee0fa44ff843705b61bbc58682ab8be20aaa377c93f150230cc3868a4d15fa06c42838d1115f2174428888a307ee2ffa16dca81063624fc4cd8aeb010e0b6c58686ef15fa145c58585ef1e361c5c3b98c51054a188425384d08ddf30cc5268a810b3e1bba129c0bf0e0a24fc384899b160a2a045838aa301663dc4575825313fe10dc16d8b0d18661e2452642db8636021c2f882a905b6234c38a83c90f7e06ac0d8861915fa129c8a147899ee22a049a38afd0ddf3b0c5858af90bde198c2e885111e45094e05f870913361c1449f8aeb010e2c145408b07154602cc664825311b227ec526822315fa06c43c481d915f21bbc76187c5229e2c32469c5f10e7a1cfc3d587190f8a180c62884cd0c311c2605f8b05160e2a8c0598655071a416c6448a4d23aa2a0457e893f161606c41fb91eb0e7a1d043d5879915fa3eec57c86670bde0fac33e91790e11228e58585ef0cca144479185cf0d051c6e3e28d88817f2a8c05f80b32236228c57f88d324564544343899915d22c044fc80870bde09942ff87b70d0a1c6c1c882db23e60a9418b8f6e91a72a8c8df80be914702cc55180bf237e101c9878f2907c2322482d8aff0d0e0e445248b0113f20c648f9825d05d6035469e40bf954630cc05f42aba12617fa05fc0bf15fe2a8c46988a3055629fa3f2c4a70fc9228e55180bf1146073405983e91ee22bec4fdc5170b82435c88881191939234e059838d15f518f622d91bc817f2a8c6198a7f15fe18f405f82ab93f61a1c18e89f9072e0aaa451d1510e0b02cc9198aa2855726645808e6713f102fe31e8aa314fe2bfc05983eb20b63dc48a881b113f60c7438282ab017e0e5c88240bf8b3e2f3c34383eb0b3e2c045818ae913f247cc254825d26120ef47c380bf1b691c1653f81b101662a8c1f58f7115fe0aac984937f08161a3e92f8f8527150aae451831d0d0e234c58089f903b647cc04282aa8c7b2a8c53f859f01660fa46648ad90e0a1a3c4fd8b09036232c40598aa307d23dc457f8a7f19922c2431e81b115b2167c32a8af70cce32046888515098a02e439b81c70d0e2ba48a08b028c7b06c418e865f0a2218f2658cf71182a3b0c6588af69d871954333851520e219f4995883899631524761868711a62ba409f8087194a43e465847058e0a2a8a57bc68715ed2c260598ad922a1235e132839723e5228e1ce8397114518f646b85f1055218f246bc8d7161216141ce85ef0c0d36f61548dbc929706c4288894aa46b0c648f952338caa2022748c4a90a2206c474885a8a45719542e4922a9b134b2c64147938f2616a24a5c94b229d18f66c4863ca45f199c2ee8680a4570f9c33c4ad98caa172456c50b787ee1e8a360d0b7107115fe111857f0d81487e1d98432a42f4dfc86151238a22159a554cd1d0a81217642e912280cf019c9698aa8a42b0aa48484c6998d2327265cc0b90479077e20385c9242a077c65c864b0cfd48562a0864923fd17862f080c2a41f0fb4889520b8256384a8fac12b259d1236132848c984f309c6ed4437886e27fa174c3f305d110de132899a816702cc551840707c24c240598aa323ca101c1f08fcb086d47c624283569a23320468851e5880e47948f7c60f0cfd479620391d5a4de474627e8682a3970ee434251bf876e1a12882c68713f1431e1de8434a157021c65e4019803242aa7f3c0191fcd3e9600c8fa4a18700649724f7d80323df2292c0190a493e2600c8f88971300645c44d6580323592264c019099107c600c81f0875700641d54d11803234427c2c0191f093e4600c8f9080d3006403450bd803248ca6c0c0191b01425600c92169e0700647815087803248aa83fc01925c521d600c887490ef006443b5061803242520ddc0190375405e00c921e9f8700649054f63803247d279dc019249d3bde00c92749ddb006493249078032241a755c01924293a8e00c8eaa9ca700648824d718032421a6abc01920fd030e00c80c2805b00640164d1d80323a8a49dc2bb12752eb684e82bb0c9e191c3108eed177619f249dc8390cf924b62fb9268883f0ca420790bc82e73cec49640b3a02e02cc20f85c31276338c059841f12761c342e18aa3218e3d8c6b88bad15f22c14586893f13fe14342f8831b020e20ac87283910efe1de43c187190e721a6c39881730cca266c9ad8a4c975b1a1c57b8b0313f2143432e85f106362eb43eb8d038f02340a49dc0b31276311e67487f3182124ee059841f0b862a8c1f686791bf644fc8638f631aaa35c46238687161a27fc49d899a988f2c0c4cc89f912770aa41328bd525a22f1a386c01909720da42df82b50a0e1c322dfc4b906d2481441486472271107e80b80b31ca624ec20f851d0cce177467186731a0a3bdc2df441f9276394c5518f631aaa35c468e8253083e0c6c623868725762bdc3b48b009277394c5518475016646746ab8d551ae23f0c60a893b0d0e2bac49a899b20c224fa49dcae9257624ec4cc9061810e33827e1c3eb1f1a142406b8f4d88760a747564e53954602cc6fd8e5319d23bde7b58c109ca702cc5518dfb1ec635546b88c331a3b394c57c8b0d1a3a293428685f10f020c7433287d69ca71a1c95d8af7160629248f8850d0be20c748b24dfb80320fb42e286790c7e)) (q (ReplayFast.packedGroup 6 0x1a1c059901f1322272455685c71ee2224c1f18acd24ea29e2449c66722f24b2460445f38cbe19c43f087af2212116c2abd19920d90e6e1f7826f07360e4448d439b8d12197c83686710fc21ebc05989c904de0fbc32b82eb0d0e10a455642498cbe227433887e10e5209241cd86891576262c6ff89e48737092444e80670d1241b432f86710fc21ca43d7919908b60e6c8718dff22b2224c07f890487371454394933d01fa456473742499cfe1a2432f889d0ce21f8439487af00ce416c12488a1117a231c18c89c90be246643e988bf08b6171c72342498cbe227433887e10e5209244f68ef11265092620d87e10f5e0efc8ab825d1235019e03392e114be019c1cd8a4304924354344839b0ce21f843bd8ae311962b2456f85ef1ff2143449b862f028229ea1cdc39b073a232a124c5f304de297c0338a430ce21a243ef87850fc21dec52f8abf22c62b8c4658ac915be17bc7fc850d126e18bc2ab8a7b0b9e000c12480fd1e6e2b422f9c06714864b843f8889d0cbe0c6433887e10d1217ca033c6891486019c51b8a39146614348408a3e80cf484c52188b7115a0e7403387870f76230446488c30bea121c3088361174522de3438ac5242619c43ef87850e66290c45b850d0166420456e48b791822af47c78a9e915b1dec3d792130722227445b8a37115a28e4520850d1ff217d43e98887062e415412e90e7147d22de1c887af25220e742fa88c11186143431788b71db20974873925a9487297c3448f651486458c57188cb15920e7433887df0e661e1465b8aa69ecb1a1c3448f65147a413e1ce8f689ecb1a1c3448a3d14be3d943384add8ce21f7c3c287330d12231c5638add1f1f04fc65bc4870ab632dc2e78f8e9ecb1f7c3c287e10f5e1a1c3448aa320da23145628ad72332272409f848708b62ab42ac850b0dc93ad63438a1a84fb17d4314827c97f72fec24a491b85c60bac74f930c910f246c4434d738a161fd24cbc9971d6a35cc56a49e38b32278a43bc0c110ed1576191855c9eab0fac867402187e2008250fc0c7143d07fe28081fe9de30e548ad423f81ba08fa6cac3d1209d327e1bc8c9e9563146455841ad80fe06b263fc2f11de109a6018826898cf00cc63f43fd841e0ff21e1c17d07852c3e068938e949f0bfc63349d581ba3652440c9d51101251e4a392728be72afc8ef88ca88bf117c2f985fc932f24cc446822712b1251e4cb8f650b2626a22becf550b1215f44a348db88ce119452788db027e2c3a6dacbff098604e46da52b5889611da92ac46708ca236a6c0c6510a36146448383548c5b171c2a28ab11b02116c3168354813b143493e4055813a0152116c07d04593cc61f892549b030c9454082851ded32de09f8cb71e612ade20880c2956b2adc55a486787763bdc43349439b0241c218fc943063d423e2e4908ea55f0c749b04867a0c2009c43352178cce485a52dc5c51279152e2a583648abb0eec1f1855d259d0a0e13981210505295652a8a5b14ad29562c4857d14a94a9e2e38ee494bb197432f8a5c94df197c32d8a6e94b715dc52d5155803a09ac97d510587d644147c3512586fe4492408c3ed10223442657c087036232ba5a4c5dd0cf92cd659a8d031691297e32d8a5e93df143c8aa49d593aa0e5c1cd89ee93ab29041d089d491cf42b447343d387a604e41a95297a54e09cc13692968ae314749008570a5571944193918aa54f0fc482a8359024e3bda94bc3f1016e3bdc1a9491b873a0e9448d51f1864a47c2949c687123d3ef63448fbc9b7b0c746de4a5f8cba197c52f524b810e492a948c39b073a2322946d10505c54a0e0838a26a4f703541735275863a0aa4792527197fe435a934c725002d49961dd8f3899cb39ec2548ce4a4c3035c6d2525b87360e7446352538d0e2b52927c68714cd492e0808000a4870e441fb8432a47304cc0004d03a5de041c681872ea45b02e492f4fb782063eda735ce6b13a60e6c4f6521f829a29fc14881a4871f4c741c751eba2863eea8e2c0ed026146fe025804f040d464613d901ea2f317742e09190a2a31484732514388261db283ac5dd20e9450668e853e885710ac33c49fba63a27ea543ca870afa2a227aacf55129139963358e64911f223c110822511ed44166d282e6a0a731ac6a281751bc93eee283850501853a8e05d823c9d233c540764e679e2a494a473c8f50b12239a4b0c3e1080625826e4c3ed20a536d63ff850117fd362630e861f098200ac1624cb190521882654cf8d087131f660093230ffd2ffe28b85c1179f327407585bc961319dc64e4b0787da4712581c6550a2e194a580cae900592bfe02482ea881b10340614afb95d23a8a540c12d15012bde2e38af70a8214fc23884c895ef171c28c8d1d099211cc2a34ae9a68615020e4c0eb03912a0608c802c94ff0cb49164a498812487a42ec669081e21743ce49fb81d209ea4cdc0e90715266663e9206914714340838ca90a650a0613982808f133474114471581fa4cf2384cdc9204d1c161f4935e8ddf12fc30e46c189723bea21bc31d05523a42129c67f0816141c85e41db8d8219fa05fc5e30cf902ce0598aa3017e094c1f0840722362bac21b899b245624fc0438f7f03561bbc4ff8c33149a076c98488d88ddf094c8df8aa287b341c433f86830c96191c42083d8886f2a8c0598253080e) (q (ReplayFast.packedGroup 6 0x10ca352c4bf17fd188e3528b3a896f12dc31143e991fe2cfc2c58b68813b240447788fd11c2027447443b7a0ae15b20c3c3e9076e20440c34ba39666118c58e499d88ca119c4ce4b1188ca119c5884b3d94ae299c4c98a6a931b00a48a843e987d2141c59e43e987d20edc21d898d046a2cf6688818696271a1c52849bd8d0e26f240ac8150052131a57ccc0317fa1274655800115f2074467f4af99a1a12746874adf805211ea564cac9138d05a6652816919791c162e485cb08e9061e1f492cd030e0fa41db8ef50e0a07cc11983530c962b4255fc6510a322a041ab4187830e33241f48f71131b20dc77a486780a611e241bcee31f190bfe17f8836874f3bdc55f42ff91a22b0a141c5c709d1061e1f48657076e061c141916d06b2192c32780431dc226348e24283853e061e1418fcb1de905be0b78e3102e235d20b7c18702de35e2141c2ff1dea0fa414183b7074e0444433887b104239d47c64ac790f6187a1e9c05108f50bfe77a82ff1f950ee626c91e885ff0ee41f482ff053e0d640cc843a85ff0ee41f483a705fe364c8b683250d6d0bfe05983e926120ee417f91cb07a50bfe77a91ab05060fa49bf826f01424c2477f82931aaa0ee40af83e9082e195c33c82ff09c7138c23a43a79e822b7a17fc33505fe366c4168ac718620d841d34ac798860bc45798031158d2b4620590bc905b2b44629435d95f20d744168d8686bb0d841ae8d8a95f343a471b4af3819e3ff2571ce5f1cba127462e4adfa5d6069256ec029003e04c2568ce3b093a38fa39ac0b904710e9e1d390090e6a30948018c34959326bc4c989c08d6f1adc2194ac7806e3382561cac30b2a15ec4774ac391f2160c5a64abf95020d4a51cca391cf12ad6080899388ce264c8cd46dd8e022be449f8af5160a2364526822322e6040436e4aaf91de2d341118954954f0aa44d746a592c62a645388d7b16b10bfe7428c6b1cc238c466c82ff019e1a9481e4aa586a20d4c0278ec6947331ac24e8e7c91db119c93f8dbe8ec3118c3b048c78b32160447648c18a2e231c22485bc917b2ab42348ab88b23164446047d5917a4bea31bc1070681019e0338fbc8ad7119c3b4452d8a3a199c2b5439b8c6e14d2033cd910d12019a187c41b0cce32043e38bab0185019e55287d500ce14b41878a3911d6195c1cd9253155e33b42f88687203e39fc4c88a79159a0c741548aa6955f39fc343901f20da264453c85f1063a0aa433c85c3159a2a9e28781b123650e6e51c8aa50faa019c296830f07c6195c33c85c307c60eec2ae92cf0a3e0e6a552ca390ff60c3a3eac0670a5a0c3c51c87d507224bc454fc8cb23451f56475841b0cbe1a1c73f906d028e2b3428792290ce21f842f887d5254523ae2e388ea948714543724a3994862a7c296830f1472197c5528a370d0e407c73f8e6f20da2b34083831922b217c4287900c954b46742964a9f8a5a0c3c52dc41b1ee128e6333913f0aaf1f1c7dd430f8d120c3c9148a5b1472019c296868712622644556808711c62b342548a9f024a433422d84d30ee61eac2ab4a9f9486296e3448a5b0a5a0c3c9148067024a435c866845b0d0e2ab456a8acd14f717c42fe84a9230d296e344830f24520c3c33792530a5a106c3438e6f155a238c18c9177159a097425482e3054a42443e187ab13922a8a51cc689061e019c2968f3d24510c3e344830e926f4b74061430f8a5a019c49b8a3920da0c3c343901f13222ab4640808714b639fc93e850f233a2b3252dcaad0a2a04944718543159a1314672430f82823cf418791570d0e39fc3d68991155a29e49408739063a0aa45668a5b07910c3e12e830e947324dc033868720da2ab42f88a7b1cfe0a5407e8a3894f7049451c4a438d0e41b4737899106e23a9a51bc68706e124de32f868706e228da296c6890a59232e3258d950cfd0ade08f83e5056e132238dcac3156918b62f88bb68a5b14b4343906d016639fc49b8ac48a5b290c1c880670a5a3ce40928aa10cbe02cc343906d158a29e42f88ef3063a2b5c4c88487055218b43c387bb0c220d841ae85590ab60f1428885cf0e7e1c6c566462d824a1ebc46589c90a1618b45564a438cbe2a8433887e10f5e290c83680b3233639fa521c65f154219c43f087af0a5a019c092868720da02cc46591991392142c22d87f5155928e61dd8ef2919717c432f862f24ca29e245bc38305d514b6465865f154219c43f0852d1cde197c5508a370b8e19c43f087af20da17c48cc845b116d28de33887e10f5e1a1c83680b313922ab2465c3971cdd14b64658e6f0cbe0c6492987af0be246643e9852d1cfd232e3bd8cf1119627aa519c687157127b612e917693cf142c8ba42b7865e0adc49ec37f07b924de2c090a092672aec5638aa50d922aba465c9e521ca279a464c45b1d29231e28b90690ffd165e3448a3c8b2316442cb8ab880cf3da403388c38b3202ca295c52b233123064608589118918d619c86350ce122fe0b58f68917b02e465082e2916f1ca418c929a80cf019c7de48ad9e2a3b6a033c0671b21228659e8b1319de2bca44ece910261224e2e1893c80cf41b4033865f209e19c43f087af233602ca2f9c6890d0e2ab2033c0671cfd092660887f320e9019e124868900cd0e6e333865706464492033d04f0736019c2f9906d0cbe19c43f0873b0f5e) (ReplayFast.packedGroup 6 0x358a29ccfc30a7d12de43d84b70059149e63d8f0d10c20e121c5c87b0dde00b2010c0350642062c0c38657247a19a48a1867d0a4e09b413991171cba355c7dd862100424c840598a3321b61c6c2d5829314fe0e2c4f189fb203d149e0c580350642061c32b90c520aa076c293812d02322a1a293c6690cfe3a1c11d88cf06fa22fa0edd0c50cd219fc8a1923d0642195c140812502222b1c72e8c7b265620a40158f4b06d6149a01ac18700ce14e40c38067146a09cc13681db0316195c07d80351a3a35e47b88e95069e199c83887f526563ae431040358316061c03381db146a03ec139826d1d221fec4108e950a0e00d411d890708f602cc62185611686199c2908a390d8a071c57c88869d2303ec13686571af328cc38d8a410c8e35e425d8e910c3d03ee13686570b7e03ec1a786791d8e187c31086471deb16ac33e4ec7a22e3c3405c8ea7a4be1a0a07dc5bf030e46746b0827306a619dc1f885b90a4a056c07d85b50c4248b44144a3583b6061c033818b1db235841aa8a35025a046456386a598f6360225ec12d023221ec30e8ac71db21a9425e8a81057e030c06d82a2946b28d4838845d1b03233c1514a3f9fe6187a0a5d30515ba12142df85b90e0208ec9aa85df205602cc28481970295076e0c380670316076c51f8f39024a36046b08e7306a5076e0c380670316195c333919d20e219f429c841503b60c143fd88211e8a188426c86791b860a7c483834f24cd370e8388187082a0c1430f864d1902195c8ce86670cfa076c410849308ba0a8c7f18d92949709b40c38a4b19a20a7c7a28dc29d2b1414748861f0c8e02fa748cf0d24d93a2e2df8e8b097e35e2745c18704e609b44839061022219dc2dc85df1a6d37a6786868294831c6c75b8fee947f061c51ac0b30d0e1a2473f8d63158a15ac56b47659f9e3dda1b5c4bd0eca030a1aed23f1db2061c525835502420444563887b005a31ec786836b0c3a0a8c2538f45031e02cc6f4835d147e29046798a349497192c3278a4a9d1339cc7a04c6f823204b432b802d089631ba612c3210222487c1aa43878cd2104c14583868a4b09b42928c25120d3a1e1c5886190c20a8a72ec87b005a401c30e4d878cee4322546cd811f4a4ce478a8d8688e311c48038283806a0a0a543c66910f6194c9ae82891a390e3e3349153232a103c496838e90bb3b641f183210cae21722c4ca870aee16245464c358a2e17040958bce8317061c1d680670316195c29c8e5d146630d46754e5d9bb60eb40c386571c923dc42e3834d0a8e150423986490a363474563867f057e1052724c71b0c8e39d428485e301723dda6fbc02b1d6d376e9a3834d21ad30d628a8657068a04640968c3498e717046714c3590f63b6a0c5c187075a019c1dd83910cae14e40c58ddb1467199c8ce871a9267197c2d2471b83b619f20c5c187075a019c29c83bb0ff62d0c6b18e4900ce16fc1c886891266297c38d8687147a2b5c338831d0bde062a499c23b104216fc14e8667190241c420a81c7060a0a8424980b30c3e188432684d709b61b146618af9120920b62f7862e8a730f8c0c385391db24b3c4098f39245631cc467823b117d204e1f183d908223b6405992cf0cae19e46518fbb10260c8c0c3882d256607cc94b8c73168624b46cd814a905b02cc65185cd1e8a467481a8d9b1aaa052c14f8dc2829711d4467816b147220b461a9255149e39a463a814b1b1d14e61dd83e307b20a740018ff10cae19e42088fbb0646061c499922b230214e4096823b26aa21ec76d82a105fe1a247b4868702d22642499c6571bee0f8c1ec84111f760eec1c88323030e0454093887b0c3a38043298edb0cb21c0405986710fc21a243bd8933231a28ca6fbc3e30cae19e41ec84111f7617348ce83bb0722061c6edc68914be1c046b18e7f0d0e169455640198c1e06fc00c86529b97089c110895e999f2d0c655d11124e1320e6558e47044e257a12cc93d04b20dfa622c7f319064a9422990f686ff0dfc77e4b0390f62c0a55fd181025a2afc43f4a4f988a376c6fb8dcb1be637bc667849d149d391e4668cab12712c366f581691bbe236257ec8cd02d22652575cb0d15d612a457e4e37820226ba6f0c0c1051931361f782ea984f23f459d8b591532258c97b8ae082d305a462682d7184d0d8e71d8deb1b1e0d8c4c04ddf91fa119c4744ca5994a22426c9c3550c9e0c9419384b7005a01dc1518e9f0c3d310e3f98d791885362e6c085409b0f195c7c883549aff2b741e94c71a09a0bfa637c12d228130466378c71182131be7438c6f093e3a22638c4a1093631c263eca990552270262ed189262631f2594cb29150930f661e8c5d1bbd148e0df85c50a4612fc2de4b299566294c4d181b5165132361378c8d12352a9e5a08aa7151535ee2fb84b786d612da6bcc5f70c3934de2848f8d00f206a2687c1fb02852bc657893771afd33c60d88d3699cb33946788b3a9a1b339467fd0e7222a2dc2678c46308ce2c92672c46508ce2c5265bd2231581305e60b81589957088c1108ada994b23e411288cc98e7305c0aa4c5398a62512635c0671295317624e8de098a72a145298b1b0d662aca621c4930fe603046584c3591fa496c4594c3180521704612c4bf19393046639849d1d15252e480889111de23cc45d88fd11c2252c44d4bfda0fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdbe52c8b31165a2cfc59d8a8b068a30e418e89f6868b29645a089af036a2a2a1a1cfb308d239fa188d12d1cfe0c0e70a8e7684d322d447088ff11de23a433185ef0a1a459a12cc0f90cfd088611d8995127229145598acb1c8e021c64d40f5a0de11a429a87790e6603d41108e8082eb31ac0a1882918a608ec8838dcb010e329c896868b03622a5a0b4c12b1f56441c6e58cbd1a26021c71b41618c8e187a0a1c995127229145598acb14fa2b4c21b8ae68257265449c8ab324962b0207ac92312aa2194495409da6da2b9200cc29d013a0d3400c80f5028607ec17540f79676162c5b240f5803202741a6829d116d006604e834501fa006414e83bb004202cc07a8667025603dc23a8ce51686050470d8e6915920be41688e5682570eb407a866701660274823802100320d141a680fd05420a741dd81870cae4d540958ce523e22b742fd8edb0a1614741bf82f91052122c4748901251623f2095c667208e03f428a91791db6096417c882909163e9a07ac0b3013a00641508297053a0eec01080f508ea33943808e3b18ea386c734812b039a049c13490db19c104ae67280fd26aa37ac56440f5875a02cc04e904700420a8414e83bb030e04ac9aa823b15862bf41b1823b15862bf467e82ff047605a204ec019053a02741f791a311960d5a04ec3ad0166006415083bb004203d4672809d02ea14b41d6829d000600841dd82a10166339404e866705f2320423a8297098a05841f8835716864aac6a78c751c76386c7348e571ef6363c249803d00b2090c067831101c210f493441758cce195c1b78155064e22b20b0c021030e0a841dd823b04b63e9a04ec4750e02353c63a809d02c6056c6c740f5875a006414e83bb01ea199c181832702aa45e41d683bb01ea0a7400c8303064e05541a18003054200840c381cb02c244242e4925c82c308ec28a8667102a02cc23e8fa71f6644b473b8d6308ca12a40b08d4d02ea37b223ec5151fc10d8e34588f886071454333865706ae3b6c33b854502b3407422585fa81eb2b6414e800300320a841dd83ad0042061c11d82ff21ae252c60f815901ea4c842a142f99eae19fa12dcb43183d089e0ac847c80330a7400c8c4d04b6343c113425b853a00646268383044f0a7400c8c4d07de0d5c32581431b3a19f20f2c1e51199045605e861c816f2a5c53688651699006614e8657060602dc113834504b60d8c17c811510f600621b1c3ad044e0eec18183451fe202dc150829d0042061c9aa878906c62b7423b919d0e023f2c3824789844e4d541d683bb1fe202dc1508297053a00840c386470cce376c30e87f308ea1c047e58afd149e2c346e5889a84b702dc181865723b2089c1a280b706060a8414e83ad077600840c3865726aa096c1b18a330fda4ad48238f8d0e021c16586878886c746040968b0284b702dc181829d0776195c32386791bb6187c30e85ab23e237a2113c303053a000c6b08356816f0eb432b836306460a740018887052e0be408a887b04b602dc49680f707760c0c7f882a10042061c33c861d03f607cc38087f30e0a2bf45278b0d1136089c4df4887853a0d8c00183230606195c49e82c3110e434400183230cae2afa443c29d06c6000c1dd8647110e2b7445fceb70c39221e1d686670c8e0d8c181829d00064d541dd8ff105420a5c01081870cae19e473a861d0a7a125c0598f8d05fe129c57e8a4f1b96265c4478cf311c10d8e32b871b0cce0d8a414c9951312226c4c0890d0d6626da181c3f107c60a8414e83ad077600840c386570606006c4438ced02b2376c059870108ea30544144887803e2902181c3f107c60d0c150829d075a0eec01081870cae02a41818a330e3602cc0ad8ddb20a21c04414cf4519ca37ac3c4ccfd15f912fe30f86210bee13021b7c5210abe0dbc340447d8e02307a181c3ad0cce191c1f880a907c619dc1508297053a0eec0108187188602cc30e83631bb616e425f8ccf08fa339433d815b06050d8e0c386571c910c0e1b18c1083cb22ec1fc88b480430794895802083cb061c010827500ce09bc3c488290646000c85d81e5060520a60108275030e019c1f7826f0286468c17582b51b3a105434144bb897618723c4c02107de09bc45b8187004209d403383ef04de000c1ab864b0c9e1da633f90f10c3d058660d8c3f02c230b2377c53d0cf1164618e8f2484ff315468b40359f9e1872010c035247a00848f58034831704b43c48a8082633a2409683210cae411433b92870a7d00860c58035026209fc010901918e6195c73381c3190213140c386ef20b21642377c18b006a04c413f86570042399c80c81c318e632042628187218a4d542c8c6870d12407c73b8aad14f226446578acc84ff00d432b818b0642008413f8861052600d432b818b0642008413f8861051219a409890c5208a19dc637427f806a062c098802106420494862866904da3d0433b8281151904c60108035030e04c46568e1301fa164434386891cee39fc6b18aad0be20a52098c657004200d43b48e67105209cc0c5818720b2070c13f81311686221a13fc27f052205440598187117e03f437748bf9e8a067a2c8c6890b21221e11d91908ed3061c34386891cfe358c56288bd0ed22b5a430c6690e163c544cc4829806a062c8628021030e03f405986efa6f61b1673b8e7f1326) (ReplayFast.packedGroup 6 0x2a5c0da89be82870a5408ec31104ba008413a818704f60c4405b801904ba050c6688651023a1e5a0a1c02104ea061c4b280b70042061c17f8ad90262050a188c275016e0fc400c818706b248fc79880fd01662d0c3624295a11e02da13ac0b707e2006432b91d9252e00ac1108d610a5a4152110c3f104ea323205bc295233a088400c80b706464bc476c826d04ba0f8c01081870622454c780875b21f211d40988d551c7639e46c7814306c229c2188c221003202dc19192f1247a204a110c295003202dc76c827304da0c8c1f186570b820e9c1108667235e41d2110c019016e4b3c79c832325e23b64139811910ba3fc414a90590042061c32b8fa70442372c11d82ff188a37946f983990d163dd214ac019016e3b6413692cf04e60a5419192f107c60dfc32b892d074e4342148c29107090a5614a85cd0042006405b832325e23b640c392cf07c63ce411d8fa70f3a305c467816a852b195c8ee80b684f704c46aa81431ac504c66728934816f006409892f1153e04c41f7826f04ea02dc3338187062104c605b8667169204c20edd0570166460c68685cf0f5a3c9c7d9912d1cfe27bc73b4131826202dc01086571466061c0598d6319ca09ec1ae41318166076c19080b7030e0a54092823b0042195c5198fa70232358c64084c50cce0d74098826d1f220daa098c0b703b6006428a866702610dae6e58fb3225a39dc23284a91bd9076e0c38021052a049432b80b7146603f47d38d6318a602cc0ed846504f50a5605b80210cae28cc00c80b3030e358c14a825d1b0e0d6214ac295132a24e483d8ab286bb3ecc0edd12d1cee2b9407dc4a919e502de05b80fb024a076c07e8353830e35541a5c6c50165076e00c818703b609d413783ef25e2192c188c2e3056a0a0620a867e83b702dc00c828106223a2c0ed4311850202dc07d8111024200645258ac7071621ec74f82bf06d61872140c6570af202dc07d8121024a04440c380190cae1c6c5258647158e43c43418035005635541ae416995320fe453840fb816e006401081870cae3bcc0b480fb064219a43698281218a0c44418825d0cd20d1605991c11aaa40c4672814306950c4605b816901f60c843348281003243141368f410cee0d1412e8ef30da600840c38657238240c40598ce506963554188434580322a320a1ccff0f6a39fc3c08f0726cd03ee00c80b702d203ec41880211de6061c059847519ca35541a2825d25a2395c55383511a1a1eb43da8fb30e721e04783814315950d4663e8b6e868b02dc00c83550c961fb469b4143868a1b245a9814314c10d2e5b78a9913822d3c5b682a9090e39520a1c9b3036a2a3a07dc02102d200647798187028603ec05982959a7e09ee7d9912d1cee1a2c2549067137e021c4af41698cae00640b48669016e431413682810642309472e42699d4602fa0bacb51167e15cc5b44169803202dc0a5cef31ac2292c1aa40fb964a2a644b18a7116ca2d644e0808719e103d632685f708f2151205bc14b0cae03ec05b80f5064219a40b48485030e08ec00c80211f4e218444e801b008605d40e4cf5902d505a66da900717fd052e05b80fb01ea19a419080190cae43147a0826d04e619dc7be84571e2a070a07ac0f5003200840c3814b0e0205a413783ef123505a611d930526aa3e9c7d9822119fa441c6e590aa829703d405b80fb0a2e36d408c812d0b822ffc015853881eb061c00c8ef3016e008411d90d70e02259413481690d3a02a400d8226816f03d405b866901f60c8432b814b090a2b74768905c8297008407d80b704ea03d49aa81870cd2006419086d30476195c08c870b05122a04803844b129605d47ac82ff029605ac4ca8291198505d633481570711052e6e582ff1bde37d465e84cd1f5503d600c80b7064203ec32b90c50526218205bc0f5029603f401081870e02259424580b704d1052e07a80fb025a061c00c8021029609bc1f787d525e1052e0e480fd26aa05d207ac0fb0296061c00c8ef30042050c4a580f506de0404883414b81f600647798187047600840a18cfd1296441c6e58fab010e052c82c92d1196a32cc1cc8a75055228c20a5c35506b2194473940f58ae2252c0a1882918a603d41b7412b817602fa07dc0fb06420064095834b0692246c6b080fa825703ec00c8ef31ac103ee0958019097a14d4978814b069e03ec1498aa51e7d052e25e81870a6a00640958701090a4bc49aa80fd00420d4433b814b0a4e187c66185ed1346270414a89ae825714d425e801906aa0d4c33b852525e241641368021030e04ac2dc80fb05263b1c310823b0e022eec1c3849104f621546848a4e8a4b09cc7828524897b14d400c86570a2e30c43828119025a241c543887b0c3e3a7c25e4705a1ae14d2352caaf1c8e121c447453580324bc432b85350d4a2b7452046a580324bc432b86a504da14b2352c535023204b443d801925e21a9430f453580324bc432b85350af319a438d4571969e23f46138579167514d600c92f106aa0064748452d8e363b1c0b045219ed615c228fc48506fd000e14e800289172b844668a4515ca2acc5608a7d15a62b6c23485ef0cc60c74287858b22c90ede28f83b688fb1484456412b82562332134c269116902de7d590cb08d214dc3bc868b0e6602da21bca3114e22604532914f14e909a645d831d04d1)) (q (ReplayFast.packedGroup 6 0x15de24e8bf08ae70ef4984876f07c2497c28484f90b75081e8d382068ae3197c63b45619f2e19f22aec58d06fd14e615d8c9718ad14d620382b31e5247446b8452d8552276a293ca6b246a2d9a292c31d0bde147a290c2652469147e2bb850d0c0d139e8fc930f1dc6035472944bd939238944fa44b7820e349a245d15d23f912165888ba288f70ccc8034471874623121d2c3a1074a229a209d14301850a2e209828b2489115e55083a1068910de63985dd1d9d100e28a8f8887e3143497e43ef9eb206921f1c5b10c390eee700861c876749c486b896d089236d21d6c3b3023e08c41d680d303510eb62e48dc8875714548648ae903f2399409743a782a206949a480471da50e662ee9192871f0f8420182c3123a389a1c4c3ed23b10e164b792af13b50dfe08386331c1a19c21bac5dd24990dbe94a802c86d734441a2435d8d0e25fa1acc65b0cbe29a21aac3e1080e0f621a9d07f0d050d3e1fb9026869b280c2c989f2869727f42c98a1c868b0d142c9922686931f3481e43478cee0baa1a2ca0f0b0227e2073c24318fe039a193c2e306ea02e41664325805222fa191c0971c850c465a78b5916de4d045924303889609a214acef50c4109ee2fb87650c4109d647984a911c109ce5928b5909522dba0b0c2bb02c224ea137c687121109b65598ae709522b4a134c24d20b9089e59c8b6516d62d3400c8eea844b199c67485dd0a41088692781db8d0e29a432d8a570b4a29420cbc9ab134e26b4698882c8317095c89e4169a1fe026c7e3913c82972c8c58a858b11c1051e05c8305251a139c17341438d162b92096c68714ad04ae3438b1e8233296408c8a60824f08947234125824a29843308a72824b198c3328b5082433d4459b41198ae629b208ac6210c3a191c13d411192be25442b989548043355c3414019967211a4591400380420f8c00c86572252006401083e30cae19e42e18f7123620c8c088800306fe147c015855c8007000c967411180420f8c00c83d9016f10447dd402180321fec00c8127004209bc1f792f12346051c325864f064a44f408a82ea81430e1c7dd4021824e008419083871f760062010c1270222195c0c380190256028405b81190042048205bc1870cce09ec32b90710502188422e80b9077219e41a78dc31b0102860938119030e044401081c7014202dc090cd631cfe02cc233809d0bde076c914811da25a42c473b40b7830e199c13d80190cae364c6b0892d0c3e241c3268e108143061c0108119062202dc0598b43014239fc13a85f108ce264c0ed811c814304640c3801902222d0c11d80210cce09ec0938d6120e2310c140862106aa117405c84d704e615840508a4f044e333208cc1111902199c00c865711d63dc428a8121023204b41a484710926462a090c11119d60062088c12101fa006408885bf024a0d4a090c1870042049400c81110b7e049c73f8d630cae170c33c8c9902863554059812108ce0974136827325a20d1c2fd847b1efa395c67f8aa70f6a1e046df8acb0d163b2a090c3550c960c9412c8ef700ee0a8a088c14b01fa04940c38d55069604946aa81430296048408880fd030e0064010887b096e2b1c30e82bf094e44b473f85a30b9e3dda0a5c1250286061c09380210296065c010818702d23554059818b08ce0d5412e83032259065e1b78ac08317192c193826902ba068a092c1430032049c09285c71b15050e00c81270042061c32b846b02861c040c585bf0b8619e41108485069e065c1658cc2844300640c58c990b7e050c38081870042049c4b2823b0166125414a8cb708ce08846f78227884e391a110c46b068a39dc154870108f6007400d80470596089c6e984271199062e0a18021030e08820a1c01906b2050c3608c3482870d6498280fd0032049c05981870042050c0c5802b092a0d34896868b12be29b435988f886b300642e381271b150d3654d8a3111762a3c1a2813f090e36120b4cb59169e05a42e88b64868b29f45188399117505a657081690c450c4647e80f7184d065e34e80490546065c050429584761c0436e8de50d4a39f213acae712d22a745af8b4125ee2402093c0190cae09d4093812b8b8633b433c4127830e00841dd812b1686049a13dd1390501049e0938363225a39fc345895f25ee2a5a05bc895016d09d6095818707760eb400c80210cae1c0411d80b30442170c64c8679092a0d3413a8ae51596391c6a842758e020d8c8658dcb108a441a110c23b0e022594059814306c6432c6e5910708ce04046f78d7f1a2504ae00c812b1ee20d3467541db8bfa39dc34587ad152e26fc6028a6c825700642e3818707760eb40108f7101660d346c1854121ae11cc324814302b608ec17f812b06c601ec60f4143919a2b2c2c18ae1119a29145728acb14fa2b4c33185ef027e121c18e905e824f24e44668a7d1c8e2b047978ad2823b24e44668101158102de4c08989121a26bc4ca889b136e0fe485c40198032047419192f1016e050405b811d06464acc32b801925e24a5c1f88ed9071e0c8c97891f51025047605b8019044202dc1f8811d208a09b412e80212416384c093827500320c8433486d30cae4ad4656818702622d0c1a28e57188e0d4494b83ab03b504760c3802104ea0c4412e811d028646740598d631a1a0d743d687390f7e2ca473b868b086e) (ReplayFast.packedGroup 6 0x9bc29086871352251c1bf4521a5321a1c908426fa5260c6494c826e891b283c187c5071a21065e23380b2824304ac0cb812102d319549534121832e04ac290848d02d21a1c59b895d0a4e0dfc12e830f024105a60cb8521091a0fac0958687166e257454a8d031696344433381688b133cd432092048a43065c3f8848da2c204aa0cbc1970a4212342c2c12b04a6192432385738c3a135c3724525937625fc4d8912313691486095819722361fc438682530c8e1964333861f054a0d1433887e10e761a1c11bc91513a2276c2c88a14832f065c11b8355091908de1aa87f0832f08dc1b58197091b26f413286870a4d065e095848d0cbe12dc29085071a2226941bf8671130a065c3f045218632197c2ec82650d0e1f848f986710a0e344459a8588896f1c34095448d8256141c6888a5506fe04b21b5c12b18ee197c2838d110d0e28244ed8a0f0a4a287211bc2372526197c34389491212249c132894d1e8d04ae001812a85fb00a40e2412b86d60bf4082825d091a0c641cb91f30255123617e8b1286d70bf43438a0285fb1a2417e8a3705fa0dac082825d0d0e11c651e8319081347cc56b436b9ce20bf6204836b08e20e8c1cb839105fa4c3c1fb868507d6041412e80b308ca18143d687390d0e22c49088a2d26fe0f14152910485fb0e5c059868705fa25fa238c47107224c3c1fb868507d6041412e80b308ca18143d686870e7227444ed8fff073a0f1445382a526fe4412238c10504ba02cc23286050f6a1ddc3438c4912dd111692b89d086d71024082836b04ba1a1c2388a69129e1cb43d984450c0911c634391f321ce0c6490887b707c2101c3989309068203fc458436b820a1a1c2388a1d0d0e274432f825d21ce1ecc3f386710caa1a1c059834506d6166428a8667114e09349bf867707d61206574827688e3274432f8a091a561692204c2370812041412e823725260c648f9868712b510261cb9292846f1a1c48a4105846e041483643bb8c9a0eea193c41b07e9094619382ea846f04142f980030d12102411b839104a204143378e6f203e11c43438105158a02cc2328ad708c247ea238d1430d0e32040618079054602cc13c846515ae47ec3d687b50f721e04649871f09024d2c55c440980061a2408282370d0e0d6623889ea84fb121c7464237846e04142f94237800608dc91e8250846f1a241ac865504a219a411b827d020a1a1c6c885f114f20c6c94c8b2115ae196c2229199176e1eb43db850b0e62062c7d882e301fa19dc204444588ca02ca204d2fd0a1615021f7c0ff0b0a19743f543598d1208dc13e810506b239dc343901f117a39fc8cc915d25dd09f63448251020a09f41ac86871cde0c6c33491430cfe0fdc85e8ad701ae17bc55182e5231e0a9484543598d0e29e213ec10504a20fd413e8669069b19549a3871a84fb041413e8a7713ca262c18d826523e62af213ec10508d21a1c13e834d13d6041c6938b20869b2444246890484fb27644c184b7124909ee13d861e84a304140018a37020a17cc082806704a21a243438a3d06322b5c8f982651642202c5518cf3094e188430e82b50c8e0a02128c003046f041473841ad860a187a082cc33069a06b408283bd046e000c34280b315e2164c2c08cab12b2286c4dc8a6715262d1c5aa83970cce188c0d882f9038e3f7c6d34105869a06b411b8104835b0fac12841058d0e000c53783bd0d0a256450d886f163a26e45b08a67152648441cb867106fe1fac7a387e10fce2ccc082825f0e761f043de835916c63f7c2fa861926c609f41e287d30c2e111427884a907ee06b45aa80c50ae50d6658e89591372021c5b080b31886188c60a8cd7090e2d1a1a6cc33046e2354537800311523ad433887e10e521a1c1f74251a6fe0ef4360423786b208dc7c38ead04a214d41de8bb311a21a3c1a5c6550cce14540c54237986610241a58359077a02cc2c085930d0a4844382823704ca0bf43b28b1e85fb11943854237877a26c44a38c810cce344490b86550a2a02e403c82fd0cee14fc151823715d24a1a1a5c3590166164c001834d06961b7448a440986b2000c29083b108121dbc5d983ab11a1148634386c9235a1c044cf8b1f0a422942380c6c906b202cc2cc8465112e1c2c44546c986b21a1c00188c3114d0d6634383588d1f0ad406b868e86b31c043648c8906b23e1c7568e9f10c614d4151921101660e441de86710fc21ebc394833b0eb633bc46e80ff12811d6e4ad80ff11ed1c063648c8906b2000c5018a1d0bde32247c38ead1d3e218c15180b307224482364c6870e021b241de86850eb6267c58f8a8304ca30cc18d8765a3e60e5c528475b816630cc232835924221c1438589bb12fe33bc1cb8ea88e1709945e24705923e256c46b89088e03000c5018915143a1b76001896f0166119467786d38f6a1ddc62446c98d0e1b246198359235a19c43f087290bb2242444b8ef112fd1b263438c330006287432d8a03114e27441ce86710fc21ebc362ccef01650fbe47a89591de2299a128cead10c63e1c8fc930f09ce0a8c1bd825107dd1b061f58ead22aa218c35b46b38a822ba429f9321025d1a9628b8c308c671704460427d8cc609f225dc5f7097507fe32681fe845314641144623a33a3b0a303c3eb1ec116ee001900e8b47199c8bc457984ca234a242c6870909))) (q (q (ReplayFast.packedGroup 6 0x43344c683a6801f416c034804508d619a408f828b156217241c88055014219441c3807107ce0504207812d237e21d400740718722047c145866900aa028432883871e7a0d647fd80450006146c328850b04ba19541c8845b00e2181491d87ad07ee1ce41c78a9714424b6c6cf438f8c0a1eb40018e6f1cee1a2c2f88acb15ca29f433092fc86b3445c326861e8143195414285ba80ab047c55880551dda028202ac11f00ee11cc02a428b808a11ac0228e030cd23cf432a800324561c6c8968fb31cde39dc13291570f5a3c9c3df867d229e173c9a08a8e808b30cc0224289809e09da08dc28915ed01a608f83ad15ee435c013811f15620fb4118811b0b9208040348289039643ac1c78140808b000c1ac80030cde1a1c3448391074214940228e7f1cde2c84132828b126245143158acc85170a2c64080c300f21a1c344841f14f239fc80b80b30352119c07e8cda896f0cac1448f4a808b12dc28a8f3d0caa05443358105008a16ea292c0030166057c33786870d1219b41d08e6f16422b5c56282650cd217bc24390e70f5a1ce43c287b90eda19f430883f7081e173c53c855b241a3bbc7b983c48a430aa42bc93628a3f195433c44bd8c8a3aca25bc5c71a2912ce1f293470f3912c68fc823522090e8664491eb00060d641d0841b02a212c433583910166450c64090bd126e025c12e826b05260b9c70792ff059a187425385f308ca461c30244b18742000c1c88105053e0d64246c1511e8a069a22bc66921791116334914314fe42f415c867d071648621d0cc8923d60e821e6d1430cd20a8c03c90bc8743000c73783a108ae02cc34385f315ae2b14232846119dd0e962078c3a86b31a1c1d28358837b009c1958289240d043e00d81bd021e49021a2c023068a027c09080671a3244fa1a2c00306890eee324864d0ed10d16090834516410c962e583e71f6a0c92090c00302410d4e04f8ead0b960fb41a98e4c846f0eec11b41218242111434383cc888b488401143cda35a11121ddc2330b960fb47888de71a96430a1c2c5df096108de1f6843a8243008c11b86551d5e048211bc02307da04842e582370466379c568867e846f008c910802302420e141f685cb1bce102c21d82370cf20eec04c90bc8777172c1f68417039a201499880eb263604d40178bb3170e2e941e68bb4870b002c0114365853a4c3a1a9c233013e3ab48bf82b5018612cc90e88211f05046e08d92b0864b12e486941bb8aee2fd2096c12d037508de7cf88350401048609086551012008a0edc44d102104860908023244202cc5a1823707ee0d4c0ed865f0ce21f843ef87af0e660c9418c8365070a455c8cc825d11b632446884385968619c43f0877b0f5e228423385a523ee237a1a9c12b102e088614e8c908257102c83f90bd0c8e39d2090c023024248840598b430442197c33887e10f5e0c942ec899d233204aa192c7af0fe212f48c68a00846f32547534121a3ca48846fd83bb1886475420581210e36191c73a8d88824318fc32081210cfa0c940aa8ed48257270c67789a08243190473a85088047008c0908003146d008e00181210cde0484246812b096e171c32a812100460e5c32f8ee50a3e1fc42f8868712de276c15480b3046e28744ed86550b8e3b944b782a90be2145c6718385141e1e1c3dd84870c220d84283855b0a0a173c1a9451f8b0a12de0908023072e04ac2838d110d0e02cc5048a0f0ad62872011c023024212361c8868480470484337812b004619542e38ee5096e123412986470a0e187462084b3018512de01186550256171c77284b7091b1a1c53589d1145a247c70382ab12fd008e011848d0d0e298c5358a570a1e42040594023891a04ac011868714c6274448f914514ad008e8b0897f12ee25e44b5890312fa141c0838e091a221de4011897a891b04ac386868713a2247c52b8107167a02ca1aec3eb0b110486001812b0242019c1ae848d07ca02dc29c448d8256048403382c306ba36e4238848d0d0e297c090806724221a2453c8a3d12622b3456b8ac5036217bc28887d71e461e642e785a9094e4e2a246c1211ce111c620d90710cf2051c20a435d82420d74590436b816e41c21aec121068b39bc344868704ca11c2161c70d240a19343238d6d0cfd04b616190868243000c095812d0caa171c772812d0256446c1a281210a420dac32f835c86d704841a28521025604b41b586870166123418789b10a4a1604597448d8d0e184c28b84371362160433887eb0fc203f43d790d90fe90dae3438986868b04b4095911b0ae2048409685f1025631dc1b5868713b60d1411bca15046e1cf483e851109190d161b586870b8e145c1c287e10ce2338c1a243858e761f041c283ef8fca42421b5c6870a5a25ba096c12106d604b41f7851f0d0e295c137831913d9147e09585270a56147a137cf870a6a3ab2096c12107de09bc09683190d0e4a644d4426f8a4e14ac13745278b224a4a1f7cfd718ee197c3438d2b0ce21f848c689f886d70484095852707d60dac2cc865f0632185c343917704ba14ac5448bab05c60a946888b2b1aaa0fbc33888e50fc24c2c39d934e8a570c6432f85f126060dfc39687270f6614ac34d46178a3e1a1c4a4451f863245dc12e865f07d617c4343851f12a62eac688459986d64a4c0968591948e0dfa293c12106d6) (ReplayFast.packedGroup 6 0x5a6129817502d20fac8ea812b01ae03747a6425382ea0fac1299347167d094e3ad8b6d02ea05a41ae8b270a5230cc539831d1bf646741c7839b0b222d4412e8e9f16d23ab4415886307220a8a0b4c75b16e205a459f8b6d1616119c6198a7323361ed43db87810e624ab447f922112ce2da42c3871e82d32dc45b681690eb605d41c68b5d164e12a46198a73063a48cc4b381b104a63bbc1e483f7054a18aa129c96702ea30cc539873d0e7e1cac3e28ef1212223fc15283bd096105a60b48175938a0fa44b3817508c62c9c88d8a9b000628a45b68253025a2dc2129c17508c62c9c88d8a9b07d2259c6198a7300062db45b48a2907de2d740d890b516160c74187825316a20494323861f0af6174428882a5257e3cb41af8dce87df171c1f782c316e1118e3ad846316d9077607f8ef104460772231c335216a118c2328b0a88c727141f48bc512cd05d63ad8b3f07d2259c6198a73066a0c642318b5102ea228c85a8b6c88c70c3c4e283e9071e2cfc4b38b69164e021c585858708c61dd429b439b89962cfc1c78b85067e400439786030f020e6a1f4cb6d186629cc9198b3f138a1d945b8814115360aa40018a2906320fa459383ed216a2e142bc8823185e409c89b93648ecb48cc59f800314522da46198a731bf62d74944922111fd0fa61f483ed0b96379c788867f0c3e147e1828fba87d3172c1f689c516e2050454d82a90a3e19e431f82f924420fa45ea451f8b960fb428f43ef938a0aa451483190a2e17c485a8f1b0e7a1f0c1f792ae8eb7000c514470d801e0e5452c430b801e0c2a385c00f13951c16491810714b10e9608383a48e03003c73546dd8b6a3f3a364c4fd01851b060018e6e8ba71cd414643598ba61a0a13fc35904fd1a9600e93368d33020481d468f968635121c3c38712e919be0948d1c8cdb003c457800f149a0e5446c465b9ec606fc7aa457d8e521dec19d863b202904462be81108ca33aac1ef462b9e520fac212462381aa369230bc05f010613b47ca460582820b222dbc12100cd1696007901a8b3314ac341424b8496000c13b459187d60b9c7c3862109b649822c4c3bd23f115de13285768b0b099481f458184ca0c6c2f881ab1ca24d8c78d873c8aef000c4eb457191360aa445d456b915628842c58a0c8ab7157c2b2824c8a73012c66391d924c114d626c86788a5b307c673852d181a05e4611452d99ce303c609452ba432497a293cd49183205f40b38c2a8a4b006c56f451b9a3a150a158c2b11471146666b8c07093a335225bc1f9025e3bb44cd416b81d205aa259c32d1e3912363ed913488af4dc444d4451804e006c13b444592c62a645ac827306a206c46d5442783f246e2212d27b2519107e126811a883b365417343cda1ee124424a84510b6d0ece44d88e10266348c0538fc511210eb60258d42801f003c6198d62874f0f948ca43a5a00218120eecf1903b90e866008b38873f25a40838b40871f2cfc0838966870f26bc083890c86ef087448943598002315416b8d2c85e30bc467c434d921a03fc44d4317836228620dec1b11ddd06064748b3904462542031c0631e2a055a007cc33001d049e0fc8ab0808b1724094909f2679003e91e8181008a000c0078127062e0e1c2f789e11686119c8a1919d06ee3eec34c886b114906060228003001e06f40938317070e17bc1a6838f0cc21434737868b25fa23343bc91ce824f0114001800f070e049c335914313c2000c1a6868b1f7623342ca85ef114a33bc25287b503021ea492885ea837b227c53e4127808a000c00783910cd206f41c78387069a278409388a505ff11944388cee824f0e3c1c389e1090e0bfc1a685c706b208a411d8885092a049c6f9438f942623bc1cf8aca870f23fc572839f14510dde50c88f3073e2b4a1acc2291e7611cc0948546869b2b6c47c839f14410c5e4748ac1073e28320a1d02308f2150a096c2650555047606b90bc80e314342ba9080801f30cc0078003008a0e4409684b700e2450c059841f1902119c08e841b23d611d4737809d1f6633bc3d687b50e721e040a18adb152e109c212841d06360f146eb82a51ae20b9a0a1c4670b0e1a2c34c919d15a5047605984670722107c8a18045058a050c7378e7723321eb439c811d15b626fc54b841d25b504762c3862b0239050e7dd919d04f504b6096807108ce2a8a096c00f1aaa011473f8669016604b45b48143169904b63348045025a2f940a1c4870cc2494478f412d808a050a038c00f1cfd01a62fb862680ab19a41d2400f986647ac1c88069001e01540228071025a01c425983b280e3044c091865500e21464334867f10fe0ddc7ae848d0889046e12b82e280e3044c09184c91aca3bb46454055a3d60e440348055001e12cc0228669023601c4600812c80e302cc99080710b82145c3f68c688237450c334867f08ae20fc7a288552432067c28b8c010d4a0df469083cc80d3003c1c880690cd2171c32a80030cf20fd4207811b187501a6007804500d10a2e1bb82a280d3195403480a1025b01c40594069800601a4334923d01663ecc2328e6f0a2e170407e865507ea0d345e78db51cee401c18b882308d501a60018655016601a405080719f6644b40388e76814319a48f3871a80e3119453d40698cd2479c60093210a2e17041fa834d18ba327202ac4b70a2a)) (q (ReplayFast.packedGroup 6 0x55c6ba8551002a3494032849b03de470c27a8e3482af38c400a8d2500ca00c40c9807b0036011c0ab8e2b219a05da0f7c52f173a1d62045c4a7049e005469280391c62019401880c9041e07542f290330456132c0f786f91c563e4c42c808b1c59093e62780c700dd086e01884db011713fc284406f9c5e38c4627803109f2142427c80151a4a00cc03280311796132c26d84d909ae331471584a100de022c35081cd03aa074c3a286cd1b8e368c42d80c3047a35d41768417100241cc71483c104360ffa125cdf905ae388a116c4490fee15ba109c4ff00624e5a09ac0151a4a074c07186a10d461b7c35781b7002a34940e98031042a084c7198e290a02394c09a421f9c321c747a941e7802a34940e780e300ca38c40f39013189e08160f78e2a8307388c00a8d2501c6082437181b70b3e38d403280d1045638c475c8e2b002a349407184f900ca060c80985e50d8638cc3a985e31dd2152471684f5238507be22480471031079e00a8d250306033440e83c31c6638ac8318eb91c5a167c24f83a88307082400a8d2501c635d40c18c4f019a319c1e186e31c5606dc0e8c59f1d71060e10e8015034635d469280e300ca1af471590130d861b347c580e51c5a1524248417d81a23f720bcc85924c6404a0b7c003025d05b601b8f9882cf2734662414b894238c20a2c49f1c6104d670f80ef943e388a047ce3505ea388a045cc87018e410a044ce231c6a0bd437f40138ea61b342448013028900ee0748043031e04d200ac03b1c5638c400a8c4f094202ca00ac0b30062005401d8e311686063c7708dc7011213f492f80031a5635547158bcb093638b414f84931bf22bc42298d33097a09944a340899c622d0c6aa8e2b006238cc94f8f0f0bca40847a58af1068a2c142338b388077005401d8d551c6100ee2a480891c5a38c40458c4f011e019427284d7198a00ec717408f811238b424f801500ca00c423b84491c5e00ec4298cc50eb20dec84186fb1b8e073440e925f1c65022e2a4808900a200c4770807b031e371c6ba856924be014400a808b000604dc2e584cb0416022471680651796139426b8cc51c5e032404780e51b46079c33c408f89da110c0e686cf0da21d5c3578617095a023c1768613054e0b3c3028e1e81170054292408980a23f5400ac031002a022c71590211c5a0224718408b802a00c48108e2d00be38c429e805100ca2f2c81c850924be3e142758e331c5e38d42a68679198e388c66282f50076313c770808b053e371c6ba8df9041608b200ac0151c5a3b04077411f9bf201946278e2305ae0d22077c4fb04521b9428a8498802b08a471880151c561b9428a80ee802b38c400a814b0117063c35e403b893e05b200ac4d71c5e13b427282df198a005402f8e31099600c46ba8551016600ec24f81e3189d00ee6e38d75041603240328113023e069c14f8df91c4600ec3fc82d70d621ab47bc86d1161e0bbc0728e290116387a00ace3100ca005427284d7198a38bc0b38ee1031a313c6ba849f0aa205b65e08c8682cf38c435e814b989e127c05940159c62019471586e512da14547668015235638cc6d18d750a9e3b7c42c40ef892a38b4044c49b01650196018815f00ca371c0448c4f1c6205bc0be8d2523563d9c33591e11686145443b8f711f1902260af8089119e3492046c133025e03bc29f40899c62057c35e8e2b00ca371c01880fd02ce35d47648ffb011a172c04483b91c5d02267188089198a057c2668cf7029502360af80fd00ca371c71881671aea3b2401891e1190a02241029359259102260328dc7011a07bc692808902be46ea046c0651b8e057c0188238811305b46274065811a019469281791c6101960af8089189e1af4074815f0112313c0218003025e4c6c9508064826b000c09a416d82fa38c2046ce3102da35d2045d1191b4500c60188e348113060c71840319c62093c7158e2305ea036c627805901ae3314018807d01ba371c06284a11f321a840448e3309ee083c3b34089818a036c06b8cc501ba371c1278e2b189e00c42508f99043e1a8c3578e230116368c0e88a1f01120f0c70f82cf1a4a013c125408b8d461abc350824f1c56388c17a80db189e016406b8cc5006201f406e8dc7018a0b8458787671c52082c6ba80f10116133471785b5101a3d4c0e68a1f07aa387a045c08d01160b4c0e691191c3d0b8627a84f11c5a1fcc717421f8d521c9435186af1f52388c17a8c4f00b237e440187f91fd20b5c69284cd039a07441868e2f1b46087c07586e70c1613dc719424f9c460bd406d8c4f00b2035c662803100fa03746e380c517963b0471684f51c62127c7cc86a10d461aa43a98b0f0ece1abc3928e29041e08241058e331b4635d41278df91fd20b5c170424f81e2036c06e824f0352419498e866b06f2156c7c8424f81e2093c2a485650abe122421e8b88849f03c406d80dd183a327c1c08f910896093c1268fe70b663a0a1f4c3af1ca50e6e13285ff22ba3eba1c7c31b04ca455c15491770f5a0e4439c934f08650d76118807a800b06fc0024325864a0502129c163069105a62879284813b05a404e417582d2003c001888082d305a454d840702ea05a454d930f1e520a74756825312ce07846d48fc884a705d4001930f1866094c14e8ead010a23fc5148a7303ba2da2129d30b02e9) (q (ReplayFast.packedGroup 6 0x11643098e331b4638a4009d17b06260f5433d818a802335d4716804b1c5e00546928065189e00cc00880390026214a01ccc4f028a38b2008cd7521ea38b2004c0151a4a35d4070804b1c5e38b427680651796132c0048e2b099a33140088c4f22fa01bc71984fd007215242f18539054500e601f903700271d643ae8edd0d5644049624011802a3494070804b1c5e13b40038dc700ca010443186db039a368c71882110936154480980130d8500266ba84cb1c5a00c40048cc524be38cc10c80110196388a008ce310aa2005469280e1009638bc276808300ca023c35d4009800e371c5e58fc91399001e047804b1c5e00e4715800709de083c10e8083002a34940188bcb1c6214bc0088c4f00b2368c045859f001238647a98ffb07ce029424d8e2d09f6030c81c8429043d02960038e310bca2bba045ce31014a1e3400a8d25009638bc00380391c5613bc29785e50882019401880a707fa166c3cf849b0eae022a053c5490a9a366c71640a5809638bc01c8e2b000e13bc22080310ea61d3442c808b89560c54716405981c6073c2d084f31816213201cc0391d8238b201cc0071c62179401c804b1c5e13bc107808300ca017c71180d10d2e0bd471a4039802a34940e681d502cd001e0258e2f000e13c471a4009802a3494718852f043a012c71780651aea068c07091bb01563312003ce35000e38a41068e311c6608740258e2f0106005469280650602002471580a5198a00e406481d5015a016462786bd0346418c716805f21121bd4045405980b2029a056c0151a4a029466281d50192002471580071c520c041068e311c66012c7178083015a313c02c849f1f2a38b463390631ae902b60528cc5002a349406480091c56001c7148301041a38cc10e804b1c5e020c018804700f6068c8318e2d00be1ae4357829f04963372053cf4f1f3102960048e2b1c6600c427e86fc8013001c7148301041a38c40258e2f0106005469280650a5e004462780a50012017c71680ab014e3312055c4cd10a102960258e2f010638c40038e29041a0c040088c4f002a3494052849b1c5a029c66280c9099a201c35c40a79c66087400a91bb205e0682052ce31000e38a405280d11c4502960258e2f010608341808011189e110400a8d250a5e00fc0328f9521121d3c37a846d099613346628863039a022e0be8e228023016425080cd1e9e05b2003ce311c6608740258e2f002a00c427e8e531c3e00447158441000e313c0d48059094203340b686a11f521d3471a86990fde0824105859f1b4635d47a980f1081a0552003ce35002238cc01884fd1ca6012c7178e1f0c2a38ac0188e23053e37e487d87130e9607ac00340119c660044627803109fa394c70f829f1bf2388c71a80d100963e7471740119c6600c427e8e531c3e38c40258e2f010600546928065019a004424f8e2d1c6a215c83182fb0a92486c6ba4011802a34940198e33006213f47298e1f1c623e6435186af002233140ea80ee80231a8c7af86a11f5a3ea406680151a4a00cc02c803109fa394c70f83f7009638bc0328fd9139a1b2416781cd1c6a45ec1768e231d2e1a6415790fb002208247d0406f907a154c36b875d206d012e00a808b198a01bc02080a5009638ac26f822c8097029c0e680a5089e13fc0568da3009638cc10a80151a4a038c0458cc51c62019480986c30dbe06dc2cf8d1a814f022c662806f008200c43ec40a581163314037804100621f640258e331c6238b403780151a4a02b46d180e300ca07340bc820480df012c71984a700dd012e0458cc509b6140400a8d25015a368c071808b198a38c40328031017a38ac02580a7014a034c0e6801f189e404c1e184c10d8602ac2cf90288097005469280bd1c5600fc0568da301c601fc0458cc500620b3c063801f0082012c92c8c4f1bf2184c02c81f105da0ad470f8245055a1c3c34a843f043638b2063c0bd1c56022c66280310146073409a8dc703ee031a09ac0151a4a38c40568da301c6019480986c70269031e1f98bcb0cf102f60458cc500622f2c89784dd1d62420a056c08b198a129c01884db018e38cc05681cd10c601be627806f019e388a056c0bd002a435c018808b198a136c7188d25015a27346d28e2b020a14bc4a840ad817a00c40458cc5018e38cc26d84f91c62129c0f092011b8e02b42618177189e033403741778082034c15c802c815b179400a8d2500ca10f4224844f1c5638b4297849b0a9a02b205ec031011633140638e3309b613e471880151a4a019405e91b70ade13040f08e2b1c5a10f46e3852f09361002063c4db0b6a1b741238029003e17dc0e5909d0149022e71880151a4a01940188085018e371c0458e3309f205dc6d185b51d723e14715852f030635d4070885109962eec3338d6a830716d427c821f1ea61314160883882ef031c6e380151a4a075471880e3041204d436384f303ce38ac37b8eb90dc2443209ac6f90305031e71880151a4a01940bb8c4f018e0694716849f190e07bc6d181d3078604d40e88e2a83df05dc62780651c620694716849f190e1a9c3c884a7049e38cc00a8d250b6a3ae47668e2b0a9214bc2ce41a5894e05dc1278e330062313c718801503de368c2da8bbb1dd206944a1823e83df031c00a8d2503a60f0c1098e2a82ef05dc2278ebc82ef00541028e2d1c62) (ReplayFast.packedGroup 6 0x82e09088e684133fec8de91c90cdd02369a89134808f151c0238aa88087151c021808c840b3a945748dd50a8107de2458dfe802f171400b8cbf0bb6196a0fac8f50012299c5aa81a5229107c626b861c83a3074499041ef892a125c0158de083d707ac2db81e783ce02ca0f5cc330d122a820f3c59321c202ca0eacfb101a1014e02985ba83a729b4090859683a3009c57b852483972bdc43141c180060efa0dbc8bb03531a1c068408d811a151a0d2c5950b1e00220d1c355028106860078d6683070fcc191417d804a16fa0bcc5f31f6505de0078c2882eb037492f416d8b860e12092ca5f0249059e00789ce82bb057c12d40358c8e00d20abc3ed1e11052e0079202828b0fcc49b40f7a15a03da09fcc71168504d607f9146823f14ac33e4017997e176c0df8017212904462ae8008821b106c33f81471f750426007837081e32884077ca1b014a39ba072c00f02420dc2071c0fd020e0e82063c0c700410386199892c81a745c496b40d181a62a4c0688a9681a7034c6198a7881a71a2454b40d1824238e2066c89b12ea040c4d740c99a46008c8d040c7801e0e54536403f807e260205ec08703b902b630988f30112144474e87950d164aa44668c33116902ae1a0833f001e0c6445a40a79a8e229a052cc330241024626a918519dd023e02c8032811725a44ab84a91289022613a890080e7019c13689cf139612a43f8839314e901be6e68ccb03aa34ba02fc93f0b062552020c8e1264a2242012c04106d201042e18025233e19147b74025a3d6019c012403f8aee29c2012c0250082170c037803f064a467402f85171f76421420881c106120a1c032c2291601009602085c300de12d401285b500e6019400e80b70ca101ce012864b0cf60f7a032c5c3008201bc01285b500ca19d432283dc80cb3f4c2e1806f004a4e142da84b518c6467c32983291d56170c604806508e625b2032c06700bf35546b18aa31cde39dc73f899300e208ba020c0410972017c1f084a7054a02cc26b896d1ac639dc6e28e7e80bf010425c85c300ca00fc33c864500be3bf2037c65723b901961e785b50cf2195c012405f857a3eea020c5c3008219e41e783cb18f24212020c63f0aad00fe2e183e50cf200fc32283e505ce0f5c04d8505156d00fe1598fba8043057c019839100424c3c20591f90d0a000c512809d0bde3f2c40b805f20b600fc020856b1a221e3c50940218006288404e8a2500ca1fc4007815f1e92275c01983910096165434289df063a01bc01c8ab5008201cc010843907ee102c96b873d0f5633bc7dd803e8043057c019842d0e6a0082039c39102be00cc21d8f71106d01be00180650722057c0198685256e012c04e800f13ae0fb440884331426056c7ab813f090e366c6be406582ea000c0328a2502be00cc1c884350006012c21c840b1f7632c401f84a719e501960af8fcb000628940af8033072208cc11b8a21007e344450982ff13fd017e001905b220645fc1a9826b0599016e1618a6480b3003c09088a880ab003c01981211169012e33689fe80831c34506403f801e281c1ca8a52807b348c91c403980720e541ce8003123100e600789230746000c487403380061692018cf810db9005e1f082b3080a0f6a00ac15501e611f2009c955090e24fa008c02b003e09da004c009157230cc59c81211665002620b8e7e800b171400240078166001c71580110296313a003c009006240840188009002e331442b84fb000e371c00a84cb002635a4008811e802f1394810401180123b04008401399d63e32008c0071b8e00440098ec91ae9004e0088e311c56001c6e38bcb053e37e40098cc500821a7465d867907d63d12009c0151a4a038402d804b1c5e110401f80830066004c00b4033809638bc22084cd002a3494297803f006611bc070806504c6043400986ca80671d44009c725011100460258009000e371c0188bcb2042172c0fa84e88013001c6e38e2d0012055c7168c4f028a005469280330022012c7178e2d00ca01ca008c0071b8e0024716804b002a00c42a480111c621534719823d047213f476690d7022241fc009814d00aa292491d8b088027012c00a8d2500624c9c0ae90f90036368c84281d301463312008c5491c5a00240258011264e43e400985c50b79004e718854d1c66152476640119c5a38c42a68e33000e371c8a18d56801338b46ba90f51c5a012c717844309da35d40048039091e004c3678757095a184c36a87491ebe1abc00880151a4a038402f80071b8e020c0328bcb1c6a45ec314829f1bf200f4348824100b2368c108808b00de0734084825f01223f24662408b8116101c95c408b882e38a41ff83c1261e0b2a037c0071e8a371a02cc05f009638bc04180151a4a0384221803d0d2209040038dc709da1d5c2568613191e167c01880591c52085c0378f45002a349401e8f5f0d5e001c6e38065039a07840848cc504be0242037c41707fe0f040e581c700360d7202cc3d52571004e0258e2f1c5a35d4004844309da004400a8d2501c2017c0038dc7010601940188bcb18b620f4072845906b638cc6d18e29053e37e401e8013095a1dac34a8241048a387c8798e5307aa43bc21685df038e3f24175401380962f2c30980128073005469280e1009638bc22184ed00ca2f2c3aa87590eae3b74256883d01ca))))) (q (q (q (ReplayFast.packedGroup 6 0x39402581d3063247cc023404b800603c413280e50d1248f4068831b0811011e343868915ad010e00786710c6a18c48af4039822202ca00ac9511abe2832006c6851866057c01c8021008e003489a80dd09190036010815f002a00e40598047008601bc7728c43001a150435980630d4a05ac032400d82be145493582b10a760032021c08d01b6078c021404782660324347403987da10cc40b812b002b30cc0af80210072011c025806f002a0032025cc33009610b402f81f300c601be32a8b4317cd018e400804a80bf1a9409986b725723dc40758288809710cc98783ed0d4a0a242e982a2808f00e40af8fcd087647e421c83ed008e1a9414481c90545011e010815f02ca00541be837907020a8c031801104d214545a19052802b00540ad40398042057c14f91bb1d5a30cc01c843b226a10e41f683f71eae011c082804b119e01bc444805f256e06ac4c4834d217d011e1f680470a0e4bd2023c6bd1d7604fc00e80470192351201cc03900420a64003815f23760a7c06c81e300f6007c24980730fba04fc66c8e171cfa39840738e8480e700e47c6405f8042334c13f80ff1455012e4b4890d030a24aa01cc15f00420a7c8dd8ead0532105c06080bb0592078c03d92f51f76006c01c9351039a08245a18fc0807302ec756843b02ae05fc08288891a22017c96a890c8067170c772402180660e541ce8020806704a41d1809d02be00cc09483a30096003c53885ef018e1654039803907da04bc0bd8103094a29647b88a52825f0e4401983ed001e29c42f7812f123609748f28711146101ce0af8129074600cc1c881cd01fe01cc097c00f14e200cc1c8803f0e221a14518412982be023c010411b814e3ec40db40e183aa03c204ac70102ee2892026d05b00d2013432a84710117106c688808b012a3502045c65500d200ac026808b00060382045c02b0836344415c802d0286022c06b82ea81170a74039cfcb23f1013620d8f710caa199c28a802b1016093402685c126022bec83a404d80560aec64084be805701a4015806708363dc482d81050caa1454026811b0c460a748fc404d8cce062c20383648057416c333808b009a04a4015815102b2053c01680730caa112c20d815305cd01ce045812900562bdc4718159000602cc097866700d243340c8818f013a19f42b18d6305621c2c0398cf282b3022c02681290056054457b86670a2a15b40ac844708f1056628a808b0cce04a4015804d0caa14fc7c49345076e054e1e8867e82a3106c00f8d97080504be333924d0f8e178411a91da809b022c094802b025e007c0268402828700a40e88402825f022c094802b15ee3fda015c515003a00ac0a182b70b820922094c08b0cce106c28a8655083e01a41a5811b15ee04a41c190cc82532bdc0e586670006195498f804d177a13241b7411b88360b9a045c41b01163dc408d91db02ea4932093d08705fa0f6a08dc41b1ee2199c28a8655031603ce171926105cd03ae21291f88117199c034841b0a2a070411d808b2592296c079934701d6071c40a87c7025242f406d816481e7106c9a381c48117085411d8069038200cc33380030a2a4c046cc80f3043e342c142811b102a04a46f1808b01fe054a08dc0f32602085411d8069038200cc3338515050a20546f187c7011642f404a888881e74c0410a823b00d2070401986670006145432a811b0c9e4ccc0798eab0662049c40a81291bc6022c0aa87a1111103ce00180690382046c9808215006608ec6cc8d0b025e46ec079815301fe07940a84153862e277a0a8c069083637741d78f71014503ce0e0889102ca03cc0aa412f91123efa08dc6550a2a3b6c98080690cce000c20d9011042a08ec0e08033083620546f18aeb01160564257811b1112415c10c4129838200cc11d8067011208546f1406982a204bc28a85c921be19543358129049a01a41818f0282a30544097812900d219ac28a865504d20c0c001842682a304a4859934b0a0619548e68492825f054c0978151025219ac20d85150caa433417183b704ae13220a9ce99025f106c094812f06ae01a433585150caa0b8c733905b086e062c0e283a6825f04bc0948cdf0c4e04a4097866b0caa0eda097c1290cd6145432a815302de01442258479005a095c1748003025d05be950841b15fe054c0b7412f842604ba08dc5fb04d2046a094c19d03f20cac19480690836080409481511e7a290c1da92310396094420e822a825308a4100812906560674781422984020c84196841b025e3be457f4201a19a067620d86550dde106c9a381f90836067411485c9040108a64e680690652106c33585150caa0b9c8a1873683f3322420d8f71065201a482d8cb919421092034c00300d20cac19681f9045208bc016844f269608b2117c0690c9e1872116d05b025d08ae14d8290845307e410fc049083635020fcc1f904e207e410d804d2199086e20d82ea843346ec61e41f980d20cac28d806906560cb43278fc30c3902d619c80f080d302d466f85f70bf2106c866806902a600b40268d4080d301a466f40b58cd6000c66f85f90bee02d420d85150caa132443f812903f22e2457f812e816b14540a991970cd6388428180b4842b320c65242138426000c099853d00060eac0994213804e00a4264852484233ebc068420f8d0e03c2106c5b711cd) (ReplayFast.packedGroup 6 0x7146f8801e80f701ec241411780f61a32088c07b1dad01060208be681ff05940cf801681cf36cc6d8849d186d0356078870901a102ee1f985c523b2379c32088410cf902be5ff8c00815b099449040aba1ce02ac2328b18815744548738b5a8137008419e40898d122b3a03ac68b01a10156081857c808306545ca403d812a119c185402b97362dd40b88b90803f071c0e2801b024d005e47e801700aa240400180a70056115c00f90d712da03f422d92bd0155007e02a890111fa17c447c801f0006029c04480ad007a23ba015c055120223f42f888f9003e005c1b188cd0006029c1c6802b015a23ba01ec055002e0d8c466802b1a2200f444d88fd00aa240400f801706c6233400180a7010a010491585c9046606dc2c09330807b000c02a80170056115c44d8515120223f42f88363119a007c47080a72182288c152857108b60f847bf840718ae43340f4853e803f0d8c46680170b8e1954772889b00aa240400180a71ee2446c1f681b7112223f422b82aa802f000c05380171a4600f400f87830e62115c055401f91f2007c00180171a4623a41b180bb119900f647c8003002e348c47480a7007a0974055872f0f024394477801f06c60c3c466403d803e000c00b8d2311d223e41b188cd014e3e1c75684e704de026c1c881b71a2220ac477401f80aa24044708003014e005c44888e9003e097483b88fc803f007c44d8363119a00f403a80851d5901d602a890111c223a426a87730f56389447e403d91c223a423488fc803f2384001801711220b3c0438c150079005e1b188cd002e01544808141036e000c053889b07da0e3c47e401791fa0d8c46683ed11d201d43da8777002e0a948bf82e711c2021423484d4802f23f403a87b50f021eb439c8363119a007c25388e911f2015400180a70152238404485af0b8a23bc00b913b015e06da054d17f2206141c2828e5306c901d600f84a711d201544808e2511c2172c04f910300ea13a200fc8e900aa24041b188cd003e02a415280d523ca23f489f909111c21f0c3d58e2481ab000c69188fd11f202a4152801f11d201544808363119a000c05390910f861cac3d5877d01563894872825d11c223bc756809b1a2102a61b188cd003e410400f88e911fa0d8c46683eb05ce01544808363119a000c0538c89116a027418c866322ee0e448fc80d51f36344428688ee803f23a447c805512020d8c4668003014e226c00f80a90ae20b540a08d23008202ac39787810177439418788ee8153000c22b8003014e01544808363119a02ec0db831b015102ee02a89010006029c0a08d2301561cb43e2909111f902a647e90910f861f24395874301560ce48138d2307220fdc97c401f913601544808003014e007c054805500060d8c4668141007a0eb48ed401f8006029c44d80551202007c0a080a98ae2430447e401f9136015448080031a4604cc01e80ff0ae2039c1d980a90176007c2618d1f05a234e2073c0030266348c07384e108ae0d8c4668b93233d03fe0018d231136029c07f8fed015503fe001845681cf000c0998d2308ae347a02ac05501cd039604e80d999e602ca02ac0e511fa23e402a88e10c82027406c8a3311de0bfc05940e591b202741b188cd07d6015447088fd01ca000c053846519de02443d687b7010a1ce43988d1905ce06dc1528faf2486409a073c05511c223f4059809d19e6129c30e40e584ba01544708363119a000c05388fd08ae0fac4058ead1f0e06dc04282a5013a17bc07288e924664d1c44888f30362426c39e87ab231e02ca072c09d00aa2384234809111b101561b188cd000601548b0845680ab23f41b188cd01ca19542e38ee50006029c06c81b7013a17bc87387ad0f6e1cc47d7830f02fa015447781af11e5039600180a701b206dc18d8363119a02cc4748b4301ca35ec6ef8fb911220fb42e58679178e3e0c5f840e586c6458446640d986c60d5446640a58e6a355a03dc07b0d120292063c1171d56429c01640a581b201ec0528121018d036661980a4818f01ec3438872814b2124343807a811b1a2c07840838ba23a742888661090e15ec2aa4081a32a16b4722407b80f6213c345887880ff3f440b0407d8eee1d0203dc07f010601f403d886d011a203c040885f211a1e6c37980a51086000c2038833214a491c40f40a5810601fc03d886d0102217c846879b0e86317c0018832810301ec046880f10da01fc041807d199220cc919881f010207643c986e90a223c9c39c88690b4e317c33385cf23a6210a040c87900f621b4919865500fe020c040821d014a16a474e85a70a1621a42e785e50cce022c9268681038e4cac6d640a5811a203c66488330f361d0c62f90c71085023603d887910da000c41980a5011a217a052c1030b1642ba046c00310f220cc03e9233103e0774619883a80f701fc03e800310f220cc03d884318be1cfc3a087190de2023440f90a510be029432a85c11dca209a052c07d0102314443e408d800620cc03d884318be1cfc3e2887d212e37ec441407b80060f84203837510d201ec8f7881e80f720cc03f807d268e217c0838f0b214901be0258121004601bc039c05f068a048434486871cfe05e49148933147901be82d8b2080cb32048ce9071097e05841f4406380962c8202fc0030d0e0392025c687008f029400180f104ca)) (q (ReplayFast.packedGroup 6 0x2fc5b240c994c22d3c18c8e62818b121c0418f331c7e2d6453280bf8c12119c6ec40b5814e0274334866700122cb452c8b3116760c642f785e7016502a63239204814f000c51280030cce02a405389df06aa39ba053c0030cb2199c33480a5015202742f78a0d142614344eb80f1063a1ec48b28795014e3182054ca0d14261fc403889fe814f199c0018a130c8e481430e90251431016e02d8a74814b199c6aa4059880e01641f0930880b301640ef8fca8127013400f405980b249348f280a480b330cc8f2815b0052005c0dc84070782000c20b9351047204cc69180c50a4e33d469d821705e60ffc3a38722806b016421780931bf600d2049c0dd1a7a0166014800300b2003400b4059846a04ac8e88f8c80731a1c05a4029814e024c1f68039000600a402c814101524924090820d0d0e03c45aa8a6701a2002489388f4815348cc0494099800611ec263409798823eea02cc09300b2172c1f686790c7e3c4401c8099080e002c11980968133024c02c85cb07da19e431f8f110072025c11980990191025e6888d4b017d016601480590006029c090809300721a1c0788b5514ce068c910871b01a2235447a8655224e002202cc0a70242024c1f680030c7e199c0ac80590d0e03c447a8b47034619e42e481528053024c01c8003015203bc919840b080e038431f86471d66187475b8f85005208cc04b81570b1239b2070c093015203bc8f6840b0c0e088406140a9814e0484049803901520564070816d02de046c8f681448237000c8e886810b9e178c0268687023505be8f2809282db024c8f280a702b2038400180590cb219c43ef87330cce048401c816d07ee47520b6c68714ce23d406887a3168d05669108092815302a4049411b81e22d5458e88f516c63edc00440ef8126002c04992330072000c1188353006b19fc341926f097600d2070c1eb009a082a064c3ed040e4cc2053d20f012703840538c330242024c57881e72192344433b937e81270ef434281a9000600e40908a6f041e310492783971e8e097404940a78072000c02c80ef07620a741508121020a29bc46a86710fc21cec3bd80c913a6285c48b80a71a02282c32a811b0b8e3b9421589dd12e20c740d883c9255e0a9451f87f08193000c02c812114de19c43f08729020a02cc064816d02b222e20b6c1050242000c02c8039223605bc34381f482b328bc778892881931cec39481210006016401c831b1f62032432a85c71ee23b94215843102b20c3c0ad92c082b322cc44688f1113206c495783c911f60a9451f40ef800600346198003014e1a140db831b00b200e40908a6f111a23c40d888d50ce23d1c3f587e104ba4684375873b020a19541e483c70b8e3b941fb889908720b5485140e181c203bc0ac803918820ef400191d50cf63eec6ab811f020a3f340088451009e2e2428a813682b30fac985937f0cf62b42077c0e1077a00e4342919302423104001900b03ce29bc7dd810504ba05ea070c0fd016600e40018059026605648c9812114de046c0b680ef01c105b60908003007229bc02c80fd01663444070c8c70ce21f843ef87290f0a038208dd11b0d0a0a7408240e182363b1407089d3142e3c4c50841598072056462086c882b300e490c80ef8172000c09986a5009a0a24049cfbb020900e601c85dd186604840f3803901261774619812114ba05dc001868701e203445338b47072e19c43f587e701fa02cc3b18c0111922d82049c093007217740bb80031866048434380f114ce03440048959168e0e5c68140d58cfe141c83f409387da000c91091130072177c049823320fe08740bb81210bba37ec0f580d514ba19c43f487a90fc21ca42e2867f0c9203bc2e780030a8217ac078800900aa23d2049c00302ee0fb4889812102da00e42ee8dfb03d6035452e86710fc21ca42ef800b20fe141c0ac80fd160e024c86d416d807217746fd81eb01aa000c1f691130242297433887e10e52177c2e2817702fe002c0b6907e82ff0fb42e280390bbe08cc83f8de70cfd05b691b80ef81fa056206ac0032442016201cc0391bf6464c090803902ee000c34380f114ce0b0c3418397020a19f41fb825d0c8e447c06a4039a32604840bb800301de1a1c0788a67071a0e5c0b6803912b105b61f585c51bce1a043f6814588162b443fe814481df464c0bb816d02fe06ac09080030d0e03bc53389b916c603441cb865f26c61cf43f1900b03d619c20bfc5c50ac105b68c98177000604840b6810504ba004422881c318ca44c452e81eb02f71a1c0778a67235203420b6c6830cfa141c324816d20fd05de203868302f60d547bf814106ea07ac1f091130242297400185ad02e2016433887e10e5208140bb417b880e4c2c1f0911306ea000c1c6805902420c7c52e86710fc21ca40bbc68701e223d400492ad14cd05c61de868482df1a1c0778d8d001105ae1cc822482b31a1c07041538012475c06841518cc20fc20a7c57b1e85050e10880f0827f164c2c38b30825f2aec0378ac082531f840214127964211aa023c5930011010e00786890d0e30cc001914301e2049c6408ad5008e264402680090252010c1bf825d028a407a094c6870d122b540238991009a48a2093c687001e30cc3448ac50cba2a8433840538caa093402982890a85007e33383e11efe101c1ba81410f8e) (q (ReplayFast.packedGroup 6 0xec01586550cae036c020803709f6011c04f803d061616340ca8051172e2ebc0c78423174201240618a4506c20c1c5e64047808213ec0904041800e01dc059803b005618fc32a8643008e010401e8bb11f99011e015829f00f600ec33a82eb026202cc01d802b0caa2f245e182991772011c0bb4041800e01dc01d802b0caa195c0ca814b172e06647e64007816600ec015865517d22f5c17a800717c6126c5f0829f08ea2efc2658e1d0235001e01580db00ee02cc01b84fb17c20a7c6cd8bd7177e00ac14c80070486057c32086450cea19542a48f4b016a01045cf819900ba3f345ef8e530c3e0b8c5e9806705a2270423389ae80ef00ac06488cf008100ee01580b300ee0a8432a803b053e190432b8bdd17ce2f1c5cd800f01920cdc0c98bb51f9a108c01e809513e22fc42db81f108e901de0598bf917ba0bd45d2802b053e2f1c150829917ce2f440648c2100ee1c0c39086ff171e01ec5f8803d082e0bdc0a9409f97b200f45eb407b8caa2e9a028c02b1dc2056a024c00f17b22ebc5d08beb0846034201bc02b0caa4dd2015c63f005619546aa86431c8202cc01b849f00a215b40ca8af10cae34ac5a184a1009205d481081a701ae0e4469380cf128d012601580b3006e18fc32a8d550c86390424f80510ada13f40ca84a100923afc5cb4049805602cc01b863f0caa35543218e41093e01442b684fd1686128432b80490722052c0d382311a66124a024c63f0caa3554321856d0a92065457886571a5602cc0d28b431a4e251c0248bdb26e62e845f98be105ea066c0678baf09b6027c03d8bee80a3065432a8b431aaa195c2b18b9902ae06440a58be2806f00ac32a8657006e2ddc074819516ea055c0c8814b170100de015819516ea02cc09d8051170600dc5c0865516862bc40cd846716f217a4004407b826e13c406f807a819f19d497340498cea01246db4051805618fc32a86431aaa06542b6805116e900de09d802b01920e440d3800f0cea195432b8d550296291c4ea843306c20512015cb871c8219540b7802b17ba2fc423a8ea1088e418c2658b8f07a63e0c5d28b9b02b22f1a015cbdd02de1fcc720816f02f6158c5d28bf905ea00dc32a8657019e105c9528af302be058c736802a819f39040b780b301de2fe45fb84f10882116c33984e9019e05ec2b18ba505ea00dc01e8be7053a0a5c5e38bd10222090c5da87071e8a07845d4417ba1ee39020b7c0b30caa05ec23a816e82f72fd45fc85071c8213f431f865500b603548f5867f156e11745e881778c1a02720b7c1bb0942127c5f6416d890a33920adcbf1032a2e5a01ec6550cae00f20acc2d704a503a65bf86750caa195c0ca8b7501d249e48858b7305d62dec16b889482af06440c68fcc82a73f349108d42828b0c1c5be413181661954023937c824319d421d80dd17f9046e5f084e5171503be32a80e580b604c2070c05b1a4503461af8a448193195c047c021011e005a05dd0ed132902d632a803b008101460288fd480ff01fc059846700061fc402d8b6b073e35dc29b877f0f6647ec04e407f9682016e014803300b601fa053c0030cfe0a0433e81ad060a190431090390a6a12e419391e280b700a4019800323d6016a03fc02320d9016e082825d00861f84394800f1cde407c31b8e7e80970cbc8534033809600ca002c00500fd012e01480190006010c3f0873b00b6450c33f923d07ee012c89f80b504f60a947378687014d02d68a1919d0b8a1fb405d8183018502a607880a7a04e0342023c58d008d01ce1f991a52179016e02187e10f5e00a473f8e7720da466c551404b80522c84025906c803319a400c803380e600a46b14019816a006405480a70c7e016c0048b41004a2cec5458033135e39fc1c4812d12a100ce31f80331ab9016e05a8019019202a4333805b01c22d32064c0a9014b031404e405b814e016c18c80b5003202a405286670cb203245a98aed032e2dba064c05b003202d405380a50006199c31f868b019203945658f2b0a1a356496340e5863200cc072850d258e1e0429980b3020e01c44b140e593662554059810701ca208c5a740e588ce2d3a064c6670c7e032428683891595032604e89730e4e4ab400b866724422b2c6b180710165016e05a80190b3e029c04e86690cce196452c8a6d14c2016c28685f5004a28c497e8779239e439400b870514e248840388aa280330294334801914b219a45298a710cce19a4530809d0bde1e3a00cc0c916ca03243338b4d0012029c18c809d014a17bc00c9276819303940648b15013a2bd417f8b3a81cb03240538319013a0294333864701ca18742488475016604c413e40e5813a0314098927681b3191c84e40c9814e02d40528667165a03243338b1701b22d4c04e86670c7e192407789550b8a183c5478b4f01ca129c2de81ab0a4226cc21091d881df1c7c3bf87b30d8a2d3a06cc667162e02743238b4f0c3a129c06c40c9962e11a45a740bf85fe2c6a05ac667014e027405286690cb202d406480bf001203865b28b6b00e22c12064cd53165a032405940bf813a02d406280bf0cd229645388a7500e22932062c5ef0bea2dba05fc0a70632199c6a9809d258e1e0405985e7166236fc5ac40b5816a199c6a980a7013a029433486590c8e187c059861d1d3e129c24880c9090e031471f8e9314da) (ReplayFast.packedGroup 6 0x2d4a01cd221003e000c3f889c7000209940118a9d00523ebc39687b3007219fc67f86490c7900e600f8023153a00a400187f1138e00041328faf0e4e1ccc0188017007230cc53a85c907ee19ec3d181db16a500e600f8c3314ea00a40118a9d20161a0c85b8b5280630fb402a4029803e000c3f8800f006e29d400b839324422b9a011d1e51ced007e014801f20d900862e68040803f017c02d80210046041482d801e8047007c02d905b04ba008c02187e10f5e17fc31c8729000600e2010d1eb0689007e0148062801718cc6004007801e02ea000cd63003e000404e80b3000e2d3c00586470c3a129c01880350042476c54c403185862d94041802a804300040018a250016006491989631866191c30f82a5003e18742538007169e29c418c89c1164a00d404384d10ee21ce402292250789002e000809d0166007c0038b4f090e366c61980030cfe19f4203840b02562a647dd8d571962035c05e8b25006216c44b1803b0ec2300c03b88fd1676044c0918ac6800f199c8ce830f06aa02d2000c021003e00b41a88a9916de00045a789c100062894003800f14e2027402580b30f4a01640058b6500f708742bd835880b3000c0108007013a2dbc0008b4f001e02cc2438a25003e27040168a9906a229c4025875f0bea199418d83f725ae1cf439f87b10f8a2d9428685110c3215ec59d802b094e128c22d80ae8043007c20b83ed004201562e58040800f258c00f802d06a22a645b78001169e27040018a25013a01146198a710166121c02587271f5e4bbc8ac8b3b01fa001c5fd825d1cbe393c16b8d5b19ae1a74151404b969e19845b785f50e721efc0a881af25fa4abc30c8b3b0056142c0d584a7000e16f2022c003008a2892005cb4f0006289421c800b12c601161de8c33002e29c42bf8b64803f007c016c05923b5007e1f5801f22c200d48fc8f290256035c973401f803e2dba003cb4f0b8200ac5b285d1000d007e6198a710136000c5128a99063600045a78613016600b400f8f87054a03242858b65013a15ec2fa92a9200a1cf42e79209078900b600c85c1013a00ac5b285f50bcd007e00f80b90182430a00fcf6d07d6047417340018c260004015900b0b9e001a000cc810cce000c000851d0bba0dd41cc807b226203a488e400796ca167c6b18003144a001c090811b003e2584139809d169e29c4062892e800f000c5128d6315320c6c003805512c606c404e80c5005a0c3c5a7402d8a2200b478b4007813a000c5128a990636167c0628007169e0c44288802d8cc23c82003c0c50b3e09cc0018a2515320c6c6b18c410cce32042628c3314e2198c825850b0a1e022459d804d000e071c222400192ca015402283ed0b8a033c54c81bf0282148c02580010462043c101802c808b0734088400187da2d942e280170002145c07b8a99064a06fc0a080452482148c06340f780aa033e6b180bd87820fb400380410b92171400c80b480432b84003cb65020e2a641a88007169e000c5129233019e006401582730ba23a6c3cd8743069e19fa003c10706a22d941f6866705f248cc067800104e623f45248231000e396c2f48dd080032cec05e89630202088c00080f702be1f44001811b144a023c54c91d703ae00844498b4e817b000402ac5cb0252358a000c0f702be2cec0018a25011e040c0008107153234a48eb802b233a2d3a000c0f71676057c001808f144a270402a86d902062c944b18133010e088c05e8001031229c434e8419027605941d88d6282530fb402041219ac6101c1b2826e8237446c00c91fe8223108405041079382358c16781a281df143c8b440ed88ce15d457640999fb62b2a003c007013103a6003847a81b7001c29a40d1800e12ca067c00707110326003818a817f001c23e40b5800e1c6a055c0071465028600391d8813f001c215409b800e3b9204ac00717110226003873680f7001c6824077800e4caa037c007265d019e0038fc880bb001c0764051800e42a2024c00704a9011e0038652804300ac02d8003004200546948f2f123101060038678807728945388b65169e15fc4b1403780060082019c0071d6500ae01d8047011200ec024802b0066416c0018047008200dc4c789e914761764094404980760d6c037803b0112011e014803a808300ec014800302cd00ee02080b30056011c1f9825d16b20bac042803b16361194048809c808344b45ac80b3008e000c50c802b20b62d5c598813f01360102023d12d000e01245328047000628645ac89b704ca00ec4b08a911f5e1cb405080b30f6602aa024c0b3008e000c50c8b59136e09944a7872d0f6600ec58d8cef0139011e001802b02ce0084020d221002d00f600391b08077001c01585cb0cf20fb4896402b805600dc566868715a500de345868916ad00ae619802b006e00a44ab8a6516b22cc418c810716ae00ec4db80b3027e119c941871f1f720e443c1825d23f21bcc1bb8eac8077041c132833f0e5a1cbc3d98781016604fc23385d7250500de014802b16b200dc5ab83eb0166022c7b88b45017e027201bca6512ae26dc13280b3006e2d7c2f8803b1636119436986028077446c0968a90806f02cc62089b704ca0c641aa8cb1152202742538eb90bde198c67987111f362c6c07e8d728057000c0148a18800f001c150802a800f001c00780770166)))) (q (q (ReplayFast.packedGroup 6 0x142c040809100ee0c6c94286631a0e18b404980f708b619f40ff8282802702cc04e85ef0c92196433380190026024402d82ff090e03dc30887bb0f5e47ec22d86e4802702cc2f7826521ce1eb43dc8611090e004c849811280fb0a5c001800d002e03e412c828d0032030457b8ca880eb3a7c30f86470bf20962039c00300020274093826521ce1edc39880730212050a039c001013a049c13280b305263a7c021868b003e0aa404c81ef090e3812036c073011101ae059847502da35bc7058dfd18961f3c6e04053803e0002026c63b0a22042c94c805a803f000c3338e6f003e097413281270cfa106c0208d9d0435007e00f806d00d61dca00fc667013a439c3db87310cfe008c333804d0f8e46740158003190202cc207803b024e050400f851500ea03f4866805319d640748da8e7b02f20b1c6604075800639bc19f834106320424039c68b0149007e001801e80db199c02687c7233a00ac64080b320e219f41b581610bc205e441c81271f1a035c04e846507960f5462490e7008240b43da85c903fa1e040778e7e809b467401580031cde199c021804d004641c433e83f70b9e01ac39e8795037a409c81682a50c42187c25381ff0bda41243888eb90e2a39fa035c7ab21ce0272026c043009a0272025c033009501360018e6f0636467401586670166439c3d687b522ee1ce43c0800f0212034c3458feb024e013409740118a920994167833500d602cc07284751aaa121c70d8e8d00221252035c6610a9217bc132831b00d61eb4873406b80320b3c39c869b01a604dc0be802280cf1ec439e80d2809707340218179000639bc82d81350222006473f802b00ce008c02584a90cfe0fdc0008003021201047378043063605e409d8c2f04ba0d1c1718085054a134c03e80a880cf19f433f809d000220e41fb82a50d2645bc813404ba0b639fc0e68111005605e401184cf0165010e03a81068017132c25384a900562ffc005403b8076010c1f28f7120b60f940794043816e00ec1f28411003201cc079401f9cfe143c23381692516007c737403b8a3e00540bc80b30576000c00084650086008c1ea830507ca00ec025934700320472025c01505d609748b591150f6a1e047379347233a39fc6df8a050095010e15d8023000217c405982a507ca00540158179229a119402187c3010a1eac03640438be212a48a6846508fd00ee00a80dd047a0fcc82d806700320b9c18290bc806b119c1d24015806a0fac20b80a3002e2d0c00a81cd0066010407284750076019c0fd81ed237636ea01dce69030e00340598417059e3ab4670829b051e31d471d806b05e100560c380a3002e00341d8803516860fac16780e1026634ec020801509c6353a00ac187026603840478b43002e02cc000841701ca119c2e18fe50012026c0a28043002a00ec1b9813d1a2607740d5842f010a032c7738b8c814732241de809d26160fac9bf9221006a01040a380c31f7613ec07580e508ea3a7c6888d551d1a38ec3068e8e806b322416d905b07d6028c1de8589046a01047b8814701d6455401a8ff481470b6c0c38017001a055c75691bb085e416c1f580d700823dc465180a3003605542964157830e005c14e800c80db01b4175401f803e4e02003c01f000d000600f80008223007c08840c5803e031208cc01f023103fe00f80fe802f007c00b4015803e005201fc01f007d038e00f80e2819b007c0664153803e0e1a009c01f0025027600f809c82a3007c95b4145803e060209fc01f044d04ee00f8342826f007c6a94135803e1082098c01f1d9504ae00f882e8247007c40d4121803e212a08dc01f14c1044e00f8a8e821f007c5a6410b803e284a083c01f14f9041600f8ada8207007c58a4101803e294a07bc01f134503a600f8a0681a3007c58b40cf803e2aca063c01f164502f600f890c8177007c4f840b9803e277a057c01f13ad029600f8a448137007c52c4093803e26ba048c01f137d022e00f89948113007c5364083803e2a12040c01f131101fe00f8a3080f7007c5454077803e2602031c01f1271017e00f892a80b7007c4d94059803e25d202ac01f1231012e00f8954808b007c4914043803e254201dc82522b1008e00f80030fe2000401182650076271a011c01f000236bc57380030fe2008c4b48b6b00fe010c54e809318662d4c53a857f02e2005a021c01f0046000400187f112d20c6c021802b0362007c8ea809d07ee439c8b783c68087007c00187f1004625a4000807f0636170428b809d018a3c6c3d3804303564c043ff85cf16a62dac059857b0e22073c2f54043803e000c3f8802312d2000403f831b16d636bc573804307ee48bc5a9801f0a2e1704000809d018a3c6c37687a7026a005c1de843900f602ca021c01f00061fc4011800100fe145c2e0831b078e1cf40528f1a8077007c00187f1004625a4000807f16d636bc57383eb011632245a98a75063215fc00b930b26fe0fdc205840701862a7401d83c70e821e64085838d005500ee0d581b120f200aa01cc465012100a6334840f1c7a0ca41f291c700a23a9404080d10389008e73b801f0072008c014905b1681008e01c905b003e00e41188023039a00640888f2918822b440398f6d192100e600f803916824884014c01f16d600c401480030fe2008c54e831b002e452c485802b02d6) (ReplayFast.packedGroup 6 0x3eec05a400d801a010420d8d9b0026008433e802923d6005c32683e2802f004c014923d004219f400d8139001a010400b91eb083619fc29580b322861b2406b84fd1f1a3d6c00782b9059e2f3c887861b00ba011c1c58367005e039c6368c3d0a322b8c17a86b480370034020801705ba004c010867f005219f48f58f5b003618742d8804706ce0a2a00dc00d0082005c16e8013005247ac20d80210cfa19fc29584fd1f1a450c3648f5b247a193430d8c9d0b7a006c83980f500620db407f4031a642037c06b835b1aaa0394035815d1c7631d467080b11b1d005e0098029001a01048f5841b004219f429591430d92035c00780030c3e0b94312864d0526219c00b85450065005e326829d009e025497f814d096d003601491431f7600a433b800f002e00c49a3800d01ae366c1758293006702746aa829d00ad00c600b80130052450c010867d243242f200bc029233a005a014c013004200240288bad06aa043403240218cd203640044013802619a43338019001200ec1f28f71268e1662009c0130012007601d867e80270074001800f005230cc000802300260974006802101ae0d1a010c01d0006003c0148c330002008c8f5801304ba003467180210a2e032406b82e4804302cc000809d1aaa039409f91fb0d16118404c401da3d6047c00bc06908360082009c04319f639ba008c043024e019c737400d8cd21fb4209400b8c9214fc00c400980060274009800900460004005800d233a05f4008864d0c8e17e433e867f1e1a02cc31082951eba129c92f83af013e0a8c679825d090203444768102802305f430f801120720b12008c61d02fa004433f91110031004630f82bf004e18740be80110cf616c403740118cfa00642e087ff0b7204a488c400d80160024011800d015602d4323861f0c3a37dc1628f0d23c61a0a006c0970016002401181150002000c75c80db07ea007c0048023077646f400c828123c619f2005c00900460054005800d0066029c32486470ae60062006c065207210542cc400b8012008c05980150002027416190390502191c30e84a7001633cc063400b8012008c00a82c320720a04323861d094e46740598001013a002c67980d08017002401182c301660054000809d05fe1a2c0674009800602742fa80090022002c07880af0172016418e800d00323f9433e85cf002e00ac2ee8d350216143480280b2802f027433185f50006143c6de8f230952015401880e8801b000c0058011013a00040068c810cce19f405985dd0056035407d80e8801b000c0048001001602e4057831d0c2605440788011013a17d408580b30bce0bfc243857b005603a428b85c1079a00c472c82cb004e3bec64e400b8166002401a8077012201cc00e80010022004c04e8003001600c491085c901ee005c17f800d00b6199c226400b81220204000809d0bea184c05e803701ee0bfc67984a90016016c01590730b4500de048809d006e116c2e38a4300b6179c86e802a806f000404e866301222edc2fe850b0f6e1cc47788017077a408c07e86bf04ba0a8c03c8d1110e2016a01ac073003a0004008809d04ca00d491080b321ce1ed43db87770e620cfc07e803700fe017c3318da10a1641ac8118082806f000409681230092011201ac00100e6000c0479298803b006400e8035002e00dc000826500ce01ec55580b280cf09947d787270e72019a01ac01d0022027491080b30002006413290e70f5a1ce4033807b006a017a033c31b01a500760048011000602040498001003a023c91080b3128e054c4c9401d8126065c18d8003003a024c91080b3128e052405e401d8126033444a8a26802301b402186c1001202740938001003a0484024801f00220262024c00104ca198c18d85f5009200ac033872b0f561ec435f858501fa279a033c01d04ca0aa418d87170e7a1f0c62882d9255e4b5c94e9215019606cc1fd8fa28093099418d85170b823c6c39e87c3255e1f9490a401d82e606d2004c0b30002005400f8015013a0074004848700cd00760928001013a0054020801d00860c740248d070c5a119c0bc85c71cfd012600a8067000201c4288802b268e39fa00ec08902360bfc03881010b8e026a004c125002a019c021806d000600547378001013a17d418e80ed026a000c00a800912e64aa4963862f0c5a1c9c39e878b0f76116c308801d0676012408280e307f206f40154049863a17d42f380490056145c73f401d82120d842bd85588013000404e85f5063a03b433b8003002a142c0048109061615ec00e40098a1617d418e80ed0cee0124082800907f243f42fe87ad08c21ccc2a540498cee17d42bd8e7f003b14fc22d84610bf9004e001809d04f23a7c00085ef052602cc009801505c619dc20d81251cde007412c80490a16019c24386110f761f4c039c31b063201fa033c0990d16043a00ec0b30c92006400e848701321a2c098401d8bde18443dd87af21fa47ea009c075004602cc14982970532027400085ef00063a7c13c8013025602bc05c805902a2198c18e801d0cce042c0f784870c2238147258e4f18b21eec1338261006e11543d787d30d42117c2898116803b0964024850b00cd004e03a802301660a5c00180011d3e09e404e8073001a005c910807d003a004c024850b010a099487387ad0ace01fc0968044810b)) (q (ReplayFast.packedGroup 4 0x22c91e80a500020284132846900564a040a581f68023001c006922b00320072006c00b000e012c004800f0016041c00180bb013a022c00085ef0735002e00380150346483c00440078016000c003808c80170274008800900160094009800d0116018c0678087016600e40004007802200240058025013a004c0068003000217bc059801b19de1ed43bb80170726001c83581a0802f0034008800900160094000809d0bde006c00980170165006e07b80ad0201005e23281270d1607dc044400b801602740088009082200ac009800d000600042f780b31cde007c0148fbb02f2119400085ef0c021ed43bb8179205a41ac093400b8d06006c00b800b0b9e00ac1c8800d0006004c008809d00460004062804d016639bc014915722ee1eb418c87850112053c08d400b8022002433f83d90c8e19dc30e8eb90015005e00b867f20e2191c947861c802f005c015800d0006004c00880090042192c33383df108e478c04e9099058e031401387cb005a0184036402d816639bc014c001007e099418c80910bce016a010c5d50bc6006e0098052802f005c33f90710c8e210200bc0110012071419880bf1d99004e008802d00110046009800d0cd2003c3b68c33081e000c01180110001004e00691430cd2000c91e8c330cfa32c41fa80410b56) (q (ReplayFast.packedGroup 2 0x105c00381cd007a48ac00c800d022200ec002800100561a0401185cf1cfe1a7c0bc400d800e48ac1f3803d013a002c20b8003247a000405085ef0022003473f4011803603a2006c02b0a1e105c23486930f5a1ed4737801f0d16159c3c081190a61002e0038003001602ec006803d07ce48ac0678e7f0022) (ReplayFast.packedGroup 1 0x58003013a001400480070002003c20b8e6f024e1a2c13291330285001e002800b082e012c00340058016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33446 : (runProg 6 (evenMask 217) (s33446,get4 s33446 0) p33446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h64 h69 h79 h84 h104 h108 h112 h116 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33446 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3998,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z701,Z5363,Z701,Z701⟩,⟨(R Z1578 u63 63),Z6717,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7497 u108 108),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4714 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z5530 u100 100) u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1765,Z6886,Z1765,Z1765⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7753 u119 119),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z453,(R Z4899 u124 124),Z453,Z453⟩,⟨(R u7 Z1149 7),(R (R (R Z5688 u100 100) u112 112) u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),Z7061,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3500⟩,⟨⟨Z563,(R Z5220 u124 124),Z563,Z563⟩,⟨Z1386,Z5990,Z1386,Z1386⟩,⟨Z2250,(R Z7241 u88 88),Z2250,Z2250⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4218,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z770,(R (R Z5401 u112 112) u124 124),Z770,Z770⟩,⟨(R u64 Z1616 64),(R Z6747 u119 119),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),Z7571,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R Z294 u69 69),Z4786,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5589 u100 100),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1833,(R Z6906 u88 88),Z1833,Z1833⟩,Z3351⟩,⟨⟨Z480,Z4962,Z480,Z480⟩,⟨(R u121 Z1265 121),(R Z5734 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2125 121),Z7095,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3547⟩,⟨⟨(R Z594 u108 108),Z5264,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1407,Z6202,Z1407,Z1407⟩,⟨Z2310,Z7313,Z2310,Z2310⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4414 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z811,(R Z5438 u115 115),Z811,Z811⟩,⟨(R u1 Z1666 1),Z6786,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2951 121),Z7615,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4828,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1064,(R Z5615 u124 124),Z1064,Z1064⟩,⟨(R Z1919 u69 69),Z6953,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z3390⟩,⟨⟨Z509,(R Z5005 u112 112),Z509,Z509⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5784 u124 124),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2185 u108 108),Z7130,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3595⟩,⟨⟨Z644,(R (R Z5301 u114 114) u124 124),Z644,Z644⟩,⟨Z1447,Z6370,Z1447,Z1447⟩,⟨(R u126 Z2380 126),Z7403,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4590,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z871,(R Z5479 u124 124),Z871,Z871⟩,⟨Z1720,(R (R Z6835 u88 88) u108 108),Z1720,Z1720⟩,⟨(R u57 Z3032 57),(R (R Z7693 u88 88) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4857 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1119,(R (R Z5641 u114 114) u124 124),Z1119,Z1119⟩,⟨Z1959,(R Z7012 u108 108),Z1959,Z1959⟩,Z3443⟩,⟨⟨Z547,(R Z5043 u114 114),Z547,Z547⟩,⟨Z1349,(R (R (R Z5838 u112 112) u114 114) u115 115),Z1349,Z1349⟩,⟨Z2232,Z7195,Z2232,Z2232⟩,Z3653⟩,⟨⟨Z680,(R Z5340 u100 100),Z680,Z680⟩,⟨(R u126 Z1530 126),Z6538,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u127 Z2444 127),Z7446,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4022 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z707 7),(R Z5375 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1586 127),Z6724,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2626,(R Z7508 u108 108),Z2626,Z2626⟩⟩,⟨⟨Z268,Z4738,Z268,Z268⟩,⟨(R u84 Z945 84),(R Z5544 u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1787,(R Z6890 u88 88),Z1787,Z1787⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7772 u108 108),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z461,(R Z4930 u112 112),Z461,Z461⟩,⟨(R (R Z1177 u88 88) u119 119),(R (R Z5698 u100 100) u115 115),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),(R Z7071 u88 88),(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,Z3506⟩,⟨⟨Z569,(R Z5233 u124 124),Z569,Z569⟩,⟨Z1390,Z6030,Z1390,Z1390⟩,⟨Z2254,Z7258,Z2254,Z2254⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4254,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z779,(R (R Z5410 u115 115) u124 124),Z779,Z779⟩,⟨(R u64 Z1626 64),Z6754,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2838,Z7588,Z2838,Z2838⟩⟩,⟨⟨(R Z298 u69 69),(R Z4793 u114 114),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1032,(R (R Z5596 u100 100) u124 124),Z1032,Z1032⟩,⟨Z1879,Z6922,Z1879,Z1879⟩,Z3357⟩,⟨⟨Z484,(R Z4973 u114 114),Z484,Z484⟩,⟨(R u121 Z1274 121),(R Z5748 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2136,Z7101,Z2136,Z2136⟩,Z3564⟩,⟨⟨(R Z598 u108 108),(R Z5270 u112 112),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1419 u20 20),(R Z6278 u108 108),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7336,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4443 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z840 65),(R (R Z5447 u100 100) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R Z6795 u88 88),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2956 121),(R Z7633 u88 88),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4833 u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1073 u69 69),Z5621,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z1923 u69 69),Z6965,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z3417⟩,⟨⟨Z518,(R Z5014 u112 112),Z518,Z518⟩,⟨Z1320,(R (R Z5797 u112 112) u115 115),Z1320,Z1320⟩,⟨Z2189,(R Z7141 u108 108),Z2189,Z2189⟩,Z3611⟩,⟨⟨(R Z650 u69 69),Z5314,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6398 u119 119),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),Z7416,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3809⟩⟩,⟨⟨⟨Z141,(R Z4615 u124 124),Z141,Z141⟩,⟨(R Z885 u20 20),(R (R Z5489 u112 112) u115 115),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1729,Z6842,Z1729,Z1729⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7708 u88 88) u108 108),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4866 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1127 u118 118),(R (R Z5656 u100 100) u112 112),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1975 u118 118),Z7040,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3451⟩,⟨⟨Z551,(R Z5052 u124 124),Z551,Z551⟩,⟨Z1369,(R (R (R Z5845 u112 112) u115 115) u124 124),Z1369,Z1369⟩,⟨(R Z2237 u108 108),(R Z7204 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3663⟩,⟨⟨Z685,Z5344,Z685,Z685⟩,⟨(R u126 Z1539 126),(R Z6566 u119 119),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u64 Z2473 64),(R Z7457 u108 108),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4054,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z716 7),(R Z5384 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1594 127),Z6732,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2637 u52 52),(R (R Z7518 u88 88) u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z272,(R Z4749 u124 124),Z272,Z272⟩,⟨(R u84 Z999 84),(R Z5564 u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1813 u100 100),Z6894,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z3319,(R Z7827 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z469,Z4939,Z469,Z469⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5710 u112 112),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u57 Z2095 57),Z7076,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3524⟩,⟨⟨Z575,(R Z5240 u112 112),Z575,Z575⟩,⟨Z1394,Z6102,Z1394,Z1394⟩,⟨Z2258,(R Z7274 u108 108),Z2258,Z2258⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4306 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z796,(R Z5429 u124 124),Z796,Z796⟩,⟨Z1644,(R Z6760 u108 108),Z1644,Z1644⟩,⟨(R u57 Z2939 57),(R Z7593 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4806 u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1049,Z5604,Z1049,Z1049⟩,⟨Z1899,(R Z6928 u108 108),Z1899,Z1899⟩,Z3375⟩,⟨⟨Z488,(R Z4984 u112 112),Z488,Z488⟩,⟨(R u121 Z1280 121),(R Z5766 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7110,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3570⟩,⟨⟨Z609,(R Z5278 u112 112),Z609,Z609⟩,⟨(R u84 Z1425 84),Z6322,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2332,Z7354,Z2332,Z2332⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4478 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z849 65),(R Z5457 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),Z6811,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2963 121),(R Z7648 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4840 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1077,Z5628,Z1077,Z1077⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z6985 u88 88),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,Z3425⟩,⟨⟨Z529,(R Z5019 u124 124),Z529,Z529⟩,⟨Z1336,(R (R Z5809 u115 115) u124 124),Z1336,Z1336⟩,⟨Z2198,(R Z7151 u119 119),Z2198,Z2198⟩,Z3639⟩,⟨⟨Z654,(R Z5320 u112 112),Z654,Z654⟩,⟨Z1484,(R Z6434 u108 108),Z1484,Z1484⟩,⟨Z2402,Z7428,Z2402,Z2402⟩,Z3833⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4650 u112 112) u114 114),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z902 84),(R (R Z5497 u114 114) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1743,Z6849,Z1743,Z1743⟩,⟨(R (R Z3095 u52 52) u58 58),(R (R (R Z7729 u88 88) u108 108) u119 119),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4877 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1135 7),(R (R Z5666 u100 100) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),Z7045,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3456⟩,⟨⟨Z555,(R Z5202 u114 114),Z555,Z555⟩,⟨Z1375,(R (R Z5864 u115 115) u124 124),Z1375,Z1375⟩,⟨Z2241,Z7208,Z2241,Z2241⟩,Z3671⟩,⟨⟨Z690,(R Z5350 u124 124),Z690,Z690⟩,⟨(R u126 Z1545 126),(R Z6614 u108 108),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2512 57),Z7468,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4098 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z723 7),(R Z5395 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1611,Z6739,Z1611,Z1611⟩,⟨(R (R Z2744 u54 54) u61 61),Z7532,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z288,(R Z4778 u114 114),Z288,Z288⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5575 u114 114) u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1817 u115 115),(R Z6900 u119 119),(R Z1817 u115 115),(R Z1817 u115 115)⟩,Z3323⟩,⟨⟨Z476,(R Z4950 u124 124),Z476,Z476⟩,⟨(R u57 Z1239 57),(R Z5727 u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),(R Z7084 u88 88),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3531⟩,⟨⟨Z583,(R (R Z5251 u100 100) u112 112),Z583,Z583⟩,⟨Z1400,Z6142,Z1400,Z1400⟩,⟨Z2262,Z7297,Z2262,Z2262⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4362 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z806 u79 79) u112 112),Z5434,(R (R Z806 u79 79) u112 112),(R (R Z806 u79 79) u112 112)⟩,⟨(R (R Z1657 u88 88) u128 128),Z6772,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u57 Z2946 57),Z7605,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4820 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1056,(R Z5610 u112 112),Z1056,Z1056⟩,⟨Z1905,Z6939,Z1905,Z1905⟩,Z3384⟩,⟨⟨Z492,(R Z4989 u124 124),Z492,Z492⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5772 u112 112) u124 124),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2169,(R Z7122 u88 88),Z2169,Z2169⟩,Z3589⟩,⟨⟨Z625,(R (R Z5292 u112 112) u114 114),Z625,Z625⟩,⟨Z1432,Z6350,Z1432,Z1432⟩,⟨(R Z2344 u125 125),Z7370,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4558,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z856 65),(R Z5471 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1706,Z6822,Z1706,Z1706⟩,⟨Z3018,(R Z7669 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4847 u100 100) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5634 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z1952 104),(R Z6997 u108 108),(R u104 Z1952 104),(R u104 Z1952 104)⟩,Z3433⟩,⟨⟨Z543,(R (R Z5036 u112 112) u114 114),Z543,Z543⟩,⟨Z1340,(R (R Z5826 u114 114) u124 124),Z1340,Z1340⟩,⟨Z2213,(R (R Z7169 u108 108) u119 119),Z2213,Z2213⟩,Z3647⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5327,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1496 u125 125),(R Z6502 u88 88),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2427 u63 63),(R Z7437 u88 88),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3840⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4667 u112 112) u124 124),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z917,(R Z5514 u112 112),Z917,Z917⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z6878 u108 108),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7744 u108 108),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4887 u112 112) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1143 7),(R (R Z5678 u100 100) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z7055,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3471⟩,⟨⟨Z559,Z5212,Z559,Z559⟩,⟨Z1379,Z5970,Z1379,Z1379⟩,⟨Z2246,(R Z7223 u108 108),Z2246,Z2246⟩,Z3707⟩,⟨⟨Z695,(R (R Z5356 u100 100) u112 112),Z695,Z695⟩,⟨Z1554,(R (R Z6698 u108 108) u119 119),Z1554,Z1554⟩,⟨(R u121 Z2551 121),Z7491,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4002 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z702,(R Z5366 u112 112),Z702,Z702⟩,⟨Z1580,Z6719,Z1580,Z1580⟩,⟨(R (R Z2585 u54 54) u58 58),Z7502,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4715 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z942 u20 20),(R Z5535 u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1767,Z6887,Z1767,Z1767⟩,⟨(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R Z7755 u108 108),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨Z456,Z4922,Z456,Z456⟩,⟨(R u71 Z1167 71),(R (R Z5689 u100 100) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),(R Z7064 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3501⟩,⟨⟨Z564,Z5222,Z564,Z564⟩,⟨Z1387,Z5998,Z1387,Z1387⟩,⟨Z2251,(R (R Z7244 u88 88) u108 108),Z2251,Z2251⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4238,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z771,(R Z5404 u114 114),Z771,Z771⟩,⟨Z1623,Z6749,Z1623,Z1623⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7578 u88 88),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4787 u100 100),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R Z5591 u100 100) u112 112),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6910,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,Z3352⟩,⟨⟨Z481,(R Z4964 u124 124),Z481,Z481⟩,⟨(R u121 Z1268 121),(R (R Z5736 u112 112) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),(R Z7096 u88 88),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3548⟩,⟨⟨(R Z595 u108 108),(R Z5266 u124 124),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1410,Z6206,Z1410,Z1410⟩,⟨(R (R Z2316 u46 46) u61 61),Z7322,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4415 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z814 1),Z5439,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),Z6787,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2952 121),(R Z7617 u119 119),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4829,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1067,Z5617,Z1067,Z1067⟩,⟨(R Z1920 u69 69),(R Z6955 u108 108),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z3412⟩,⟨⟨Z514,Z5008,Z514,Z514⟩,⟨Z1315,(R Z5789 u112 112),Z1315,Z1315⟩,⟨(R Z2186 u108 108),Z7131,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3596⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5303 u115 115),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1461,Z6374,Z1461,Z1461⟩,⟨(R u126 Z2382 126),Z7404,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4594 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z873,(R Z5481 u112 112),Z873,Z873⟩,⟨Z1723,Z6839,Z1723,Z1723⟩,⟨(R u57 Z3033 57),(R Z7698 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4859,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5643 u115 115),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u104 Z1961 104),(R Z7018 u108 108),(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z3445⟩,⟨⟨Z548,(R (R Z5045 u114 114) u124 124),Z548,Z548⟩,⟨Z1358,(R (R Z5839 u112 112) u114 114),Z1358,Z1358⟩,⟨Z2233,(R Z7198 u108 108),Z2233,Z2233⟩,Z3656⟩,⟨⟨Z681,Z5341,Z681,Z681⟩,⟨(R u126 Z1533 126),Z6542,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2449 u79 79) u112 112),Z7447,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4030 u115 115),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z710 7),(R Z5376 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1588 127),Z6725,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2630,(R Z7514 u88 88),Z2630,Z2630⟩⟩,⟨⟨Z269,(R Z4744 u112 112),Z269,Z269⟩,⟨(R u84 Z948 84),(R Z5549 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1788,Z6891,Z1788,Z1788⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7778 u108 108),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z462,Z4933,Z462,Z462⟩,⟨Z1196,(R (R (R Z5700 u100 100) u115 115) u124 124),Z1196,Z1196⟩,⟨Z2083,Z7072,Z2083,Z2083⟩,Z3517⟩,⟨⟨Z572,Z5237,Z572,Z572⟩,⟨Z1391,Z6062,Z1391,Z1391⟩,⟨Z2255,(R Z7261 u108 108),Z2255,Z2255⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4262,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z780,(R Z5413 u124 124),Z780,Z780⟩,⟨Z1633,Z6755,Z1633,Z1633⟩,⟨(R Z2848 u56 56),Z7589,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4797 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1044,Z5598,Z1044,Z1044⟩,⟨Z1893,Z6924,Z1893,Z1893⟩,Z3359⟩,⟨⟨Z485,(R Z4977 u124 124),Z485,Z485⟩,⟨(R u121 Z1276 121),(R Z5754 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2138,(R Z7106 u119 119),Z2138,Z2138⟩,Z3566⟩,⟨⟨Z599,(R Z5271 u114 114),Z599,Z599⟩,⟨Z1421,Z6298,Z1421,Z1421⟩,⟨Z2323,Z7337,Z2323,Z2323⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4461 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z843 65),(R (R Z5448 u100 100) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),Z6798,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2957 121),(R Z7636 u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4834,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1074 u69 69),(R Z5623 u124 124),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1924,Z6972,Z1924,Z1924⟩,Z3418⟩,⟨⟨Z519,(R Z5015 u114 114),Z519,Z519⟩,⟨Z1322,(R Z5798 u112 112),Z1322,Z1322⟩,⟨Z2193,Z7145,Z2193,Z2193⟩,Z3613⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5316,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1475,Z6410,Z1475,Z1475⟩,⟨(R u126 Z2394 126),(R Z7419 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3823⟩⟩,⟨⟨⟨Z156,(R Z4642 u124 124),Z156,Z156⟩,⟨(R u84 Z891 84),(R Z5490 u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1732,(R Z6844 u108 108),Z1732,Z1732⟩,⟨(R u121 Z3060 121),(R Z7712 u88 88),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4869 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z5661 u100 100) u124 124),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z1977,Z7041,Z1977,Z1977⟩,Z3452⟩,⟨⟨Z552,Z5193,Z552,Z552⟩,⟨Z1370,(R (R Z5848 u112 112) u124 124),Z1370,Z1370⟩,⟨(R Z2238 u108 108),Z7205,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3665⟩,⟨⟨Z686,(R Z5345 u112 112),Z686,Z686⟩,⟨(R u126 Z1541 126),Z6570,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2476 u40 40) u46 46),Z7461,(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4062,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z719 7),(R Z5388 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1597 127),Z6733,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2719,Z7522,Z2719,Z2719⟩⟩,⟨⟨Z284,Z4771,Z284,Z284⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5566 u112 112) u114 114),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R Z1814 u100 100) u115 115),Z6895,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z3320,(R (R Z7829 u108 108) u119 119),Z3320,Z3320⟩⟩,⟨⟨Z470,Z4942,Z470,Z470⟩,⟨(R Z1206 u56 56),Z5713,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2099 57),(R Z7078 u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3525⟩,⟨⟨Z577,Z5243,Z577,Z577⟩,⟨Z1395,Z6114,Z1395,Z1395⟩,⟨Z2259,Z7275,Z2259,Z2259⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4307 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z798,(R Z5431 u100 100),Z798,Z798⟩,⟨(R (R Z1654 u88 88) u128 128),Z6764,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u57 Z2940 57),Z7594,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4807 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1051,(R Z5606 u124 124),Z1051,Z1051⟩,⟨Z1900,Z6934,Z1900,Z1900⟩,Z3376⟩,⟨⟨Z489,(R Z4985 u114 114),Z489,Z489⟩,⟨Z1282,(R (R Z5768 u112 112) u114 114),Z1282,Z1282⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7114 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3572⟩,⟨⟨Z615,(R Z5283 u124 124),Z615,Z615⟩,⟨Z1426,Z6326,Z1426,Z1426⟩,⟨Z2334,Z7355,Z2334,Z2334⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4486 u100 100) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z851 65),(R Z5462 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1701 65),(R Z6814 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7653,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4842 u100 100) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1079,(R Z5630 u124 124),Z1079,Z1079⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z6988 u88 88) u108 108),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3427⟩,⟨⟨Z535,(R Z5022 u112 112),Z535,Z535⟩,⟨Z1337,(R Z5812 u124 124),Z1337,Z1337⟩,⟨Z2207,(R Z7154 u108 108),Z2207,Z2207⟩,Z3642⟩,⟨⟨Z657,(R Z5321 u114 114),Z657,Z657⟩,⟨Z1485,Z6454,Z1485,Z1485⟩,⟨Z2423,(R Z7430 u108 108),Z2423,Z2423⟩,Z3835⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4651 u112 112) u114 114),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z904 84),(R (R Z5501 u115 115) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1756,(R Z6852 u108 108),Z1756,Z1756⟩,⟨(R u126 Z3205 126),Z7734,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4881 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1137 7),(R Z5668 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),Z7047,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3458⟩,⟨⟨Z556,Z5204,Z556,Z556⟩,⟨Z1376,Z5954,Z1376,Z1376⟩,⟨Z2243,(R Z7211 u108 108),Z2243,Z2243⟩,Z3674⟩,⟨⟨Z691,(R Z5352 u100 100),Z691,Z691⟩,⟨(R u126 Z1546 126),(R Z6626 u119 119),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2515 57),(R Z7470 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4113 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z725 7),(R (R Z5397 u112 112) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1612,Z6740,Z1612,Z1612⟩,⟨Z2764,(R Z7542 u108 108),Z2764,Z2764⟩⟩,⟨⟨Z289,(R Z4782 u124 124),Z289,Z289⟩,⟨(R u84 Z1010 84),(R (R Z5579 u115 115) u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1820,Z6902,Z1820,Z1820⟩,Z3325⟩,⟨⟨Z477,Z4953,Z477,Z477⟩,⟨(R u57 Z1242 57),(R Z5730 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2119 121),Z7087,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3534⟩,⟨⟨Z584,(R (R Z5256 u100 100) u124 124),Z584,Z584⟩,⟨Z1401,(R Z6154 u108 108),Z1401,Z1401⟩,⟨Z2264,Z7299,Z2264,Z2264⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4363 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z807 u79 79) u112 112),Z5435,(R (R Z807 u79 79) u112 112),(R (R Z807 u79 79) u112 112)⟩,⟨(R (R Z1658 u88 88) u128 128),(R Z6775 u108 108),(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R u57 Z2947 57),(R Z7608 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4824 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1058,(R Z5611 u114 114),Z1058,Z1058⟩,⟨Z1909,Z6940,Z1909,Z1909⟩,Z3385⟩,⟨⟨Z493,(R (R Z4995 u100 100) u112 112),Z493,Z493⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5777 u114 114) u124 124),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2171,(R (R Z7124 u88 88) u108 108),Z2171,Z2171⟩,Z3591⟩,⟨⟨Z631,(R (R Z5293 u112 112) u115 115),Z631,Z631⟩,⟨(R u84 Z1434 84),Z6354,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2345 u125 125),(R Z7373 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4562 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z859,(R Z5474 u112 112),Z859,Z859⟩,⟨Z1712,(R Z6825 u108 108),Z1712,Z1712⟩,⟨(R u57 Z3020 57),(R Z7674 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4849,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5636 u112 112) u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 Z1954 104),Z7002,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3434⟩,⟨⟨(R Z544 u79 79),(R (R Z5037 u112 112) u115 115),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1341,(R Z5828 u115 115),Z1341,Z1341⟩,⟨Z2214,Z7181,Z2214,Z2214⟩,Z3649⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5333 u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1497 u125 125),(R Z6506 u88 88),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2438,(R (R Z7440 u88 88) u108 108),Z2438,Z2438⟩,Z3841⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4686 u114 114) u124 124),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z928,Z5517,Z928,Z928⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z6880 u108 108) u119 119),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u127 Z3256 127),(R Z7747 u119 119),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z436,(R Z4890 u114 114),Z436,Z436⟩,⟨(R u7 Z1145 7),(R (R Z5680 u100 100) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z7057 u88 88),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3472⟩,⟨⟨Z560,Z5213,Z560,Z560⟩,⟨Z1381,Z5974,Z1381,Z1381⟩,⟨Z2247,(R Z7227 u88 88),Z2247,Z2247⟩,Z3708⟩,⟨⟨Z696,(R (R Z5357 u100 100) u114 114),Z696,Z696⟩,⟨Z1564,Z6713,Z1564,Z1564⟩,⟨(R (R Z2556 u114 114) u115 115),Z7492,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,(R Z3967 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4010,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z703,Z5369,Z703,Z703⟩,⟨Z1581,(R Z6720 u88 88),Z1581,Z1581⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7505,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z247,Z4735,Z247,Z247⟩,⟨Z943,(R Z5540 u124 124),Z943,Z943⟩,⟨Z1771,Z6888,Z1771,Z1771⟩,⟨(R u127 (R (R Z3263 u119 119) u125 125) 127),(R (R Z7765 u108 108) u119 119),(R u127 (R (R Z3263 u119 119) u125 125) 127),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩⟩,⟨⟨Z457,Z4924,Z457,Z457⟩,⟨(R u71 Z1169 71),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z7069,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,Z3503⟩,⟨⟨Z565,Z5225,Z565,Z565⟩,⟨Z1388,Z6002,Z1388,Z1388⟩,⟨Z2252,Z7250,Z2252,Z2252⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4246 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z774,(R (R Z5406 u114 114) u124 124),Z774,Z774⟩,⟨(R u64 Z1624 64),Z6752,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R (R Z2771 u119 119) u125 125),(R Z7581 u88 88),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R Z296 u69 69),Z4788,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1023,(R (R Z5592 u100 100) u114 114),Z1023,Z1023⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z6913 u108 108),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,Z3353⟩,⟨⟨Z482,Z4966,Z482,Z482⟩,⟨(R u121 Z1270 121),(R (R Z5741 u114 114) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),Z7097,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3550⟩,⟨⟨(R Z596 u108 108),Z5268,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1413,(R Z6218 u108 108),Z1413,Z1413⟩,⟨(R (R Z2318 u46 46) u61 61),Z7325,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4434,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z817 1),(R Z5441 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1677 1),(R Z6789 u108 108),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2953 121),(R Z7619 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z334,(R Z4831 u112 112),Z334,Z334⟩,⟨(R Z1070 u69 69),(R Z5618 u112 112),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z1921 u69 69),Z6961,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z3413⟩,⟨⟨Z515,(R Z5010 u124 124),Z515,Z515⟩,⟨Z1317,(R Z5794 u124 124),Z1317,Z1317⟩,⟨Z2187,(R Z7133 u108 108),Z2187,Z2187⟩,Z3606⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5305 u115 115) u124 124),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6378,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),(R Z7407 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4602 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z882,(R Z5486 u124 124),Z882,Z882⟩,⟨Z1724,Z6840,Z1724,Z1724⟩,⟨(R u57 Z3034 57),(R (R Z7701 u88 88) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4861 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z5645 u115 115) u124 124),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u104 Z1963 104),(R Z7023 u108 108),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3446⟩,⟨⟨Z549,(R Z5047 u115 115),Z549,Z549⟩,⟨Z1364,(R (R (R Z5841 u112 112) u114 114) u124 124),Z1364,Z1364⟩,⟨Z2234,Z7202,Z2234,Z2234⟩,Z3658⟩,⟨⟨Z683,Z5342,Z683,Z683⟩,⟨(R u126 Z1535 126),Z6546,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2461,(R Z7449 u108 108),Z2461,Z2461⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4042 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z713 7),(R Z5380 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1590,(R Z6727 u108 108),Z1590,Z1590⟩,⟨Z2632,(R Z7515 u88 88),Z2632,Z2632⟩⟩,⟨⟨Z270,(R Z4745 u114 114),Z270,Z270⟩,⟨(R Z969 u115 115),(R Z5552 u112 112),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1789,Z6892,Z1789,Z1789⟩,⟨Z3317,(R Z7799 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z464,(R Z4935 u124 124),Z464,Z464⟩,⟨(R Z1203 u20 20),(R (R Z5703 u100 100) u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2086 57),Z7074,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3519⟩,⟨⟨Z573,Z5238,Z573,Z573⟩,⟨Z1392,Z6074,Z1392,Z1392⟩,⟨Z2256,Z7265,Z2256,Z2256⟩,Z3725⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4286 u112 112),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z783,(R Z5424 u112 112),Z783,Z783⟩,⟨Z1635,Z6756,Z1635,Z1635⟩,⟨(R (R Z2850 u56 56) u63 63),Z7590,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z306 7),Z4800,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1046,(R Z5601 u112 112),Z1046,Z1046⟩,⟨Z1894,Z6925,Z1894,Z1894⟩,Z3372⟩,⟨⟨Z486,Z4980,Z486,Z486⟩,⟨(R u121 Z1277 121),(R Z5759 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2145,(R Z7107 u88 88),Z2145,Z2145⟩,Z3568⟩,⟨⟨Z602,(R Z5272 u115 115),Z602,Z602⟩,⟨(R u84 Z1422 84),Z6302,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2325,(R Z7339 u108 108),Z2325,Z2325⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4462 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z845 65),(R (R Z5452 u100 100) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),(R Z6802 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2961 121),(R (R Z7639 u88 88) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4836 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1075 u69 69),(R Z5625 u112 112),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1931,(R Z6978 u108 108),Z1931,Z1931⟩,Z3422⟩,⟨⟨Z522,(R Z5016 u115 115),Z522,Z522⟩,⟨Z1326,(R (R Z5800 u112 112) u124 124),Z1326,Z1326⟩,⟨Z2194,Z7146,Z2194,Z2194⟩,Z3620⟩,⟨⟨Z652,Z5317,Z652,Z652⟩,⟨Z1476,Z6418,Z1476,Z1476⟩,⟨(R Z2396 u112 112),Z7424,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3824⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4643 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z892 84),(R (R Z5492 u112 112) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1734,(R Z6847 u119 119),Z1734,Z1734⟩,⟨(R u64 Z3078 64),(R (R Z7714 u88 88) u108 108),(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4870 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1129,(R Z5663 u100 100),Z1129,Z1129⟩,⟨(R u7 Z1990 7),Z7043,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3454⟩,⟨⟨Z553,Z5195,Z553,Z553⟩,⟨Z1372,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1372,Z1372⟩,⟨(R Z2239 u108 108),Z7206,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3668⟩,⟨⟨Z687,(R Z5346 u114 114),Z687,Z687⟩,⟨(R u126 Z1542 126),Z6602,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2507,Z7462,Z2507,Z2507⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4082,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z720 7),(R Z5390 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1600 u79 79),Z6735,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2735,Z7525,Z2735,Z2735⟩⟩,⟨⟨Z285,Z4774,Z285,Z285⟩,⟨(R u84 Z1004 84),(R Z5568 u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z6897 u108 108),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,Z3321⟩,⟨⟨Z472,(R Z4945 u112 112),Z472,Z472⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5715 u124 124),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2112 121),(R Z7081 u119 119),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3527⟩,⟨⟨Z578,(R Z5245 u124 124),Z578,Z578⟩,⟨Z1397,Z6130,Z1397,Z1397⟩,⟨Z2260,(R (R Z7289 u108 108) u119 119),Z2260,Z2260⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4330,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z801,Z5432,Z801,Z801⟩,⟨(R Z1655 u128 128),Z6767,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u57 Z2941 57),(R Z7596 u119 119),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4811 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1053,Z5608,Z1053,Z1053⟩,⟨Z1902,Z6936,Z1902,Z1902⟩,Z3378⟩,⟨⟨Z490,(R Z4986 u115 115),Z490,Z490⟩,⟨Z1288,(R (R Z5769 u112 112) u115 115),Z1288,Z1288⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7120 u88 88),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3581⟩,⟨⟨Z620,(R Z5285 u112 112),Z620,Z620⟩,⟨(R u84 Z1428 84),(R Z6334 u108 108),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2336,Z7356,Z2336,Z2336⟩,Z3782⟩⟩,⟨⟨⟨Z87,(R (R Z4506 u100 100) u124 124),Z87,Z87⟩,⟨(R u65 Z853 65),Z5464,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1703 65),(R Z6818 u88 88),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7660,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4843 u100 100) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1082,(R (R Z5632 u112 112) u114 114),Z1082,Z1082⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6993,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,Z3428⟩,⟨⟨(R Z540 u79 79),(R Z5027 u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1338,(R (R Z5817 u112 112) u114 114),Z1338,Z1338⟩,⟨Z2210,(R Z7159 u108 108),Z2210,Z2210⟩,Z3644⟩,⟨⟨Z663,(R Z5322 u115 115),Z663,Z663⟩,⟨Z1487,(R Z6478 u108 108),Z1487,Z1487⟩,⟨(R Z2425 u63 63),(R Z7434 u88 88),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3837⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4654 u112 112) u115 115),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z907,(R Z5504 u124 124),Z907,Z907⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6859 u108 108),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u126 Z3206 126),(R Z7737 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4883 u112 112) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1139 7),(R (R Z5670 u100 100) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),(R Z7049 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3469⟩,⟨⟨Z557,(R Z5206 u124 124),Z557,Z557⟩,⟨Z1377,Z5958,Z1377,Z1377⟩,⟨Z2244,Z7217,Z2244,Z2244⟩,Z3675⟩,⟨⟨Z692,(R Z5353 u100 100),Z692,Z692⟩,⟨Z1547,(R Z6638 u108 108),Z1547,Z1547⟩,⟨(R u57 Z2518 57),(R Z7475 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4114 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z758,(R (R Z5398 u112 112) u115 115),Z758,Z758⟩,⟨(R u64 Z1613 64),Z6741,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z7548 u108 108),(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z291,Z4784,Z291,Z291⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5582 u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1822,Z6903,Z1822,Z1822⟩,Z3326⟩,⟨⟨Z478,Z4956,Z478,Z478⟩,⟨(R u57 Z1248 57),(R (R Z5732 u112 112) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2121 121),Z7088,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3545⟩,⟨⟨Z589,Z5258,Z589,Z589⟩,⟨Z1404,Z6178,Z1404,Z1404⟩,⟨Z2266,Z7300,Z2266,Z2266⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4382,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z808 u79 79) u112 112),(R Z5436 u112 112),(R (R Z808 u79 79) u112 112),(R (R Z808 u79 79) u112 112)⟩,⟨Z1659,Z6783,Z1659,Z1659⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7612,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4826 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1060,(R Z5612 u115 115),Z1060,Z1060⟩,⟨Z1911,(R Z6942 u108 108),Z1911,Z1911⟩,Z3386⟩,⟨⟨Z499,(R (R Z4996 u100 100) u114 114),Z499,Z499⟩,⟨(R Z1312 u58 58),(R Z5779 u115 115),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2180,(R (R Z7127 u88 88) u119 119),Z2180,Z2180⟩,Z3593⟩,⟨⟨Z632,(R Z5294 u112 112),Z632,Z632⟩,⟨(R u84 Z1437 84),(R Z6358 u88 88),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2346 u125 125),Z7377,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4582 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z864,(R Z5475 u114 114),Z864,Z864⟩,⟨Z1714,(R Z6829 u88 88),Z1714,Z1714⟩,⟨(R u57 Z3021 57),(R Z7689 u88 88),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4852 u112 112),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1107,(R (R Z5638 u114 114) u115 115),Z1107,Z1107⟩,⟨Z1955,(R Z7005 u108 108),Z1955,Z1955⟩,Z3439⟩,⟨⟨(R Z545 u79 79),(R Z5038 u112 112),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1346,(R (R Z5830 u115 115) u124 124),Z1346,Z1346⟩,⟨Z2226,(R Z7184 u108 108),Z2226,Z2226⟩,Z3651⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5334 u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1498 u125 125),(R (R Z6518 u88 88) u108 108),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2439 127),Z7444,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4687 u114 114) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z935,(R Z5519 u124 124),Z935,Z935⟩,⟨(R Z1763 u114 114),Z6884,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R Z7750 u108 108),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨Z440,(R (R Z4892 u114 114) u124 124),Z440,Z440⟩,⟨(R u7 Z1146 7),(R (R Z5685 u100 100) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z7058,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3491⟩,⟨⟨Z561,Z5214,Z561,Z561⟩,⟨Z1384,Z5978,Z1384,Z1384⟩,⟨Z2248,Z7231,Z2248,Z2248⟩,Z3710⟩,⟨⟨Z699,(R (R Z5358 u100 100) u115 115),Z699,Z699⟩,⟨Z1574,Z6715,Z1574,Z1574⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7493,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4014,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z704,(R Z5371 u124 124),Z704,Z704⟩,⟨(R u127 Z1583 127),Z6721,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2625,Z7506,Z2625,Z2625⟩⟩,⟨⟨Z267,Z4736,Z267,Z267⟩,⟨(R u84 Z944 84),Z5542,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1773,Z6889,Z1773,Z1773⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7769,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z459,Z4927,Z459,Z459⟩,⟨(R u71 Z1172 71),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z7070,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,Z3505⟩,⟨⟨Z566,(R Z5228 u112 112),Z566,Z566⟩,⟨Z1389,(R Z6014 u108 108),Z1389,Z1389⟩,⟨Z2253,(R Z7253 u108 108),Z2253,Z2253⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4247 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z777,(R Z5408 u115 115),Z777,Z777⟩,⟨(R u64 Z1625 64),(R Z6753 u88 88),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2837,(R (R Z7584 u88 88) u108 108),Z2837,Z2837⟩⟩,⟨⟨(R Z297 u69 69),(R Z4792 u112 112),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1027,(R Z5594 u100 100),Z1027,Z1027⟩,⟨Z1871,Z6917,Z1871,Z1871⟩,Z3355⟩,⟨⟨Z483,(R Z4972 u112 112),Z483,Z483⟩,⟨(R u121 Z1271 121),(R (R Z5745 u115 115) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2131,Z7099,Z2131,Z2131⟩,Z3563⟩,⟨⟨(R Z597 u108 108),Z5269,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1415 u20 20),Z6238,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7333,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4442 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z823 1),(R Z5444 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),Z6794,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2955 121),(R (R Z7629 u108 108) u119 119),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4832 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1072 u69 69),(R Z5619 u114 114),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z1922 u69 69),Z6964,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3415⟩,⟨⟨Z517,Z5012,Z517,Z517⟩,⟨Z1319,(R (R Z5796 u112 112) u114 114),Z1319,Z1319⟩,⟨(R Z2188 u108 108),(R Z7136 u119 119),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3610⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5308 u124 124),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6386 u108 108),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),Z7413,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3808⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4614 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z883,(R (R Z5488 u112 112) u114 114),Z883,Z883⟩,⟨Z1726,Z6841,Z1726,Z1726⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7705 u88 88),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4862 u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5648 u124 124),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u104 Z1965 104),Z7038,(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z3447⟩,⟨⟨Z550,(R (R Z5049 u115 115) u124 124),Z550,Z550⟩,⟨Z1368,(R (R Z5843 u112 112) u115 115),Z1368,Z1368⟩,⟨(R Z2236 u108 108),Z7203,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3661⟩,⟨⟨Z684,Z5343,Z684,Z684⟩,⟨(R u126 Z1536 126),(R Z6554 u108 108),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u64 Z2464 64),Z7454,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4043 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z714 7),(R Z5383 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1592 127),Z6731,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2635 u52 52),(R Z7516 u88 88),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z271,(R Z4746 u115 115),Z271,Z271⟩,⟨(R u84 Z998 84),(R Z5557 u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1791,Z6893,Z1791,Z1791⟩,⟨Z3318,(R (R Z7814 u108 108) u119 119),Z3318,Z3318⟩⟩,⟨⟨Z467,Z4937,Z467,Z467⟩,⟨(R (R Z1204 u20 20) u56 56),Z5708,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u57 Z2089 57),Z7075,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3521⟩,⟨⟨Z574,Z5239,Z574,Z574⟩,⟨Z1393,(R Z6086 u108 108),Z1393,Z1393⟩,⟨Z2257,(R Z7268 u108 108),Z2257,Z2257⟩,Z3727⟩⟩,⟨⟨⟨Z35,(R Z4305 u124 124),Z35,Z35⟩,⟨Z795,(R Z5425 u114 114),Z795,Z795⟩,⟨Z1638,Z6757,Z1638,Z1638⟩,⟨(R Z2851 u63 63),Z7591,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4801 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1047,(R Z5602 u114 114),Z1047,Z1047⟩,⟨Z1897,Z6926,Z1897,Z1897⟩,Z3373⟩,⟨⟨Z487,Z4981,Z487,Z487⟩,⟨(R u121 Z1279 121),(R Z5761 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,Z7108,Z2151,Z2151⟩,Z3569⟩,⟨⟨Z605,(R Z5275 u124 124),Z605,Z605⟩,⟨Z1423,Z6318,Z1423,Z1423⟩,⟨Z2330,(R Z7346 u88 88),Z2330,Z2330⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4463 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z847 65),Z5454,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),Z6808,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2962 121),Z7645,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4839 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1076,(R Z5626 u114 114),Z1076,Z1076⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6982 u88 88),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,Z3424⟩,⟨⟨Z523,Z5017,Z523,Z523⟩,⟨Z1331,(R (R Z5805 u114 114) u124 124),Z1331,Z1331⟩,⟨Z2196,(R Z7148 u108 108),Z2196,Z2196⟩,Z3635⟩,⟨⟨Z653,Z5319,Z653,Z653⟩,⟨Z1481,Z6422,Z1481,Z1481⟩,⟨Z2401,Z7427,Z2401,Z2401⟩,Z3830⟩⟩,⟨⟨⟨Z163,(R (R Z4649 u112 112) u114 114),Z163,Z163⟩,⟨(R u84 Z901 84),(R (R Z5494 u114 114) u115 115),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1737,Z6848,Z1737,Z1737⟩,⟨(R u64 Z3090 64),(R (R Z7719 u88 88) u108 108),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4874 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1132 7),(R (R Z5665 u100 100) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),Z7044,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3455⟩,⟨⟨Z554,(R Z5201 u112 112),Z554,Z554⟩,⟨Z1373,(R (R Z5858 u114 114) u124 124),Z1373,Z1373⟩,⟨(R Z2240 u108 108),Z7207,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3670⟩,⟨⟨Z689,(R Z5347 u115 115),Z689,Z689⟩,⟨(R u126 Z1544 126),Z6606,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2509 57),(R Z7464 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4086,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z722 7),(R Z5391 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1606,Z6738,Z1606,Z1606⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7527 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z287,(R Z4777 u112 112),Z287,Z287⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5570 u112 112) u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R Z1816 u100 100) u115 115),Z6898,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,Z3322⟩,⟨⟨Z473,(R Z4946 u114 114),Z473,Z473⟩,⟨Z1235,(R Z5723 u124 124),Z1235,Z1235⟩,⟨(R u121 Z2115 121),Z7083,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3530⟩,⟨⟨Z580,(R Z5248 u100 100),Z580,Z580⟩,⟨Z1398,Z6138,Z1398,Z1398⟩,⟨Z2261,Z7294,Z2261,Z2261⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4342 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z805 u79 79),Z5433,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R (R Z1656 u88 88) u128 128),Z6769,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u57 Z2945 57),(R Z7601 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4813,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1054,Z5609,Z1054,Z1054⟩,⟨Z1903,Z6938,Z1903,Z1903⟩,Z3382⟩,⟨⟨Z491,Z4987,Z491,Z491⟩,⟨Z1302,(R Z5770 u112 112),Z1302,Z1302⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7121 u88 88),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3585⟩,⟨⟨Z621,(R Z5290 u124 124),Z621,Z621⟩,⟨(R u84 Z1431 84),(R Z6346 u119 119),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2342 u125 125),(R Z7366 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3783⟩⟩,⟨⟨⟨Z88,Z4554,Z88,Z88⟩,⟨(R u65 Z854 65),(R Z5466 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),Z6819,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7663 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4845 u100 100),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1088,(R (R Z5633 u112 112) u115 115),Z1088,Z1088⟩,⟨(R u104 Z1951 104),Z6994,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3430⟩,⟨⟨(R Z541 u79 79),(R Z5034 u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1339,(R (R Z5821 u112 112) u124 124),Z1339,Z1339⟩,⟨Z2212,(R Z7162 u119 119),Z2212,Z2212⟩,Z3645⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5325 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1495 u125 125),(R Z6494 u88 88),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2426 u63 63),(R Z7436 u88 88),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3839⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4666 u112 112) u124 124),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z915 u114 114),Z5511,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1760 u100 100),(R Z6865 u108 108),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z3209 126),Z7741,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4884 u112 112) u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1141 7),(R (R Z5673 u100 100) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),(R Z7052 u119 119),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3470⟩,⟨⟨Z558,Z5208,Z558,Z558⟩,⟨Z1378,Z5962,Z1378,Z1378⟩,⟨Z2245,Z7220,Z2245,Z2245⟩,Z3677⟩,⟨⟨Z693,(R Z5354 u100 100),Z693,Z693⟩,⟨Z1553,(R Z6658 u108 108),Z1553,Z1553⟩,⟨(R u121 Z2550 121),(R (R Z7485 u108 108) u119 119),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4115 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z761,(R Z5399 u112 112),Z761,Z761⟩,⟨Z1614,(R Z6744 u108 108),Z1614,Z1614⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),Z7568,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z293,Z4785,Z293,Z293⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5588 u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1827,Z6905,Z1827,Z1827⟩,Z3341⟩,⟨⟨Z479,(R Z4959 u112 112),Z479,Z479⟩,⟨(R u57 Z1250 57),(R (R Z5733 u112 112) u115 115),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2123 121),Z7089,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3546⟩,⟨⟨Z593,(R Z5261 u112 112),Z593,Z593⟩,⟨Z1406,Z6194,Z1406,Z1406⟩,⟨Z2295,(R Z7303 u108 108),Z2295,Z2295⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4386,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z809 u79 79) u112 112),(R Z5437 u114 114),(R (R Z809 u79 79) u112 112),(R (R Z809 u79 79) u112 112)⟩,⟨(R u1 Z1663 1),Z6785,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2949 121),(R Z7614 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4827,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1062,Z5613,Z1062,Z1062⟩,⟨Z1914,Z6952,Z1914,Z1914⟩,Z3388⟩,⟨⟨Z503,(R (R Z5000 u100 100) u124 124),Z503,Z503⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5781 u115 115) u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2183 u108 108),Z7129,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3594⟩,⟨⟨Z635,(R (R Z5296 u112 112) u124 124),Z635,Z635⟩,⟨(R Z1443 u124 124),Z6362,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R Z2347 u125 125),(R Z7379 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4583 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z869,(R Z5476 u115 115),Z869,Z869⟩,⟨Z1715,(R Z6832 u88 88),Z1715,Z1715⟩,⟨(R u57 Z3022 57),(R Z7690 u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,Z4855,Z387,Z387⟩,⟨Z1110,(R Z5639 u114 114),Z1110,Z1110⟩,⟨Z1957,Z7009,Z1957,Z1957⟩,Z3441⟩,⟨⟨Z546,(R (R Z5040 u112 112) u124 124),Z546,Z546⟩,⟨Z1347,(R Z5833 u124 124),Z1347,Z1347⟩,⟨Z2228,Z7192,Z2228,Z2228⟩,Z3652⟩,⟨⟨Z679,(R Z5338 u124 124),Z679,Z679⟩,⟨(R Z1499 u125 125),Z6534,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2441 127),Z7445,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4702 u115 115) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z938 u20 20),(R (R Z5525 u100 100) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6885,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),Z7751,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨Z452,(R (R Z4896 u115 115) u124 124),Z452,Z452⟩,⟨(R u7 Z1148 7),(R (R (R Z5687 u100 100) u112 112) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),Z7060,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3498⟩,⟨⟨Z562,(R Z5215 u112 112),Z562,Z562⟩,⟨Z1385,(R Z5986 u88 88),Z1385,Z1385⟩,⟨Z2249,(R Z7234 u108 108),Z2249,Z2249⟩,Z3712⟩,⟨⟨Z700,(R (R Z5361 u100 100) u124 124),Z700,Z700⟩,⟨(R Z1577 u63 63),Z6716,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7494,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3990⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33446 ok33446)
