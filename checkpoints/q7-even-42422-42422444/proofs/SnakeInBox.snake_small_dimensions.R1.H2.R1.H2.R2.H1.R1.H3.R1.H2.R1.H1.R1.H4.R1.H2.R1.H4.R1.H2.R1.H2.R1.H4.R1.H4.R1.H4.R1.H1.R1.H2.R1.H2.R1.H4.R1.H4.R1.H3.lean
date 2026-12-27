import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s26635 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026943869671735392) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 918834384642424876) (lf 1368103) (lf 1368103)) (node (lf 101553901283135817486237712) (lf 5903624713299868942348) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 8121147481)) (node (node (lf 221195) (lf 8486322012608304431128) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 1026943867054456884) (lf 7449468971) (lf 7449468971)) (node (lf 15101272277) (lf 7305793440084505690132) (lf 15101272277) (lf 15101272277)) (lf 3473717)) (node (node (lf 14161207443) (lf 3892740124) (lf 14161207443) (lf 14161207443)) (node (lf 8120508441) (lf 1008922871206674490) (lf 8120508441) (lf 8120508441)) (lf 15772442819) (lf 3187075)) (node (node (lf 86871821664394) (lf 1080989262411497500) (lf 86871821664394) (lf 86871821664394)) (node (lf 48933166964805) (lf 9371981933915436531796) (lf 48933166964805) (lf 48933166964805)) (lf 69826572574827) (lf 1144006673658003496))) (node (node (node (lf 1204359) (lf 83566776254488) (lf 1204359) (lf 1204359)) (node (lf 8486322024707362447494) (lf 1144037459110920236) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 6107603027) (lf 6051225687487578062860) (lf 6107603027) (lf 6107603027)) (lf 3482023)) (node (node (lf 647185) (lf 1143997876692123672) (lf 647185) (lf 647185)) (node (lf 11215841098488869093392) (lf 918834384642457654) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 120410684874907) (lf 7969714100451206758426) (lf 120410684874907) (lf 120410684874907)) (lf 3260743)) (node (node (lf 116558434312324) (lf 1008906378532012060) (lf 116558434312324) (lf 116558434312324)) (node (lf 1564849) (lf 1008926169741606984) (lf 1564849) (lf 1564849)) (lf 13208400242012121219110) (lf 83572212269080)) (node (node (lf 10805829783) (lf 918826688061014056) (lf 10805829783) (lf 10805829783)) (node (lf 120410416455883) (lf 8855473106447699329120) (lf 120410416455883) (lf 120410416455883)) (lf 131407411994799) (lf 123154362794036))) (node (node (node (lf 11074084997) (lf 756688305114120216) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824393) (lf 131948912001076) (lf 97318121824393) (lf 97318121824393)) (node (lf 118761551708308) (lf 7010528436916257636364) (lf 118761551708308) (lf 118761551708308)) (lf 3277079)) (node (node (lf 1433759) (lf 8486511163792654336024) (lf 1433759) (lf 1433759)) (node (lf 12282388643) (lf 8855355989767643299894) (lf 12282388643) (lf 12282388643)) (node (lf 1843407) (lf 7969885260326791331908) (lf 1843407) (lf 1843407)) (lf 3424613)) (node (node (lf 13745439023113) (lf 126450682888220) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235375299) (lf 8265096220299510841420) (lf 15235375299) (lf 15235375299)) (lf 9076870067985174806694) (lf 1143997877296545816)) (node (node (lf 123705863905425) (lf 8855256902879259574312) (lf 123705863905425) (lf 123705863905425)) (node (lf 5167947789) (lf 5534689829625983565832) (lf 5167947789) (lf 5167947789)) (lf 16175194289) (lf 112159514787898))) (node (node (node (lf 1630343) (lf 83567715975192) (lf 1630343) (lf 1630343)) (node (lf 128654337392778) (lf 1080976068271767604) (lf 128654337392778) (lf 128654337392778)) (node (lf 2023623) (lf 6125039689778361270292) (lf 2023623) (lf 2023623)) (lf 3326247)) (node (node (lf 10805715081) (lf 918826688060915740) (lf 10805715081) (lf 10805715081)) (node (lf 135801968320663) (lf 9150566945342316298294) (lf 135801968320663) (lf 135801968320663)) (lf 1585320401054597152) (lf 3375473)) (node (node (lf 84122774184073) (lf 1053958868151468060) (lf 84122774184073) (lf 84122774184073)) (node (lf 954875284410613892) (lf 9150621000632472748108) (lf 954875284410613892) (lf 954875284410613892)) (lf 1925227) (lf 139647037456412)) (node (node (lf 15235113123) (lf 8412670153098246389800) (lf 15235113123) (lf 15235113123)) (node (lf 14027448519) (lf 6272631650169745866760) (lf 14027448519) (lf 14027448519)) (lf 8523817079) (lf 1026932874555457612)))) (node (node (node (node (lf 155659) (lf 1117018061242564708) (lf 155659) (lf 155659)) (node (lf 88859811120682653817520134) (lf 1116992771199516716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 132505178595533) (lf 6493920523659648335884) (lf 132505178595533) (lf 132505178595533)) (lf 210015244697710)) (node (node (lf 1269899) (lf 9371765728147973521432) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 1117015860944044084) (lf 11879702699) (lf 11879702699)) (node (lf 15101272217) (lf 7674755343157132083220) (lf 15101272217) (lf 15101272217)) (lf 3440955)) (node (node (lf 1220629) (lf 119852807651356) (lf 1220629) (lf 1220629)) (node (lf 1414162721943142426) (lf 1117015860944044090) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 195719848542276) (lf 3383707)) (node (node (lf 18143888236565) (lf 1144042956669141020) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933166964745) (lf 8412724223781565628506) (lf 48933166964745) (lf 48933166964745)) (lf 69826438324303) (lf 128652189450284))) (node (node (node (lf 1335435) (lf 981868287690506264) (lf 1335435) (lf 1335435)) (node (lf 2751782949) (lf 918834384642424884) (lf 2751782949) (lf 2751782949)) (node (lf 14295916691) (lf 7231817308207136849932) (lf 14295916691) (lf 14295916691)) (lf 3293449)) (node (node (lf 81605370723245044590002182) (lf 9150503878454858579992) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702697) (lf 918834384642572342) (lf 11879702697) (lf 11879702697)) (node (lf 745549) (lf 7674611236765148987428) (lf 745549) (lf 745549)) (lf 3195211)) (node (node (lf 10256524826167014998022) (lf 1080963973643681820) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12752126112) (lf 1053965465221333064) (lf 12752126112) (lf 12752126112)) (lf 16577847527) (lf 954846692946640920)) (node (node (lf 12819095707) (lf 1026913080728518696) (lf 12819095707) (lf 12819095707)) (node (lf 129207314784459) (lf 9150639026026098540640) (lf 129207314784459) (lf 129207314784459)) (lf 9372026984762366017742) (lf 139647037456436))) (node (node (node (lf 13221601413) (lf 8264898033328603856920) (lf 13221601413) (lf 13221601413)) (node (lf 11879653541) (lf 119852807815220) (lf 11879653541) (lf 11879653541)) (node (lf 1777875) (lf 5682272796012252938260) (lf 1777875) (lf 1777875)) (lf 3277083)) (node (node (lf 1187857) (lf 9371954879332323426328) (lf 1187857) (lf 1187857)) (node (lf 1387137825643986964) (lf 8265096208204882935862) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 17114603679) (lf 3408231)) (node (node (lf 48930482233367) (lf 981896874993221660) (lf 48930482233367) (lf 48930482233367)) (node (lf 55530505183301) (lf 9150539935839179931724) (lf 55530505183301) (lf 55530505183301)) (lf 16712081639) (lf 100064886702108)) (node (node (lf 1335331) (lf 918826688061177896) (lf 1335331) (lf 1335331)) (node (lf 936861435992506508) (lf 6124985639985762959368) (lf 936861435992506508) (lf 936861435992506508)) (lf 974947) (lf 136348502523962))) (node (node (node (lf 79791760533807327459983364) (lf 1026904284635496472) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 1026937269984591924) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108004269683425430) (lf 7674566191972782178324) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3309867)) (node (node (lf 14027071633) (lf 1026913080728420380) (lf 14027071633) (lf 14027071633)) (node (lf 1107986125593821334) (lf 8634085132875273601078) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 123709622460577) (lf 3482023)) (node (node (lf 119307817394325) (lf 1008926169741606940) (lf 119307817394325) (lf 119307817394325)) (node (lf 1026937276964839556) (lf 8265123246295321624660) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1630361895557480490) (lf 92368305291304)) (node (node (lf 55528357437477) (lf 9150566937645734903848) (lf 55528357437477) (lf 55528357437477)) (node (lf 1695947) (lf 7674584199774221926408) (lf 1695947) (lf 1695947)) (lf 8523800631) (lf 1026937272601968724)))) (node (node (node (node (lf 548883) (lf 1144042957541720170) (lf 548883) (lf 548883)) (node (lf 100617059377319) (lf 1117004865827602476) (lf 100617059377319) (lf 100617059377319)) (node (lf 132505178579089) (lf 7453151215494289850380) (lf 132505178579089) (lf 132505178579089)) (lf 1720444884563640382)) (node (node (lf 42334217805837) (lf 1116976278525132824) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 1117018059967332404) (lf 11745452199) (lf 11745452199)) (node (lf 136903762026649) (lf 6493992586751244533782) (lf 136903762026649) (lf 136903762026649)) (lf 3277119)) (node (node (lf 46732801187861) (lf 128649974415388) (lf 46732801187861) (lf 46732801187861)) (node (lf 11732696719070832476190) (lf 1008918473160097864) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 195719848296484) (lf 3539327)) (node (node (lf 1302559) (lf 92362466754600) (lf 1302559) (lf 1302559)) (node (lf 48933703852041) (lf 8855464095949909688410) (lf 48933703852041) (lf 48933703852041)) (lf 140203907735787) (lf 100064618266676))) (node (node (node (lf 1597603) (lf 1053925882802176024) (lf 1597603) (lf 1597603)) (node (lf 2751782921) (lf 1026920777309929524) (lf 2751782921) (lf 2751782921)) (node (lf 14698569923) (lf 6125039685380314759180) (lf 14698569923) (lf 14698569923)) (lf 3211535)) (node (node (lf 1433745) (lf 8634031073187070640152) (lf 1433745) (lf 1433745)) (node (lf 16174686377) (lf 1026920777310076982) (lf 16174686377) (lf 16174686377)) (node (lf 794653) (lf 7969786163542802956324) (lf 794653) (lf 794653)) (lf 3211601)) (node (node (lf 100615582834835) (lf 116553870163996) (lf 100615582834835) (lf 100615582834835)) (node (lf 5033746499) (lf 1117018059967332424) (lf 5033746499) (lf 5033746499)) (lf 15503777959) (lf 1008889888743620632)) (node (node (lf 1564831) (lf 1144006672784982056) (lf 1564831) (lf 1564831)) (node (lf 8634004080183119200394) (lf 9372063005305799114848) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9372026984762097385646) (lf 954863185621057590))) (node (node (node (lf 7231862348606289805445) (lf 8855193843688383250456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 131948912115764) (lf 1400875) (lf 1400875)) (node (lf 2023641) (lf 7969669061156398088212) (lf 2023641) (lf 2023641)) (lf 3277089)) (node (node (lf 5435957257) (lf 9150620972045170425880) (lf 5435957257) (lf 5435957257)) (node (lf 3691307031) (lf 8855392018564662329398) (lf 3691307031) (lf 3691307031)) (lf 17114554575) (lf 3391851)) (node (node (lf 2214797333) (lf 1053954470104891420) (lf 2214797333) (lf 2214797333)) (node (lf 117111747289283) (lf 9150566957436944203852) (lf 117111747289283) (lf 117111747289283)) (lf 16175112361) (lf 116557561364508)) (node (node (lf 11208532131) (lf 1053934678895558696) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 7305577260705321746440) (lf 1695823) (lf 1695823)) (lf 2023651) (lf 123151745351691))) (node (node (node (lf 92919001325701) (lf 1143997876691959832) (lf 92919001325701) (lf 92919001325701)) (node (lf 1351106279510409228) (lf 1144030862041055284) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 53332287332377) (lf 7010501419716539875348) (lf 53332287332377) (lf 53332287332377)) (lf 3178801)) (node (node (lf 1543675923) (lf 4832198684) (lf 1543675923) (lf 1543675923)) (node (lf 3691421721) (lf 8634112154473037873206) (lf 3691421721) (lf 3691421721)) (lf 7181475939) (lf 3473779)) (node (node (lf 972865490711134356) (lf 1117012562409111580) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 98531217785703672605851654) (lf 8412724220483030745172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 129207851638955) (lf 1008898684836642856)) (node (node (lf 125905424130211) (lf 9150611973642008690728) (lf 125905424130211) (lf 125905424130211)) (node (lf 1958095) (lf 7305793433487435923464) (lf 1958095) (lf 1958095)) (lf 16712130743) (lf 1117009265149542484)))) (node (node (node (node (lf 1204357) (lf 756688302966538264) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 1117012562409111596) (lf 127005875298467) (lf 127005875298467)) (node (lf 1080978823360118928) (lf 5682272791614206427148) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3187075)) (node (node (lf 112159850864778) (lf 1008889885857742872) (lf 112159850864778) (lf 112159850864778)) (node (lf 16040452263) (lf 1144040757645852724) (lf 16040452263) (lf 16040452263)) (node (lf 6107521051) (lf 6125039693076896153626) (lf 6107521051) (lf 6107521051)) (lf 3227973)) (node (node (lf 954846693886673028) (lf 100060390408220) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17114325175) (lf 1053958868151468104) (lf 17114325175) (lf 17114325175)) (lf 125909249589412) (lf 756688309341978648)) (node (node (lf 2080595991) (lf 1053934678895329320) (lf 2080595991) (lf 2080595991)) (node (lf 99740291179273090748661770) (lf 9150666044325327929434) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140203907735759) (lf 9328721972))) (node (node (node (lf 4630585349) (lf 756688303235072024) (lf 4630585349) (lf 4630585349)) (node (lf 3288670217) (lf 1144014369366392884) (lf 3288670217) (lf 3288670217)) (node (lf 5973385285) (lf 7969714092754625363980) (lf 5973385285) (lf 5973385285)) (lf 3326223)) (node (node (lf 1695883) (lf 8265123213309972791320) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 8043699250522946633782) (lf 1466419) (lf 1466419)) (node (lf 1843419) (lf 7969786166841337839658) (lf 1843419) (lf 1843419)) (lf 3490145)) (node (node (lf 12282159251) (lf 116553870278684) (lf 12282159251) (lf 12282159251)) (node (lf 15235326147) (lf 1144042956669141064) (lf 15235326147) (lf 15235326147)) (lf 135805726941383) (lf 1053925885017407512)) (node (node (lf 10625756950164884619280) (lf 8043600163634562908200) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 44535388921925) (lf 5903588682303826657288) (lf 44535388921925) (lf 44535388921925)) (lf 202317723713616) (lf 1008906381418037302))) (node (node (node (lf 581639) (lf 954846689523761176) (lf 581639) (lf 581639)) (node (lf 129204361715875) (lf 981896874993221684) (lf 129204361715875) (lf 129204361715875)) (node (lf 16577667223) (lf 7010456383720266088468) (lf 16577667223) (lf 16577667223)) (lf 3211559)) (node (node (lf 9731940489) (lf 9372062965723380514840) (lf 9731940489) (lf 9731940489)) (node (lf 100617327796375) (lf 8412697182392592056374) (lf 100617327796375) (lf 100617327796375)) (lf 1144037465285836958) (lf 3244399)) (node (node (lf 48930482233353) (lf 981901273039798300) (lf 48930482233353) (lf 48930482233353)) (node (lf 117111747289221) (lf 8855446073854818779212) (lf 117111747289221) (lf 117111747289221)) (lf 131956832239784) (lf 128652189450268)) (node (node (lf 11476983971) (lf 8412634124301227360296) (lf 11476983971) (lf 11476983971)) (node (lf 5302214727) (lf 7674521149379438624776) (lf 5302214727) (lf 5302214727)) (lf 1859763) (lf 139647037456456))) (node (node (node (lf 756683911430455428) (lf 7822239225953552613400) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4228259887) (lf 1053962166686400564) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769417) (lf 8781397857995132813332) (lf 66526963769417) (lf 66526963769417)) (lf 3309873)) (node (node (lf 12013707411) (lf 123151745122332) (lf 12013707411) (lf 12013707411)) (node (lf 8120623129) (lf 9372062982216054931510) (lf 8120623129) (lf 8120623129)) (lf 15369789635) (lf 3424633)) (node (node (lf 1269787) (lf 1053965465221333020) (lf 1269787) (lf 1269787)) (node (lf 15503777987) (lf 9150593983432754987092) (lf 15503777987) (lf 15503777987)) (lf 129207784521898) (lf 1080956277062172683)) (node (node (lf 1026913085091496068) (lf 4832264236) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 62127843418185) (lf 7969885227341442498568) (lf 62127843418185) (lf 62127843418185)) (lf 2023655) (lf 1026940571136852058))))) (node (node (node (node (node (lf 155653) (lf 1117015861950873696) (lf 155653) (lf 155653)) (node (lf 56628540153895) (lf 954863182198259756) (lf 56628540153895) (lf 56628540153895)) (node (lf 101553901350691461298487312) (lf 6051198665889813790732) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 206716307161176)) (node (node (lf 352267) (lf 8633895965198249279512) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 1035951066443415604) (lf 4228243495) (lf 4228243495)) (node (lf 16711885013) (lf 7453367392674450538516) (lf 16711885013) (lf 16711885013)) (lf 3522869)) (node (node (lf 12013756563) (lf 4832264220) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 1117009263874179130) (lf 34638576050203) (lf 34638576050203)) (lf 15772442787) (lf 3219847)) (node (node (lf 981871590588432522) (lf 1117018059967332380) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 40136939708425) (lf 9150639019429028773972) (lf 40136939708425) (lf 40136939708425)) (lf 69826572574823) (lf 9328558124))) (node (node (node (lf 1335431) (lf 83567715778584) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 1117021358502264876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1745107) (lf 6125012663782550487052) (lf 1745107) (lf 1745107)) (lf 3178761)) (node (node (lf 385055) (lf 7822338305145354944536) (lf 385055) (lf 385055)) (node (lf 11216124826914795126824) (lf 954863182198292534) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 120410617757850) (lf 6494001601647080685604) (lf 120410617757850) (lf 120410617757850)) (lf 3293511)) (node (node (lf 1237015) (lf 1026920777309929500) (lf 1237015) (lf 1237015)) (node (lf 1564833) (lf 1117012562409111624) (lf 1564833) (lf 1564833)) (lf 16040911075) (lf 819738704125280280)) (node (node (lf 12819112095) (lf 954855485616848936) (lf 12819112095) (lf 12819112095)) (node (lf 129206509478091) (lf 9150621011627589025888) (lf 129206509478091) (lf 129206509478091)) (lf 140203773485263) (lf 125353654517812))) (node (node (node (lf 13221568645) (lf 7527028270378879615000) (lf 13221568645) (lf 13221568645)) (node (lf 11879653543) (lf 136347495383092) (lf 11879653543) (lf 11879653543)) (node (lf 972894631594852500) (lf 7969759128750899150860) (lf 972894631594852500) (lf 972894631594852500)) (lf 3293463)) (node (node (lf 1695903) (lf 8634085116382599184408) (lf 1695903) (lf 1695903)) (node (lf 12282388627) (lf 9150503894947532996662) (lf 12282388627) (lf 12282388627)) (node (lf 2089185) (lf 7969930296323065118788) (lf 2089185) (lf 2089185)) (lf 3457381)) (node (node (lf 1677910037) (lf 128649974579228) (lf 1677910037) (lf 1677910037)) (node (lf 8338874188302428700867) (lf 8486457149184428113996) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175128805) (lf 9060122652)) (node (node (lf 15100813465) (lf 9150404808059149271080) (lf 15100813465) (lf 15100813465)) (node (lf 114912724082885) (lf 5682263782215928414216) (lf 114912724082885) (lf 114912724082885)) (lf 132507191877809) (lf 116557561364538))) (node (node (node (lf 1122313) (lf 954846689523826712) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 1117004865827602484) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630359) (lf 6272613642368306118676) (lf 1630359) (lf 1630359)) (lf 3162411)) (node (node (lf 11879456905) (lf 954855485616750620) (lf 11879456905) (lf 11879456905)) (node (lf 855784546461073558) (lf 9371927874227233570870) (lf 855784546461073558) (lf 855784546461073558)) (lf 15101272273) (lf 3408241)) (node (node (lf 88520954929289) (lf 1080980466318344220) (lf 88520954929289) (lf 88520954929289)) (node (lf 1026932878448541828) (lf 9371981929517390020684) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 61030076604459) (lf 139647305891868)) (node (node (lf 8338730055520019054755) (lf 8855392010868080934952) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1712335) (lf 6493992579054663139336) (lf 1712335) (lf 1712335)) (lf 8121147495) (lf 1117004867103031372)))) (node (node (node (node (lf 286731) (lf 1117019160485757030) (lf 286731) (lf 286731)) (node (lf 88859811120685952419553286) (lf 136347495383084) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 132506252353743) (lf 7010429357724455305228) (lf 132506252353743) (lf 132506252353743)) (lf 1720444884563640382)) (node (node (lf 1400971) (lf 954846689523875864) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 1144037459110920244) (lf 11879702695) (lf 11879702695)) (node (lf 16711884953) (lf 8781623037976501747732) (lf 16711884953) (lf 16711884953)) (lf 3473723)) (node (node (lf 29139004497941) (lf 123151745187868) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564735) (lf 1144037459110920250) (lf 1564735) (lf 1564735)) (lf 195719848542244) (lf 3408255)) (node (node (lf 18143888236557) (lf 1117024657037197340) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933703852101) (lf 8855446081551400173658) (lf 48933703852101) (lf 48933703852101)) (lf 110620845065368920025317422) (lf 131950724382764))) (node (node (node (lf 1597579) (lf 1008889885857382424) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 954863182198259764) (lf 22542605918217) (lf 22542605918217)) (node (lf 1794259) (lf 7969687071156861091852) (lf 1794259) (lf 1794259)) (lf 3326217)) (node (node (lf 1187979) (lf 8043735262827291246616) (lf 1187979) (lf 1187979)) (node (lf 132503030849705) (lf 954863182198407222) (lf 132503030849705) (lf 132503030849705)) (node (lf 745501) (lf 7969759141945038684196) (lf 745501) (lf 745501)) (lf 3244363)) (node (node (lf 10256632912558071889926) (lf 1116992771199516700) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1597507) (lf 1080987063388209224) (lf 1597507) (lf 1597507)) (lf 16040911047) (lf 954846693215076376)) (node (node (lf 1302683) (lf 1035920280117477416) (lf 1302683) (lf 1302683)) (node (lf 129206509461699) (lf 9371999954911015813216) (lf 129206509461699) (lf 129206509461699)) (lf 9372026984762366017710) (lf 139647305891892))) (node (node (node (lf 11074183301) (lf 8412471985918548705304) (lf 11074183301) (lf 11074183301)) (node (lf 11342749833) (lf 123151745351732) (lf 11342749833) (lf 11342749833)) (node (lf 14564352199) (lf 5903633724897170210836) (lf 14564352199) (lf 14564352199)) (lf 3293467)) (node (node (lf 5435957261) (lf 8486529178191163850776) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 8412670160794827784246) (lf 1499191) (lf 1499191)) (lf 1794255) (lf 3424615)) (node (node (lf 1677910025) (lf 1008918473160097820) (lf 1677910025) (lf 1677910025)) (node (lf 55531042054213) (lf 9371900864724097204300) (lf 55531042054213) (lf 55531042054213)) (lf 16175128745) (lf 9328721948)) (node (node (lf 2617548835) (lf 954855485617012776) (lf 2617548835) (lf 2617548835)) (node (lf 114362968260748) (lf 6272559592575707807752) (lf 114362968260748) (lf 114362968260748)) (lf 974899) (lf 136348770959418))) (node (node (node (lf 79791760605864921497911300) (lf 1035911484024455192) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1351106279510458404) (lf 1035944469373550644) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1777753) (lf 7969714097152671875092) (lf 1777753) (lf 1777753)) (lf 3391789)) (node (node (lf 14027202705) (lf 1116985074618007580) (lf 14027202705) (lf 14027202705)) (node (lf 1107989974220062870) (lf 8855446061760190873654) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 123709555343520) (lf 3359091)) (node (node (lf 119307817394313) (lf 1026940568519524380) (lf 119307817394313) (lf 119307817394313)) (node (lf 1630279) (lf 8855419056655101018196) (lf 1630279) (lf 1630279)) (lf 131407411962059) (lf 92368305340456)) (node (node (lf 55528894308389) (lf 8412724196293774934056) (lf 55528894308389) (lf 55528894308389)) (node (lf 16040714443) (lf 6494001586253917896712) (lf 16040714443) (lf 16040714443)) (lf 7986798647) (lf 1053958870366240852)))) (node (node (node (node (lf 548899) (lf 1117024658312331376) (lf 548899) (lf 548899)) (node (lf 127005338443943) (lf 981901273039798316) (lf 127005338443943) (lf 127005338443943)) (node (lf 132506252353681) (lf 7674512144379207122956) (lf 132506252353681) (lf 132506252353681)) (lf 17114783983)) (node (node (lf 81000834017446539126980612) (lf 918817891968155672) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 1144039658134208564) (lf 12819226795) (lf 12819226795)) (node (lf 136904298930329) (lf 6494019608349008805910) (lf 136904298930329) (lf 136904298930329)) (lf 3309887)) (node (node (lf 117108257235091) (lf 131948911951900) (lf 117108257235091) (lf 117108257235091)) (node (lf 11732696719070564040734) (lf 1117004865827602504) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 15369789637) (lf 9060286475)) (node (node (lf 2214846491) (lf 92363808931880) (lf 2214846491) (lf 2214846491)) (node (lf 1663051) (lf 9150612001129799385178) (lf 1663051) (lf 1663051)) (lf 132507192090831) (lf 100064886702132))) (node (node (node (lf 7158066364012550996100) (lf 1080947480969052184) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 1035927976698888244) (lf 3288670245) (lf 3288670245)) (node (lf 14698569875) (lf 6272613637970259607564) (lf 14698569875) (lf 14698569875)) (lf 3244303)) (node (node (lf 1695889) (lf 8855392002071987912728) (lf 1695889) (lf 1695889)) (node (lf 132503030800529) (lf 1080963973643829302) (lf 132503030800529) (lf 132503030800529)) (node (lf 696397) (lf 7305793448880598712356) (lf 696397) (lf 696397)) (lf 3244369)) (node (node (lf 10268893331) (lf 123151745237020) (lf 10268893331) (lf 10268893331)) (node (lf 13356277955) (lf 1053968763756265544) (lf 13356277955) (lf 13356277955)) (lf 131407143526599) (lf 1026904287253135384)) (node (node (lf 1318945) (lf 819747495990444072) (lf 1318945) (lf 1318945)) (node (lf 8634058124478226456714) (lf 9372063007504822370404) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 9372022478413690945710) (lf 954863185889493046))) (node (node (node (lf 73735) (lf 9150341748868272947224) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 136347495497780) (lf 58827831877675) (lf 58827831877675)) (node (lf 1777815) (lf 6051225691885624573972) (lf 1777815) (lf 1777815)) (lf 3293473)) (node (node (lf 3288604689) (lf 9371981900930087698456) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 9150539923744552026166) (lf 34638307581975) (lf 34638307581975)) (lf 17114554527) (lf 3441003)) (node (node (lf 1677893641) (lf 1080976068271767580) (lf 1677893641) (lf 1677893641)) (node (lf 125907840311491) (lf 8412724216084984234060) (lf 125907840311491) (lf 125907840311491)) (lf 16711983273) (lf 119856096296988)) (node (node (lf 11476967587) (lf 1116985074618269736) (lf 11476967587) (lf 11476967587)) (node (lf 5436465227) (lf 7674512142180183867400) (lf 5436465227) (lf 5436465227)) (lf 2023635) (lf 123154631229512))) (node (node (node (lf 92919001391241) (lf 819738698957897752) (lf 92919001391241) (lf 92919001391241)) (node (lf 1433647) (lf 1008926169741606964) (lf 1433647) (lf 1433647)) (node (lf 66526426865737) (lf 7231862348601457147924) (lf 66526426865737) (lf 66526426865737)) (lf 3211569)) (node (node (lf 1812127763) (lf 112155286667292) (lf 1812127763) (lf 1812127763)) (node (lf 8120623157) (lf 9150620988537844842550) (lf 8120623157) (lf 8120623157)) (lf 7181492323) (lf 3252619)) (node (node (lf 972861642219094152) (lf 1144034160575987740) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12027736542807803314182) (lf 8486511196778003169364) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 130857656139978) (lf 1026913083346157608)) (node (node (lf 125905424130181) (lf 9150638995239772962856) (lf 125905424130181) (lf 125905424130181)) (node (lf 1712209) (lf 7674728314962298044424) (lf 1712209) (lf 1712209)) (lf 17114783975) (lf 1144030862645379156)))) (node (node (node (node (lf 1335429) (lf 83565836730392) (lf 1335429) (lf 1335429)) (node (lf 6715398561535624495238) (lf 1026943867054456876) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1080987069898670224) (lf 6051207673089068548108) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3252619)) (node (node (lf 112159649513604) (lf 1026904284635660312) (lf 112159649513604) (lf 112159649513604)) (node (lf 16040583343) (lf 1117021358502264884) (lf 16040583343) (lf 16040583343)) (node (lf 14698569931) (lf 6272613645666841002010) (lf 14698569931) (lf 14698569931)) (lf 3162439)) (node (node (lf 116558434312338) (lf 918834384642424860) (lf 116558434312338) (lf 116558434312338)) (node (lf 17114325167) (lf 1080980466318344264) (lf 17114325167) (lf 17114325167)) (lf 1892455) (lf 756688309610414104)) (node (node (lf 4228112411) (lf 1116985074618040360) (lf 4228112411) (lf 4228112411)) (node (lf 99740291233317385855918090) (lf 9372063002007264231514) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 140203907735727) (lf 116557292929076))) (node (node (node (lf 4630618117) (lf 756688303771942936) (lf 4630618117) (lf 4630618117)) (node (lf 97318121824421) (lf 116553870164020) (lf 97318121824421) (lf 97318121824421)) (node (lf 119311307530389) (lf 7231862344203410636812) (lf 119311307530389) (lf 119311307530389)) (lf 3162391)) (node (node (lf 1302663) (lf 9150566928849641881624) (lf 1302663) (lf 1302663)) (node (lf 3691421747) (lf 8265060179407863906358) (lf 3691421747) (lf 3691421747)) (node (lf 15101288655) (lf 8781505956480817807402) (lf 15101288655) (lf 15101288655)) (lf 3514795)) (node (node (lf 12282224791) (lf 119852807815196) (lf 12282224791) (lf 12282224791)) (node (lf 13624729795) (lf 1117024657037197384) (lf 13624729795) (lf 13624729795)) (lf 135805726941351) (lf 1080947482513244184)) (node (node (lf 10805829785) (lf 8264961092519480180776) (lf 10805829785) (lf 10805829785)) (node (lf 44535388921869) (lf 6051162634893771505672) (lf 44535388921869) (lf 44535388921869)) (lf 202317723713584) (lf 1116992772206690358))) (node (node (node (lf 1122439) (lf 1008889885857513496) (lf 1122439) (lf 1122439)) (node (lf 95668988559498) (lf 1008918473160097844) (lf 95668988559498) (lf 95668988559498)) (node (lf 1728711) (lf 7231817312605183361044) (lf 1728711) (lf 1728711)) (lf 3227943)) (node (node (lf 10805715085) (lf 92361929850908) (lf 10805715085) (lf 10805715085)) (node (lf 105015642742935) (lf 8486484158687564480566) (lf 105015642742935) (lf 105015642742935)) (lf 1843297) (lf 3285391)) (node (node (lf 5972959257) (lf 1008922871206674460) (lf 5972959257) (lf 5972959257)) (node (lf 125907840311429) (lf 9150593979034708475980) (lf 125907840311429) (lf 125907840311429)) (lf 136354878750888) (lf 131950724382748)) (node (node (lf 12013854883) (lf 9150503887250951602216) (lf 12013854883) (lf 12013854883)) (node (lf 7449731147) (lf 7969669054559328321544) (lf 7449731147) (lf 7449731147)) (lf 1728691) (lf 954875280517398604))) (node (node (node (lf 756688309476966532) (lf 8043600154838469885976) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7449485359) (lf 1080983764853276724) (lf 7449485359) (lf 7449485359)) (node (lf 53332287234073) (lf 6494019607249497178132) (lf 53332287234073) (lf 53332287234073)) (lf 3375413)) (node (node (lf 14161191059) (lf 125351036813340) (lf 14161191059) (lf 14161191059)) (node (lf 3557105689) (lf 123151745351738) (lf 3557105689) (lf 3557105689)) (lf 15369789603) (lf 3449251)) (node (node (lf 50031738724379) (lf 1080987063388209180) (lf 50031738724379) (lf 50031738724379)) (node (lf 15503843527) (lf 9371954912317672259668) (lf 15503843527) (lf 15503843527)) (lf 1071985919098699946) (lf 1080956278874701864)) (node (node (lf 1026913085091496068) (lf 116553870114860) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 62128917192781) (lf 7969930263337716285448) (lf 62128917192781) (lf 62128917192781)) (lf 16577781943) (lf 1053962168901124186))))) (node (node (node (node (node (lf 286725) (lf 1117015862219309152) (lf 286725) (lf 286725)) (node (lf 88858040197222780681601030) (lf 981884780365135916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 101553901350691461298454544) (lf 6124985642184786214924) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16712122584)) (node (node (lf 614411) (lf 8855256894083166552088) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 1053965465221333044) (lf 7449468967) (lf 7449468967)) (node (lf 14564368537) (lf 7674728321559367811092) (lf 14564368537) (lf 14564368537)) (lf 3359035)) (node (node (lf 14161240211) (lf 112155286732828) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629418) (lf 1117012562409111610) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 8634112179769926238370) (lf 3416479)) (node (node (lf 119857371897994) (lf 1117019159478976540) (lf 119857371897994) (lf 119857371897994)) (node (lf 48933703852103) (lf 9371999948313946046548) (lf 48933703852103) (lf 48933703852103)) (lf 69826572574799) (lf 100064886702124))) (node (node (node (lf 1597575) (lf 918817891967795224) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 100059450884148) (lf 1384489) (lf 1384489)) (node (lf 14698586323) (lf 6272586616372495335436) (lf 14698586323) (lf 14698586323)) (lf 3227913)) (node (node (lf 647199) (lf 8265060162915189489688) (lf 647199) (lf 647199)) (node (lf 91882494582086001678942224) (lf 1008906378532044854) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 794715) (lf 7674593222366639472676) (lf 794715) (lf 794715)) (lf 3342663)) (node (node (lf 30238650343447) (lf 1035927976698888220) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819243169) (lf 1026943867054456904) (lf 12819243169) (lf 12819243169)) (lf 15504007367) (lf 83571943997464)) (node (node (lf 1319071) (lf 981877083783725096) (lf 1319071) (lf 1319071)) (node (lf 120410282221763) (lf 9371981940512506298464) (lf 120410282221763) (lf 120410282221763)) (lf 140203773485231) (lf 136348502523956))) (node (node (node (lf 10000375941) (lf 7822176175558769311768) (lf 10000375941) (lf 10000375941)) (node (lf 11342766217) (lf 112155286896692) (lf 11342766217) (lf 11342766217)) (node (lf 117112082825364) (lf 7969786150348663422988) (lf 117112082825364) (lf 117112082825364)) (lf 3326231)) (node (node (lf 1695919) (lf 8855446045267516456984) (lf 1695919) (lf 1695919)) (node (lf 100067571941522) (lf 9371864823832450269238) (lf 100067571941522) (lf 100067571941522)) (node (lf 1843359) (lf 8781587035567761784900) (lf 1843359) (lf 1843359)) (lf 3539301)) (node (node (lf 18143619768329) (lf 136347495497756) (lf 18143619768329) (lf 18143619768329)) (node (lf 1613893) (lf 8634031101774372962380) (lf 1613893) (lf 1613893)) (lf 16711999717) (lf 9328558108)) (node (node (lf 15100813457) (lf 9371765736944066543656) (lf 15100813457) (lf 15100813457)) (node (lf 112713566560397) (lf 5903624711100845686792) (lf 112713566560397) (lf 112713566560397)) (lf 16174948529) (lf 123154631229498))) (node (node (node (lf 40134926082057) (lf 981868287690702872) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055131661) (lf 981901273039798324) (lf 26941055131661) (lf 26941055131661)) (node (lf 2023575) (lf 7010483405318030360596) (lf 2023575) (lf 2023575)) (lf 3195179)) (node (node (lf 14026940553) (lf 981877083783626780) (lf 14026940553) (lf 14026940553)) (node (lf 1107989974220161190) (lf 8412724203990356328502) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15101272225) (lf 3441009)) (node (node (lf 119307817394327) (lf 1117009263874179100) (lf 119307817394327) (lf 119307817394327)) (node (lf 1026937276495052932) (lf 9150639015030982262860) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1630363545429098570) (lf 92368305225768)) (node (node (lf 1351717) (lf 9150539916047970631720) (lf 1351717) (lf 1351717)) (node (lf 16040730831) (lf 7231862342004387381256) (lf 16040730831) (lf 16040730831)) (lf 8121147447) (lf 981901276328181844)))) (node (node (node (node (lf 548875) (lf 1117019160754192486) (lf 548875) (lf 548875)) (node (lf 88859811120685952352403462) (lf 123151745351724) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 132506252353741) (lf 7231790286609372577804) (lf 132506252353741) (lf 132506252353741)) (lf 210015244697662)) (node (node (lf 1663115) (lf 981868287690752024) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 1035953265466703924) (lf 12819243183) (lf 12819243183)) (node (lf 136904298930389) (lf 5903651740395191353366) (lf 136904298930389) (lf 136904298930389)) (lf 3522875)) (node (node (lf 46731190542357) (lf 125351036878876) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823216705591) (lf 1117021358502264890) (lf 69823216705591) (lf 69823216705591)) (lf 1603336999258325028) (lf 3441023)) (node (node (lf 15944730714125) (lf 1144046255204073500) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120437257) (lf 9150593986731289870426) (lf 44535120437257) (lf 44535120437257)) (lf 110621361578709332299202606) (lf 136348770959404))) (node (node (node (lf 1335443) (lf 1026904284635299864) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 981884780365135924) (lf 3288670247) (lf 3288670247)) (node (lf 1728707) (lf 8781343810401557757964) (lf 1728707) (lf 1728707)) (lf 3195149)) (node (node (lf 1187975) (lf 8265096191712208519192) (lf 1187975) (lf 1187975)) (node (lf 16174686383) (lf 981884780365283382) (lf 16174686383) (lf 16174686383)) (node (lf 794709) (lf 7231916400593078714404) (lf 794709) (lf 794709)) (lf 3342667)) (node (node (lf 10256632915856673923078) (lf 1144014369366392860) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4765294659) (lf 1117015860944044104) (lf 4765294659) (lf 4765294659)) (lf 16040911015) (lf 981868290979348504)) (node (node (lf 12819095703) (lf 1080956277062271016) (lf 12819095703) (lf 12819095703)) (node (lf 129207314768067) (lf 9150666047623862812768) (lf 129207314768067) (lf 129207314768067)) (lf 8855513644349823500462) (lf 100064886734902))) (node (node (node (lf 13221666949) (lf 8486258962213521129496) (lf 13221666949) (lf 13221666949)) (node (lf 11879653513) (lf 125351037042740) (lf 11879653513) (lf 11879653513)) (node (lf 14564352151) (lf 6272568606372032331796) (lf 14564352151) (lf 14564352151)) (lf 3178785)) (node (node (lf 2214731785) (lf 9150611964845915668504) (lf 2214731785) (lf 2214731785)) (node (lf 4228309031) (lf 8486457137089800208438) (lf 4228309031) (lf 4228309031)) (lf 2089179) (lf 3457383)) (node (node (lf 48929945346057) (lf 1026932871938015260) (lf 48929945346057) (lf 48929945346057)) (node (lf 55531042086981) (lf 8265123241897275113548) (lf 55531042086981) (lf 55531042086981)) (lf 16711999657) (lf 112159514787868)) (node (node (lf 2885984291) (lf 1008898681950765096) (lf 2885984291) (lf 2885984291)) (node (lf 112713499443340) (lf 6493920521460625080328) (lf 112713499443340) (lf 112713499443340)) (lf 811059) (lf 112155286896647))) (node (node (node (lf 79791760605869319544422404) (lf 1080947480969248792) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1351106279510458380) (lf 1080980466318344244) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 53332287332425) (lf 6272631656766815633428) (lf 53332287332425) (lf 53332287332425)) (lf 3440941)) (node (node (lf 7674638256168252833928) (lf 3490021404) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9076653868811560468630) (lf 9150593966940080570422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1859683) (lf 3391859)) (node (node (lf 720660063086346376) (lf 1035947767908483100) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 56630151028807) (lf 9150566961834990714964) (lf 56630151028807) (lf 56630151028807)) (lf 131407411962027) (lf 92363808899083)) (node (node (lf 55528894341157) (lf 8855446054063609479208) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695943) (lf 7674593206973476683784) (lf 1695943) (lf 1695943)) (lf 17114800375) (lf 1080980468130512980)))) (node (node (node (node (lf 1106053) (lf 1144050653854679160) (lf 1106053) (lf 1106053)) (node (lf 127005875314855) (lf 1008922871206674476) (lf 127005875314855) (lf 127005875314855)) (node (lf 1080987069898670284) (lf 7969660049559096819724) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 17114718399)) (node (node (lf 112709673787525) (lf 954846689523990552) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040452267) (lf 1080990361923141684) (lf 16040452267) (lf 16040452267)) (node (lf 1117015867454554264) (lf 7674728322658879438870) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3350935)) (node (node (lf 117108257235077) (lf 136347495333916) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819292335) (lf 981901273039798344) (lf 12819292335) (lf 12819292335)) (lf 15369789605) (lf 83571943637016)) (node (node (lf 2214846487) (lf 954855485616783400) (lf 2214846487) (lf 2214846487)) (node (lf 58829979623499) (lf 9150621008329054142554) (lf 58829979623499) (lf 58829979623499)) (lf 132507192090799) (lf 9328607284))) (node (node (node (lf 1089541) (lf 1116976278524887064) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 1080963973643681844) (lf 26940786647049) (lf 26940786647049)) (node (lf 1744981) (lf 7010483400919983849484) (lf 1744981) (lf 1744981)) (lf 3260687)) (node (node (lf 1302667) (lf 9150539907251877609496) (lf 1302667) (lf 1302667)) (node (lf 16174686353) (lf 1116992771199664182) (lf 16174686353) (lf 16174686353)) (node (lf 696349) (lf 7674728330355460833316) (lf 696349) (lf 696349)) (lf 3342673)) (node (node (lf 100615985504407) (lf 136347495383068) (lf 100615985504407) (lf 100615985504407)) (node (lf 13624713411) (lf 1144040757645852744) (lf 13624713411) (lf 13624713411)) (lf 131407143526567) (lf 1035911486239457304)) (node (node (lf 53328528777241) (lf 7527091329569755938856) (lf 53328528777241) (lf 53328528777241)) (node (lf 8634058124478159274122) (lf 5460866824533992112136) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1974385) (lf 981884783653765174))) (node (node (node (lf 188423) (lf 9371702677753190219800) (lf 188423) (lf 188423)) (node (lf 90068884478223274941366282) (lf 139646433034292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16577667271) (lf 6125012668180596998164) (lf 16577667271) (lf 16577667271)) (lf 3195173)) (node (node (lf 5436088337) (lf 9150638986443679940632) (lf 5436088337) (lf 5436088337)) (node (lf 105015642841255) (lf 9371900852629469298742) (lf 105015642841255) (lf 105015642841255)) (lf 2089167) (lf 3457387)) (node (node (lf 5972893717) (lf 1117004865827602460) (lf 5972893717) (lf 5972893717)) (node (lf 125908377182403) (lf 8486511192379956658252) (lf 125908377182403) (lf 125908377182403)) (lf 16712081577) (lf 123154631229468)) (node (node (lf 12013838499) (lf 7822338313941447966760) (lf 12013838499) (lf 12013838499)) (node (lf 5436465223) (lf 7969660047360073564168) (lf 5436465223) (lf 5436465223)) (lf 2023603) (lf 125353654517832))) (node (node (node (lf 6198790635083801870468) (lf 819738699897421848) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288719403) (lf 1026940568519524404) (lf 3288719403) (lf 3288719403)) (node (lf 48933972287513) (lf 7305649324896429572116) (lf 48933972287513) (lf 48933972287513)) (lf 3244337)) (node (node (lf 10134659219) (lf 116553870049308) (lf 10134659219) (lf 10134659219)) (node (lf 3691323417) (lf 9371981917422762115126) (lf 3691323417) (lf 3691323417)) (lf 15504023779) (lf 3375481)) (node (node (lf 972865490711134344) (lf 1026943867054456860) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12027736546106405347334) (lf 8634085149367948017748) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 130857656139946) (lf 1035920282600914984)) (node (node (lf 92370051022980) (lf 9150666016837537234984) (lf 92370051022980) (lf 92370051022980)) (node (lf 62128917192783) (lf 7969876220142187741192) (lf 62128917192783) (lf 62128917192783)) (lf 2089207) (lf 1144030862913814612)))) (node (node (node (node (lf 1597573) (lf 83566373601304) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 1080987063388209196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1080987069898653840) (lf 6272568601973985820684) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3318163)) (node (node (lf 253969) (lf 1080947480969412632) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 1117024657037197364) (lf 1450033) (lf 1450033)) (node (lf 14698569883) (lf 7010483408616565243930) (lf 14698569883) (lf 14698569883)) (lf 3211591)) (node (node (lf 954846693886673028) (lf 954863182198259740) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17114325151) (lf 1117009263874179144) (lf 17114325151) (lf 17114325151)) (lf 61029808136231) (lf 83571943768088)) (node (node (lf 4228112407) (lf 819747494782468136) (lf 4228112407) (lf 4228112407)) (node (lf 99740291233317385788735498) (lf 8855464099248444571744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 140203773485287) (lf 116557561364532))) (node (node (node (lf 9463472261) (lf 6715371531134182948888) (lf 9463472261) (lf 9463472261)) (node (lf 92919941079177) (lf 123151745237044) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311307415701) (lf 7674584201973245181964) (lf 119311307415701) (lf 119311307415701)) (lf 3211543)) (node (node (lf 1433735) (lf 9371927857734559154200) (lf 1433735) (lf 1433735)) (node (lf 3959857203) (lf 8486421108292781178934) (lf 3959857203) (lf 3959857203)) (node (lf 17114603739) (lf 8781587021274110623786) (lf 17114603739) (lf 17114603739)) (lf 3375461)) (node (node (lf 6715326495144419672198) (lf 123151745351708) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 15235342531) (lf 1144050653250650184) (lf 15235342531) (lf 15235342531)) (lf 131407143297191) (lf 1116976279532273688)) (node (node (lf 15100813471) (lf 8486322021404397453352) (lf 15100813471) (lf 15100813471)) (node (lf 42336231399437) (lf 6272523563778688778248) (lf 42336231399437) (lf 42336231399437)) (lf 202317723467824) (lf 1116992772475125814))) (node (node (node (lf 1237127) (lf 1116976278525018136) (lf 1237127) (lf 1237127)) (node (lf 1053937981793255562) (lf 1026932871938015284) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728663) (lf 7969687075554907602964) (lf 1728663) (lf 1728663)) (lf 3260711)) (node (node (lf 11879456909) (lf 92362466721820) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322663) (lf 8634058111277509328950) (lf 135802505322663) (lf 135802505322663)) (lf 6510223393) (lf 3309935)) (node (node (lf 5972893705) (lf 1026937269984591900) (lf 5972893705) (lf 5972893705)) (node (lf 125908377182341) (lf 9371954907919625748556) (lf 125908377182341) (lf 125908377182341)) (lf 136355549855912) (lf 136348502523932)) (node (node (lf 15235080355) (lf 8043735271623384268840) (lf 15235080355) (lf 15235080355)) (node (lf 7449731143) (lf 5903651732698609958920) (lf 7449731143) (lf 7449731143)) (lf 135255098540210) (lf 981896878281670732))) (node (node (node (lf 756688309946753158) (lf 8264961083723387158552) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 3154468903) (lf 1117012562409111604) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769369) (lf 7969759133148945661972) (lf 66526963769369) (lf 66526963769369)) (lf 3391797)) (node (node (lf 10403111059) (lf 136347495268380) (lf 10403111059) (lf 10403111059)) (node (lf 8120606761) (lf 1008918473160097850) (lf 8120606761) (lf 8120606761)) (lf 15772475619) (lf 3473785)) (node (node (lf 50031738740763) (lf 1117015860944044060) (lf 50031738740763) (lf 50031738740763)) (node (lf 1035941177349128326) (lf 9150611997831264501844) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1957999) (lf 1116985075625295912)) (node (node (lf 125355399856260) (lf 123151745187884) (lf 125355399856260) (lf 125355399856260)) (node (lf 62128917192777) (lf 5534689831825006821388) (lf 62128917192777) (lf 62128917192777)) (lf 2023607) (lf 1080983766665396314))))) (node (node (node (node (node (lf 548869) (lf 1144037459715145824) (lf 548869) (lf 548869)) (node (lf 88859811084653856798556166) (lf 1008906378532012076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 123709085573325) (lf 6272559594774731063308) (lf 123709085573325) (lf 123709085573325)) (lf 2089087)) (node (node (lf 1155211) (lf 9150404799263056248856) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 1080987063388209204) (lf 7449600047) (lf 7449600047)) (node (lf 16711950553) (lf 7674737328758622568468) (lf 16711950553) (lf 16711950553)) (lf 3391803)) (node (node (lf 7748434236364146507923) (lf 116553870114844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814629402) (lf 1080987063388209210) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1876069) (lf 3359103)) (node (node (lf 981871590588432522) (lf 1117021358502264860) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 44535120453641) (lf 9372062998708729348180) (lf 44535120453641) (lf 44535120453641)) (lf 69826438324327) (lf 119856096297004))) (node (node (node (lf 1204363) (lf 954846689523630104) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 100060390408244) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916739) (lf 7010456379322219577356) (lf 14295916739) (lf 14295916739)) (lf 3260681)) (node (node (lf 647215) (lf 8855355973274968883224) (lf 647215) (lf 647215)) (node (lf 11216124826914795094032) (lf 1116992771199549494) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 745557) (lf 7231889378995314442276) (lf 745557) (lf 745557)) (lf 3162443)) (node (node (lf 84022336846697872777953286) (lf 1053942375476805660) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450145) (lf 1035951066443415624) (lf 1450145) (lf 1450145)) (lf 15504007335) (lf 83572212432920)) (node (node (lf 10671579287) (lf 1008898681950601256) (lf 10671579287) (lf 10671579287)) (node (lf 129206375243971) (lf 8855491120846208843872) (lf 129206375243971) (lf 129206375243971)) (lf 140203773452463) (lf 136348770959412))) (node (node (node (lf 11074117765) (lf 8043537104443686584344) (lf 11074117765) (lf 11074117765)) (node (lf 97318121808009) (lf 116553870278708) (lf 97318121808009) (lf 97318121808009)) (node (lf 118761551593620) (lf 7231979437793722482700) (lf 118761551593620) (lf 118761551593620)) (lf 3195163)) (node (node (lf 7600842271574581133446) (lf 9150593950447406153752) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3557072917) (lf 8043735279319965663286) (lf 3557072917) (lf 3557072917)) (node (lf 17114603727) (lf 7969930297422576746566) (lf 17114603727) (lf 17114603727)) (lf 3359079)) (node (node (lf 2214797335) (lf 954875276826345500) (lf 2214797335) (lf 2214797335)) (node (lf 46734412161093) (lf 8855392030659290234956) (lf 46734412161093) (lf 46734412161093)) (lf 15504023721) (lf 100064618266652)) (node (node (lf 1008894837821472912) (lf 1116985074618155048) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114362968260804) (lf 6051198663690790535176) (lf 114362968260804) (lf 114362968260804)) (lf 132507124760752) (lf 128652189450298))) (node (node (node (lf 79790579942186610048679940) (lf 1008889885857579032) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 24741897609229) (lf 1008922871206674484) (lf 24741897609229) (lf 24741897609229)) (node (lf 16577519767) (lf 7231844334202947633172) (lf 16577519767) (lf 16577519767)) (lf 3244331)) (node (node (lf 11879587985) (lf 1008898681950502940) (lf 11879587985) (lf 11879587985)) (node (lf 1107989974220161174) (lf 8486511180285328752694) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15101206689) (lf 3457393)) (node (node (lf 119307280507017) (lf 1144030862041055260) (lf 119307280507017) (lf 119307280507017)) (node (lf 8412670172895966150788) (lf 9371999943915899535436) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1630363545429098538) (lf 92368036855848)) (node (node (lf 29140078370853) (lf 8265123222106065813544) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893198023) (lf 7305649318299359805448) (lf 13893198023) (lf 13893198023)) (lf 8523800679) (lf 1008922874092453972)))) (node (node (node (node (lf 286739) (lf 1117021359777448042) (lf 286739) (lf 286739)) (node (lf 100616656707747) (lf 1008918473160097836) (lf 100616656707747) (lf 100616656707747)) (node (lf 123709085556881) (lf 7305577262904345001996) (lf 123709085556881) (lf 123709085556881)) (lf 210015244632126)) (node (node (lf 1155085) (lf 1008889885857628184) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 1080989262411497524) (lf 16040468655) (lf 16040468655)) (node (lf 123709622493337) (lf 6272631657866327261206) (lf 123709622493337) (lf 123709622493337)) (lf 3244351)) (node (node (lf 46732801155093) (lf 126450682724380) (lf 46732801155093) (lf 46732801155093)) (node (lf 11732412989545260630046) (lf 981896874993221704) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1603336999258325028) (lf 3473791)) (node (node (lf 18143888187405) (lf 1144050653250650140) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166948361) (lf 9371954915616207143002) (lf 48933166948361) (lf 48933166948361)) (lf 132507192090855) (lf 139647305891884))) (node (node (node (lf 1597587) (lf 1035911484024258584) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 1008906378532012084) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728659) (lf 6051252709085342334988) (lf 1728659) (lf 1728659)) (lf 3162383)) (node (node (lf 1302673) (lf 8486457120597125791768) (lf 1302673) (lf 1302673)) (node (lf 11879653521) (lf 1008906378532159542) (lf 11879653521) (lf 11879653521)) (node (lf 794701) (lf 7674638258362913259556) (lf 794701) (lf 794701)) (lf 3178833)) (node (node (lf 10256632915856606773254) (lf 112155286781980) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5033730115) (lf 1144037459110920264) (lf 5033730115) (lf 5033730115)) (lf 16577781959) (lf 1008889888475185176)) (node (node (lf 1302679) (lf 1116985074618105896) (lf 1302679) (lf 1302679)) (node (lf 8043708269824413548682) (lf 9372026976508780085344) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 9372026984762365821102) (lf 100064618414134))) (node (node (node (lf 13221798021) (lf 8633832914803465977880) (lf 13221798021) (lf 13221798021)) (node (lf 792726454291169416) (lf 126450682888244) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1777863) (lf 7674521155976508391444) (lf 1777863) (lf 1777863)) (lf 3244321)) (node (node (lf 3288473609) (lf 9371972893730832941080) (lf 3288473609) (lf 3288473609)) (node (lf 4228309015) (lf 8634031089679745056822) (lf 4228309015) (lf 4228309015)) (lf 1794207) (lf 3359083)) (node (node (lf 5972893719) (lf 1035940071326973980) (lf 5972893719) (lf 5972893719)) (node (lf 97926681079912863791333380) (lf 8855419052257054507084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16712081637) (lf 116557292929052)) (node (node (lf 2886000675) (lf 1026913080728682536) (lf 2886000675) (lf 2886000675)) (node (lf 114362968211596) (lf 7231790284410349322248) (lf 114362968211596) (lf 114362968211596)) (lf 1666396739890462770) (lf 119856096297032))) (node (node (node (lf 79791760605869320014209030) (lf 1116976278525083672) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1351104630041640972) (lf 1117009263874179124) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 66526963769429) (lf 6493992585651732906004) (lf 66526963769429) (lf 66526963769429)) (lf 3522861)) (node (node (lf 1204243) (lf 100059182366748) (lf 1204243) (lf 1204243)) (node (lf 3691421737) (lf 9371954895824997842998) (lf 3691421737) (lf 3691421737)) (lf 6913040483) (lf 3424627)) (node (node (lf 7969714099905612644488) (lf 1080983764853276700) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12027628456416746422278) (lf 9371927890719907987540) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 131407411765419) (lf 92368305455144)) (node (node (lf 88255274378863047984037892) (lf 9150593959243499175976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040714439) (lf 6494019600652427411464) (lf 16040714439) (lf 16040714439)) (lf 2040055) (lf 1117009264881107028)))) (node (node (node (node (lf 1138821) (lf 1144050654123114616) (lf 1138821) (lf 1138821)) (node (lf 127005338427555) (lf 1117009263874179116) (lf 127005338427555) (lf 127005338427555)) (node (lf 1008921229322190992) (lf 8781316788803793485836) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 140204243271870)) (node (node (lf 79174300680324) (lf 981868287690866712) (lf 79174300680324) (lf 79174300680324)) (node (lf 12819226791) (lf 1117019159478976564) (lf 12819226791) (lf 12819226791)) (node (lf 1794139) (lf 6051252716781923729434) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 83572884127876) (lf 139646432870428) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819292319) (lf 1008922871206674504) (lf 12819292319) (lf 12819292319)) (lf 15369543845) (lf 83572212072472)) (node (node (lf 4228128799) (lf 1008898681950535720) (lf 4228128799) (lf 4228128799)) (node (lf 99739700883462732043010058) (lf 9150639022727563657306) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 140203907735783) (lf 9060286516))) (node (node (node (lf 2483101701) (lf 1143997876691763224) (lf 2483101701) (lf 2483101701)) (node (lf 2751766537) (lf 1116992771199516724) (lf 2751766537) (lf 2751766537)) (node (lf 46734814781461) (lf 7231844329804901122060) (lf 46734814781461) (lf 46734814781461)) (lf 3293455)) (node (node (lf 1433739) (lf 9371900836136794882072) (lf 1433739) (lf 1433739)) (node (lf 1080961229026295952) (lf 7822338321638029361206) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 630813) (lf 7674728331454972461094) (lf 630813) (lf 630813)) (lf 3318163)) (node (node (lf 12282175639) (lf 112155286896668) (lf 12282175639) (lf 12282175639)) (node (lf 14161584323) (lf 1117021358502264904) (lf 14161584323) (lf 14161584323)) (lf 127008828350631) (lf 1035911486507892760)) (node (node (lf 10625473221738958618640) (lf 7822239234749645635624) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1679437) (lf 5682227753418909384712) (lf 1679437) (lf 1679437)) (lf 62129856716849) (lf 1008906381149601846))) (node (node (node (lf 319495) (lf 83566373732376) (lf 319495) (lf 319495)) (node (lf 90068884532267569981440010) (lf 954875276826345524) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14564253847) (lf 6272586620770541846548) (lf 14564253847) (lf 14564253847)) (lf 3162407)) (node (node (lf 5436219409) (lf 9150666008041444212760) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841239) (lf 8265123229802647207990) (lf 105015642841239) (lf 105015642841239)) (lf 2089119) (lf 3162479)) (node (node (lf 2214797321) (lf 1144026463994478620) (lf 2214797321) (lf 2214797321)) (node (lf 125908377247941) (lf 8634085144969901506636) (lf 125908377247941) (lf 125908377247941)) (lf 136355549855972) (lf 125353654517788)) (node (node (lf 15235063971) (lf 8265060171711282511912) (lf 15235063971) (lf 15235063971)) (node (lf 7449747535) (lf 5903633718300100444168) (lf 7449747535) (lf 7449747535)) (lf 1859795) (lf 128652189450312))) (node (node (node (lf 684626317392527492) (lf 7527091320773662916632) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288719399) (lf 1035947767908483124) (lf 3288719399) (lf 3288719399)) (node (lf 66526426865689) (lf 7674584206371291693076) (lf 66526426865689) (lf 66526426865689)) (lf 3260721)) (node (node (lf 10403094675) (lf 119852807585820) (lf 10403094675) (lf 10403094675)) (node (lf 8120623145) (lf 9150639002936354357302) (lf 8120623145) (lf 8120623145)) (lf 15772459235) (lf 3408249)) (node (node (lf 972865490711117960) (lf 1035951066443415580) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12027736546106338197510) (lf 8855446078252865290324) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 130857655943338) (lf 1053934681110429736)) (node (node (lf 125355601207458) (lf 9372062974519473537064) (lf 125355601207458) (lf 125355601207458)) (node (lf 53331750395977) (lf 7674737322161552801800) (lf 53331750395977) (lf 53331750395977)) (lf 17114783927) (lf 1008926172627337306)))) (node (node (node (node (lf 1138823) (lf 819738698689249304) (lf 1138823) (lf 1138823)) (node (lf 8486322021408760414342) (lf 1117015860944044076) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728595) (lf 6493929530858903093260) (lf 1728595) (lf 1728595)) (lf 3350935)) (node (node (lf 385041) (lf 1116976278525247512) (lf 385041) (lf 385041)) (node (lf 62125695672361) (lf 1144050653250650164) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698504347) (lf 7231844337501482516506) (lf 14698504347) (lf 14698504347)) (lf 3227975)) (node (node (lf 116558232961156) (lf 981884780365135900) (lf 116558232961156) (lf 116558232961156)) (node (lf 1144019320927797406) (lf 1144030862041055304) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 13208400242012121219142) (lf 83571943833624)) (node (node (lf 10805829787) (lf 92363808997416) (lf 10805829787) (lf 10805829787)) (node (lf 113813212455107) (lf 9150612004428334268512) (lf 113813212455107) (lf 113813212455107)) (lf 131407411994831) (lf 119856096297012))) (node (node (node (lf 10000343173) (lf 756688304174596120) (lf 10000343173) (lf 10000343173)) (node (lf 11342766245) (lf 125351036928052) (lf 11342766245) (lf 11342766245)) (node (lf 118761551708356) (lf 7969732107153134878732) (lf 118761551708356) (lf 118761551708356)) (lf 3227927)) (node (node (lf 1695879) (lf 8412724187497681911832) (lf 1695879) (lf 1695879)) (node (lf 3959873587) (lf 8633995060882726027318) (lf 3959873587) (lf 3959873587)) (node (lf 15101288607) (lf 7674737355146901635140) (lf 15101288607) (lf 15101288607)) (lf 3391845)) (node (node (lf 1253401) (lf 125351037042716) (lf 1253401) (lf 1253401)) (node (lf 14161633475) (lf 8043735291414593568844) (lf 14161633475) (lf 14161633475)) (lf 135805189808295) (lf 1116976279800709144)) (node (node (lf 10805780625) (lf 8633895973994342301736) (lf 10805780625) (lf 10805780625)) (node (lf 44535388872717) (lf 6493884492663606050824) (lf 44535388872717) (lf 44535388872717)) (lf 16175194321) (lf 9328721978))) (node (node (node (lf 1368199) (lf 819738698689445912) (lf 1368199) (lf 1368199)) (node (lf 128654538793098) (lf 1035940071326974004) (lf 128654538793098) (lf 128654538793098)) (node (lf 14161600663) (lf 6051252713483388846100) (lf 14161600663) (lf 14161600663)) (lf 3309863)) (node (node (lf 14026940557) (lf 819747494782369820) (lf 14026940557) (lf 14026940557)) (node (lf 135802505322647) (lf 8855419040162426601526) (lf 135802505322647) (lf 135802505322647)) (lf 53332287299617) (lf 3342703)) (node (node (lf 88520954929301) (lf 1035944469373550620) (lf 88520954929301) (lf 88520954929301)) (node (lf 1026937276964839618) (lf 9150611993433217990732) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 136355549839528) (lf 136348770959388)) (node (node (lf 12013887651) (lf 8265096200508301541416) (lf 12013887651) (lf 12013887651)) (node (lf 14027448523) (lf 6125057697579801018376) (lf 14027448523) (lf 14027448523)) (lf 2023543) (lf 1008918476045942860))) (node (node (node (lf 106507) (lf 8412535036313332006936) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 1144034160575987764) (lf 4228243499) (lf 4228243499)) (node (lf 66526426767385) (lf 7969786154746709934100) (lf 66526426767385) (lf 66526426767385)) (lf 3424565)) (node (node (lf 12013723795) (lf 100059182432284) (lf 12013723795) (lf 12013723795)) (node (lf 8120606745) (lf 1117004865827602490) (lf 8120606745) (lf 8120606745)) (lf 15504007331) (lf 3506553)) (node (node (lf 85232590957989897410068490) (lf 1144037459110920220) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 44535120453701) (lf 9150621005030519259220) (lf 44535120453701) (lf 44535120453701)) (lf 62129856929895) (lf 1116985075893731368)) (node (node (lf 125355601207428) (lf 136347495333932) (lf 125355601207428) (lf 125355601207428)) (node (lf 101553310987325458780586000) (lf 5682263784414951669772) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2039929) (lf 1117012563684425818))))))
set_option maxRecDepth 524288 in
private def p26635 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15c6e840d981e601546b3403d81b200f403a4d4580be351269ac5ef1a6934660458d189a37022c68d4d1181163442679c0e919e50ebe04683ae8137021c04d4cd380be334a10dc05f04350ec604683b08447017c111421f80be087a10ec05f0439088602f822084b7022c12d425d8116097212fc08b04bd33660458cd884c3022c130437d80c20df209ec05d027901f602d807c8133021c04c41838112060a0c0c089030137e60728cee99ef010c67b4cc980be33226fbc03d01b201da6c6c4df072236326fac501006537ce06d8097810e025a6f8c05d0342058c09e4def84f237b606982a08cc7198c12a465b859a196a6d2c19b00ae0b4c6d24dab804200bc1be4d53834a13940e346f389b21a4e21584a28d1f1adc349465b8506015c0cd8dab0cb6354a32fc2d10cbd196e32d86f30d1d1ab634a86ac9bd70f941e54de9811206ac6ee407980b601e2123c041048d379e0d080c69bcb0fc46e24de38262041a6e5c1d103f118c6318825699b7022c66d463580ae372a054c635015137860758ddf87c2031a6eec0eb1bb70f8c0634dd9849a01e26ebc5b7080137560418d8a9ba71a6c311461f80a6021430f8dba9b4336840dc4db3866236ca6b5cd6b0151374613e8d529b9f1a74354c7030d5137360458289018d0ece04683b29b970b34106462f80a602a431787010c4601ac0028dae9ae3039c0e3469f815235c40944633815218bc31987010de6188c34f8069000e0dba6e4c48106c1371e06e8dc4876b02341da4dc580be0a2c0634d8d80de36340dc4dc1833602046e04dc385a6197a6e0c0f31b7f0b4c6c54b398afe2ce26ddc3d300a60cc46dd4dbd80a636ee1c383709b6f36dc0544db98d5e10026dbc6330c4a01aa31cc639015136d60298145025136ce2b1839c9b6318bc0544daf9aaa081a376c7050dda173a6d6c053045600dc0334dab86060c3a6d4c6250ce9358e0a280cd045e09dc32fc0531af21adc32f8205001e00146b14d7980a618a43218d789ad735ac10546918db61a426d3c5c5056d19a635b86688d331bcc34c46a58d2a1a926d2c0f3024d341e02f8d069b471c2c343c7050d0d36866b9864e9b07021c06e8d829b3f070c275461d8c3a1ad26a2c28b0435341e1458d448df31bec37c46378c6e02a2331c6631a0e0a82183c2bf061a0c1a6a5c0db1a951c1e38487071a5536760b1807a9b370f940634d9987e21362332c03f00f518c605486310cc9365e38086629a1b01046864d9589c611a26c9c1b1018d36460e7851d0419363e379865a9b1b193c312c6f30c49362e02a80a91ae204ba342c7090d0919ce3328673054918b6381862c9b13353c1524d87999e1af26c2c50b1abb173c6ae86bc9b07011c04b4d7b8106015c0e78d7b04aa19646b7c7030cc935ae6b7865a8caf015c6bd461f8d4a1876054861f0c71186632b865f0c32187431186a31ad5360631980a89ad735ac0354d7f8de61a7a6bec65f0d6e1a8a6bdc1cf040d18fe0a58d4c8c3701540678239029602a431786330c32186c311863f1af3019c001812699df010467746738e0619ca6bbc08d07be031a6bacd71015135b66b680a89ae71bcc31f4d718c7e35be37986329adb18d468181268cf3187433c4d6b800e0dc26a5c0871a9518ee380863a9ad3015401b80cd028a353603380a91a9a188a324c6db0c91357e6af86569acf0664093407780b601da6b2c7010cad01d602d80748c8f1c0c323469b8e021a6a318c7030c61061604481848c83190436d865c9ac7049c0338d618c76357e38086229abb1c2437541ff811607fa67ec08d19f9356e30e865e9ab30a5c1744d578e161b4638286d09aab197c054861d0c6d07fe149825e83ef07dc00d81fe830f02240c34d53839e08120c3c0fd030d35461508d4f815219c46a6c7010c5d352e02280969a9302bc058831e9a8f017c14b8d4583a2086a03dc05b00f51b9e02f829703a20872310c6210dcd350e2f0860b19a333443014d41803a00c40fa4d3f8086339269ec3f3078d34ee04481869a73165c30b4d378bfa04dc16082e69a6b120c3024d3383b607742ee4d3180e605d2697c13705d134b62f186029a571784306467d8e0a19f2694c5f10c09349e2f4860c8ddf1bbc2e74d258822171a691c5ed0c2d348608185dc8cff1bec33f4d1f856a0ab40634d1d805a00bc2824d1b8526096a68cc29104b9345e1ab83c69a2b0ea41e3441d8c1216e438387090dc1105620a80b30839344e00c802f06c134460e9825a9a1f118c22d81069a1b016c125807a99d70cec6754d0b811a0f9c19d83b482bf057c07a81169a13195c683c7010ce1341605980c3038d340668084689a071b6c320452f86fa149429785dc9a0306942fa84d899ff02e405f803283af07540eb85dc99fb0fa41da4cfb87e2031a67cc0e10342058c0e34cf781c2016c0b5807699eb17b43024cf389ce33c61f1841a848f016c071824700f133be02d824b00f133b614785b099d702341f383ae99bf023419a8cde99d30f84673c06106660df2672c05b01ca01e2671c1a509ce0f8c26c4ce180b6039403b4cdf87860f7c1d74cdd88ba11240b84cdb852a097a66cc1d904b5335e37b86bf8e0a1afa66ac5db0ba608541744cd38a7a3322668c6f5199f1c243834ccd892618120c1c1050305332e2138429006533260ec82910445) (q (ReplayFast.packedGroup 6 0x1fac77884b70fb53bd625a8ed09de7333c3054ef1811a022c70180870056005c7754eef861a32ea776cc1905a2308a76cc4b11db11e162be830b0c2d1e0e3c282f30f053bae1b283cc9db712dc25587dc986b30cc61a83031db53ba636186809dcf12047344ee58d6e18da771cc5f0316300a76dc08701123b6c61a4c8d831e3232770c08d010e3b7e20683ca98af13c428547fb8ea61fec1298c338116315c619818b031a318a619cc57010e022c603818918653b7612985668f3b02340448edc8e573b7c3ce872102221caa3cec10d02161e7276fc7170e8a043c3a84edd884a128a76dcc9b05a63124646818f18313b5625587fe9d97108c24284408a47148c2ee4c9b810e022464c8c55031e308a632c0b5004e04f476a8ecf18ca12ac64d4c9d84a60c242b3868b8daa1a2a64dcec90ebd319676487fe98af021c0458089184a326c0c78c5698b302340458e20986b021c0448c591d9631940c68c3498b3316464e4ed99da21d2276acecf1daa1ed476bc2f30f3d3b5676a84ab0e913b562558ed09da7106c1e54ed185e61d12767c08d01121a4a766c5910b8d1e56179879498b331640c78c269d9706240c58c0a9873063461c4ec98bde122c3024ec78522076410e4ec59ac2049a761c28b03a208ec10e4ec193c227541a489ca9d7f04dc211843f08d20fb46734ebd83be07842ee4ebb810609d431b4eb983a208fc10e4dcf87b20cc41bb8dcf07393ade1ed83310a3a0dda75ac0f30d3d05360a6812c9d67179c3054eb181ce068c0634eaf81ce3ab60d280c69d5717141f084189d530a246884ea781c2010403a47078e0e1bd2752c4f10a1d0eee1dd83b918193a8e2dd8ea18c421bf271fce3f06dd3a7e60a814d17f93a7607480db182531e613b827b18f13a6e29e82229d33022c14980c69d2f15d468540f181e203cc5ff469f80aa1a7a74ac04f00653a4e05980b10c2a16ba12ac275039a098c12a4e91818a02cc747c21d1d1b006c03c4e8b8b6e0a9a740c3e71d0135d60ca8d7502593a261458241056d32ee129858119753616277850a824313bc6c2411b8242006408d4e878b02182a742c425087d3a0e14a8d109d030cec1be4e7f887e174c3024e7d8a120da636086d286bf0d7c00e83689cf717bc3024e79884a110273bc5e10c0539d621284449cd7178427b83a91cd615ca739c4251ce30d5c2224e6f8bfa0b9a736c423088539ae2be86089cd3108c2204e678752128a732c3570a3103de07b81809cc710342754e618bfa397e09b82e69cbb13dc2b94e5b89f613e40194e598352060272bc59b018d39561a283c69ca71be43694e5187c6104c0634e4f89e215a2726c0570d4635fc6ad8d810016081a725c08507b61aea724c08701b6031a723c01903e91a7629086cd0b9d0ece1d983b5066a0f3a316c62d0d39374e1b88dd300d539160d280e91bb5390e27e85729c8300e41c183711c7f374c03445c3851e170c1f285ac893b069c07e8180830712740c14e3d8bea185a71dc2491b4d38e616781269c57038c0218e2a9c6f145c1b140cb827a114c0bb407f833e060201dc0cb00760efc03f467384c607343394df5856e031420c45398a0637d2299c5330a72177271ac2d3061d38ce352836e8c63020c13f83030c6138c61188d669c5f0f841be4e2d884610fa715c24d00f1357e0e58dad1abe024a714c3ef06f9389e02e81ad018d38962da858a9c47005c03c4e218b2215da70fc28f0b820ada70ec2cd1acd379e02e8de69c37171420c4e19851a06c46ee4e058362381270bc5b10b5e385627e85789c27137c1ff4e11865a0dba707c593018d383634a86609c17010403c443d887a382619b83649c0f006403b4dff8a2e07f216fc3f11bfd0b5e16f82d70bb9381614d8cfa9c0713dc2bc4e018c82082a6ffc6151b7937f616880d89bf70af41824de18b6a15626ecc3e1082d370635d86390c461a946e04dd1872201ba6e0c06b000e0dba6dcc6bb1b7136f614d85b09b6b075c0fe4db38c4a01aa6d8c32d06e119ce13a867304a936be28b83648cc7020c13181cd0cc50cde19c83370bb936460338d6101b1363607484169af7010403b4d6b828a0362175c0df012d0b8e17185d505d535a66be83709ac7014c6c6466384ea198a384c0571b5d1c1602b8d6a8a5f0184297461f87b2187a30cc0590c311c0e0ca8d688e0302146d946fb85063702378c0591b211bbe0308dd88dd701846f046e9832a36d236fc1951ac51b761ea8dbc840b09f46bd406b80a601aa033c05300cd01b6029806c80d3014c034406f80a601ba049c057040901fe03f809284ab020c12a417f810205fa1b9c05906e50dc602c8370873302141cc436f80b20dba1bbc05906ed0dd602c83748413015c104420d80ae0832103c057040d082e02b820a825f0154097412980aa04a2095c055025504b602a812c824f01540934397810a0e5a1cdc0850735095e0418256873b02141ce46d78df61bba365c6fb0d951b0637d86c08cd71c1433546bb8e0236c2353c7010dad1a5e38086a68d1b1a5c34646838d2e1a0a337c6970cdd1ae635d86b88dab1ba436a46cd8dd21b32361c6e90d851b6e38486ea8d9f1c2436746c78e121b1a34ac6950dbd1ad634a86b48d6f1adc36e46518db6194232ac7030ca9173e37885ce8dd71bac2e7430f8606066c13f830e9acf) (ReplayFast.packedGroup 6 0x180a3d8c7ef05e61ec27aec46d08de294a71bc04f1c6d032e0d780ca8c63066c3184d6381a2358a7a2c3831e893c662f38f189ddf0344777465f8462197a745c0d71d153afe2428ebe8c3f034430f4eab81d63aaa758c28d1d6138ee0758e3a9c73067471c470187b21c02378c2810de13cd60278f34872f0f4c1cb4f5b82d63cba47dc1ab11f53c8e0d58f2297733b9c5dc4e8981c63a2274dc2991d351bbe07186ee9e57149c7954f59852634420c1c1ab030533661488cd89eaf14747754f5583da09ba7a9c319196d3d4614582208c6718cc000800d1c7d3d3e0e8821e9e9b0b447a14f4b819e3baa7a2c32d007208c41688f450c461a6c6b28371014e082a7a4c5db05d1341e11d8d069bdf098c6f74f4787d60a542b785ac9dd72f447754f45829601b27a1c1cb0452024a650c3f10362185426c4c69839e31a261cc04b023d30ae25384b5096625225eacc2b187232825e0cc4b17b6050c5ea4b39915612ac4134b359896053c0aac15517812cce5998b3916692cce2c1858116653d061a6834b13913cfe3a08d430e793cf605380a51e77024c79cc64102593cde0e5828301253cd6124851703a607e207bc1ab01ed33462f08cd10c112226444887105e623621cbc32f07720e5a799c52b1c5134660ec8d189e630a0c1668704894304142508d3a9e5f038403e4f2d82ae033403348fb87d2127c26c48e98a020e9c2b945ab8b5623a447681eb11f523a60f381e9121916ae46d88e903da2372170c08d00ba0b8416c8d330bba0d0401945a98b5203142d54f2b8ba2175c1218d331e530a2c10e4f278092025a628cbd502963142792c04300ed3bd60718ef49daf147476b4eed83963bb2791c49f1a753c860ca80d30d3d30ae0c7818918552ee605f80bb1cf22ee426c4f1f817600840c04f1d8bae111278dc021002a047c24781168c3b0b4c36f44038c3a100a78cc5830a3d3c5e067822f04ee1aec34f86230006019a78ac1cf0e11195e13e86569abf08ac6af4ebf8bfa3afa789c01106ed3bb61138eec9e231a846bf8d031b0200240944f0f8bae17442344f0d8abe157427a85189e1713bc2844f098506370a783cc01032a2ff26d7c025002a36ba782c63b024d3ad62118e7097bb0ea42b94bc383323ad25dcc5f50e5d2ede5db8bc5176a062c5e14bb7976e2ee40c68bdc976f063c0c48bb6990307b42884bd1802600146e94bcf80c22f3c1c3838d19012f3e030805b17a20dfc5e74f0180ba016c7804e41865a3902397c06100ba108c23441199cf6017402d872f027e120c77e81191e03312c78081511e07051c5e04f0180ba312c02d8bd797ae050c5e241198042005408c4c4b82ae054c0a58c4a9dff0834320812e9dfb02ec05681c6984b0c7c194472f891634d43974715984a1c52397c72f095a1ca277dc4ad0f613be602f8ef9047208dc6514ef980be016c5f5823317bd3bde02f805d06320b8a77ac24d00f93bc600d821a9ddf189c350838706de001c0344eed84ee1c2232fc14b0cbd3bae30c82069dcb0cb41c0836e9db3072c76bc285040d36ce6d986b29da7010c03d46998d321aaa67fccff06f93b4627e857a9d0714c475c4e15816602c430a85b29a730cd41d74cbb899a0c7a65bc5f70c2d326e699821a81e70664079812e992b0d042ee4c8d893e33aa634c27d041931960268362989306740974c479dca162a620c35d0096146261ac3eb0ad60d041d84b6b96d6129c255896296d72dac25a896e984f0ecc1e547158e2a1ca4088871e984b30943a1810f0e9d3096086810b0f35306602f821d0052031a409c4230ffb17f42ee47fb89e214223f8c3490a111fae0d18e988fc715946ab86088f8b13dc7018e830ae51f0e1d483cc8f8316042788e7d0ac91efe2bf84f30ac91ee62478e788f6b012404d47b3811a022c70a47ad8a0e15623cac6c10dc91d26248860486cf0d9c3a487cb0f2a1eb23c3c0b9016a3b3c26c474986ce1e0c3e287b90f5a319405c80ab0056005c69a87c30f7e1ed43e08361082e1faa1b3c7870f061e1c3d98749017202dc05a808b0f1a1d7c1b38ee110261f8c3ff879d097a3bc418f88170b5e3bbc40747e389561d7a1b3cc65016e02d40468087011600a404487e301221fec129880f1c060d9c3ff817b1dda306411182cf09fa309c2bd859d063d0d9e40487e3016e02d4043802b002e1e7425e87f106ce0c7c40b834d061a311a3fdcc65016e02d4043808b0112309460e817b059e1ffc62084bd063d1e1e3a48787100a1fec3ce84a50ffd1fee3a48787100a1fd625687f08fdb17cc69c47eb87ee0d1c65b82d119291ef60f485108f0f34d43c38755095a1d423c3c7b90f66319405c80b7016a02ac01380171d9e3b240e381190f7a30d40bd831f0fee1e1c3f2872d0f9e31640da810d0ffa106c1fe8c688f7b02240438eed19360b446468c488f0f02d40558027002e1e1c69a8ec9038e04643fd47b9816e00a410d854d04451ed604680870056005c77580b901560234043854f1da51ece3de87b90fd61ed43ce84ad0f651fae25287b88f7b1d243de8783890e39ea3a4c7830e921fac25a87b28fd71e7425587b48f071e0c3ce8ed109563b5a3c1c7831db23b4405b80b50fd612d43f384ab0fca12f418f87f5061a1fb425b8ee10fb51fb63fa8561017202dc04587ed0b5e32ea3f5ced11dea))) (q (q (ReplayFast.packedGroup 6 0x1c9e398847908fa1c9a398c73108fe1f4a846c5d90ba20b9a83ec53b0bb93e9600a802506c13b7627d8fa4885b17f42164cb989e63b72658c595210e171a135c25304d532ae4cf8479134d311602581f496f30d54213844496b7163c2ba4b4996b62de42578b4896b712b42598b5a9887023483e4c3f987e32e46228267196130fe61f826304d2310a61fcc3f04ca32aa845d0290ff94226144825e8ffb10ac3fe508785120a3c2ba50858512096a841c2530609314617a82fb146d2f6e628815302862f6a840c4170b8d41fe0d48d3a9c8f00b4723507d866a00ca83cc3351ee60eba7c7d0791f1d272e17e89ca9f4b006c0188fa4a0f704a400486baa0f30bf417f8854a0ef2a6c4ff5075867e0eba839c05d006541c609b8d2f1cde41be14b821ca0db0a6c2d9506b87da0df2834c4f71cba15e40e99058a0cf0e941e35065860620fa831c5fb20521772830c0cb02d9417e13090591cb9417617481010bb92a6e52182531535416e224845103ad3de62fe8f78a0b315e42ca825aa0530b048145057a0a2171a82ac5fd026e40ac23480c306f9414e22c844d0bb904ce099816ca0a302c405985b2a0530b0c019501787c6105a78bc299043911be237889508fa2c5a237c47708de22625bdc0571e2d11c6238901720522de259ec5fd085e0b0c2ee4b2f967a2cbc5bd504f826e0b8a5c3c5db05c92cf659e8b8708da2ec2826c2c50bb918ce02c863281f703e407d85dca0970b0c17249b194720bdc4d85049834a3922823c1cf0c6141162c0841c87670c2c743439f87960ecc1cf8cfca0870bbc820c2f110a540fe45d84a9115140f62788564a06716047518e769f031afc7c04fcba06609c2203c40f080e031a43fcfcb10fe28c27e5c2f31f953e8e56c82f314e93a960f68fa31d4940ee1a884449f1f3e3c4d8503983d2335a81bc2f910d927164d882f3138934be2fe8d2ea04b035c2db827b1b11335e3018cd718ad3bce77986e0a007400c56b4f7d9efa40945d74f6b9ed640d62788566a06719bc362503183d220ea817c4f30bd615fc101c2030a4140b61f88d22a05711a41f684d8a05311ec58e4d3d872634f2813c29f0b7510b621685dc9cab0e4c72a50258afe2e92811c3e907613a867ff8ea11a5940862c085b8a03f006c0188360a03b11742ee447188e2405a23ac46f08e611dc44c447188e211d4596501b85fa27325bdcb7b08f22c7a80cc29f04d53ede17989b69ebb0bcc4dd4bc1895a129c5c64a6794ce294c544846d14dd299e5338f5d1f6d299e525847314cd2cd659a8bc0a02f231c44f846d1169405602e805b02e52bd62f085e50bc62bd2809c4f30afe159a808c30b0651403e14e8328a01b16046684f919f220f327b7c08f1edd402e3dd82f10e79402617982ff1105401e19a83b09feb0bcc7fa488985fe2222802c2f315bd400e17888b8a0030f9420d4fff8b0616e27fec2f315c53fee17f887a9ff30bcc5774ff783ae07d27fac2ff10f93fce25884af12a13fc62358442950b24442588a8496af2d5c25b89789fdf12c448b4fed83da07ac4cb4feb9fd612a42528b5a9fd72e342578b508b9b17341644fe98bf613fc2ee4fe79fca2e34255897c9fcb129425889709cfb13c473e8fa68cff175c2e9867e9fc729d42528a8094e73f8c48584ab14e53f8e25284b1121121fe17f887e9fc3335c301467f84321502287c67f0d820b247eb850e95870bc4561451f8d96147a7efc2ff103d31962128c649fbb0bcc55d4fdb895e25da7eccd4b079d319621f8e79066a31927ebc345021211127eaca89096224525a9cb5312aa12bc4be4b53896e12c45ad494d96a612bc258894c96a72d4c25b897496bb3f545ae84b712fd3f5625784b112ad3f4e16686d30d9614827e8cfd114b612dc4854fd1895e12c44824fcf884a013c02584449d6712ac5324d578b0e3e9c6ab8eb296d32da425284ab12b52da65b484b112b13f365b684a516f13d9e7b38fa69f8f3e9c6ab8fc69f9312d47e44fcb85f221a27e4c4a7095a25a27e3c5870bce1822438c10d10e13f1600d8d449f8717c41724fc1812224527dfc4ad12413ef615d85eb0db53eee2588b789f7312c45334fb788f2291a7dac4b116f53ece2fd82e89f630bcc4904faf895a242a7d6c2b10b8d0aae15982ab018d3eae25b8a569f5312cc4824c95867e32521a0c031003a0d027d3c4f30b0e15921a0c341066a14642a881f49f4b0d8428c4b419f4a2d044a384af12b52d0625884b716813e9625984ad096a252a7d1cee905913e8666b8e769ee70f7c7b94f9f86760f9c1d84f9d87860f7c21f8427084a0ed27c3c0b101663e1a7cdc0b307693e662fc85408f7f3d9c3df4f9785fa237a7cac2f305fa27024dfc2fd137d3e4e43882f914713e461da83df079d3e3e18088709f1b009405f83b49f170d041da4f89845214827c3c25d00620ed2597c46f08e62cba7c2c46f08e62ca2595c46f08e62caa0d3c5831a85061e0d381869f0703a420d4f818dc616e27bfc5e70b0618227bec5810b0e2e827bdc111021e20da54ac5810b0e2a527bcc42f0bb93dde17b8a2e9eeb035c6dc4f7387d6171a427c2ff05fa213a7b8c6d30ad13dbe1f983ce9edb16046a14f6b8daa1c3c3054f698b063aca6bac0551ae93d9e7298d2c9ecb0bdc42f4f6385e60bfc17e883c9ec306cc1944f5f8df2) (ReplayFast.packedGroup 6 0xeba27cc5811f02315a21ec5b90f2a14220b0c161121510de7f0851087830854171416182c2239c49983c112f610dc2aa897c886f079417982ff124220ac21b823f209d10de15e85e10aa225d4185854b12ee13bc306870b0e1a1afc33e86ed0df21434164841f086e180c1a281091fe2256a1e0c8e7078225f417982ff124220ac0f2823f087a25dc2a38975127a13e42be858112f213f42ba81d31a36413a27cc5e10c121c2c386870f0d7e1be431085110c060e2c2dc443d849624cc15e81e51efe1c2c386867d0df20b24696810908d604dc0b943c183ca239c2a689770aa625d41d9cd850d7a0ce66678f7e82c3239c863897d09f225d40b0833907660a7415782a90d92248448582ff105623e44bd83c10dc616ec2be85830b0225dc4bc82150aea096c0ef8d2e878307b435f866b1902315c138834512f2023c1e0894b079e106c1d183cc876713e44ba88e7218e25f40b0833912f610f4867824f12ea331419c90c707660c2c18b8933121625f44bd85e10eaa007c17f882b00e624f42ab80c719f2180c7b68d430dee25e42be86870aea09446fd4cf98bf611ac239895b084604dc1bd8468887b25f42f088e7040233e410a897709de10f267cd0cf12f93316863897d198a08448674cc5849e1b24490831507651b2686390cd12f90ce648582b1218e25f42f08755003e0bcc17f89211056152c4bb90550672093c03983b306160c5449980c70a0a25e42c38f6b04a623e21d9c2e319f20ca219cc2b120aa152c4bb84ef0eaa007c1008211041e09141d9897906720c2c16d8505018e06fc0ba8d1b08d615d42be8d428a0b3dcc2c9857286730ca40df80c719b2164c2ba416191ce431c4be85d912160bcc17f8921105634bc47390c709f225f448582f312420bfc415816109da1784100821512ee0ce44bd843d8b06148436690c8867325d410a8977041e084410085d9121613b42eb85e10eaa007c30382b1127a0ce41d989790a02331473b86f70dfa1afc36687f10a42252c2be85c7026e39bc2088d92876717842c385210d921afc62b81ed11f10ce649e897512ee13b42f08f73067214044bc85870a421b2435f87f1129610241e34339927a25d427685d70c0e33142828e770b261bdc2e386bf08121fc44a541618ba217642eb897512fa1d5400f834506720ecc4bd854b02c2083c2828e5f048a0ac418a831705b610f40df80c71ee6164c66c8576887b05b40ba804d0879058615882e9049e059c0b08043088238221d9c5d10bb213b42f085091a7a1af44bb8ccf09fa08544bc83b305c941560dd8fff862e0ca269ec5830a121af466786c71ed21484185820105c9147e366870e89f3432c47386070aa225ec86290c712fa151c4bb90d10bae13b427b84f90a2625e42d4890b05e60bfc490882b0a3e331475087bf9a7a1efa662c93d08d611cc4ad8e8520a9147e49e897b12fa178420a894b07f23ffc7508cc50dca0e0428f50d191ce151c4bb893d12f6431428c90d321aa252c1fc90d11d4143562f08755003e39941a9835b12b611cc0d386030dfa1b34253852112d20b348458920a1a7239c2a38977127a1784279897921a2180c37e86f50c42333c7ff90d312953ffe1fc8ffea1a739944ad84a71cd625a2868c755003e11cc4ad842306ba0d542ee9029219f2484866c2f31215432e47390c712fa242c17985fd1241431e863855312e9431e863855512f5431e2a68977218e43263878f7ea18f160c27786c30d9a18842848f190b720dfc49e50c58b06151c4bb50c3885e11a26c3cf691b0e3612860c5b50a3608944dec5ff0ab926ae4d582f3137942fe0278c429e9709dc7a54dd781ae375a6dbc0531b6d42f62988ce6a17708f40e8821a9c630b4471850b987aa3b926edc0e500b606c46ed50b781160a4406350b587b20cc41b741e184be096c0f08572a16703f479150b181ca138c80b50af89ee15d2856c05f00b6005401182b1049e15440fe50ab8b2215d282ec49119e93c3e256801e9df7033c0354dff85e21eea680c3dd039635a2403c30b0e0d200e02f805d05c51d3e25684b10e9d1ede17982ff0e4517be2e980bf00c2017c02e805b002a008c2f785fd0f6e200c3d287bb05de0bc43be873d090a05d46808e85064e37fc12748038bfa200c00f82f309621d1a401c01f09621d0a3dbc5ef003e1edc25687ee8f6f1edc00f84ad0f351ede00f85fd05e63bea3d0c11f02e5007e3d087b7003e11ac08c880300be01741718ef706161c1c403401f8bfa018402f805d002a007c0118f0f08d2176c82e50a980be0174853c5d90ba20ba236dc2bd0db51e8608c880305e61e82852c021002a047a851cebd04b93f2629e8f169d1709ec7454b699f922da2850c5f1199935b602a8d6c9e2301547885073859a3cda82ec5fd20ba0ba42169072a13f147475b8d7d041535a628e8d691dad42761c6803900d13bbe32e862700ce00141034e3f828a3bbc1c38d030dd200440018e3e978702045e145a78be6169c30b509b9a3e171a2f6c5ed199942660748d9a9caf123c22045998b32395a7c2c28f1d5d0c7618e831b018d2c6625c8f85163211e45ba47078e0e39da84bd09705fe0c044d1509790c60bf442250958aea33642a05093810e02341e6509182723c3a847c13920d611a2098c13105d117562e985d5020d1cc625384b30fb9)) (q (ReplayFast.packedGroup 6 0x375c1958013065a0edc6dc8c0c8b1b0fa4046805f032209ec2db80d707aa162c2c685610c0e38341b88d7f0d66375c20283b709b6408c47d802f17fe066c0c98199181630045fe829705b6031c71bc1bf027938361958cfd093e2ffc0cd819318160c8c6004db987d2023413d85b707aa434c811849f0ac22ffc71b819b032606646018c0b18022ff46dc8c050a3a089c2c58e0d040d36e602e81910b6e035c14b82db018e03845da82391ef619cc67c8c069987003413d85b701ae0f5402c86391b721ad46615127846a300a78ec6b31e3908f611e8dcaa24b30247bdc27b01ae08941c38c67180a16dc1ea823f180600dc035862b0d6a3c766eb8cc3895e1012648c27b0b6e089406b824504963014601851d1db2363c33a82a686db06b41b6813d08a6006460a83850712304c6708bb486db02040d6805d183e2ed40b38163182a30041c283810326304c60680e51bf234fc1f18e2b1d32300c11282451812301c1318c0504ee034c6f6865706da19c260fc38917f7114c60a4bf5848e14a61148c028a47147419683dd06ed11d6294852288e311c45fa8387198511c61bf838317f511be238845588de11d423f84791159112e22a844b0bb9306e22d84611a65099e60d826704c6307a60dcc1b04ca324245bc871116d3b8e8148e6e9913322477188f5021e23b2771c10b021a27ea644c8591036044442b43bf877632121dec3b919120ef460943b9877e0ee46084db381a236cc3044ed1828a04b2711c3d509be0e142024c97877218242b186b10d520e62637c23100dd318e026811e8c130ee43044c5f808601e2625c69f1e2200441b74bd7905e257c087890e90e33dec438891697ab28bc50381ed15c92d0e25684b111c52c463c380c6926f040c0c04897912e2c4425b893c912f12c425789368fef2254253889682a3312c0a88bd68fcf12d425b8b428e9b125c3fb84a90e991f6e0e183288eab125c76d874a8ea73b6c3a9418b97aa062a3a8c751096a12dc25887db1dc21f9a3a8c751096612b43a68ee10ea91fde25884ab1db63b843fb4c4d8eee44743b94c2f85fe1c5a3f2c35721251f763f287df094a1f723f2c4a9095e1fda398c7310fca12a43ed4bcb811630bc5e54c3384ce09946374c31811a022c7684c2f811630cc6318c4d028a1c5a5f7cee318a52efe6178c97031a317a5dec18d18612eee5de8bef1776098c5df4bef84ca099c5f14be18156388a3b5c423090211a23b2c7770eca094c3b54bbd977a2f841348bee960300c401782c492670d5c78e8e6492632c0449984ad12612c0625884b51601448e01784311e073c0c2514fe19fc21fea4bec965095a25f24aec4b1095a25725c7c97309622e3a890c3cf07960d141c987c0a23f12bc25b8932a23b022c0468e02a2373b1c795857490bf217c43c8111103d3fb61d18572858f054c11b82c710753dde17e8f769437269c54081e913f927ae7f68a1b03ce27aa88cc1e913f5445e17e8840a22b0bf4425511388e611dc43051119aba1422887c16112fd443643781ed1199442e4b2810f1229353e06b8d4e85db17ec1765107857a0c261298308a20b13f42ba42038bd6080a881c4fd0b3a15d221cc5f30872231c302854d1092219c177887d22033d4c18c90f58a5a3fd622982e29187150446182d50bb9326e0f48c5691870a5c64d45cb867e126c1da443990ce3fd421c90fb118510e642d910121ea22fc278888f0872441c2e591030d7a441428551038d0a1b3c8814439868a11ac21c88ad1d0a442645c84ab1055441e87a88bf19ae44160f68866a20343d445f84f10ff61af436186850d9e1bf4880846b0c06172c447910384a60c242b48499099a22e2880d0f5117e1fec35e86cf09e2223c1298569072620ac25584b5117222b487fc425088243f607b84a2a1f716747a950f99fea219a87ac5470a8a212487a88c6a1ef0d5c21f50f585fa219a7c2c3f11f0943ce86582351b5132de82a8319196e0ca40df8598a1e3108c34cc5fd026e11a21a7c32f07321a641a750ef9dce1204876c04d087d43ae18682bf060943a6159821d16b713f45ad50e78b06179c20e4f57881a0f1a64fc58f1c85308e0c78189184531ae141820a970f174c5c34c6787ba3d5a630c3f10b5930de14a825c985330a40c68189186d30a6614818f193d315662a8c0498bb090472f418b982a31740c58c6a98b7316c0c58c6698ab31540c58c60a1cb30346028c0f07ba072c19683811ad127de57c82ef13ed438e404878d03da1e9a3ebc5630fad438606380290435432e01b90caa1bf00dc03445af853616ba777c22f1ddd0db602c836d0d7543760168d1aa1b700b408b50d98b8a13aa843c4f7210d435e2d082590ae9421e8438ddca1ab3af412d50d387d234e2868c52d0439433e33c82a08b77145c2dd50cd9d7a346a6d4cda90541432e11a8066a19319440dc50c786163d82862c48f02ed3fc61ef90069f03024442e4f03835606020a8c1510366312c7814e5f85b60ca26a7c27b1a9e3a2a709cc091806198c6034e09923e12a448d4da1832a36840934d51810609d41318d509bf709d41534d9d8396081a6c9c0e500f934f66f880191b3933e60ec829104353316726837112b70034009870892173cac76185188f2b0e1470946ed866a408a364c13702e918261e984008b77013c0fe450d87d2) (ReplayFast.packedGroup 6 0x11b62db8f74840b305c05883d707ba0f6c6098c0f1822113c60a9105089e342c73484b9099a33c42a48b2f0b122c6459b8ba908da2e0a0ebcbfd03322ffc28d81cf182a437c605828d18120a6c60b85f9018a02f405b846906f236748598c110ac6081460181d70066040c29750df84e602c40ce82d3041a1974681812d029a04fc03b8bb49b3b09442d091048457146c60a82730086013c5da8c031d3e03441c890df0c4635948ae8c07052230141158d9ca2bb300c28d81cd180a0a2c1098c0922b7098c11a8992a2b316d42db841b1825455e0ca819721d32ff416d8c0a839b073413e822b040d3b460718bb5006e039c60080eb182603240588195028a43a4602915722aa087411182250596019c6b08ed0a2af03240718bb501ce30048748c05028a065401b80b122b2303c8ab821d0446089416580670c4618ec096515981ce30040718bb501d6304c0648e3ea2af00c4059837ca2ab0f5460d8c0ea1d3065413e865e9ef304fc0a28e15827a2ff26fdc297005a040c6fd85dd1ef217e41114dfb81de00b40918089052e017c29a821d044608941659155180e455c09586430cf2381416f8e15019216d48748dfb1811455e5fe814f028e052c60a8c0102d62ed28aac1a905aa0a5c0ec825d0ada1ff47bc8d3aa2a318ec8a882cb05b62ff40a5812ca2a314b46644f8781e62ff2230c06108c1348632f8c0488c3060c1f681b11d324544608849f1f0e118469d85711a4145461f681b11d3245448a9c44f18294546064805507a6021405486510292137c0dc49c9871627227a6c28522a237e47a68c02a2a3197468182d10259453e00782068a5308940728e0b0a5145360208528a0f71acc3578d7320f5452e1128cef00f2300c00e9149045230128a4c5311d220df28a3c05b01c6031a89cc2cb05b644e45fe5145870e0e24609914389c630528a0c6bb0016024a79ec04f1b97145c6e54f29832e09e435d427f832e020c13f80a90d220c3c791c18117fd3a562b7825c9923020c13f8d808f2b3c8c5ff4337866e3a52304c05f2196019c601803503a200e40198337181908f60ae8bfa82d705ac0708d52830f01641e9808501aa061c1bf8385181a30540218e2b181242e489b8d810d7635fc6c7864d0ce2324479e83fd054e08b41198c051806145c11e418781aa0cc402c83d3010a016c3048c092172450435586b31b02065c0ca819318162ff45ff81871c462fea0c3c08907a616d42db8c171c0a3a4c2b0839d092e061a304c0d507a638ac1dd8ef50c1206545fe8167182a1e548a086b28c1338ac60680e3049a0354198805907a6021479483711afe1acc6c0860904e616d415b4f2987e60e4c71583c90776038c126851b19de01e44e48c03003608a47948c04a28335fc85a4c9187a602143388d0d1806113c6078c911da630341bf90b4992342e411282451922301460b90731dda0a9c605851b0b6a0b7a85cc27304ea09dc13d8c07180a305c0ec824521a13cf609f81b89e4b059c60a4d7d981235f4602912d1e2535f667b8c0901ae08d401b806b0c5219e4311869b1afa146c7468f1387e2305a746cc09046a035c13d91250b6e3b1c1528e6184c6301a6becdbb18220fac2c68c1698f33a3405980310a620df2202c3b9180a03847ad8c5f182a303413b814f045a0b442028c031bf2304c85c86a10d46340c6ad812b001e024a202c2d1029e072c7a18f3d0cc21a9477243b9844e305c070805b053214b4122821d0442006c01482c100ea381473042278afa10145fe8c791812089c09f8d7d180a09142be840517fa31e46048227027e35f4602816b182a0f740708c5f181a0e0477286a11afe340c35983b905960b3c60582971de10ee602d812b025a03c40c8819d0112302c14b8ddb018e304c1f483b91bad35f613d83dd22661474168820b0cba198468186a51e2604aa63cc3dd1c5609346068f5b182a3b9435086a31a06356c63c813f1afa3014142851d05a20834007812a9afb03846be82cb1f8935f6096819d1ef531e61268f2e844f03841138ce100ea3244609422781c23c9460680411806089c602824500f9089e11385230a3a1a8c6ad8ed8880b305c07081631e4a30342028c131bf23384601807d003209341228df11812301463c82cb0a4635f47a1440582c6101477a8c08a27f37146028bf521c9101660b83dd01c2058c7928c0d065a33dc1b78d7f0d6606842db80d7080a136c0e34ead81c2016c756513d81a201aa7bdc325181533de1c3838506fe2ed460a8cf7181932466488f7b176944ee1318227054916361c386dd1b76330c2c68c109de33bc403c4fc584823f1403c5139828e0362250c2cb062e0c9460084a1032a051c07881269e2b020c78a5137832a44d62298bfca267089c1178c03176a44be78e8df918253c7611685b701ae0f748978f1d226314741ee8d7f1b1e0dc40098ed6a25f44b45da824b00820a1428e838500f630540b38bfd05a23a2c684820aa25b035c142822f22570e1c6334ff187863fc2102c22704c6081270bc1b107c6016c0728e9905361854702808d0b7e385a894c3d907aa3044609808d1bb5434e1e18c0ca167127c6854e0d8b160edc2b083b09b87066c24f8bfe9b732ff474f8dc28d4f06540c986a68db30c8c605819b033a1a9e5ff90b317f916361ea858d0db21a9c6bf86af06e2)))) (q (q (ReplayFast.packedGroup 6 0x90c6044c79981a33a4607419f8342067c5fe80d917fd16160678279034743cc1318cf0825306bc5fe81a31c0e04a20d1c0af0b0a37c47008c1717fa31e40d18c0e98f3030463c814d8a620872094cbfd1bce06440608bb51d7637bc0668129182a0534681862700de019c1c48037181e3a5e7418c029c033bfc057801b00f237bc5da8bfd03660514094816f1c0137be0d28c0082532ed46f380cd028a3a5c60b8eff03a207646018c07006e019c31186290c7619e40948def181504a60c881a901e204a274bcbb5028a03340c88e971c0e3b140008003006e35b4601827b050230247548c069d8b05146f38e07019a0644778806700123b12778cebb00a6379c0c880cd1c0e36446a68bff050e06a46054e8f806e300a6f8c0af01823bc26f3cf3b1d1e37c45da814b1bcd3a3e11280af0182086c00d8e8f027e01d475d8bb49d1f0894060821b003602bc03c8de69be33a3c11280af0a5a14c460b8c0f0346161609f807c83470b2c0618c011be2304c2c281a3181537c606a8df11dc93a3e11280af01823a3a7bac3dd182d3cee0d78bfc9bcf06946f38c009dff03048684e019c023b960d88c0a9c032ed40e88ee503b2301c7008c01033e41945ff4e0183b2301c5da81d11dca300c01b80cd00ce18a433c8def9bde3802772cc03046a38067008c089d77055c60081a11d5b052c5fe4ea782ae300274bc3dd1d13113c6074e6d8c4618ec71c4e0783620b3c6054de7844a2ed46f38cfa9c0302bc70f4df183220a1c1ee81ab17fe03c40408d6c9bcf2ed406680c103a23a0c75c8c0f0a3614b460b83dd1c8230346f2c04f0a2e07ea6cec1b31a0e0ca269ec5750b95342e03c8bb49a130a0460b8275181214b47684cfb846e300a679c0e71bcd1a5e1128245048608fc2968bb51812300c01b8697181e0e1c89e86231b2e0fc460482990b5a158412a8cf199b2301a34bc0370a5a0fcc1f78ce719e230342b0838d227a188c6cb869704aa301c7a38c11077a0f4c197839899e30a641f785ac8413089c60583d50412301414b851b19e209147474cf18a36082460280c3180203540ca805901c630246a88c070cab091476342098186300402d82090a3a305c0c38c11188e038c60482770caa3d0a623c08d1c0908260e582090cab195432e4585852e2f846ed44dd844e302c112822904662f846028c09052e038c7e280790036087428d84a11bb6304a250cf2b05ba0b542ee8e2b181a0cb414b9129018630040c3837f18220dc43508d030941089e1138c1300b2030c6008195028e0f5406a8585180a0b3c32a8c471ae6193c26e4c47818630040ca8059024e002407880a9011206ac13c82871812305c0718de48cab030c60080d5028e065432884dd89ba06e22c2c2cf039608a41418093080b19746c78d031b020ee60048126844f0b3c0618c01028e06540d18c05039608a41418f3a836f06e425881b68347030c18583290b8a3a220b5c241065103861678bfc818703840b58c0f044e068c60b8c0b018630241268e1e82d703840b58c05048a452400e807882d703846778c03077208942c28c0b20e61974681824d18120b342318bfd02d63054605814f033a04b21dcc585181608040708f5b18be01f403c8c15181a04fc0b1801d229a2ff41718f3305a6067460b89b307163d3460940c3844e0ee460b8c050caa3054061840507aa304c2df8cf2880b038462f8c0d0772301485c8ee5080a1a8c5fe8d5b188d19560618f5a8347089c60b8655180a0fc40d14c479a7a058c1658ea70fd73d0c601465581c2195412280788cab091400d8297043a14c42968c0f044e305a2c4ce01025916161f681a286273a0460842a386fa0ccc606416b833a09e40b58bb5019e197c0a58239180a35e4347867906260a9c30385b519b2301c041861b07a2161460b82990a7a16c20f7cf33182d035e6888c02818703846778c03044a41cc6c78675049a30241418227182e035c603808b052a07bc0618eac83df0a5404580e100b633ea06bc0e119de300c13182a3054216d406b8cf31825068e0708cef1806072c100805b03461fac603827d03de089462380930cba340c2c48c0f044e305c14d80c70112005c1b38bff00ee04dc7c3458980b603843f58c0719de300c0f7824d181209f40e582250402068c62380930cb235bc12a856119e2305c2b18c111d02146c2318bfd0b1242cc5ff41ef80b603843f58c0704fa33bc60181cb00fa3d6c62f807902c6303400b803517fa3ac416882291812024c1318659132619540f78e6d06962652678c29b1e660fbc01580c6988f0b2c0708c0505a22ff46f881631c0d2cde8698418965f0c0c0bf4403982e16dc1eb80d70a3609cc2318bfd00aa067458c8c05052214dc6038ebb0d6e162c2b18c111d2e113c2014b19833a01541698b191b02362c6c7800f04192c66004800b1dfd11ee2db80d704e60a5c1498c05180e3c748998c030cae342489d440386f209441028c170a36020c13980b108c612e424f8bfd17fe01540cc846d1812100c80b9023182615842db80d7188d100e28d849f17fe11b4604819901e239e424b8c15010609cc05883b70806304c678854908de04fc7908129180218f4323817f06060c8c605446d84e60a2c1468c051816073c16985888807066402a85b701ae11b4201847b17851626106864101e5) (q (ReplayFast.packedGroup 6 0xf746878c0e861f18dc347830e9c0f032406880c71b430f8c60945718486449229fc1390ae114de29b853f0bb915c608080ff005a15c41114d9b847e300a2b8c5f90a4e177204fc2730ae2305c0168d9b013e14b4111409f8ae2305c6cd852d05860b2c2b88c171b42366c04f8273005a08741128243181209d413c8c07181615b416d82dd0bba2ff40828bff1c0e09145da4e078296364401b8e019d72300a2b8cda11b3609cc016857d04f630242b88e431bcf090c10e457184f630246cd8273005a15c4121821a9bbf00b474d856b167915c66d08281180e15c459e4da58042009c0728dde9b43366c6d08c17050234646034da187e2366c1398021004e00b406780c704ba301c13a8c090a5a0ace2d682b3043914d629a907c9b3730141418c0b04fa43746034d899e8e301a33fc2c10cfe3fa26aac3d707ba0f6c6098c0f182202343754ce1980203246048145032a0b2c14c80cf1976049c68186272196300c2968eb8997703bc0c080f08f9b0674312805501a2324460386230d36002400886bb050609e46028c0919762ed43e6851b0a7a1b746074cbb848214b4763444b81a201a41c38391181e3054795844a8c8b067402a80d10002001c0018037024e300c3228d731d861a9428d86dd181e14f460b8c6b87ae0a1c6c0423d80ae034411882cd1ace363c648819d17fa114c11e8dd118292f0e1448e3a932708bc77d47cd84863b1a377c3ef019e0a3c8a380170ddd0ee66028c0f03963b5c32e8d031b1e0f74142813f00ae030c60080d3182603443e68c1502ce44dc5fe8d8105a20ee23e6c0d1180a303c0e58ed70cc21ad40618c0121ca388c2db8e2b18111ac6075824d00fa04fc0694655851e366a318c0cd02b201a22e5c6611aca1a943118371000e01b2230c461180a14a61458243056d11862308bb50a360f540688059019e147460b83f1051e16b416f8561181614a46e680c7180e02240e7863117fd14a6141805d17fa067432f4461819e030c1268c0117c2061c60883e91b8a451c602828f08c1065e0618c01030e30441f4808d019e065c60480e31b8a170460284618a3a305a0cbc51b032e06b60d681ef8466300a0d6ccef01623ae41168c04832f42e42da80c3180244dc28d83d501a201640cb8c0319de343405881671d722ff460282a705a219d43388d8f2281065e85c85b50a36030c600818718220f54068805900b6065c0f78c07035a305c28e8655180906b605883e90ade41442e586132145065e1f4808d07aa034402c80cf018e065c602851d182e0a546a88c06832f033c85b8299180e305c04182632049034e0948c0f018630041f180e5032e305489b84e3083637e42e28c03181208cc0618c010b8a302406985bf182e09ec1ee8df9180616d4072805900b6033c0d68c05216e301c0f7c08304c636220d6c5c5181216fc60b827b1bf2300c0728460832f03941f18129181e016c0678df91806065c604824d1c562f8460680c71b8a0cb41c0828f180a305c2948d00832f37e460180e507c604a460780c31802034c85c81ef1a7e08941228c0508c2305c70b85bf1816106c0cb907309b606b2230c0c31802072c069805b019e3b5c32e8d8f0ca219d46f682a7180e456474c84db1816065c0dc41ef853a37e460180e507c604a4061805b019e07bc608808d018e08cc2308c1721ca0a5c194446181860a7470b832886773c441b741ef8252303c60683812172030c60080d31bf2300c07283e300b6033c11981ef216e09146038263132507be60783d9010a01640618c01180a439460b8e171816065c6aa90728253030c094801d06660cec1cb8ce103de118c0b84397803a1bbc60490b901863004069833b182202141998c0d005e304c1e483bd07a6113c60a84df07160ffc3e686b10d5e1aa435d8f29072e064c605849720fe2ffa0f7c3cd216104a68358129035f14c4602412987da118c5fe845b20d6146c0618c0100b6033c0948c1303de0344292852b0a5e305c1428bc3163206bc5ff8c0b044a4534044810300f2418c69d80b1197506be835851b08c62ff40ca81af1816034478a8bc3180e11845ff41ef8252304c1eb81ee835f0b4c79c8c6a8253118c09481ee8323356c6344129818630045fe81951e990356607839122a5033e0c88c0f22a604a460280cf182606c460581af17fa0b4c0d28c01035603c406884df02923682068c0d101aa37ba6bdc2311dd533c61bf8e1083233cec0678c1307aa04a460280570322069460080d5036206ac6058bff01e20a0c16980811b0235b46c7813f028a2ed40948c05015e35ec03e8c03044a3cda3f5c247180506b6864865c819f033c5da8129180a1fac604827703591fae05780c1049a369a0d6c0cf176a030c60081ad028e3cea0d6cf3b03562ffc0d88c0b025230141698da50c8204a460280cf176a37e43f540cf819e3b920cfcc17033e3042067c0cf1e75067e19d8f32819f3aec0948c0505a60a0c0c880cf033e3004066865e819f04a460286431ab608c40948c0505a606440608f091e6e033c6018e3b1811068674a8c10825333c40948c01018606847568bb4825333c409481b31bce2ed4120814717fa06b41944de782ae33c60948de719e137c606980cf1bdf30040618bb49bcf379c09481b1181608fc5da8585180537b613a82631bd9379e122812899e3) (ReplayFast.packedGroup 6 0x377411180c701ca33845da40a982f2015c01680e1052e02a410d82c3085e041a187c05717fa0664040809f01de35b430d81471bdd02a60548c0901c20a5c0d7805717fa06640408077181e015404f852d182e09141ee823f176a1aec60186230296432a054c02d0152090c6a240a98102015c5fe8199013e038414b81af00aa01dc607830f18260f540548d0322722cba187c0e10042009c70c41af8042009c0678e0681c3015c0bc85d5005a03846f88c090486351416182e681c3015c5fe8c0b0a5a305c0708077181e0f740cc809f010203bc6c5419380ae2ff40408199013e01541874077832601dc0d74589851a0a4c6048c071be208bc78a407780ae2ff416880768a7f08c4602453398163a64603452f80ae2ff40108027019e14ba0c9c02f03260df2297ce1901d6302c6e282d3180912662da85b705be305a0cdc03901a236cc2008c11076e32320c9c0770596015c5fe802d018a088c080c2d1180901de1f6805717fa027c0178019019e0df428d81011826064c5da80c31b4a0394600807900ee06541128213027e16246024193889e064c6048df1005e0df428d8057013e3a7c0cd8d031dde06ba0c9c101182600bc1be8021004e033c0c980eb0dd619546e68204820300bc1be851b00ae2ff404f80d1089e30542978bb50932066c74f83911812190c68181011ab6189c6028069000a0832297c0c3025205246004499889e305402b809f0336190c6818e9f1ab60e44313836d056630121b6cdf1213a0c4685e8c0c8203009c01680cf03260a2c6e286eb1aaa040460942b3845e264c00280928337015c5fe80ef089e3a7c095419380ae2ff4077802f03260a2c1468289180a302c603837d0a3631243208c688327015c5fe809f01de00bc0108027019e031c8a380c901ce2ed46008145032a35b40408bff02060414297410187a6305c608853d1bbe0aca070c05701c103ce11182cb01e503f6325868f1c69015e33b836d0202305c1478c0905323014116829b18160a546038e1d06da040460b8299180a015c07e8bff0536302c14a8c070606073c1478c091be2064c0628081013e03bc01786591b1e35bc3238d8104ae05fc1ec8561033504061b6810118120a34144828b1816301c60283110cb2126428d82cd18d11266188865906da0404604828b180a0a346058289180e126460782cd0de112661b680c51b550c4607e8bff06da0404604828d18160a246038303051630140e78193018a027c077802f1ade191c12b817f0ac2158c0cdc497076a3042080c10101fe00b40cd8c050622303c24c85370272087a24cc311181e066c602836d018a00bc109837c862303bc07e8bff06da066c602829718160a446038303032637c4040809f09322ed402983dd015219240bf84970d2208e414e83111a9e181c6098ce3065112661b6819b180a0a5c061900e83370db40588019033608941178d0a88eb37c428e8eed225e300a151c62f1b6e146c01c82a28337066c1ee86768337015c6f8819306da03f45ff8081013e18dc6ad819b1816064c07e8bff0102118c607851d1e61066e1498c07039e3b5c33b419386da031405880fd17fe027c0108027013a064c0cd8c01181638140618eb1052e305c5da8c09180a08bc2318c0f183e319a1b6c6770dba305c23a80270042033c29980c701921264605853f180a03f45ff809f0a3a0f747548c0103260db2754c0c901863a7474dccf718ce2ed236ec0cf0932302c36e8139063d0db602b80810e0a18dc66282cb1ab60db270bc2cb063d1b7624c8615181511d6299810101fe00bc23a852f181d11d601380cf0a6614fc6028475182e44cc604914717e911d607f81010a6614fc60284750932302c30a85b10b8208b460445338a7e301429983ed181e1b747894bf584622ed2299c5330c6b0fb4607453387c6304c29f8c0517ea14cc6038f13039e006476b851d0cc21a9431a83311b430fa46084bf581a23682597c32518011b768998c0904622fd45da453387a214fc60280fd17fe027c299819318020fc41f683e30186305c6078c13176a147467b8d7a8a670fa4299463587a202cc1b886dd070a2ed479280768a6703f45ff853f180a0fc4016825d1822305c1e88081013e015c31c86ad1b0235fc31b86b70ac20fb41f18c0f18261474198858b06e20fe41cc44998c6a0fc431a810101fe11d40138021019e031c29986490c6a343c07e8bff033614fc602810101fe03bc017802d1c2e12646088ea904ba33f46038497165d126631a8d0f01fa2ffc0cd853f180a03fc08080270042033c0638e170a661924077802d1d3609746038303093205fa74dc0570ac211942ee856d1d353aa602b85610ade3a6e8238c069c2f118c60783d51826385c1ec8c109c2f385c2088c3508ca1772299c6351a1e03f45ff819b0a7e301402b8081013e02a429983d50cef118c6074533805e03fc080863501fa2ffc0cd8081013e14fc60280571a1e02a40138021019e0f4406386770cba00b46098ddd01ca30245da822f054e16d42998c0f07b2304470b851b0cae3a5674a8c069c2f16b42d8856b0c261772299c5331c51343e0108027019e032406880c707ca304a31ac021004e033c7038c1701fa2ffc0cd853f180a015c040809f1a1e18dc6c08d5b1afe118c607851d06ee004c31a4e11848e2ed2687c0ff01fa))) (q (q (ReplayFast.packedGroup 6 0x301460784190836450c118838902ba02a460683c318220f6419883710b961a9432b862b180e01b45e18e8e815300e419680cf02ba08c47a2806d17fa188c02e869b0152027c1b8410387ca03ac2df81030247138c20d410584863062081c3e50b7e33b4081805b00ba017c5da8bfd02e63a7c60282d11dee1c8a081c3e50b7e33b467a85c3019e02a4078d11d0aad03be145821b05b62ff40a580ef181e087428d80cf0a5a305c6aa8e41019a2cba077c28b0299038672c8bfe814334ec5ff409d8d3642d203bcbb501420294053809d013e033c03b80a9851e377204fc0570052005c015808d18220f64607852b19fd027602f8d2080ef30045da8c0900ee0f4406780c7013a301404f8ce1176a051405080a71b3a300c29690f31992398204fcc01176a027460283d100ee048c30a809f194202a447d8c1107b2303c29e844f183608746de8c1502de39e42aa846e8153033c30a8077028a028402b80f10dd20c7c68182d505ba189c11c8608813f033c728852d05bd027605080a5014e197a03bc2990536301430e8c0a80af033c0138021005e015c5fe8077181e02a45ff8103020a02741e883dd07b20f5460b8c111826127c1da83af0ad617743098ce311f630042718407182a0a64147829b029230146048c0b01a618745da409d81522ffc02b8bfd013e03bc0108027019e02740708c1703260fc4063812b18263a746f480e5180230245da81451e4104ae04e80e1182e064c0d7805717fa027c077812b180206540bf412b825e02740708c17032606bc0958c0500ee303c02b8bfd00aa027c010802701863e1467b8bb5181237040c886a30d4a356c31582b3024a01ba0c8c077181e33dc0708c17025e030c5da805717fa027c02a809d035e064c6e090b50db23042097c0e1182e04ac6028021004e08940978c0101863e145da822f181104be04e80e1182e064c0d78077181e015c5fe809f01de00640ca8e3f061e1a7a070c09d035e02a45ff8077181e015c5fe809f01de00640108027019e04bc6048de91826038411281911802065471f8bb5228e038c1f48075182204fc042869e832302740978c0900ae2ff40958c05035e027c03b8c0f0a3a2c647bd40e1813a00840548bff025e30246f48c1300ee303c0958c050a3a06bc02b8bfd013e03840ca8c0101863a6a097c077181e04ac602851d013a06bc02b8bfd013e0084013913301c2065460080c31c8a2ed48968c12813b04ac6028077181e015c5fe809f08da027423a8c170a3a2c64605828d05263024603913308f6195c60986610d4a3adc2918c1119be303204ec0c50256301403b8c0f00ae2ff4077809d01a237c46098c090a5e0a3c144812f182e301c321851d032111d60958c0500ae2ff404f80ef05360a546058c07033a0b4c6ea446d825630140548bff00ae2ff404f80ef093e3044042846d08ea305c14d8c0b033a36fa23ac46d01522ffc24f8c11092e04ac6028077181e015c5fe809f0a3a2c646e78c0b0ac60a4c603446d818a015c5fe80ef013a03446f88c13181214bc1478289025e305c603863d0d5211b2187c13f00f62ed2095c12b0522301c041809f051630246f8805717fa0a5c605819d01de0c3c0bf8c0088db02a45ff8077181e125c24f870118210c3e0618bb502560a2c6048df100ae2ff414b8c0b033a0a4460380830162027c077869f027e354c74f412b81522ffc082810300ae2ff404f80ef005a06bc0958c170a6a064c11182cb1b1606746fd8c0a82570c3c0d78077181e015c5fe80ef005a11b45da838708ea146c1ba86a10d4a340c315858904360b2c0a5812a8b1301dc607838700ae2ff41128571829601ba23ac46d176a01dc607802d0ae20872236c0a917fe041401780190042009c0168245043608742939062861f06bc02b8bfd0042009c0678c131c8a0f8c60080c7032a03945da814501522ffc03b8c0f00ae2ff404f80ef0d3e18cc04283831822303424f8cde83433dec6004193805a020c04281a1180d05fe0a3869e81fb15bc61b40e19c9a256c1bb40a982fe302c013846d181203f401080cf0326031c0708c170152301402b8077181e2ff430a830f07aa44a474e8bb51802385c36f430f81c2305c0bf8c0b0c2a11b460480fd019e385c2368c091be20c3a0bfc46d02fe3022236c0e1182e02a4602805717fa066404f8027019e0a3c6878193228e197c5da419381c23c4a0bfc0fd1be202a4602805717fa1bec03b8c0f00ae2ff40108027019e0f441ea80c71826039474e8bb50c3a300207ecdf101c2305c0548c0500ae05e42ea8bfd033201dc60780ef005e033c062829b052a302c60382d3060603f40c9817f07b20f5424b8c1118260ed42d28d99085e3652070c0a9180a015c5fe8199010201dc607809f0a3a0f74317846d181237c423a80e1176a0b4c2c48c0a88db18bc03b8c0f0152301428e805717fa0a242368c068c5f06bc02b8bfd0152301416880e180ee303c1ee805717fa066404f808100aa18e435286371ab602a4602851d01de35b4382820d2266004c0e58c0906e2300c0328e10815300b405480e11be230241458de681c302a4070805717fa18bc1488297180e302c16781928c5f020402b8bfd0332027c05480e101de00b411182cb1b15038603b8c0f00ae2ff40108027005a033c1e883dd07aa305c60982992132) (ReplayFast.packedGroup 6 0x1541eb85b701c6303c0968c15029241ec711412d981e034c609814d180a44cc082812c825305241c2819a81c7030c600805917fa051c0944079818630045f080d31826034402c8bfd032a0154071815b182e0f5c123807900fa051c601801d02e2064c6079149180a0b4414284051e85064e0698c1300b22ff41b5814d09ba0ee20adc0d31826030c60080cf0dde064c60781871821034e02c8bfd018630040a380d280b301640ad8c1282cf37c40dc415b81863004069845302b6305202cc0c3180201642318c0f030e1a9c6084059819e0164604824d1c56038c5f081670326305c22983e908c6305489f87ea82cf030c6008c11030e303c22b81671829064e1f5828f228d059e60883f300b230241268e2b01c630341e483bb2296272202cc677018630040c38c1100ae064c606805b0086310c1ea805901a206b41c28c1502ce34347698c03044a11642268d511d7a301a0d6c0c31802061c6088193181a0cd4021808d07aa01640f790b900b6034402b80cf035a003466186bb182e193435783eb03720ffc09f83b7027a30d484583ae83df030c60084df17f506b60618c01030e30440c98c0d00860cd41ea8059217206b46bf836e835b034432786b31b0206e41ff87d102b60edc6e48c1483270f5402c90b90186034402b80cf06fe0cb40c981671a1a04f460182cb06de1a8c6bf8d5b1b0208cc7a1876d18ba30120c9c37f018630040c38c1107aa016485c80d1182a137c0ad81930372301432786530c9a08b489886790d7633141538c170106146c2da8d888327030c6008c1509be061c608837f07e6064a0cdc1950675064e0618245011a016c02b81930466300c0e88cef008200cc058807b067e42ec1708170832713ac4e6414d848a030c600818718220dac0a6816717fa064c6bf819b181207bc60682090a363a440d6812c83df016c02b804318be310c05981d103de04b2104c3d506fe36c20cdc3d51c56038c1238fc5181a300c165837f065a13741048370832705340b38bfd048a030c60081871822023402c80cf0326066c604914701c6091c7e28e911806146c11384a11815066e0618c0102ce2ff40ca83d500b2034402b827b1b0202043ca414d848a030c600818718220f5477a807d1da601ec0a68c09016202cc606801b003a1a8c6bf827b0b6e0dfc10e86b70d66375c28d8e0c825b303c0cd8c051e3a1474601812d1db1066e0618c01030e304404685b704f615f402d83d500b203441f980cf048a3a2c33a86791afe05340b38bfd032a18dc84d8778829b0f5403e8ed300f602c4606801b06fe0cb410e851b06e104166078c05020a300c0e583f1182e3b5c096cd8f0cea3a2a082cf1d1e2503ce1218c1b0299036606783ed01b20a2c0c8810481b3113c60a839107da014c604846318362ff474f836d0c4618ac312863b0d6a03641128193044603cc1658bff025a02940ce8c0b0932066c188419381a20a5c14882991816301c60b819d010631aa06cc21f043a0b2c14b812d033a302a066c15722ae0334165805300ae033c06c8c09051609fc6aa8193182e304c0db8d6307aa3a2460a41b7846e300c2968ec2832703ac14580cf07a235546e2809f182d036614e90c680c730247b0815722ae06cc6f8806300ae0a5c16d82dd05aa03645fe816d0326182438d82150e6d064e16580cf032506be604823902ae455c1658df100ae033c04590c718160b6c16e82d517fa18240c9c6230c7632ec09340d98472055c8ab81b3059637c4031805705b60b7416a8bfd02da35e433c819317961824311863b01b203820c9c51b1bda38020c8c0e71802055c0c882431ea106467618c03006e039c60080eb1826014c06480b122ae08dc03382430c4a08747639155180e324476890e882ff00dc064863100d6300411a80e7181105be11782771be2015c06786251b1e01bc159813f1d3e0b2c09e412f981a00e41c8822f093236cc189412397fa06746dc410387120e3c63c40f189ee146206bc03704f637c4633806b180a188c02f8d97019e09ec12a8c67180e42dc60240a9853214b460c406d80da30242df83e507e602a40588e9d01ca30045da80f1180a040c603812304ee055c6f882cb1abe035a091cc0918022ed4602812317fa04ae02b80ca820701b460483f301523a7460080e5176a0f942df80f1180a048c5fe810300ae04ac16580ca825701b4604823902ae37c46b3865d0ca244dc0db412385a21b7a081c3e50b7e02a41f98e9d01ca2ed40788c05181208e402b80cf182a05dc0918c070206359c71882cb1c29048e1f980a91d3a039460a83e50b7e2ed40788c05181208e405881230a3614ac60783891e960f641948c110ade3a4a091c5b119ea15742ab824f03e2096a078cc09047230040ab80b11be214b475c85ad180615847098cc919c2161487440a9981216fc1f280cf01523054091812f018e022c603812b180a14b42d885ad19ea03c2097cc1500b601740308bb502e63a7c60783890e4904ae1168c15024616fc1f281030cae359c28d82cd05a216c42d68c0b17fa33d40788e26820708b413b8df10205048e6f8827305360a5414c8c0b180e3014166822d1ace040e6c78d650cea188c1508263180637e45da815d00de0e3c1c48c0d181e0ccc79940a98b7e0f94091406d8b7e0f9407581030a361ac4296852b176a)) (q (ReplayFast.packedGroup 6 0x34402c8291180e01540718f4f22b6300a071c00d176a30341c1803900b20a6460b83dd0522301c0418297181609cc02a80cd180208e46f8800d176a36dc6e18f5319c5034602c8299182e0f7414880c500aa37c40068bb50a36149c109821701a2304406b8c0d00720cb41c180bf1ba5035e0cb8b5b1fe1034660b8c07001a2ed41c985630af602fc4e88383181a37946018263133102fe00682391769016602f8055001a2ed40678059182635dc60880d1181e08e405f40d180b2304c02f80cf07c2031c01585311c5d02fe02c8c1300be0154067839307c642dc0638c0700da305c2b180bf00da305c1f18055001a2ed420d914501ae366c3b740bf80da301c6f885b50ce615dc601823f0eed02a613d84e9054e16d42bf8415076e0e6202cc055053a00345da80a9181e016428d852d182e449405f8239001a2ed40948035007200dc0a38c0c817f00345da86230d36163202cc0a9181e015414e800d176a033c75c8c03006e08d409486290cf23a3402c8f13183101660548c0f00aa0a7475c8c03001a2ed411a8037025218a433c8e8d182e37c434b85b500b2301c05f8cc880b309d402c40bf80be015414e800d176a033c85b81af1afa3002054c00d176a14c406c4055981202a402a80e3180901560068bb5046201546098c0901520184079800d176a033c05f8c0302b6301c32b8d650c46059c0688c11011a031c147828d182e302c1eb823c81a302fc601815b180e302407986571aca188c0b380d100aa304c0548061001a2ed4067839307a608f4605828d018e1dd4292852b0af6305c2b1877682cf30241f680a882b7034402a8c13181202a4030800d176a033c6e681871e6a0f9c2da8c0d182200e41c68db2817f01546098c0901520184079800d176a033c05f40d180aa304c60480a900c203cc0068bb5019e089412482431806301405fc0bf0c4635940e68ed9180e305c1f78dcc817f00345da803701a244f46d683910296056c60a40559812033c05483e1017e015460240bf84860a2c2988c1880ab171405483e100da305c06780611b9a301c14080f3017e015415b40bf839e00345da80cf044a0924154820718061bac6b280370112188c5ff8f2d0cb60682054c0f3001a2ed460780bf015201b42e28c170336301414281ad00aa38ec15b8c03044a00dc0e58193040e059c6b28c010c463cb202ac289180e0a34605800d176a015c0678181046201520d6c331065a2cdc608419b815201b460b80bf001a033c02f8243051630648708dc51b9a30c4044808d180e2ffc60885630f8e0c0c60582db064a05b40a88738832f0f0c20c419387ba35a468081cf18062f0c6034167801a2ed41c4841b09d23052054c0bf181e03cc0678c1302ce30440548c07011637346e28c0500ba2ff40068bb51b761a94315838701a2064c30f828318160c947808c6e832706540ce81a0815309440b38c11181e00345da8c13070e02fc0678193180a090c79580a91b8a15ec3eb8c16832703cc0068bb51b761a8c6ad82310cad059e60980bf019e02346e28c05181e03cc0b38c17051e031c0118e9507aa00345da838701a209f46bd418785120ada0b3c00d176a0a14118800d176a0344895412d801a2fd205fc0f3181e02fc062800d176a04b415b82370462300c60281f70a863b0a096c0f3181e00345da812d182603441c3816707d630446dd86a50c5601bc1938ea682cf36841e88c0f01e600345da812d18260e1c0688bd10c32305c76b8c05017e36ec6bf86a50a521acc31585b50252100401a80370776051e6e58c02825b03cc05f80c51b4d02fe06280bf017200345da80cf044a09241218c03180a00dc1f88c171db2359431181291bba304a094c387227903ce079812d181d03ce28d80f318263aac6748e81079903ce1f6800d176a051c1248c03006e03cc60282250a36033c6738c0d071a44f43118d6520e6302c1468128825b03cc6028147055204b460982b108c1056e22b8bfc829b3de460041498ac60fcc1ed8039071a0ef4197834f192e141c6f0414781e6301428d81470b820ab460b851d181e033c1f68128828f03cc602851b1c3e0adc60b80c5051a0a2428e8c07181e339c606855d0ab20df47408d231c060cac608814718260f34755414787b600345da80d1071a2ccc64b412980c204a4063412d8a36033c0368c170a3a303c1f086eb025300ac1be40f384860a2c0798da7182503ce28d82431d8e301c06780f3182e0a2c60c80e3181e00345da8f2b070e0fa42bc8c110ac600345da8ec31806090c11b89d081e7090c70f40e3851603ca069c13f0279030e699821c80f3118c5fe405984c60a9202ac65b17fd00466a78c16801b030c600805917fa01540ca80d3182603440068225049a09141258c09180a300c0a390b905a23d0c32e8d8f1ab6340c3288675024e059c153800907ea18da006c0d301c6305c0068c0f072e3cca006c0c3180201645fe81470186300402c8bfd01a6304c0688079181242e41ea81951e2200346258f211aea0dfc00882cb181a0ddc62f851b01620884080400d80f2302485c805917fa034c60983d5018630040ca80d11e2204a460a80e3182e061c60883eb010600346038377052a15bc28d81970b5904a61ea819502920e14094800d1895038e03c8c092172034c60980d10186300402c8bfd032a) (ReplayFast.packedGroup 6 0x30040758c13019200345da8011182a115c607838702ae01ba008c39102b201ba003c6771812001c6028277001a2ed411780110c461a6c6b2804f00aa0274103801306e5015600886230d36013c6048007180a09dc0068bb5000a08bc6b28057019e304c07683d506de004c04982cb1c6d013e0068c1f176900460068bb51812001c602822f000a03242298c15071202fc03740079812001c0678057027a0b642fe80110a4e4072008c0cf00ae04f416d8c0b000a02c475c8c0317f600345da815d0b09001e00280b1026e001c607845f08ce34cc2988222800f04dc09f8c09000a0324058800d176a001c31190cb18060744005c23f0435001e34d8137000a02c4006805708ba11940658d331d3a33dc11183d50a360dd2002c007181e0fb40028c13000e303c030800d176a01540278c05045e37c4067801118163a64603806b0a36195c6b286230016115c60a815d1ba1002e0068bb500aa013c602822f000a304c0678007181e01840088c0b1d32301c035851b0cae3594311806d181a002c5fe819917fe022422d844f018e08ac0eb406b8022302c0028c13000e303c0068bb500aa013c602844f182a339c09740118016001c03c8c0e80170014609806b000e303c0308055009e301413b800d176a08bc6f880cf0022301c04f8c0d00720e340368db70c4602140058d651822024c1f38e99059a302a04fc007181e0ccc0088c07011600146098007181e018402a80cf013e0df474c80c718160a54201409f800e18d2008c005182601ac0038c0f00aa013c6028277001a2ed41178df100a6020c78a8d810a3618940368c0d066638a4008406d80720e3489e400580da001c60783e100c200345da8055009e30141178df1019e001406b8e99180e028428d8ce9181a00e404f86ab0c4a363c03380d11acd027e0038c0f07c2028428d837d0656027c6088c17019e018400280d71d32301c2b1806b07320edc6ec846309ce3c1a050c09f1822305c0038c0f07c2033c030800501ae3a646038563009e30140e7806b00aa09dc0068bb5045e015c32b86590cc235bc354869504ae162c2da8419076e0e6c24b817d0141001604f8c11010a001c60783e100d6018402a804f180a09dc0068bb5045e37c406780a91e2a001429940a980aa013c60282771be2027c6088085001a2ed4029806b0c721ab460b8e4b0ce2001c60783e1045e0a8c28d8ce906fa040c606832b182a00e422b8d4d17fa05140548c00800b01ac02a804f180a09dc0068bb5045e37c40298057019e1c24382800505960b4c6a680d317f9035e6058079833a01e204fc007181e3a0428d804f000e303c02a809f181601ac60282771be22c6403c40bf801a05745da409f800e303c1f08061001a2ed402a804f180a08bc0678e99180e3a0428d80d70cae30346b280390c46264c1c7915280d7001c607806b1826027c0718c1707b60c4a035c055009e301413b8df1001a2ed4117806b017e048c6058007181e01841eb83d3182e311c60840e3819e001c6078061013e305c1ed8c111aee0f4402a804f180a09dc6f8800d176a08bc03580bf0246302c74c8204813f01540278c0504ee37c40068bb5045e01ac05f81231816001c6078061013e381205fc0071d1101ae33b800780d6013c60280071826027402a8277001a2ed41178df11dd60e2460a9135017e013c08040d18596015c067813f024a385205fc007182600345da80551be2013c6028277045e02740368c171dd60e0c606820b0cc21a5484f8c1107be3fc40cb85611c49027628e805880d70f64608800718260f8c0068bb500d60e0c8a290d3082d01ae0038c1300aa013c6028277001a2ed41178df118ce01660368c16800f0dac02a804f180a09dc0068bb5045e37c4067912d020a0e1c1ea8c17000e301c0458295018e01745fe806b0e260162035c19d013a302a003c04f180a00345da8055045e09dc1ea8df1070e3bac28d912d182e0dac08281cf000e302c14d806b013a2ff47138089011a2ffc60883310c2a114c836816f0ac2199c355825702fa0e7204ec29b019e06645ff80891e3e031a035c04f180a020c1ea800d176a0e1c02a8277045e37c402cc0531b81001e0278c05039e0f540068bb5070e01540278c0504ee08bc02c80930cc235943118993000e38ca02cc04f059a3012027c00d176a01546f8805904e60a6460b8291180e013c60980bf181e0e1c0358c03053a449479e8c0d007208e4006809d176902fe0278c1300b20a446038299182e09cc06280551be200345da90bd0a6230347408039071a30440718148813b04a431486791d1501ae01b823504c636a4035404f80b20a446038083052e302c14c8c1704e601540068bb5009e303c2988e2f1d020cf460883db0ac6027411f8f4f059610b416c8bfd033a186a04ecc071be200345da8c03046a198a027c0590522301c041829718160a6460b827300aa37c40068bb500a60f7404e80bf18223fc419a83c319be158485783631b86013c31b8c030cd2095205fc0590522301c14c8c1700aa37c414e8563017e089411f8e12817f01641488c070532305c2b1809d00aa37c414e80bf1e7a384a04ec0590522301c13980551be200345da8c0d00720e0c07180d118220274311823900d5038e6f8800d176a089411f806b180618a413190ce81a300345da8c0d0706))))) (q (q (q (ReplayFast.packedGroup 6 0x10f202ac4250bc239e4222846b068a3f82029c2bd03da441c1298f55031a0b22027c42321ed00e62bf85b8806f094c8754035875215e2009c0970162037c68a825c802325f425a8fba801f2f047e6400d878e002e17583cc801317642e882e4800f2f6c0a7815d02a9001622684591a65000e2d485b107d615e2000c0090596002c602800717fa000400280031a0e300c6848c07055e33e2001c00d000600040078004801300340018001000a0024007cc0901da09ec02c400980163014000800717fa001405680ab001a2ed402b8191001e302c0048c071a120a046018c171a0e074411d853b05aa0042004c00f1816002c6028009000e2ff40068bb5000630040a280050192015c0ec8e5917fe364401a8037180608ec0fa400f800a03ac609800b180a00240038bfd001a2ed40018c01028a000405380a301920a1c3228c1700ce188c3e68f048017000402b8283181603840038bfd05a2000413e8c07000a09dc6048009001a2ed40018c01028a03246c88039006e303479a8c02801300345da853f000200345da8009181609e41438c09036e305a004c001014e00345da800f001233ea001c001014e00140068bb501ce302413b8279180a302c001800f046a00246014003800200140738c0904f2302c13a8c0704f6305c13b8c05014600345da8003000a3a740068bb501ce30240058c0f070e001c5fe80c90ae1002e0008279181609d4603827b182e09dc60280a3000e2ff400280c9015600345da805719a60b5416e814b0c12000e8a886228003001c5fe8005019200345da8001014a002c00180551d39002e0318c09001a2ed4117800b1809000e000800d00c600140768013182230040278c0f000e2ff45da806b180a000c311863b1aca3a0428d914f0dd1004e0038bfd001a0f6c0094003980201ac602800717fa00345da814500c600140768c0900a600040278c0f0192019c0348003181a33a428d8eef1a061ba2035c001009e303c00280b11d2e001c5fe800d176a05140318c09000a03240d1400b80c63024000800d176a002c8934063800202940038bfd000a03240068bb501d6304c02ac0551a41014e000804f181e0b2c0298c0500c60f5c1e9819e80c7001c5fe8005001a2ed46098e9d01d6300436f8c0880a700140068bb500a6300c02a8c131d3a03ac6008c09046a018a02ac04f181e00345da83d7182e14f406c4053800a02c40278e83181d013e0038bfd000a00341ea83dd18263a74009c077182d002e0e880050162089410e8e830a5a3dd46074009800a02c40e88225043a17ec05680ab001a2ed402b82d5066e08e460680ef1811000600280ad015600345da805700120004602800b044a003c16a82dd047208dc6048c0303a2004602780ef1819003e112800717fa001406480b1001a2ed41108d47180608d460480eb01ce14c46098c011c7e303a005c00717fa00345da814b0016001c5fe819917fe002402b8e58801700240008c05001e001c5fe8005019200345da80531a9a000c01b8d6d18060b2c005400f80ae02040704001801a2ed40038bfd0296002400080130c4500060968005019200345da80670022000400740138c76001c5fe80571bfa0382008c005000e2ff40ca8c011d3a03240068bb500de33dc06a400f801e30240038bfd001a2dec5da400f800e2ff400280c9001a2ed40738c01032a197a004c00717fa001406480b3001a2ed40298c0b033a003c60480eb01ce304c6008145001230141698d5f0022300a004c00717fa00345da8005001e30240738c01028a004c60580c91a0e300c01b80550e06019c0048e6c80ab00345da8d07180600dc002800717fa039c600814501d6304c0ce80c900a608946a28cf903b6301c64886250895003e009800d176a003c11a822f00d6300c0e88c04801f0014064800d176a014c0038bfd1816067402a8d811b1e35cc03c8c0505a601b40078c4880f3004c0068bb500f200dc601800b83a20014058800a80f3001c5fe8c0b033a00345da8053000a032402a863e80d300345da803900d101560098c0b000e2ff400280ad001a2ed402b8083010a00040048c071822015460181d3217e303403580690c4618ec0a58e3880db0b4c049406b800a02c40068bb5044a08bc10d8c0480d30014064800d176a015c067806d00ce3a740a64055981600345da800717fa052c0068bb50012001c5fe819d000a032416780548027004c6054055824e35848654013802602045ff8057019e0602009c00717fa06740068bb50596004c30d8c08809f074419b4013800a03240068bb500a6001c5fe819d1b0235cc1658057019e039c6008d6b1e45004600886bb1b0235b43118d8f0006003c84e8069041a30341c3851b19ce303a008c00501d6304c0038bfd019200345da80830012301c0938f351a063034313909c800f00140068bb5000e039c6008157009e30140068bb50462013c60280111aca004c1658d67180e17f4002800701ce30040758c13016200345da908521aa07242268093182a028c6b1404f801a2ed4002800701ce300400982db18160334603819104324212009c005000e039c006812a80232fec002800d176a001c0088c05032217e431180e7180203ac60980c9015a02ac02b839102b205fc84e8c03181a341c0e882d9066d0046311800d176a08c4002800701ce) (q (ReplayFast.packedGroup 6 0x1c7439487251a2211cc12b417f8042005408b8bb8804b0acc02f805b004a0a8416783130efa093c02d817f00be017416d82d902aa1112189c05b02fe017c02e82dd05ca093c16c844502aa1edc3c842d9804616ea167c0250542008400a82d9022d0a8601282cf05420b845dc846b1dfa3c04172831285bb1d9c17f871885430b3c01282a1017602b439e81c71e010b3e01282b300be016c167877d049e079416e82e105b50b76084805f00ba0b8c3e48ef7102a0c2c85480610f4a03cc33d8ccf0c1a183c2f3857d05b90b3e00f802500be017417082cf08f20b9418982ff0f220b8c77b830b0e0e1ea2189c05f00ba1c8c1718ef706161c1c3a042e585f20bcc38f42cf85c2007c392847d059e0be43d74025a14a0b9402e805b062605cc2358025059e1ebc1798796859f017c02e82e31dee0c2c38387d8804b009400f82b316860c4c02d805d004a05cc235805f049e36bc167805f003e0b9402e832b05c63bdc18587070f521fcc0888760865712c43a382f30e850c4e01282b300c2017c02e805b092a001c38c8725049e36bc02c402580ba016c18880250e4a3c042728006804b0c44159806100be017402d802500b2001c1958718804b0c4405e80ad004a0054011846b0e2a0b3c1b28fa50972091412d8f8d215e15f42728312865736bc127431386220ca4780830b09863cfa188c05d00b6070c0b642e58fde12d43ae42cf80c2016c5e78c87190a0e0c5e942b3859e08943d282e505de0acc18787ba859f0c0418882cf0386017402d82d31e3605b2167c2cf05ee0c4c17e879086270bf44018ef706161ea45338706859f0b3c18882e1890a0662167c2d900c2017416782e086230bf438f41a78e7a1cec3a081a70e690c3e190880285c30bdc17042e5802a008c0fa42e18f760c0439142b3856608c477c42dd9f32202a16dd00b0f490b6624782d380ba016c0e1817485a3042409542cf8bfa1daa159c05b1df208a4153c22d17c50a9648c82a385e6240a029c6bd0d8a1a14337868300a50a862429014852f15cc2bc829521a9034e069831d1c790a461b4903c851b25745b884b512e90a2e47684b113f90a264f58a1a831306245f7418f85e62aca0c4cbbf031e0624610426b8cde09aa143cbad16562dda142c09100010a0e24d83e920e90a063ac875b0b021d8a13fc18d088509f62198431006509ee0d284ea84f330e4631851884ef17c43a44275895e12dc88742738826171a133cf7d174d068e66c81ff05c905f60d1895309622d6201dc17d0c5a00ea132cca9187a099465742639a5a394c809425d896e228a12bc00118fa099463f425598660002125ca0913fe0bc442e418381d6106a02bc057070a049207bc18301ee1102122c3cb1e4e0f1a11fc5c1215d08f62538970847708ec2778d5c846b08d44aa423b89de1fc211ac4a912e108be1d48e42845743dc2eb8e64844f12ac53d421f9a6a2da210bc42302b6084e2118ecb090a059c0c68333087d06ae0d58184841b337c2b9420b945a082625588fe840f12ac4d2420590e222dc4b3810b14e107be43184b51039078e255891483b722d425a883483b322ec0ebc4ab1069074e40e84ab10c9041e09c8106839f0054010805b0f4107362d08e42839702dc81485fd1ab23b8a0e4c4ab173506ee2558a7e837306e4885810d021629ba0dcc8b5106a044443741b79fde2a2a0d7c2ff119106b657e84b1125d06a658484b11269068e25784b712f506867da8966833f12d47d7419d9bee3b4c6c983ce833714dc17441998bde1cba0cbc1a9126d06565178479144d064e52582f3155d064625b8968831b044c08a80328253179c0944187874a448a0bfc1c3218905f61ea8cf082df021c6e3416b89fe435a0b3c48521e1058e21190ee82bb0bcc821415b85823fa20acc28b1d5d013608b811b009a3a120abc1bb065101260248335078a0d8a0aac5d31e91016602c847107120e141c08bf280b301640aa838f07162fda0aaccbf07222fc202cc0591981054e2cb8f52820b160c082414f82f2128a09ec13d1509053610c81e28297084410a85ac829301ac1b14147864e171a0a2c42700d640ea09ec4b914f212ac488412f8992131c68f86150b320714194405980b2331a096c36500920f2a095c50b1dd203ca094c4f30b0e1482093c59d1c8503fe07f82c4824b13bc7bf851f1e31048e2bc8573052a16c2082cef30b71015e2c18056820713a46c640d581aa099c60e41019c8e30e2079c2bd059103be2298cf481cf0b9c17482970185038e14b822281c312c447a40db83da1afc33e85cd0a15036601a85d71ccd035e21283a921fa1112009c4f7006a03c43e181d3008e004a069c4d70b31033e06780d313b103560478267191e09a464940d39d82033c1a389ce81a309a41328ca6819f3d0476040cd97ae0334086811110d50336457810b14d5032e06d80988193160481a40bf8b223d4a054c16305c5029e1299012814b05ac17140a3837e34c2050c211062a413a04fc5670d160c1204ec03104b6098414a88e88127140c01a4041808201ea042cfcb0a15020e0d887ec81030fec2dc40798b22185a03bc5951c1d01be1ac84448097012c020817280db12d449d406b805e007408b406980d2313c0a98bd880d3050c0a58bd280cf0bf443640638ba6176c173405988e20e345fc405789de) (ReplayFast.packedGroup 6 0x134625b8fda86c73b9c0358362894312844a984a912dd128625b84ab169d127e53084b71225126e24d82f3206d126e51a82ff11091266242839c892f2414254890888f712a448f4475896e12ac55c446788ce0bcc17c883a88e30b64194446d85e63f42233c99d05fe20f2232c42309460edc267893688c312dc55d445985e629ca22bc4b111bd112e491844789622b92221c2f3136510f608d8000886f12d42598952886712d425688e6886312d4256897e885b12d47df41d183a208720cfc19f1f72241a214c5d901cd105e21783de87ff0d541ff4411885210260f981f10065101e4ea84b711c5101625988e08807030405782b6880327b425689e287ff13d41ae83a4850f11e414343f5831a395a1f7c4f716790f9e0d884d887c3164c69c4135862e04d21efc5fd211d05ce021817287bb121402743db8822102406343d98966253a1ebcd1d16790f561858d2a87a72a6417f88d28187018c06143d187d20ee20f0c1e10aed0f360b88175007e33921ddc48f1b3d0ee621290fc803f17fc1dc8301003e212a1dcd11510d10ede21285dc874b0b3c1984135826a0b8a1cec39d088210fc1a8818c873b109c167818d06b2111a1cdc4b7095225621b1c16306c50e668768440850711cc141436386c638b21c1c42507050e361f88f5287130abc1944131858604c21c1cfcf1b690dde08480f286eb12c44c04373862e04d41e04371923212dc554405b81ee2ad44a28371128a0a94255805b16450a964a284b5163903de15282f306d203dc152434f896e291207bc2f305f20d3c481886101ee0dd21a7c2f3148e12d448142a586de2464152838301ee0d3a165c919054b12d455542a3890238b202dc0f700b5073e1298f6a83270c346678d2681ef10940e1848f01ee13ac2518c6507523e72064c2530191054e2c0903c8047073c69a802280c33af41304023804601841c28b2c825f0ad4692406180462514255838880b7227c1788a5280470ddc011805b025e064c16580bf00c212c457d8a0d02a6292c59484ef03da014c285406180460c643f680bf128623c44a0874b127601842f1838f06e6335a0c9c05b054a12c40c9414f8726053a097c05b0956129449e405b80460a8c02d838d025d016e02d84bd15590a8e01182a3025e3b843aa42a3873212ac151439989562462097c12f1ea50dde1bb8b25072f12c449f438f89a2134c169832a86ef29343ea8023039e0ddc0e1848f0992131c27582d308260cf41944385896225121b4c9030962292a05dc345086d01e6129903480bb01e405d805c8047073c69a802306d20e142588b2d05e6292a1c2c02306d212ac1c484ab00b712f402d436985462512011c60706d20c647a983f109860e3c25884ab165a292c3e98b2105fa134c4e682ff00460e141948391855e0aa406343859ea60fc40df8385018d0e3e261893d094a133449d436986de12f41b4438d897a1f3a1c4c4bd16450e1618c85a70aad0e0e51382ff10e90e06630861686ef0bfc44d4375895629221b9c945104611f449e437189622cb21b7c91909622aba1b6c2531c9d0da648c834f89562ab2037c06f05b90d3626a80c6868f0bc44d9433f85f60bd4513433d86320d9c18940d389aa034a19dc4c705a50cde0e280c6866b037404c427d894a2922003c00704f909fe003827e8427001c1094217800e085a0acc00702b10636003818c8397001c0e5412f800e04ba155c007055501de003807681a7001c0694333800e3b8a198c00720c50cbe0038e5a865b001c588432b800e32da18ec007210d0c4e003831c8623001c84d430f800e1662172c00718850b86003908a85bf001c20342dd800e40a216dc0071c910b660038e0485a7001c68f40c7800e031a019c00700650b3e0038cca85670d344494283894e12cc58741cf839e095e14182568543272c5234283896a12b449e426ba036292a12bcb17096224e2093c3a9024d073e25e806c834f001c05f83191ea640b42cd85bf0b820ca48248c2682a72c9c0a98aae83330bfc179887482ff091404b801d19f904b627e9094817b02f462b406d80da2c54255893880db129c03641199caa40f205ec26b0d8902ee14981e10506433202ece2100ba42aa056c35d1882111204dc09b0f6a011c0784069875200d42bb84fd05bd018648181ed127d017e003853880bb1404286405b85e62922012c12d1a29008e44c84bd114100861a8843e803f27c417f89a8800f007c3c18006803f0464003401587fa01a2003c0150042008c08b805b0046018402f805d000e1c7c3db8ef702aa42a42fe801f08d611a2003c0150042008c08b82ff0046001c02f805d05ca3c040128790803f017c02e801f05c60c2c00382b1004601840d385fb0a8215f479f405b8f4a008c39e800700be0174780832505c637fa012c32505c5007e00f802382fe008c1708007061e3c3c3d8879a80473c6c188401f856602f2003c025000e007c05680150042045c23582b300be016c0118f0106521cf438f871906161edc856824f1dee069c2a381fc815b02ec05684e9038d007e00381990386007c170874e8333017402d8021002a05b478d82e1023d02f616e877c800f017402d8021002a02f40bf8117000e1cf205ec0bd02ff01740e782d3033102f615980bd015a017c02e805b0042005408b817f05ba1c54003824f012e))) (q (q (ReplayFast.packedGroup 6 0x1c062e384eb04f601de0e280768df72bac23c8ab28de32a1c23c8a508ddf293c23c8a828d3711b42b9c4b909b90f4603583d089bb170c179849686c33fe454542a98bfe22247c940438cea0d841548043049d0f9675e90cd210a0ca2172c4bd05c90ebe26e84a9095e25a21b0cd13203e15cc1b0412387522f74091869b07ca0912172c0f109ee407c68986e90b4a0ebc12d82e48dd738ac82b8c5e8b7f16fc66f8e5c84db08cc136423fa10a08fa0d6d11f03591ba68578e5d04b6031469c458f8b1e33ac64f43d987b21014860843685230a442cc46dfa0a60ba21cacaff072a2c12342c59d215d168e2d285a3018d0c2615f83088b4f0c6c2d34235846a12dc342462d91b612c44cb44df89be18b21c5ce7307151b7625288e48c6718cc25584b513b91b664f784b111d51aee4f284b511d5184e1d487c48b13162430946b78962206235ac98709622ea2292c525096212944b746b385be0f2a358c98b09622eb2357c8fd0962287a356c98309622e7a34bc985096e2d821fdc4b712890fde50884a914310efe33a80c5077d084610782110ce9001e0038032853330a462d80008447088c0718298878f336c0ff8616875f007400d85a50b46096c1d78578875b0fdc1fd40459f2201141758097078e02cc7c5439b98560e6a04ec01701390a0e04b80dd0d4501b6141806c800f001c1d6409d80560d94849405f80be0274019429385360a4c2ba452189da0a5201cc7bf007110c62778520834310c40d0459b8b3612d434b46ab8d5612d42558a1280d3423486680688a7314e4494405d8b220172355c8f5094e23da354c85b0962206a353c25102f20362352cc6521fd1a8e82882728d432dfc25a89848d2f129c4b9414181aa05045dd41c98392263a155c1c1098201dc155467b9d0219ec018869685672254159889a8d3f123473f466981da031a31ecb830c7a2c0a280c501013b0274334469b816202cc2d846978a0219e21d6c3ad068508f611e8b6d095625922b9c3ad000e3c0a14ac579052a15ca34ac8350962231a348c4ad104d1a3e25888c88d1712c45a6468589562d4233dc37d1c523a0406281e08cf341642b94673805e19ca33bc52d0ae919d612d80028ce70eb47814671967212d42538828820b179c0824669874e15e2333c6bf1b09198e2b1817d16a640cc5ae44e187fa138232fc5810521060e32d81828463197c11b8231194919865db823109fd197e5f4822917d919761f184188cb7031405982b68cb3131426082d28caf27a425588ea8cab0b642e346539d0238a472e43bf9a72048a1dec3bd077e320a2c7c58f02590fee44e889307f622621fbc3f7118a0fe44524651930e12ac5cb464f815602dc15b464d81820ca21fbc3f707fa229a172c0f105ca380a001c0030ae9192e40c84b510890a5614a825a8c9315d42bb808d00bd191e0c58c3f1035191646d84b51329190e4c384b51705030605880c1038d08e611c82370462328a320cbe717d20dfc5f242918522315a31fc0eb1be918f61298a16847b12d411e463b851e16b2143cb2b050e2c6a141c4b9050501b659c847f00d90cbe197863985ba204a1c5c38b126514ce3a68752832312bc254819087170d5c5bc8f91008e025c05980df076a345a02bc0570716439a1cdc39b0a66251a2cdc96709562dba24bc497096e166a0ddc1bb122d18de31b8909094e241a31bc4b51d6518d648b84b514e118ce47284a711c5046635f86d102321fea318c79d0eae12ac3fc462f895612a44a5462d93ae12dc473462b91ce12ac4f3462980462952313cad5096a24b2312cd4b012e103c27542998532185a311c92109562b5a30fc7e5126639940898115065d16662cc84ad096a25e230ec30d1ed1183e084860e8c371214716417f8912398c20684b9038205fc1cf46198f3a1f72309cb89095625d2113c22712250aae15585c68c1f0d1473a460989e244422f7c4b1096a22b22eac4ab1171174e1a990668b9b094c2c390348b970ff401c426384a6098a1a6c4d7069914de25a85368b8711d470444dd89ba25222ddc3e91a7916de20683ce8b53090c88d431da23a0c722cdc4ab14b10f461dc83d107610d2e1a5834911450a1e2ff82868b332dd425889608b272eac2568b848b1b1c5c255872c8b172e3c25284ab12fd162625284b112d516162c284b5094e247a2c2cac7095624722bdc92309562b622b8c8ef0962281a2b7cae90962249a21cc47908fe10e22b5c927096a2b3a2b1cff316ad14ee17b853a8ac338f426a83128a830bfc43b453f917e12c4416453b9f2a28d229cc4ab15bd14de25988248a6b0bcc230453389562cfa297c52f095a12d44bb452f96e612c44af44dd894a252a1ecc4dd0fce0f62294c5291f52241a294c4b51f55146e28d89610966254228dc4b5096e2d1221bc4370a3505de0e181768a4b25ec2558b8a8a4724a417989128a3f147c4b184b116ed147e25684b512f514760bb80f502e9146e5a384b712c513fe62a8c23177a326226ec7e712bd11b6236846189ba12c423044e989d2259c259895689d312d425b8b4a89cf21e425a881e885b10b456484b11239137e25884af11c1137648d84af1241101e20384dd09be0bcc48344df896e0bcc52b44dd896a12cc1798904880f101c55b84b71239101e25a84b31235101620384b5080910ce2198b4313bd) (ReplayFast.packedGroup 6 0xc641e041af835e049401f826105da14d410a8319209d0bb6130803f05da2d5469686f7079a2d02176c261007e134425b8d2d11f21bdc0f68666835f098401f81af05da12dc17f882a835f12bc1a54125807e010c4a6812509d104c60d78a8a824b00fc21f812508f2225a092c26108ce10fc235813105e600fc2208b5905da2aec3ef80a102ce04dc1b583ed01460494063837316a913a601f8b5c89432a2c23c8a5488cf10fc2338479007e225a233c44104c204c401f82ed05e62aec22fc54b1d7d110601f822504e910fe01f8b5d04c204c4112803f1cee1bdc13a83cd87be1afc1e684b1075e0d8c47943cd8d7e283c5a6836381b6183c640434b85da12c417f882485db0bfc4524261807e3f42098cb41007f00fc098857308be0982159c1c3026e12241e68d9e807f04c4159803f0ae50ace09885730a9609760ef802e8483125c17e82ff03472064255884682e314dc12e88268263010c1b184b90a520bfc338407186960aca01fc1c30bfa12240b886c9034600fc12082ed0262047a017c1c3091205c4364802f00e2047a1b1c48106c510de38489a088530c2c14e87da884f12dc51444178c2a0ca2202c229019d0ffe7b1846706023d921f1c2f30c4d05262208399029210fa19ec2730b8e102c19e43e1884a19ca017c02f082d0f7e252862e87b3175c2dd4021884e00821e8c1bf06510efe1298a3c870312e42c7435d864e1c02172cb0119290a3e0b385311a5d056e3ce84251d0a056c1ff427f8846121413f41df9d7e11da0b6c1090f71057e27b857907c242ba0acc5d7085103161c0863b0c9901b6427813c808717fc34d8043029a01b418c85f71ea60e340ac80c502be11ac0ef816705ca14f4827415f88d611bc09b8d37209e018c234814b1f91031634d806d1ea617042a181590d36053423580430bfe03141e985ff0d36010c0a68159018a150c23582e4818b150c237855101890566261806d82da053423580430d3601b40ac828f077e0d740af83d086ab108c1aa83df065d0f46201865b09b10d7634d806d029a11ac147854307a50cbe1ae8355065d0a3e0a6806d08d61a6c147854705c90efe33c90fe85cb108c0b3906b06aa10fa147c043029a0564036816d08d61a6c147840305c90a3e34d806d0a863afa0acc06d02da0534235869b0c7205640afc54707a505660a6846b0d360a3c327863f0cb613ac0ac832505c62e1c220839902bd0a3e0a6846b0cfd01b60a685ff051e01b4237428f968205340b6846b051e0ac4157865d1b3d0a3e0a6846b02da0a3c2a1863f1b3d0a3e1ec814d08d605b42e28d9e82db05b40a6846b00861a6c14783bf03bf1c9c21183d303be10fa1dfc28f02da010c34d8ee702c60a8c23b8117004e077a147c16d029a11ac021869b20aa0a3c172c1670bb23e7c87f428f9d7e151c22f416d82da2d042a8869b029a11ac0d1806d897201b20d1c1c309d60f8c20c80e50146397c127416d96821a6c0a6846b05ca070c20284ea829b05b42a184f50346010c34d85ff211205342a3864f051e0ffc786428f851e2d0213cc0fb04f10a3e261816d0346010c2a1829d0bfe198c147869b02da13d40d18043211205342a1854705da0a743278f8f07fe0f4425084972066213a176c3bb01d61972147c04302da150c0d1829d0a3610dc81984e882db068c021869b02da0efc18c85f71ea60a3c1c0416d83460ac426f869b05da11dc0b6467f864e4362176c1a300861a6c1768043034605b431c829d0bfe198c0d1816d0c720ac426f4639877603ac1f18e1a89471464485800885db3d4c14785c118c10b3e37684a283bf13d41ff81df0299068e31c85430bfe151c786863900861bac176867f06ba0d5434d804309ea17ec82a861905ba0edc0d18185029a063401982cf1bc51bae31c85430bfe151c3758f0c87a30f4473a46eb8d3618e42a382ed0086117c33fc69b09ea077c0a683ff0f3a125c76d8c2e88bf070c24783bb080b04dc1e642ed8c72151c130c40505fa14a20ffc44909d50536160814c83bf17ec0ff8d1904c2336c03081df0cfe117c176463982da010c34d8639077e0c642fb832908ee03041c0855107a6114c73782e30ac70b0410e43bf808618e43758715077e1bf43108fd102fa158c5ae85810b720bfc1d647158dd6154426f47138bfa108c229842908c91bae31c816d08ee1a6a33cc6ed1d0918e634d8ebf02d9137e7e882fd09bd176621184850bfa04dc81543d3884639a41cc83d288ef3b9c0b1842309020f4e03583df022d08fe17f899e815302a4127416d847e2d02062cedd026e41c42ec82c30a3209e4062832902da0c641e940c5837e0c8c827821d1e2e031484043d39a7e1baa11fc4b9073505c60e18489026e05c2054c0a90651010e078823f00850efe73b8d2d07a5010e0218b4085cb425c23b911308e6445a137c5fd203a39ba033c06710a1010e02180f1047f1a6c27b835d223a0d5431c404389ee03c488e869b047e15442a38042847f17fc11f80f1097209ba11fc4f701e23b7433c823f097241e2021c2e5203e084402183be84df13dc2ae901f0dd2167c2d08d3904b615e2136c26d04dd1c0e2588a828a7714ec38147059eee3d744d34195832a0bf41798704832b32ac17b81948e130bdc5144705937611e44d94207840e237219dc4c906751c0e4e082f31359)) (q (ReplayFast.packedGroup 6 0x5fe1d783df0d1501be2fb8319071a0e0c26980230722061c03780a9041e0e72042c1ed04e2021433685c91ebd04e62fe81631dce045c161813905d2085423b40db8d7e036c7eb8c808233122408c817e82d30b041b9404b80963afc24c82c1043234ba025c423090a04dc2fe8023009636d20b2ca950279041e217810680df0ca40b4816500c601bc173427f85820ba20b9c137090a059c2ad828f06f20b0416e827f031a05ca033c06706020bfc4d643a588660bf40cf41fb8052005c0fd436181460d84234437b814204dc242816701460dec196436186f6031a16fc4fd074a204c2ed83988527067c17f81bb8bde06c6348882a82a719c417f8636822306c4149831e8127141c07b40498126054c17980490222130c2668a728223128425c81ba8127054c17985e502220f8c04986030dee1afc3688a73084a0f3409e8fe1068a39d487e83931c9e0fb425883be8127130c1f1815305e6012408882a906ce245c0dd84b1030e10941b083f507760aac0498259097e0b7a1f1c15305e6067c1f1815305e612f431b43e382a60bcc024863484f7168c7f641cd875243fa0a9c153037a13340a9804915de12c449641538986054c024892d09562b8a0a9c0490222054c0e6827b0557123c1dd8f9d21fd09ee25e82a8839b01240e6420d896a28aa0e6c4bd07c628e20a9c111075212f41548a3907c6123c87f4119881a398c13d82aa80af123c275404982320bcc024805714e5046602b80490379015e02b811908d6044421f80490bc2054c179813d039a070c1dd8e6307e6411411341cd82a60bcc17c804903a5054e08c811102a611ac0e18e6300ae10fc1dd83f30092178410581cd0a7212ac20e8581124d073656e8a0515be07b427c41538092054a02bc11908d6044421f80490a0e0d9c1ae820d05e60be40e983bb01ee073421c80570956243c0b5c4c502d6126221cc4ab1225073653d84c50546015c16f8cdf039a29da106c111087e0464235836706ba01242f0850702a60eec07b843907e614e42558057083a24942be82a309fa083221ccadf00ae131424c8adb02d705ac16f415382a612ac7ef820a82a73fec516411982a60464179843f0bc204f47f08363868a0a8a0a9c11905f20bcc17b8e770dea333c37e8621022210fc0248367040e17841b182270872074a08cc4d1087e044408c815307fe070c2478e63201a14ea08cc049087e134408c8e770dea333c37e86210bc211d2268c111087e17fc28384d107fe070c2478e630abd1346088843f06ce39dc37a8ccf0dfa188402485e106c611d629c820b08720bfc233c81f095621ea220c63705fa18ca08cc1111cee1bdc158840d1f5a15f46a18119061604f43ed9008887f012421bc58505e618da1b1c2b1081a171c380857d00ee11ac8088d4282db04f41798153937e04f2064c913096a29b2024c4370222141c25c80c905e60d8c09e816d084a015487e839302a611ac7428f9d0de20124890436382220ea421f416d85e6067a064c4370a0e05b421680c908d643fc74280f70df60e4c1a284790f822ba2064c4371cee1bdc064857082db110408841539cee1bdc37a86d102a605b2064c6d10d7e0d8c51a813d0192289221bc111086e0ffc23a870508ce1c142588f9711fd11d6206836b1b3e15f42358cd0886f10dc25c847505e604f40cf842500aa43f41c9854b08f611ac3778e85068a39f223dcf670e06243a23ac437097215c421684250ade015487e83930a96141c07b84750dee39dc23c8ae91f8e2b9a23ac6bf0da211d40f68c571b0a2bc223aca331f4e04f2233c2f705e6118625888dc886f044421b85070bfe0ea464f855a886f044430382b1086e0ea4230843f85e610fc0cf44618222181c158843708830ea4216843fa1fe0f342358fa0886f0d9c1b584bf00ee1654612440789de3ef21dfc3bf13f90fb6480825311d90f3621283a901ae3c0c1a2802d0a4214221aec40d06ba398a1d0c40d0b223b3426484c7025e0ab40634025875200921b5c40d097e3b8409785c7048a0e8416941bd8c4612c40de434b8c5612c436e41bd894a247a0b6c19314810446283811080ef06f403b4111879a0bcc23083cd07da008c0f2843706d60f341f6802302220bcc560816d158a169c688910282db0bcc1a58a01123617840b686e30e16101c21cc3bb07e616f4214860c82db0bcc06d840702da11d221bc2f312362afc5008aa100a7014c62b436b804604442a581f682230f341f6802303ca0d2c1798abd1542178c2778d8502561af4084836b02210f361e68fd087db12dc21b83ed05e624b423084bd08f510de1f6891709863f421f6c3ed05e60bf430382750972170a1f6c8ff05ee181c13a83cd8972125a1b9c20f1a5d0dae36d841f1cad0b4627e83308223246c0888ab684c30bf443041af94b60bf44eb41ad89de1b043658f891b09049621b82fd05e626d201fc9c505fa26c2011c023007e137a011c03f00862534092803f008606bc0d68261042a0c648278439004506b60d7812500860dac0d7846b007e3f440d68a0f16aa2bf40f684ef025604241ef8b411cf22d320d6c03f1fa206b425b88f8835b06bc235803f03da2d042688191035a13bc1688e7884c309840d78043024a008c23c803f1f6212dc7ee436b88f2008a1a5c2f30a8106be092803f035e12c426683ae85db) (ReplayFast.packedGroup 6 0x1e0c890fb1a52064427e85f10286064469484fd167a035469a811b00c2100c0c08ef50306196c2839085037644142d0852b1fea07f40aa83e71cce0d7c0e5800681ab064427e8d290be203540a1c2c104321b7a06acd35023634a40c884fd167a018428381f703f20c5418b8d1b030206ec882859f0a5607f40aa83e71cce10541af8007039600f47ad82310076322406a826502860eb201dc00118da31d463b8c7304aa00ea118c35f0b560a6420284fe8397141c1af81f700a20b6c0a883ad00e2072c65a41fd889a0b5a0fcc4fd0652030412d90f50ae9074e41c81eb10ad073664482c71775072e28381f7075a09c41188838837713f433b419180c21eb2004c3210aea16a40044085843a41bc32640618046141c0428061002e009c0c8873f0f4e1f2c3af81170216021c00b808b00520224871878d03fa06246368c5304aa0c0c1928c7083231e0c03080b70aaa02e42a681910b5a3d4c3c3419180c202340458191063203bc8468578832301842aa80b90a9a02dc046808b0b6215da062c17b14f902ee25a891480d33d4c18c838d018901860348061004602ec3c18023047a008c25c80bb8a0e00445b4854d085613341eb8599034214bc78183931f8d018603080850271018669a80231fce01a404280230d2a17f40118fd50d6a1094283806107061abc0d481ed0176094c73c8c6d08a6050c647406980d2130c0c881a3899a2da20c8c4c3004634d406bc4cd1fcd01a601180d700d206363c1817e804b138c012417f897208f2034c0110a9a155469485f116822da4091842b08a601a206bc17f010a008c06b847682ff008c0428d3501ae06342fe84231fce2d4c1d483d31e0643f42328453030e006484681cb064605446ed8df70795035e27e88130582035c2408ee700d60b7a06bc4fd1026176c2a6819102fe0b441ac80d71fcd05fe27e8379074e05fa0c8c54d16a506360c681db0f0606ea0c6c18d08ee34d434a418d8a9a13f440982c10d2a12e4240903f00420b7a0bfc3510685059e44a84ad11310216042808d010e009c00b80290112008c28381672142070c3af90e303fa062408f83b91da9059e04280b901560234043802b002e141c0b385550be21d2420d836507922d020b3c085004604de40284a50ffe1e743fa408582ce02140178135842a04d42fd81370912028414a405383da014a0b3c023010a3b24008411987fa439a07accb3196a0e1c32040a5891e0292042c45f0109036e2838556810b3b2c13b8507010a155a05dc4f103da109487e81a907260af4129850f1ee102160b4816706f20632026c19102fd008e05d804d00461e742c682ff0e8a12ac3cf4023809a005c01485ff0a0e02140fc80db00463b842af40db810a0e94042804d0f3a0a3a042c0850a0e013400b802903fa008c07a8601013a141c00b802903fa008c07a846b1b3e0fcc77081370986108c77382a31d7e04241a2821507821ecc697830b0572036c3c58789208a1e3a06dc1191a561c2c35f80db0ff604f208cc7ab1d4a204207ac507002e00a40fe8023013a141c00b802903fa070c043808b091e04dc2618ebf0d920f04185824d0e0e30fc3c74085810a02ee0268507002e00a40fe809d0045021602680b50f3a04dc75f82ed0bb1013602680850176054a036c8ed096a27ea026c04d010a141c036846b039a07dc01180210176108c0b18ee7098a0f4c312811705a203d467e81cb0d6502ee25c804c80db0734042804d00da0bfc18088dd095612e405d406d810a141c0e6811904e2074c7c785e11cee335c37b806d0d7e142c28884ed068a07dc01182910345074e042804d097a068e0d182fd03a509c60f69030839b01340428138809b01340428292809b0134539808505fe0734884420f8baa443a0e6c4a5036f12c4414419b90ce0c044d340bb934a0c04432405594ee3a8453d404d899a1094042805508d639e41cc80bb0bfa01ac02682dd05c203d4848819b01cd046608c88570602264208cc2fd05fe20e205dc42500aa11ac1cc8e79010a01ac02682dd01ea0f4c10a8fb280ab1094042850700aa07dc7c785e11cee1bdc35f8023079a01b4138903901b611844d34055810a02ec08c8e770dee1afc1e680550d520bfc14540559cee1bdc368842501b604f402a90fd072611ec727903d0a96094c2c08a40823302140db82ff0d1e20da05dc0850a0e008c0f283831f9e177c0fe802d022e02ec73a4085810a083c283804b088102a624781cd05550216054808508d602960e18d9f026e02843648ddb0149021610780a906c2141c02582eb1cee1bdc37e86ab0c6e1afc3108c81068a0e6c08c8b6b06e60a740424373900e1f6a042c5bd1ede02121b0c319071a13241c887da85d7083c283804b0b350a5666a836085230ea468a87c3052a006c175420f897202a6054820f0749018e09b8f53063234dc82780631f921a62147c34b05fa29ca138c62d05fa0a2a0b0ca870962244a0a5c0a1029502a6054820f16d211ac051c1370142028c26584cf018d02a610780a916d239dc37b86bf0bc208940b4819f04e207b40708161096a2852070c4ad01c109c65a08cd70a16166427683a90529052e18c834d037e0e22054c20f16d2083c0d085f7071e3d4c18c838d0afa134c1c88329037e168c0a5904b170e02a478181e507260a42107c5070095)))) (q (q (ReplayFast.packedGroup 6 0x16f414e85b90dfe1ae40478479095e12c42c5807f0366138203fc57d06520c5403f804316ce3444857407f8afa01fc4c4408f88f20ff473b86fd0c4216f414e84791cee1bfc35c8707218e1382037c4b1131e12c42a38119130901b6010822b082243da030c009000a0184258828d0b1224344c1806f05fe14fa030c3fd001200140308a91152611e473b86fd1d42188454685b90afa160409e84fd095e3f8c5ee8a5c80c300142588061042a0334036837b051901b60048005011e0bfc4164061801200140308ebf0519018625883fd000a018404782ff00da232a047c005130501b623c8ea080c3233c17f8bb2807713dc5ee4031884a13dc1db83e1015a0b72004c005001215140304009801200c42aa854f03ed00c676480bd0012023c0fb85151c8e35046948d0d0be200c4036811b00760c2c373831703fa0604174815105ba10cc0238661106620ac4118837105e0ff4082403b83ee145c03683291b06060c01d40bd8012023c6948323018207447fa40bb831208a427f40098012153c05d40098012023c764803186323d4c2f880690b4a03bc01840bb800a34d414640099d92023c69485f10012156405d8317017e10ac22980e702b2065c28c84cb0de602f480340bf9a52120c5b440bb9a52023c0048559090602ec19484a30806144c59e8181017e176c05e82cf16d102fe2f8905305cd02f61a9835b05b902ee0478d2901820c8c22980308013023c69485f10ab213dc05d8009062a07f4001867519b209fa004c5f10652196c67685a900122e1c1f240bb9a5217c406083230062000c33a844d1d79023e002855300c334a4241828c804b001414640239a0a3e0c7ec4005800a01840118507004a022400b8027010e1dfc3d381fb05f607ac39f808f03861d7c0c4811f0f3a3b52047c023000a04dc012c025011e0184159408f804a001403080230022141c0b9407f97ba0ea42eb85d107ca15da012c07f004a001401180bb14dd0096002802300fe245405e89ff00c226bc01280bf027a2a6c2788c9b0d7a1b14367866f0ad209b41c9808f01223b7c53140bf817a009405f85fb070212041ae40bf800a0184283855a817b01fc01180051fa901fe03f8005004602f417d81db00fe02f417d8005004602fc0848ee6817f21740f5889101e61a0436183630f7902f60118061000a1aec0028061004623ac429810b133607b44e380f30d021b0c1b18c8080ff0184002802300fe1b62042ca5305f6227a03fc2fb0d2901c654482fb118d009600280610a0e157a002cec9000a01fc2f88605091a1d4403f85f10c0a1234038802500fe17c43028071091a021203fc005002e34d4038850700c207ec0558075016e00a403f8549043a03d42e28ecf011a141c00b802b06ca021c1e4873080ff001476780050a0e005c05580b900c2156403881fb00ea02d432780f50a5a3d4c26c40718f0606ea036c4831a510096030850700e212d42d5802505f6240403680c3122500962838171103620844198025053e02f4418407180fe01c417d80bf104d01c6038850713f628ec061c529053e009405e813c817f141c42c817110c6222c0128053116100960c38024800b1e0c00240858ce20bec31b407f91660bec536407183d64462028c0e1142a12d447c403b879e2d02002cec90009001e49e84b5162d00166948007000a01842a482ad08a60c84018c5f101860b8a003cd2900c2141c2ac9101037634d400382fb033d001e6948d35000a018432d85070ab23bd40fb8031037600ec08d8403000e17c45b4842b08a601442d7844f11863cac853405185c60b9c0b78937031206c201dc11b0a0e0a242d580d503d208dc0da8c89178900c62f880c11a0a35c41928cf308060b9c17185490ac5001600380610a0e07dc69485f1000a0ca418c80310a9200ec69a81a502aa03d201dc07d1b26415a018c005000e34d40d280611ffe00c40ce807b00fa006400e80b303020ec43498b688063141c030855902360ca40fb80f50a4e397c16a81510ffa19c2002c00700c2141c0fb8d2901823d6c682825f00fe152469a811b020602fc07a8051010a006c01882c103ba00141b2833306fa1ff418c83170b66071c074812f007601c40a08c88817f01840608d0500fe152469480071a6a040c12f8f5b0a0e07dc32280bf01a2033c2d984cd034d040e6f982db0036087406640d19a5201fc0608d050206171a067c35f019e32b40688c3a817f046c0e6800104aa09a463d407f9a6a01fc69480611eb6141c0fb80f5086501fe6948d3500c2141c00385591a0a3d6c29685271ea606940288b3d00fe2da426786f3072616640d0865f0a3d014608d81e9046608dc6448bcc800f001c2a480610a0e07dc69a811b017e0ab42e08ef50b52078406682d307460eac19a835f00a20c8416e8fc2819b0c5c09d82e2817f064469a811b000e152433d80bf00c2141c0fb8d290be23ffc194830b062a06ec10f842b08a643540a190a701ce03d42ba8035126e00f47698d930afa08c401d80cd040a179c0d6870d0c2106960308432832306440d28d70832334a40308f5b0a0e07dc0c880f50375040e08181a507b506ee0308d35086506466948061000e15242f881558892050e699808481eb050c0aa40718a0e0d7c03880f50fed055611c82a717bd050e1198229046e2faa06ac27103a5) (q (ReplayFast.packedGroup 6 0x306400b808b005200cc62687750ef61e043b8876f0eca161c1fe8cbc80670adc0fa80f4805f1da438d82ff0efd009e0128553004e12e423b81530479009e0008027002e045c01780250aa600042a8911d017202dc2d9803308de125405a80ab010e02240e3872b03160a0464540338fca1862017c001004a447405c80b700573d4c2a885ac804b00140008733017202ac04680870056009c00b87a305fe0bec40487730aaa1e0c69a841b0fd204741b283c9021e0ef43f0401f853642ba005c00b0829003e1d28010800f123c03640018002001c00782b2803b0a0c00e835b1eae01a467e400f8002001c0b48135042600ba000c0070972003c0008241000e12e400380050002003c00f804d0881003e00384b9000e000409c8152801324342558a748003001c261800700660acc0048001000e003c038817e801f13d47738163084601ac19840018066001c15980070066002423b811b00fe018402f85fd00e212e404a811b0372003c03e802502a2127404c80010146021417d8065176e245204ac2b508261a8c0ff84f7052e023e1a0850c80bf17f42068e6303fe12e426284c108a60614169831102b202840ce83290bba0c54047906d058203b404a805e80c3001c23b811b00e206e4019800f0012071403080cb004a000405182fb1f82298a030c1c5081a018412284b906820ed41938f72814723ac04889da81430b0c083408f818e102c32a407f80e200cc2ae40718f06001a004c033000e00143c182b3001101a61b584bb0b82019e836832880c3103403b814680ab12041aa82a2809b1204027404b94fa12a45314035896e2d7a019c0070066151c0ef818c8067001c3c18005130600c40528138806312d45be402590ba22a408d81b901320a1441a400f80fe266a004c04d13e1001e003800f004a00cc004826b095a00c41504033860208fa004c2611081001e0198009004a003c52582ff1132151c75f8006806700240078005164900260048551006900260078009006a17dc18c8547029601a427b83ef04de0b040198896801300d42a88035004a003c2a3800914aa0bfc45084ad1d7e2c7a004c0350a8e0094007800900962944527858319a211f45338ebf10c1012e01a8547004a003c17f84b104ae3afc41140398c061bf43108038806b003c0028396804b003c0048b2d001e00241c2400f806a0094007804b00620e92025c19b05fa0bfc424400f801e154401280bd0069003e0128035001e00145ce8a8705fe23140a58547174228745d78ebf160e0a1c69686f70dea1b44667804b174e099c65c402580aa009401a84cd051d015602a8025001e1544266852480ab009401a800f000a0154158832b011d01560028374804b00d4033802500c20e9401a854300aa0a3a030c00500c212b44f082fd14d1019e01a800f004a019c0188070809713dc10883d5209d00960128551001e012c258898c8097003c0128035009605f4061851e8097003c2924025804a00d40258005011f12c429f82ff121901c6256840105fa29b2037c4f7024500d60048005006a2e7c0078bad011e01bc03880550021023e00480050a862e7a038c009000a15445cf406f80123f9a01ac009006a3f5202ac42b0bfa01bc38984530682056405682e0806b002401a82fb002200240188694806b002436c8009001e12c43588009000a15444c1402399b615b407e905e801f00240028023044a003c17e803503362a044fe828f00e2023c54585f7074a015426f408f853e0bf41128e7720661bf409e86210b7a409c1fc857d007606ba038c46b14ce01be742815b06a900d6011800f05fa0c04112800509620a3c01a85f7074a137c40e890d00ab01bc30f403585fa12c40478916801f008c0048005001e01c45cf80110b6a00247f38b53044a187c02a85fb00dd003e011800907fa12b405180a11692003c50b8a6f053e079c2de86e30cd64064128863d09ee00d2050c00900460ff4050842501461abc14f85bd0dc619f47ea81e716a606a41ab83770889028e11285b50abd02860048fe480ff27fc17d885c80df10940374055844a1572026ca9105f62332011c00900aa008c4f789a705fe21242198031842e3afa011c5fd006201542da80bd0a8e01fc18c838d0296133426b806907220a4c02683ef06520cbc0118eb480ff16d402a8031017a151c05f807f02d2028412d8b69014611ac26584cf065a16c40df8389215e0c2c3838a21174a2c2c131859280ff04c403f84550b06334205fc5b500aa00c405e85471d7e04c413a80bf0186229417f8fd08187151c75f83d308d60d5c75a80230996133c1c88807065102fe53982ff041d02f60028a8105fe22fc025828c80ff230417f8a82806301540048005173e035c5d880110a8e2e8c2c18fe716a63ad421185e70bfa00c487e86b5072613cc3f14055801216d402a86d908f210cc2fe80090696108c030806f029a0d5c786406f9f9e3fda030c0050096007a019c501006610241ad80f080ab0ff4004806100aa3d4c2be8547094a12c403784790b721b9437c8d2d099a25b2037c4cd1fc9015603083fd0012151c25284b1095e01bc7ea8479122e16d473b8ea100aa1bf437a8a5f0c42333c2dc8e6b02c901be25784ad0a8e002403782ff011e01fc5c088d307ba2d8a03fc4791a5a1bf403f86210b9501fe1fe86fd0c42) (ReplayFast.packedGroup 6 0xce40e84b10956219c25c88648053153c2a88062802f12e400b402385de29f200ec4b515a9005e2a880290046022426084c30a86196400b80670065005e0118029003a153c2a18081098619643518099002e02240d5804b000202b4194807f0616022c30880910e1613cc36885670aca0e5412983f681232d945cb8b0d130e288c048817b185900a600e8532802f025c2a1854f0986005c014801d0046027c0fa8042813f203440b8587101d025e2a78023012e02dc19d8543013e020205bc01d008617147238247011200041ff80570202418204bc57d012e00ce00e80430066145c2e3854f09c60a8c0808177008d025e01180890afa09cc2a785c70816150c040800106520c4c04b80ad0b0e27cc1778af6815b00044fb409f8392161c3284097827a161c54f401d881a007426484c71dc20c44044801d0b82105a00ec0230112150c00e8089081a008c1cf854307960fa425f8ee105a6171c3518470811315440e1854f008f027c0564023a23a008c2068047016e0c9c023c04709ee008c0448d8301ba14641ad80968113008c20684f71962447404480bd098a031a05ec2b5008f008c20684eb09ee32c488e85050aa2011c24484c5033a19a2023c02309ee011c2068519078a32c4275857903fe114486a4047804610342a884eb0a2e16dc023905b03e902de03b85c6811f22a47c08834804712e427b80230a32023c834402389ee447425c85bf1962008c24084c509820cdc27540238972057c28b8edd004501be69a801080c304fc0378060813f04fc030406f813e2a442a88a43153a000451b80c9153e027c54880bd027e092c2a380810c3a029c385813d0d0e0c1c05b806f018902f609f80bf013e2a440008a3701922a7c05e8a43061a154454e83f90a8e0414040409f816e027c0008a3701922a7c52184ab14fa12dc02880bc813f000451b80c9153e290c18682bf027a41dc278809f0b02161c54e854b0101029e12980a68193130c06440a7857e17ac279857f014e3f4c04f40c981922a22067c00121f2231a066c001067e26ca065c001009221fa064c4b1016d030e0008049110d02fe03a8a52817b00045618a62817306e421e406180020ffc628800107fe0182015c001005502de05b82f105f2245205bc00112560bfc47f40b5821a042c51540ad80020ffc437815d110d02862ce85a70be60282054c0a9019102ae000853a8153127c054802f151d02a61ab80a90026089a054c0a902c20d5c742848f014502a60b080a307160d5c2478115004202967c880971f360032051c00109350286342812d08b6435204ac4b5136d0096544802513dd02362f1807e81170fc430a906c80a30ea4186808b0afa15dc1288d271b4643aa01bc2530b020c1404f868d0b921c447434011806e004428f4037806e15f40d181a116822da42c185810a5e08bc2cc4037800200dc14681a3034210b4046859900a224c42f4830d039d023600081a303422da42168b411262022e2f4830d0c161c2c34390eb0d4e0c1a01bc001085a068c0d085e916d22d040288931061a022c305870b0d0e43ac183803704a205e406c859881172d045b4819f03460684000842d0afa00ec2cc85810a3e1544177843280230044146808b0aa210ca045c001085a0bbc0cf4011833e00040248011000210b41778555086502261d18deb1cb902064c2808109622e8a042c0d30b2204ba040c081172a12ac4c24081952e000457986970d4202a417888d080ff17ac2f38af880e3006c86d406b800201c403f806b05e60dc2035c06b00fe0fec589407f80d6000402d807f000201c404082f30595020603f806b054901fe035807107ba01d6000819900022ad4178889e80e3240c1a7806b14a6000407b8a2705ee267c17c886106d21e6400384b5148d01ae000807100d615344cf833f1d922182035c00100e201ac5278075133e0cfc430807f149617b452a85830102409c4fc408186721b8203fc071000201ac03a899f067e2184513808120ba01fa040c06b149e29542c18f7f0e1a1c3c3658621040640bc04084ed027a2914091827c80eb154c5268075149e000451380850d7a3c2c1a280891496240c25a869f148d0226258890280e300043c18ec91a6a01c4178816680e301c455740878002021c17d8346810f000443a82ef108102162c185e9199e1b1c7b482cd086101fe2568a4680eb154c3144071895a2aaa035ca5100d62cec000818e80d73b24528889d00020bc4559406980d2018e000806280d30bf4000844280c72ad44e982ef14a501864e19041135d017e0ea80fe806737e412385c68047008c374402f80020122015c92b0962009c57684b915c1009e255892a804b0bbc576400f9266010a002d10d10b900060128005005e151401582b3001e00042428063004d00be012802b000202e405b80b501563064159904f06320cb2002c02b000200143d1877305fa20242f88ccd04ee00bc400402b8056151c00080050eae12d431887e8805709740008033223a02e405b802b0f0d00ce0028033099a1622019c001000a2004013802f895a1fa2013c0b50f3a1762012c001004a009c2a2802f0a8e0092013c001004e00cc017c02f00be0c0417e872080bf1cfc17d87a6806700040558017004e01d405c80b7004a4474002854f0f0616b47a980ab0172106c05b85ad016a))) (q (q (ReplayFast.packedGroup 6 0x12e01382f5008e3b24019404785fa0252013c06b09b60054013808d0096124c73d402780d6089402384b9004d01ae1128001012e023c06c82fd00d5025e2ff8095002a021c019409580d6023426d808700020bec04684b101b9021e0438010811b0bbc17d80011d9221f400082ef05f639ec24684e680d7000417782fb110e01ac0114087892239ea035c2ef000224ac1128001097212c40124023810e39ec01382ef05ee008c48a4059895e0492011c4ab0045015e0e18e7b002e01ac26284c1011a05dc0ba851d08c6015c02c841907ba318c61c8f0c80b3070c00080b101d60264194405780ae318c02c408d802e39ec6cf80e51a7e382c7864027810e000473d8023004e000417e8208810f021c046809505de089404d808e812b023417e82ef0046000404a408d80460004053848f012e0bdc04640978046025c053c0ad013712940114097891e129c5374095891e129c569408f8002027c576408d894e28aa011c08d05ea0bbc019808d05ee3b24011408d8002023457082fd145902360008e7b002a21ec043c493012d01f62a8806480f70004802407785e62b6203ac8ab05e22b1a037c07517363b24037407594fe00047fe406f802a22f2033c02313d1019601c8065099a195c000802303c60bbc0134065899a0186000806105ee0bf410540618002081c17989b90956237a02ac0011355010606489a2807b00f40ab830f1c79008e000802315c100f615a83d08073133400a80010072013c01982ef08cd00e62458cf480330054002c69500322174466800511aa00cc41a805300cd006600288d5002e235c42e80750002011c4438547014e0202002c005119a00f400c803903ae184c45d4019808200644544041800a23341ab801303b100f641a8005119a13dc25b84b51152399445a4039800a2334047809b0171001641a8005096e22a2002c03d11b2001441a81270071001600280da807b20d400c88a9095622ec03a8051018500e625588ba803312dc41a40058d2a011c002873f00320e842068017119a00cc158854b00021c040408887011a0aec0908481097222d421088ba800b005c0024019802e001400b88cd115200e4040804700aa130c46c85e709de00cc000888705760d24888841f056201d409580190372138c0a440398a96011a015c4bd024500661b38ecd0b8e01dc1948d4905b1005600c801505e20be403084db00dd006600a82f105f201843c180ac802b00540008019005600f401c89bb0a9a2b9a01ec019005600540008e7b091a00f425a80410a9a237a020c001124900f64db854d1599006603d807d0a0e006401580650082000401e8039896200e203ec02b00ca010401c800100f6154c223407b805601940208039002a000425889ba80cb00e40158019002a000404a85530002035c085800109de12d4551812b03da280a020c48d1cf500e60158783007100f65ea8086807300ac0008921095a34d448e402b80320bfc0154019802a00044ce8039146600645134039827e15342a380cb00c1006600088ff003202b401c80ed1cf500e600088ff002a267409f8061019611fc2a880a9096a28ac21385e311fe0d5c01c813d0956004c51640198002036200ac001027e089417d82f5002a00f4797807b008201f4332801b003202c4057821b030202ec47f4015844a0bd417d813f008e39ec00088ff01ce005406880650906121c05a80ad036a2f1200ac2f5019a039c09f82f505f6011c73d800100ca03bc68280ad090602d400a8f83146a0ff45e94015827e000417a80471cf60bec07780c10a92088400a40ef91fe03b6246820c802b04fc0238e7b09ca0194073800105f60bd43c9813f008e39ec0608d05090602d45e48229045a2f1c5e681f719e6153c17d80ad05ea00047c180151469039e09f80471cf6120c08d40c5818a290a070c5610b4a0d3206ec2ef103d02d642f80b5123a043c47f40d9896223fa06bc4b5159502960e0840f00ad0246010838b06ae045474280a4808b0514022408780922bb42a68ae7010e2bac27783b315de33d4048812b1242042c04b887c810f01242aa8aec80eb01d425c888d0956208203ac09109622082033c8910002019c439405580aa021c019405580aa018e2aa806a80ab01d4019404f8c9634d4429804f005e212a027c0d7002e02ac38d864b0902013c2618069108621541fc806310a615144268105107e0c3402a883c81af1adc424408598b20212003c7e5000d00fe000803e81ab000415440d180020cfa036c7e500d902a60548a9c815703444288ec9015627d2068c0d100022702068c2f1135903260008fb680d301a47648087133d02fe00b806a80d301a44cf402980520004035801706dd00a603582f3005102f603580011562293417982ef166215544e740b789de160c385870d0e1e1afc36586211e163c641bf85b8815b02b40378a88815b02dc4fe80ad027a0004517802f15021c1454180bd0aa22a1a05ec0a7012102b67e8802f150229cc0568012816f02dc00080bc806f0c3401b40bd8a8e1c1205bc02f150102b61ab8010813f0004382407980f21e14841409989860c7a048c09101322c22048ca3d1d92024204cc001147a0bcc552409789220042048c88f00020bc4552408b88121572044c039110101fe732804280cf0bcc01940638bfe011a025cd3503dd) (ReplayFast.packedGroup 6 0xc240a7836c801b0af415d80348017017c00c8065005e01bc2a8800309de00340218045005217ac15f85f5044634cc20f800a801b01942a8805f0032009c001802f19920804037803d003617d4699841f001a07b46c286bd080e00d4027c0530039003620f84ef006e00cc15e85eb04761a74304804f0afa0d141ec800c807b019400a800506ce090c01780e30079017e0178cc921561744281822280ab130c008402f898600bc2a484cd00bd00be3f683210b2e15242a180830b8e130c03a83db00aa02743ce802e80eb0c6c3f6400b8b9e1b5c36a868900f1000e001800a800b000c002407180060312012c003004901be001808080db000c36c406b80063f52034c0030469019e00181a880c7000c3574061800608f202fc0031fd501760018fe680b3000c5a9405780061d7a02ac0031009013e0018a108097000c53140498006262a023c00311f901160018a428087000c51b404180062eb201fc00315d900ee0018bb0806f000c505403580062a9a019c003141100c600189348057000c4c74029800627fa00fc00312290076001892a8033000c00c8007003a261c255800f096e190c1558b64803b000c35a40198006190c00b8003130e12dc35a8b65091e024200bc01900070004001400b930600c40038983006e260c35683bb091e3a1487f83c3006900262fa84cd010a0172003c0cb0031000e00b80090aa200a400f80090d36000c0058017002a00742a38357000e2bd401980a305e60224441401d8006007c005802b002a17fc00e8033015218d47b6842920650076179801d0a464034496402b827a0bcc2b5401d803a12d48068ad0803f002434d801708d601b4008803b09721612001c009002e13dc014802b008600fc00580410386151c02780031eb2007a020c01502e100fe28b82a2805700a4004804d001600ac31382f30c6900ae004800b005213dc00b8015004e00ac2358473007621e46cf84c5063a04443ed403b804e11cc1798907097200da015c02b00763342015c2f30b0a13dc015403b8afa00ec31b402b8a8e00aa014c009002a00fc1798029006500fe00b8009007e11ac008806d08d900fe008803f0012005c00a85ff004e11b42a383dd019e220400583fd1d42035201fc009014600a600883dd08d9005e014800b007e17840258023004e010430186fd0dea1884667816d002e02ac8108e8720660ff4185829d0fb6027a00bc16d0052002c01f85e10c061bf436680230012005c04f854300aa161c0948d43059a115a020c04100530024014819480830114020804b001200a404f83dd00b101060118040808b10d4008800b007e1784301800909ee012c0118017038602ac2598125008a018411781110afa0ca414e8ea2805300a4025404589ee048c253800e8013011425c804900120bcc22540458092023a004c0491462179401380090c061bd40058a93032628fa004c479015a12e400440378956003a017c4a5001d000e6888002805b02dc7bf400f8002015c016802f008a011c5c98a19046a29f40f68ae1001e01bc7f38037172e2c141868d8701021ffc00a800502d60eea01bc2bb006e2c12007c045005a011c5c9805712e21ffc53e8a19002a001411a8fe7001e2e5c0298b0480af011402b4047805a01140338045005a0064022802d008e2d4402f8b8d000e08f202fc045005a3f92023c045005a12dc4b84045886e025c0228047145a170c17f82fd10f6001c4dc4047808a0bcc0268496808b01247d1402f805a01140178b9900922e42017c047005e015e016823c805f011402b802e808f00bc023804500af012403b4047808a00bc0168b93005a019c023802d00ae0054035800480af011c0168a1903da2b8415d897100de17a42a58081160a13bc09581210212042c20f8e570009011e0168fe6808b00b40228b99002e3f9a022c02f00f600bc00b82f3037900be0168a7b14fa012453a801714e500b673d802d092612340178075005a39ec2498015096a20a2017c909096a2992016c087005a400c056402d802a06da007c48f073a140c016801b0992029413d85a3001e031a014c48900ad009e013802300c601a2013c027005200bc05e4029817e011405e802906d1011601380010125003e12c86488017000426680950132011c261800b086e0e2c1ee800f00e23112005c00b012a026426685f5008e0114059808d1a2e0042022c00b01320d9c26680470bea158412283eb0119002e04a83670aa2002c80085608017011426685f5012a011c059808d0aa207cc28b800a808b02542fa8099008e017c022827901ca03a406f82af078e13340d58547049e088c699845d0892337459a84550c8d017e07282af012a17d427d84f50446093c28a8094808b01fc1c5806d03e203ec21d904c801f01fc30f800f06ae0112023c001012a011c27b807f099a10da023c095008e028403e81f11379011e04a8099008e0284280807d223a17fc217808a808f026428080950142447427b85f50bfe1774162805f1c8e03ec3298e71098603848618495037e01cc0234099899a000426e409788b206f204ac00100921334047c57b05e60022046c2e5076901ae15887db0c2a0cf202dc617025e0c4a027c2490651012e0118015009d011e07c8132804f0004529802900b5008e01382f7008e012c7ea802705ea011c01984b90045)) (q (ReplayFast.packedGroup 4 0x424086a500d10026002800105460d5c00440078002001c004c4b900d1001e00084c3000a009c0378001009a120415184b900060d140078f0b09561af402b8047006200ac367802d0b9a01241ae8018800b018425c80018002003400540018012017402c801106ae004c00c84251ce200142a18067077201bc1c98d57061a0004003400d8012017402c801106ae004c00c84251ce204240028581002e187c03581e5001a16e4371867d0592000415d8006801b1094013879d07e60ff42e98001001a0092004c067000601ac002805900220174000800700a20064278801b00c50016002803b096200aa003c009007d0016008805d084a1e7402c806b0002008c00a806d000a018c0338187001a000c0038127003213c400d804e800f001c2ab400d9ce2187c0898408801701242588040801312c400e40078002001c2aa8038800f001c0048018800f001c014804500860afc26180ad06ce13542fa84cd001612bc025400b808a00bc03784f300b6007c2be80711939001e003803300aa0d9c032800b006e00bc03784f3001a0d1430d8016801b01f400182b10a121b1434182f1000a3b2c08480f303ca093c03980d2800f003402a807d000600bc03781ed000e3614362868305920424765400780fa001a00dc1ed057a109428786890da6) (ReplayFast.packedGroup 2 0x8783002234d4000c001000a001c25c800f095600c4005800d0032002400182a3068a3b9c084801f057a3a94023400d8bf2108c27e829680170014000800b0972120401080070bf20a8c0b18ee719fa337c27e80fb0776045a005c009000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26635 : (runProg 6 (evenMask 217) (s26635,get4 s26635 0) p26635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h46 h64 h94 h96 h100 h107 h111 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s26635 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4652,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,(R Z5211 u86 86),Z917,Z917⟩,⟨Z2053,Z6886,Z2053,Z2053⟩,(R u28 Z3081 28)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4808,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5397 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2269 107),Z7145,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3568⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4938 u78 78) u90 90) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1414 28),(R Z5544 u93 93),(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u121 Z2550 121),Z3866⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5044 u78 78),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1820,Z5782,Z1820,Z1820⟩,Z2827,Z4188⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4737 u78 78) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z968,(R Z5297 u86 86),Z968,Z968⟩,⟨(R u57 Z2089 57),Z6918,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3335⟩,⟨⟨(R u7 Z306 7),(R Z4848 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1203 u32 32),(R Z5420 u93 93),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2339,Z7303,Z2339,Z2339⟩,Z3647⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4959 u78 78),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5680 u100 100),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,(R Z2635 u52 52),(R Z3988 u90 90)⟩,⟨⟨(R u71 Z736 71),(R Z5077 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1899,Z5844,Z1899,Z1899⟩,Z2864,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4756 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1002,(R (R Z5337 u90 90) u93 93),Z1002,Z1002⟩,⟨(R (R Z2185 u110 110) u122 122),Z6973,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3427⟩,⟨⟨(R u71 Z330 71),Z4884,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),Z5461,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 (R u107 Z2432 107) 111),Z7799,(R u111 (R u107 Z2432 107) 111),(R u111 (R u107 Z2432 107) 111)⟩,Z3778⟩,⟨⟨Z548,(R (R Z4997 u78 78) u100 100),Z548,Z548⟩,⟨(R u65 Z1704 65),Z5710,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2665,Z4046⟩,⟨⟨Z802,Z5099,Z802,Z802⟩,⟨(R u46 Z1942 46),Z6731,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u116 Z2911 116),(R Z4380 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4787 u90 90) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5370 u90 90),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u111 (R u107 Z2232 107) 111),Z7069,(R u111 (R u107 Z2232 107) 111),(R u111 (R u107 Z2232 107) 111)⟩,Z3506⟩,⟨⟨(R u71 Z365 71),(R Z4910 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1387,Z5486,Z1387,Z1387⟩,(R (R Z2479 u47 47) u64 64),Z3826⟩,⟨⟨Z574,(R Z5017 u78 78),Z574,Z574⟩,⟨(R Z1760 u100 100),Z5745,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2719,(R Z4118 u78 78)⟩,⟨⟨(R u65 Z856 65),Z5151,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2010 71),Z6794,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3019 57),Z4532⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4688,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z941,(R Z5220 u86 86),Z941,Z941⟩,⟨Z2059,Z6890,Z2059,Z2059⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4812,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5401 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2275 107),Z7158,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3593⟩,⟨⟨Z440,(R (R Z4944 u78 78) u90 90),Z440,Z440⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5570 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3881⟩,⟨⟨Z653,(R Z5053 u78 78),Z653,Z653⟩,⟨Z1827,Z5817,Z1827,Z1827⟩,Z2839,(R Z4240 u86 86)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4743 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z972 28),(R Z5316 u90 90),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u121 Z2119 121),Z6924,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3357⟩,⟨⟨(R u7 Z317 7),Z4857,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u96 Z1213 96),(R Z5443 u100 100),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7507,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3663⟩,⟨⟨(R Z515 u43 43),(R Z4963 u78 78),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5689 u100 100),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,(R u116 Z2644 116),Z4010⟩,⟨⟨(R u71 Z745 71),(R Z5082 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1905,Z5848,Z1905,Z1905⟩,Z2872,(R Z4310 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4761,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 Z1009 116),(R (R Z5355 u90 90) u100 100),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R u111 (R u107 Z2216 107) 111),Z7037,(R u111 (R u107 Z2216 107) 111),(R u111 (R u107 Z2216 107) 111)⟩,Z3446⟩,⟨⟨Z334,Z4888,Z334,Z334⟩,⟨(R (R Z1313 u30 30) u58 58),Z5466,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u111 Z2437 111),Z3786⟩,⟨⟨Z553,(R Z5004 u78 78),Z553,Z553⟩,⟨Z1724,Z5715,Z1724,Z1724⟩,(R u116 Z2697 116),(R Z4064 u78 78)⟩,⟨⟨Z811,(R Z5127 u100 100),Z811,Z811⟩,⟨(R Z1973 u118 118),Z6735,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z2939 57),(R Z4414 u93 93)⟩⟩,⟨⟨⟨Z163,(R Z4793 u90 90),Z163,Z163⟩,⟨Z1088,(R Z5376 u90 90),Z1088,Z1088⟩,⟨(R u107 Z2239 107),Z7077,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3524⟩,⟨⟨(R u71 Z369 71),(R Z4915 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1391 u92 92),Z5490,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2498,Z3830⟩,⟨⟨Z585,(R Z5029 u78 78),Z585,Z585⟩,⟨(R Z1764 u100 100),Z5761,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R Z2744 u54 54) u61 61),(R Z4128 u90 90)⟩,⟨⟨Z877,Z5170,Z877,Z877⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6801,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,(R u57 Z3031 57),Z4568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4720,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z948,(R Z5266 u86 86),Z948,Z948⟩,⟨Z2072,Z6895,Z2072,Z2072⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨Z267,(R Z4824 u93 93),Z267,Z267⟩,⟨(R u71 Z1167 71),(R Z5406 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2284,Z7204,Z2284,Z2284⟩,Z3610⟩,⟨⟨Z459,(R (R Z4948 u78 78) u90 90),Z459,Z459⟩,⟨(R Z1577 u32 32),(R Z5656 u100 100),(R Z1577 u32 32),(R Z1577 u32 32)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3886⟩,⟨⟨Z705,(R (R Z5057 u86 86) u90 90),Z705,Z705⟩,⟨Z1836,Z5825,Z1836,Z1836⟩,Z2853,(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4747 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z978 28),(R Z5321 u90 90),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u121 Z2126 121),Z6933,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3384⟩,⟨⟨(R u71 Z321 71),Z4864,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u96 Z1226 96),(R Z5448 u100 100),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7518,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3690⟩,⟨⟨Z522,(R (R Z4969 u78 78) u93 93),Z522,Z522⟩,⟨(R u1 Z1672 1),(R Z5696 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u116 Z2649 116),Z4024⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z5087 u90 90),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1920,Z5852,Z1920,Z1920⟩,Z2876,Z4330⟩⟩,⟨⟨⟨Z87,Z4765,Z87,Z87⟩,⟨Z1023,(R (R Z5360 u90 90) u100 100),Z1023,Z1023⟩,⟨(R u111 (R u107 Z2221 107) 111),Z7049,(R u111 (R u107 Z2221 107) 111),(R u111 (R u107 Z2221 107) 111)⟩,Z3472⟩,⟨⟨(R u7 Z341 7),Z4896,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1349 28),Z5470,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u111 Z2441 111),Z3803⟩,⟨⟨(R u28 Z558 28),(R Z5008 u78 78),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1743,Z5730,Z1743,Z1743⟩,(R u116 Z2705 116),(R Z4084 u78 78)⟩,⟨⟨(R u65 Z840 65),(R Z5134 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,Z6741,Z1977,Z1977⟩,(R u121 Z2955 121),(R Z4487 u100 100)⟩⟩,⟨⟨⟨Z181,(R Z4798 u90 90),Z181,Z181⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5381 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2255,Z7086,Z2255,Z2255⟩,Z3545⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4925 u78 78) u86 86) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1397 28),Z5499,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u57 Z2512 57),Z3839⟩,⟨⟨(R Z595 u92 92),(R Z5034 u78 78),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1788,Z5768,Z1788,Z1788⟩,Z2764,Z4164⟩,⟨⟨Z894,Z5181,Z894,Z894⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6856,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,(R u121 Z3048 121),Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4733 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,(R Z5290 u86 86),Z958,Z958⟩,⟨(R Z2079 u100 100),Z6901,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3318⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4842 u100 100),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u71 Z1174 71),(R Z5411 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u46 Z2304 46),Z7294,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3635⟩,⟨⟨(R Z488 u78 78),(R (R Z4954 u78 78) u100 100),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u96 Z1586 96),(R Z5668 u100 100),(R u96 Z1586 96),(R u96 Z1586 96)⟩,(R (R Z2611 u118 118) u122 122),Z3978⟩,⟨⟨(R u7 Z716 7),(R Z5069 u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1894,Z5835,Z1894,Z1894⟩,Z2859,(R (R Z4268 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4751 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z987 28),(R Z5326 u90 90),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u46 Z2147 46),Z6942,(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z3390⟩,⟨⟨(R u71 Z326 71),Z4876,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,Z5456,Z1235,Z1235⟩,⟨(R u111 (R u107 Z2428 107) 111),Z7639,(R u111 (R u107 Z2428 107) 111),(R u111 (R u107 Z2428 107) 111)⟩,Z3762⟩,⟨⟨(R u107 Z535 107),(R (R Z4992 u78 78) u100 100),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1695 65),(R Z5704 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2656,Z4036⟩,⟨⟨(R Z783 u32 32),Z5094,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1925,Z6716,Z1925,Z1925⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4344⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4774 u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1062,(R Z5365 u90 90),Z1062,Z1062⟩,⟨(R u107 Z2225 107),Z7059,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3500⟩,⟨⟨(R u71 Z361 71),Z4903,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1381,Z5482,Z1381,Z1381⟩,(R u111 Z2451 111),Z3821⟩,⟨⟨Z564,(R Z5013 u78 78),Z564,Z564⟩,⟨Z1756,Z5735,Z1756,Z1756⟩,(R u116 (R Z2715 u100 100) 116),(R Z4108 u78 78)⟩,⟨⟨(R u65 Z849 65),Z5142,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1990 7),Z6759,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2962 121),(R Z4510 u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4803,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u7 Z1137 7),(R Z5393 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2259,Z7106,Z2259,Z2259⟩,Z3550⟩,⟨⟨(R u65 Z421 65),(R (R Z4930 u78 78) u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1404 28),Z5508,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u121 Z2541 121),Z3860⟩,⟨⟨Z599,(R Z5038 u78 78),Z599,Z599⟩,⟨(R u107 Z1805 107),Z5772,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R (R Z2770 u118 118) u125 125),Z4179⟩,⟨⟨(R Z913 u86 86),(R (R (R Z5196 u86 86) u90 90) u100 100),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2042,Z6865,Z2042,Z2042⟩,(R u121 (R u107 Z3058 107) 121),Z4628⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4666,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,(R Z5212 u86 86),Z926,Z926⟩,⟨Z2054,Z6887,Z2054,Z2054⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4809,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5398 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2271 107),Z7146,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3570⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4940 u78 78) u90 90) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,(R Z5549 u93 93),Z1461,Z1461⟩,(R u121 Z2551 121),Z3868⟩,⟨⟨(R Z647 u78 78),(R Z5045 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1822,Z5784,Z1822,Z1822⟩,Z2830,(R (R Z4192 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4739 u78 78) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R Z5308 u86 86),Z969,Z969⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6919,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3351⟩,⟨⟨(R u7 Z314 7),Z4849,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1204 u32 32),(R Z5421 u93 93),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7490,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3649⟩,⟨⟨Z493,(R Z4960 u78 78),Z493,Z493⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5685 u100 100),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,(R u116 Z2640 116),Z3990⟩,⟨⟨(R u71 Z739 71),(R Z5078 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1900,Z5845,Z1900,Z1900⟩,Z2865,(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4757,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1003 116),(R (R Z5338 u90 90) u93 93),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R Z2186 u122 122),Z6978,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3428⟩,⟨⟨(R u71 Z331 71),Z4885,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),Z5462,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 (R u107 Z2433 107) 111),Z7808,(R u111 (R u107 Z2433 107) 111),(R u111 (R u107 Z2433 107) 111)⟩,Z3780⟩,⟨⟨(R u28 Z549 28),(R (R Z4998 u78 78) u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1706,Z5712,Z1706,Z1706⟩,(R u116 Z2693 116),(R (R Z4058 u78 78) u90 90)⟩,⟨⟨(R u96 Z803 96),Z5100,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1951,Z6732,Z1951,Z1951⟩,Z2914,(R Z4384 u93 93)⟩⟩,⟨⟨⟨Z141,(R Z4789 u90 90),Z141,Z141⟩,⟨Z1077,(R Z5371 u90 90),Z1077,Z1077⟩,⟨(R u111 (R u107 Z2233 107) 111),Z7070,(R u111 (R u107 Z2233 107) 111),(R u111 (R u107 Z2233 107) 111)⟩,Z3517⟩,⟨⟨(R u71 Z366 71),(R Z4911 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1388 u92 92),Z5487,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u111 Z2485 111),Z3827⟩,⟨⟨Z577,(R Z5018 u78 78),Z577,Z577⟩,⟨(R Z1761 u100 100),Z5746,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2735,(R Z4120 u78 78)⟩,⟨⟨Z859,Z5154,Z859,Z859⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6795,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,(R u57 Z3020 57),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4702,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z942,(R (R Z5233 u86 86) u93 93),Z942,Z942⟩,⟨Z2064,Z6892,Z2064,Z2064⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4816 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5402 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2278 107),Z7169,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3594⟩,⟨⟨Z452,(R (R Z4945 u78 78) u90 90),Z452,Z452⟩,⟨Z1553,(R Z5571 u93 93),Z1553,Z1553⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3882⟩,⟨⟨Z654,(R Z5054 u78 78),Z654,Z654⟩,⟨Z1829,Z5820,Z1829,Z1829⟩,Z2848,(R Z4244 u86 86)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4744 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z973,(R Z5317 u90 90),Z973,Z973⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6928,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3359⟩,⟨⟨(R u71 Z318 71),Z4860,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1215,(R Z5444 u100 100),Z1215,Z1215⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7508,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3665⟩,⟨⟨(R Z517 u43 43),(R Z4964 u78 78),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1659,(R Z5690 u100 100),Z1659,Z1659⟩,(R u116 Z2645 116),Z4012⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z5083 u90 90),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1909,Z5849,Z1909,Z1909⟩,Z2873,(R Z4312 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 Z1012 116),(R (R Z5356 u90 90) u100 100),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u107 Z2217 107),Z7038,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3447⟩,⟨⟨(R u7 Z338 7),Z4889,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,Z5467,Z1341,Z1341⟩,(R u111 (R u107 Z2438 107) 111),Z3787⟩,⟨⟨(R u28 Z554 28),(R Z5005 u78 78),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1726,Z5716,Z1726,Z1726⟩,(R u116 Z2699 116),(R (R Z4076 u78 78) u100 100)⟩,⟨⟨(R u1 Z814 1),(R Z5128 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6736,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u57 Z2941 57),(R Z4416 u93 93)⟩⟩,⟨⟨⟨Z164,(R Z4794 u90 90),Z164,Z164⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5377 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2242,Z7078,Z2242,Z2242⟩,Z3528⟩,⟨⟨(R u71 Z370 71),(R Z4919 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1392 u92 92),Z5491,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R (R Z2506 u110 110) u128 128),Z3833⟩,⟨⟨Z590,(R Z5030 u78 78),Z590,Z590⟩,⟨Z1765,Z5765,Z1765,Z1765⟩,Z2757,(R Z4136 u93 93)⟩,⟨⟨Z879,Z5172,Z879,Z879⟩,⟨(R u71 Z2019 71),Z6807,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3033 57),Z4576⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4724,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z950,(R Z5269 u86 86),Z950,Z950⟩,⟨Z2076,Z6896,Z2076,Z2076⟩,(R u111 Z3254 111)⟩,⟨⟨Z270,(R Z4838 u100 100),Z270,Z270⟩,⟨(R u71 Z1169 71),(R Z5407 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2287,Z7227,Z2287,Z2287⟩,Z3611⟩,⟨⟨Z470,(R (R Z4949 u78 78) u90 90),Z470,Z470⟩,⟨(R Z1578 u32 32),(R Z5661 u100 100),(R Z1578 u32 32),(R Z1578 u32 32)⟩,(R u116 Z2589 116),(R Z3927 u100 100)⟩,⟨⟨(R u7 Z707 7),(R (R Z5061 u86 86) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1871,Z5826,Z1871,Z1871⟩,Z2854,(R Z4256 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4748 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z981 28),(R Z5322 u90 90),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u121 Z2128 121),Z6934,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3385⟩,⟨⟨(R u71 Z322 71),Z4865,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1227,(R Z5451 u100 100),Z1227,Z1227⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7539,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3691⟩,⟨⟨(R u107 Z523 107),(R (R Z4972 u78 78) u93 93),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u65 Z1689 65),(R Z5698 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2651,Z4028⟩,⟨⟨Z758,(R Z5090 u100 100),Z758,Z758⟩,⟨Z1921,Z5862,Z1921,Z1921⟩,Z2877,Z4332⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4766,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,(R (R Z5361 u90 90) u100 100),Z1032,Z1032⟩,⟨(R u111 (R u107 Z2222 107) 111),Z7054,(R u111 (R u107 Z2222 107) 111),(R u111 (R u107 Z2222 107) 111)⟩,Z3473⟩,⟨⟨(R u7 Z342 7),Z4897,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,Z5471,Z1358,Z1358⟩,(R u111 Z2443 111),Z3805⟩,⟨⟨(R u28 Z560 28),(R Z5009 u78 78),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1744,Z5732,Z1744,Z1744⟩,(R u116 Z2707 116),(R Z4092 u78 78)⟩,⟨⟨(R u65 Z843 65),(R Z5136 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1981 7),Z6743,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2956 121),(R Z4488 u100 100)⟩⟩,⟨⟨⟨Z184,(R Z4799 u93 93),Z184,Z184⟩,⟨Z1129,(R Z5390 u90 90),Z1129,Z1129⟩,⟨Z2256,Z7087,Z2256,Z2256⟩,Z3546⟩,⟨⟨(R u1 Z398 1),(R (R Z4926 u78 78) u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1398 28),Z5501,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u57 Z2518 57),Z3854⟩,⟨⟨(R Z596 u92 92),(R Z5035 u78 78),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1789 u43 43),Z5769,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R (R Z2766 u118 118) u125 125),Z4168⟩,⟨⟨Z906,Z5188,Z906,Z906⟩,⟨Z2030,Z6858,Z2030,Z2030⟩,(R u121 Z3055 121),Z4586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4734 u78 78) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z964,(R Z5292 u86 86),Z964,Z964⟩,⟨(R Z2081 u100 100),Z6903,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3322⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4843 u100 100),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u71 Z1175 71),(R Z5413 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u111 Z2332 111),Z7295,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3642⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4955 u78 78),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u96 Z1588 96),(R Z5669 u100 100),(R u96 Z1588 96),(R u96 Z1588 96)⟩,Z2613,Z3980⟩,⟨⟨(R u7 Z719 7),(R Z5071 u86 86),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1895,Z5837,Z1895,Z1895⟩,Z2860,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4752 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z997,(R (R Z5330 u90 90) u93 93),Z997,Z997⟩,⟨Z2166,Z6951,Z2166,Z2166⟩,Z3422⟩,⟨⟨(R u71 Z327 71),Z4881,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1239 57),Z5457,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2429 111),Z7659,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3763⟩,⟨⟨(R u107 Z538 107),(R (R Z4994 u78 78) u100 100),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1698 65),(R Z5705 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2657,Z4038⟩,⟨⟨(R u96 Z790 96),Z5095,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1928,Z6717,Z1928,Z1928⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4362⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4777 u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5366 u90 90),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u111 (R u107 Z2226 107) 111),Z7060,(R u111 (R u107 Z2226 107) 111),(R u111 (R u107 Z2226 107) 111)⟩,Z3501⟩,⟨⟨(R u71 Z362 71),(R (R Z4904 u78 78) u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1384,Z5483,Z1384,Z1384⟩,Z2454,Z3823⟩,⟨⟨(R u28 Z565 28),(R Z5014 u78 78),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1757,Z5736,Z1757,Z1757⟩,(R u116 (R Z2716 u100 100) 116),(R Z4112 u78 78)⟩,⟨⟨(R u65 Z851 65),Z5146,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1993 7),Z6760,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2963 121),Z4516⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4805,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u7 Z1139 7),(R Z5394 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2260,Z7107,Z2260,Z2260⟩,Z3563⟩,⟨⟨(R u65 Z422 65),(R (R Z4931 u78 78) u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1408 28),(R (R Z5525 u93 93) u100 100),(R u28 Z1408 28),(R u28 Z1408 28)⟩,(R u121 Z2542 121),Z3861⟩,⟨⟨Z609,(R Z5039 u78 78),Z609,Z609⟩,⟨(R u107 Z1808 107),Z5773,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R Z2771 u125 125),Z4180⟩,⟨⟨(R Z914 u90 90),(R (R Z5198 u86 86) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2044,Z6874,Z2044,Z2044⟩,(R u121 Z3059 121),Z4636⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4668,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z938,(R Z5214 u86 86),Z938,Z938⟩,⟨Z2055,Z6888,Z2055,Z2055⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4810,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5399 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2272 107),Z7147,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3589⟩,⟨⟨(R u65 Z431 65),(R (R Z4941 u78 78) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5564 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2556,Z3875⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5049 u78 78),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1823,Z5785,Z1823,Z1823⟩,Z2833,(R Z4196 u86 86)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4740 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,(R (R Z5313 u90 90) u93 93),Z970,Z970⟩,⟨(R u121 Z2115 121),Z6920,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3353⟩,⟨⟨(R u7 Z315 7),Z4852,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1205,(R Z5424 u93 93),Z1205,Z1205⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7496,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3651⟩,⟨⟨Z499,(R Z4961 u78 78),Z499,Z499⟩,⟨(R u96 Z1640 96),(R Z5687 u100 100),(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u116 Z2642 116),(R Z4002 u100 100)⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z5080 u90 90),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1902,Z5846,Z1902,Z1902⟩,Z2866,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4758,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 Z1006 116),(R (R Z5352 u90 90) u100 100),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6988,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3430⟩,⟨⟨(R u71 Z332 71),Z4886,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5463,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u111 (R u107 Z2434 107) 111),Z7811,(R u111 (R u107 Z2434 107) 111),(R u111 (R u107 Z2434 107) 111)⟩,Z3783⟩,⟨⟨Z551,(R (R Z5000 u78 78) u100 100),Z551,Z551⟩,⟨Z1712,Z5713,Z1712,Z1712⟩,(R u116 Z2694 116),(R (R Z4060 u78 78) u90 90)⟩,⟨⟨(R u96 Z804 96),Z5101,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1957,Z6733,Z1957,Z1957⟩,(R u116 Z2923 116),(R Z4396 u93 93)⟩⟩,⟨⟨⟨Z161,(R Z4791 u90 90),Z161,Z161⟩,⟨Z1079,(R Z5374 u90 90),Z1079,Z1079⟩,⟨(R u111 (R u107 Z2234 107) 111),Z7073,(R u111 (R u107 Z2234 107) 111),(R u111 (R u107 Z2234 107) 111)⟩,Z3519⟩,⟨⟨(R u71 Z367 71),(R Z4913 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1389 u92 92),Z5488,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u111 Z2487 111),Z3828⟩,⟨⟨Z579,(R Z5019 u78 78),Z579,Z579⟩,⟨(R Z1762 u100 100),Z5748,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2740 u54 54) u61 61),(R Z4124 u86 86)⟩,⟨⟨Z864,Z5155,Z864,Z864⟩,⟨(R u71 Z2013 71),Z6798,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3022 57),Z4560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4704,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z943,(R (R Z5251 u86 86) u100 100),Z943,Z943⟩,⟨Z2070,Z6893,Z2070,Z2070⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4818 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5403 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2280,Z7173,Z2280,Z2280⟩,Z3596⟩,⟨⟨Z453,(R (R Z4946 u78 78) u90 90),Z453,Z453⟩,⟨Z1566,(R Z5582 u93 93),Z1566,Z1566⟩,(R (R Z2584 u52 52) u58 58),Z3883⟩,⟨⟨Z657,(R Z5055 u78 78),Z657,Z657⟩,⟨Z1831,Z5821,Z1831,Z1831⟩,Z2850,(R Z4248 u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4745 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z975 28),(R Z5319 u90 90),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6931,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3373⟩,⟨⟨(R u71 Z319 71),Z4861,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u96 Z1217 96),(R Z5446 u100 100),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z7514,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3670⟩,⟨⟨(R Z518 u43 43),(R Z4965 u78 78),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u1 Z1663 1),(R Z5691 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u116 Z2646 116),Z4020⟩,⟨⟨(R u71 Z748 71),(R Z5085 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1914,Z5850,Z1914,Z1914⟩,Z2874,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 Z1015 116),(R (R Z5357 u90 90) u100 100),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u107 Z2219 107),Z7041,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3469⟩,⟨⟨(R u7 Z339 7),Z4892,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1346 28),Z5468,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u111 (R u107 Z2439 107) 111),Z3789⟩,⟨⟨Z555,(R Z5006 u78 78),Z555,Z555⟩,⟨Z1729,Z5725,Z1729,Z1729⟩,(R u116 Z2701 116),(R Z4080 u78 78)⟩,⟨⟨(R u1 Z817 1),(R Z5131 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6737,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u57 Z2946 57),(R Z4469 u100 100)⟩⟩,⟨⟨⟨Z165,(R Z4796 u90 90),Z165,Z165⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5379 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2253,Z7083,Z2253,Z2253⟩,Z3530⟩,⟨⟨Z386,(R (R (R Z4921 u78 78) u86 86) u90 90),Z386,Z386⟩,⟨Z1393,Z5492,Z1393,Z1393⟩,Z2507,Z3835⟩,⟨⟨(R Z593 u92 92),(R Z5031 u78 78),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1771,Z5766,Z1771,Z1771⟩,Z2758,(R Z4143 u100 100)⟩,⟨⟨Z882,Z5175,Z882,Z882⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6813,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,(R u121 Z3045 121),Z4580⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4730,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z952,(R Z5270 u86 86),Z952,Z952⟩,⟨(R Z2077 u100 100),Z6897,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u111 Z3257 111)⟩,⟨⟨Z286,(R Z4839 u100 100),Z286,Z286⟩,⟨(R u71 Z1171 71),(R Z5409 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2294 u100 100),Z7267,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3613⟩,⟨⟨Z481,(R (R Z4950 u78 78) u90 90),Z481,Z481⟩,⟨(R u96 Z1584 96),(R Z5664 u100 100),(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u116 Z2590 116),(R Z3974 u78 78)⟩,⟨⟨(R u7 Z710 7),(R Z5063 u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1879,Z5830,Z1879,Z1879⟩,Z2855,(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨⟨Z35,(R Z4749 u78 78),Z35,Z35⟩,⟨Z982,(R Z5324 u90 90),Z982,Z982⟩,⟨Z2136,Z6937,Z2136,Z2136⟩,Z3386⟩,⟨⟨(R u71 Z324 71),Z4866,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u96 Z1228 96),(R Z5452 u100 100),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z7541,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3696⟩,⟨⟨Z525,(R (R Z4977 u78 78) u93 93),Z525,Z525⟩,⟨(R u65 Z1692 65),(R Z5701 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2652,Z4030⟩,⟨⟨Z771,Z5091,Z771,Z771⟩,⟨Z1923,Z6713,Z1923,Z1923⟩,Z2878,Z4340⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4767,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R (R Z5362 u90 90) u100 100),Z1046,Z1046⟩,⟨(R u107 Z2223 107),Z7055,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3489⟩,⟨⟨(R u7 Z343 7),Z4899,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1378,Z5472,Z1378,Z1378⟩,(R u111 (R u107 Z2444 107) 111),Z3806⟩,⟨⟨(R u28 Z562 28),(R Z5010 u78 78),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1746,Z5733,Z1746,Z1746⟩,(R u116 Z2710 116),(R Z4096 u78 78)⟩,⟨⟨(R u65 Z845 65),Z5138,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1984 7),Z6744,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2957 121),(R Z4492 u100 100)⟩⟩,⟨⟨⟨Z188,(R Z4801 u100 100),Z188,Z188⟩,⟨(R u7 Z1132 7),(R Z5391 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2257,Z7088,Z2257,Z2257⟩,Z3547⟩,⟨⟨(R u65 Z415 65),(R (R Z4927 u78 78) u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1402 28),Z5502,(R u28 Z1402 28),(R u28 Z1402 28)⟩,(R u121 Z2535 121),Z3858⟩,⟨⟨(R Z597 u92 92),(R Z5036 u78 78),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1790 u43 43),Z5770,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R Z2767 u118 118) u125 125),Z4172⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z5190,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z2038,Z6859,Z2038,Z2038⟩,(R u121 (R u107 Z3056 107) 121),Z4588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4735 u78 78) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z966,(R Z5295 u86 86),Z966,Z966⟩,⟨(R Z2082 u100 100),Z6905,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3326⟩,⟨⟨(R u7 Z304 7),(R Z4846 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,(R Z5415 u90 90),Z1182,Z1182⟩,⟨(R u111 Z2334 111),Z7298,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3644⟩,⟨⟨(R Z490 u90 90),(R Z4956 u78 78),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u96 Z1589 96),(R Z5670 u100 100),(R u96 Z1589 96),(R u96 Z1589 96)⟩,Z2632,(R Z3982 u86 86)⟩,⟨⟨(R u7 Z722 7),(R Z5073 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1897,Z5840,Z1897,Z1897⟩,Z2862,(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4753,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z999,(R (R Z5333 u90 90) u93 93),Z999,Z999⟩,⟨Z2177,Z6954,Z2177,Z2177⟩,Z3424⟩,⟨⟨(R u71 Z328 71),Z4882,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1242 57),Z5459,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2430 111),Z7681,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3775⟩,⟨⟨Z540,(R (R Z4995 u78 78) u100 100),Z540,Z540⟩,⟨(R u65 Z1701 65),(R Z5707 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2658,Z4042⟩,⟨⟨(R u96 Z794 96),Z5097,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1931,Z6719,Z1931,Z1931⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4364⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4782 u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1072 u86 86),(R Z5367 u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u111 (R u107 Z2228 107) 111),Z7064,(R u111 (R u107 Z2228 107) 111),(R u111 (R u107 Z2228 107) 111)⟩,Z3503⟩,⟨⟨(R u71 Z363 71),(R (R Z4905 u78 78) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1385,Z5484,Z1385,Z1385⟩,(R u46 Z2469 46),Z3824⟩,⟨⟨(R u28 Z566 28),(R Z5015 u78 78),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1758,Z5737,Z1758,Z1758⟩,(R u116 (R Z2717 u100 100) 116),(R Z4114 u78 78)⟩,⟨⟨(R u65 Z853 65),Z5149,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1996 7),Z6764,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4524⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4806,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u7 Z1141 7),(R Z5395 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2261,Z7114,Z2261,Z2261⟩,Z3564⟩,⟨⟨(R u65 Z424 65),(R (R Z4935 u78 78) u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1409 28),(R Z5535 u93 93),(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R u121 Z2544 121),Z3862⟩,⟨⟨Z615,(R Z5040 u78 78),Z615,Z615⟩,⟨(R Z1814 u100 100),Z5777,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2825,Z4182⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z5201 u86 86) u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2047,Z6884,Z2047,Z2047⟩,(R u121 (R u107 Z3060 107) 121),Z4640⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4670,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z940,(R Z5215 u86 86),Z940,Z940⟩,⟨Z2058,Z6889,Z2058,Z2058⟩,Z3211⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4811,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5400 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2274 107),Z7153,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3591⟩,⟨⟨Z436,(R (R Z4942 u78 78) u90 90),Z436,Z436⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5569 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2560,Z3880⟩,⟨⟨(R Z651 u93 93),(R Z5052 u78 78),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1825,Z5788,Z1825,Z1825⟩,Z2836,(R Z4224 u86 86)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4741 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,(R (R Z5315 u90 90) u100 100),Z971,Z971⟩,⟨(R u121 Z2117 121),Z6923,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3355⟩,⟨⟨(R u7 Z316 7),Z4856,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1207 u32 32),(R Z5429 u93 93),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7504,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3661⟩,⟨⟨Z514,(R Z4962 u78 78),Z514,Z514⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5688 u100 100),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,(R u116 Z2643 116),(R Z4004 u100 100)⟩,⟨⟨(R u71 Z742 71),(R Z5081 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1903,Z5847,Z1903,Z1903⟩,Z2869,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4760,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1008,(R (R Z5353 u90 90) u100 100),Z1008,Z1008⟩,⟨(R (R Z2188 u110 110) u122 122),Z7001,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3443⟩,⟨⟨(R u71 Z333 71),Z4887,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u28 Z1302 28),Z5465,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u111 Z2435 111),Z7823,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3784⟩,⟨⟨(R u28 Z552 28),(R Z5002 u78 78),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1723,Z5714,Z1723,Z1723⟩,(R u116 Z2696 116),(R Z4062 u78 78)⟩,⟨⟨(R Z806 u78 78),(R Z5113 u93 93),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6734,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R Z2928 u118 118) u128 128),(R Z4408 u93 93)⟩⟩,⟨⟨⟨Z162,(R Z4792 u90 90),Z162,Z162⟩,⟨Z1082,(R Z5375 u90 90),Z1082,Z1082⟩,⟨(R u107 Z2235 107),Z7074,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3521⟩,⟨⟨(R u71 Z368 71),(R Z4914 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1390 u92 92),Z5489,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u111 Z2489 111),Z3829⟩,⟨⟨Z581,(R Z5020 u78 78),Z581,Z581⟩,⟨Z1763,Z5749,Z1763,Z1763⟩,(R (R Z2741 u54 54) u61 61),(R Z4126 u90 90)⟩,⟨⟨Z875,Z5165,Z875,Z875⟩,⟨(R u71 Z2016 71),Z6799,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3029 57),Z4564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4716,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z945,(R Z5261 u86 86),Z945,Z945⟩,⟨Z2071,Z6894,Z2071,Z2071⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨Z247,(R Z4819 u93 93),Z247,Z247⟩,⟨(R u71 Z1165 71),(R Z5405 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2281,Z7203,Z2281,Z2281⟩,Z3609⟩,⟨⟨Z456,(R (R Z4947 u78 78) u90 90),Z456,Z456⟩,⟨(R Z1574 u32 32),(R Z5655 u100 100),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R (R Z2585 u54 54) u58 58),Z3884⟩,⟨⟨Z663,(R Z5056 u78 78),Z663,Z663⟩,⟨Z1833,Z5822,Z1833,Z1833⟩,Z2852,(R Z4252 u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4746 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,(R Z5320 u90 90),Z976,Z976⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6932,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3382⟩,⟨⟨(R u71 Z320 71),Z4863,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u96 Z1225 96),(R Z5447 u100 100),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7517,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3689⟩,⟨⟨(R Z519 u43 43),(R (R Z4968 u78 78) u93 93),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u1 Z1666 1),(R Z5692 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u116 Z2647 116),Z4022⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5086 u90 90),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1919,Z5851,Z1919,Z1919⟩,Z2875,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4764,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1017 u92 92),(R (R Z5358 u90 90) u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u111 (R u107 Z2220 107) 111),Z7048,(R u111 (R u107 Z2220 107) 111),(R u111 (R u107 Z2220 107) 111)⟩,Z3471⟩,⟨⟨(R u7 Z340 7),Z4893,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1347 28),Z5469,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u111 (R u107 Z2440 107) 111),Z3801⟩,⟨⟨(R u28 Z556 28),(R Z5007 u78 78),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1735,Z5729,Z1735,Z1735⟩,(R u116 Z2703 116),(R Z4082 u78 78)⟩,⟨⟨(R u1 Z823 1),(R Z5132 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6740,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4484 u100 100)⟩⟩,⟨⟨⟨Z166,(R Z4797 u90 90),Z166,Z166⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5380 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2254,Z7084,Z2254,Z2254⟩,Z3534⟩,⟨⟨Z387,(R (R Z4922 u78 78) u86 86),Z387,Z387⟩,⟨(R u28 Z1396 28),Z5493,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u57 Z2509 57),Z3837⟩,⟨⟨Z594,(R Z5033 u78 78),Z594,Z594⟩,⟨(R Z1787 u43 43),Z5767,(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2761,(R Z4144 u100 100)⟩,⟨⟨Z887,Z5176,Z887,Z887⟩,⟨(R u71 Z2022 71),Z6818,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 (R u107 Z3047 107) 121),Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4732,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z956,(R Z5275 u86 86),Z956,Z956⟩,⟨(R Z2078 u100 100),Z6900,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4841 u100 100),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u71 Z1172 71),(R Z5410 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2295,Z7293,Z2295,Z2295⟩,Z3620⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4951 u78 78) u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u96 Z1585 96),(R Z5665 u100 100),(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R u116 Z2602 116),(R Z3976 u78 78)⟩,⟨⟨(R u7 Z713 7),(R Z5066 u86 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1893,Z5833,Z1893,Z1893⟩,Z2856,(R (R Z4266 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4750 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z984 28),(R Z5325 u90 90),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2145,Z6938,Z2145,Z2145⟩,Z3388⟩,⟨⟨(R u71 Z325 71),Z4867,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1231 u86 86),Z5454,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7607,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3756⟩,⟨⟨(R u107 Z529 107),(R (R Z4991 u78 78) u100 100),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u65 Z1694 65),(R Z5703 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2655,Z4032⟩,⟨⟨(R Z779 u32 32),Z5092,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1924,Z6715,Z1924,Z1924⟩,Z2888,Z4342⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4768 u86 86) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R Z5363 u90 90),Z1049,Z1049⟩,⟨(R u107 Z2224 107),Z7056,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3498⟩,⟨⟨(R u7 Z344 7),Z4901,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1379,Z5481,Z1379,Z1379⟩,(R u111 (R u107 Z2446 107) 111),Z3818⟩,⟨⟨(R u28 Z563 28),(R Z5011 u78 78),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1755,Z5734,Z1755,Z1755⟩,(R u116 (R Z2713 u100 100) 116),(R Z4100 u78 78)⟩,⟨⟨(R u65 Z847 65),Z5141,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1987 7),Z6749,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2961 121),(R Z4500 u100 100)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4802,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1135 7),(R Z5392 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2258,Z7090,Z2258,Z2258⟩,Z3548⟩,⟨⟨(R u65 Z418 65),(R (R Z4929 u78 78) u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1403 28),Z5504,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R u121 Z2538 121),Z3859⟩,⟨⟨(R Z598 u92 92),(R Z5037 u78 78),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1791 u43 43),Z5771,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R Z2769 u118 118) u125 125),Z4176⟩,⟨⟨(R (R Z912 u86 86) u90 90),Z5192,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z2041,Z6864,Z2041,Z2041⟩,(R u121 Z3057 121),Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4736 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z967,(R Z5296 u86 86),Z967,Z967⟩,⟨Z2083,Z6906,Z2083,Z2083⟩,Z3328⟩,⟨⟨(R u7 Z305 7),(R Z4847 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1195,(R Z5417 u90 90),Z1195,Z1195⟩,⟨(R u111 Z2336 111),Z7299,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3645⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4958 u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1605 u93 93),(R Z5671 u100 100),(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R Z2634 u52 52),(R Z3986 u90 90)⟩,⟨⟨(R u71 Z733 71),(R (R Z5076 u90 90) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1898,Z5841,Z1898,Z1898⟩,Z2863,(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4754 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 Z1000 116),(R (R Z5334 u90 90) u93 93),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6955,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3425⟩,⟨⟨(R u71 Z329 71),Z4883,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),Z5460,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2431 111),Z7798,(R u111 Z2431 111),(R u111 Z2431 111)⟩,Z3776⟩,⟨⟨Z546,(R (R Z4996 u78 78) u100 100),Z546,Z546⟩,⟨(R u65 Z1703 65),Z5709,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2659,Z4044⟩,⟨⟨(R u96 Z801 96),Z5098,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1937,Z6720,Z1937,Z1937⟩,(R u116 Z2910 116),(R (R Z4376 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4784 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5368 u90 90),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u107 Z2230 107),Z7068,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3505⟩,⟨⟨(R u71 Z364 71),(R Z4906 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1386,Z5485,Z1386,Z1386⟩,Z2472,Z3825⟩,⟨⟨Z573,(R Z5016 u78 78),Z573,Z573⟩,⟨(R Z1759 u100 100),Z5741,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u116 (R Z2718 u100 100) 116),(R Z4116 u78 78)⟩,⟨⟨(R u65 Z854 65),Z5150,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2007 71),Z6793,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3018,Z4528⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4807,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5396 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2262,Z7124,Z2262,Z2262⟩,Z3566⟩,⟨⟨(R u65 Z427 65),(R (R Z4937 u78 78) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1410 28),(R Z5540 u93 93),(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u121 Z2548 121),Z3863⟩,⟨⟨Z625,(R Z5041 u78 78),Z625,Z625⟩,⟨Z1819,Z5781,Z1819,Z1819⟩,Z2826,Z4184⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R (R Z5206 u86 86) u90 90),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z2052,Z6885,Z2052,Z2052⟩,Z3071,Z4644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26635 ok26635)
