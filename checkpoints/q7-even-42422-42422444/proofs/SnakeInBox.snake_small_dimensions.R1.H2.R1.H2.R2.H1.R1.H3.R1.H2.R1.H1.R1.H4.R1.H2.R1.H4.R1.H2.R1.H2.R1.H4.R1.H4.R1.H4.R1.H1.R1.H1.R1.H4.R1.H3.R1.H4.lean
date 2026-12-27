import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s26234 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102266125352984) (lf 57349) (lf 57349)) (node (lf 137451705688242) (lf 1117019163505655910) (lf 137451705688242) (lf 137451705688242)) (node (lf 6913040483) (lf 137998776221718) (lf 6913040483) (lf 6913040483)) (node (lf 3326223) (lf 7674638250666331865110) (lf 3326223) (lf 3326223))) (node (node (lf 30238650343447) (lf 9150666008041444212760) (lf 30238650343447) (lf 30238650343447)) (node (lf 1044949476048404616) (lf 1053962172055240794) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16712081641) (lf 138001997414442) (lf 16712081641) (lf 16712081641)) (node (lf 3424597) (lf 1044926379994988582) (lf 3424597) (lf 3424597))) (node (node (lf 2080595991) (lf 1144034162589548634) (lf 2080595991) (lf 2080595991)) (node (lf 119311307530389) (lf 8486529211176512684116) (lf 119311307530389) (lf 119311307530389)) (node (lf 9445818464107210014896) (lf 1103500669920936016) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 12080840728) (lf 1071978764487606346) (lf 12080840728) (lf 12080840728))) (node (node (lf 163834346455083) (lf 1117015864433901664) (lf 163834346455083) (lf 163834346455083)) (node (lf 9150593986187843240088) (lf 9150666053121420951658) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 9445854496202495295672) (lf 855758700152176648) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 13691732044))) (node (node (node (lf 4630683653) (lf 837769596450029592) (lf 4630683653) (lf 4630683653)) (node (lf 175926021586976) (lf 8486421108292781178934) (lf 175926021586976) (lf 175926021586976)) (node (lf 1603338648727093284) (lf 138003205521434) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3326235) (lf 8781541974282720559126) (lf 3326235) (lf 3326235))) (node (node (lf 48929945346069) (lf 117659825045590) (lf 48929945346069) (lf 48929945346069)) (node (lf 120960239378628) (lf 1117021362931564650) (lf 120960239378628) (lf 120960239378628)) (node (lf 15906726093) (lf 1130525564072607792) (lf 15906726093) (lf 15906726093)) (node (lf 3244383) (lf 972881985465417790) (lf 3244383) (lf 3244383))) (node (node (lf 15033704600) (lf 12483723436) (lf 15033704600) (lf 15033704600)) (node (lf 103367511432038939215151126) (lf 8412724221582542372950) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056439) (lf 74771756843016) (lf 2056439) (lf 2056439)) (lf 1474716)) (node (node (lf 7449600047) (lf 1035927981933772854) (lf 7449600047) (lf 7449600047)) (node (lf 15101304989) (lf 134702523547656) (lf 15101304989) (lf 15101304989)) (node (lf 69826438225983) (lf 7969849198544423469064) (lf 69826438225983) (lf 69826438225983)) (lf 125358016593996))) (node (node (node (lf 253969) (lf 8633995044390051610648) (lf 253969) (lf 253969)) (node (lf 125358554316997) (lf 9371927874227233570870) (lf 125358554316997) (lf 125358554316997)) (node (lf 128108608413863) (lf 1103503965234642976) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178801) (lf 7674701306558673305632) (lf 3178801) (lf 3178801))) (node (node (lf 88520954929289) (lf 1053942378832674870) (lf 88520954929289) (lf 88520954929289)) (node (lf 62128917192721) (lf 8855401037858544992332) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826438324327) (lf 134705745166440) (lf 69826438324327) (lf 69826438324327)) (node (lf 3391851) (lf 1071971072872398928) (lf 3391851) (lf 3391851))) (node (node (lf 10847144907794593103878) (lf 112162669690956) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 53332287348821) (lf 9150666042126304673878) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523817079) (lf 8191029983444245594120) (lf 8523817079) (lf 8523817079)) (lf 15302230116)) (node (node (lf 101716973625493) (lf 1008918478797406284) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202833862875) (lf 137999446966284) (lf 140202833862875) (lf 140202833862875)) (node (lf 17248952545) (lf 936831191234035724) (lf 17248952545) (lf 17248952545)) (lf 123159932829786))) (node (node (node (lf 5570224147) (lf 9150548914451132366872) (lf 5570224147) (lf 5570224147)) (node (lf 14027382921) (lf 963886880972783700) (lf 14027382921) (lf 14027382921)) (node (lf 132506789404901) (lf 1103489671985922086) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211591) (lf 882806693175001126) (lf 3211591) (lf 3211591))) (node (node (lf 7969822190145161576584) (lf 1080976071224852556) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 5839151171) (lf 9150666036628746534988) (lf 5839151171) (lf 5839151171)) (node (lf 62129856913457) (lf 1103490773510832196) (lf 62129856913457) (lf 62129856913457)) (node (lf 3424633) (lf 1044939574134521918) (lf 3424633) (lf 3424633))) (node (node (lf 15637815461) (lf 1008922876307046484) (lf 15637815461) (lf 15637815461)) (node (lf 119311441764505) (lf 9150612004428334268512) (lf 119311441764505) (lf 119311441764505)) (node (lf 16577781943) (lf 8560009900915381501960) (lf 16577781943) (lf 16577781943)) (lf 15302295652)) (node (node (lf 7010591510958326464662) (lf 1035945574119817302) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025179345) (lf 134702523645972) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178761) (lf 7969714097152671875092) (lf 3178761) (lf 3178761)) (lf 131956831289446)))) (node (node (node (node (lf 286739) (lf 1026915283241828376) (lf 286739) (lf 286739)) (node (lf 4228309039) (lf 918836590779400246) (lf 4228309039) (lf 4228309039)) (node (lf 6913024035) (lf 137999446966298) (lf 6913024035) (lf 6913024035)) (node (lf 3211543) (lf 999900282413105174) (lf 3211543) (lf 3211543))) (node (node (lf 84022336846697872777953286) (lf 12483657884) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 58829979623499) (lf 1117015865373425760) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925227) (lf 138003608223786) (lf 1925227) (lf 1925227)) (node (lf 3359063) (lf 8560289140584953397286) (lf 3359063) (lf 3359063))) (node (node (lf 6375596055) (lf 1080987066341130336) (lf 6375596055) (lf 6375596055)) (node (lf 121510330671253) (lf 8634112170965712289876) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445818463007429755056) (lf 1130534362313244752) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 112160387203096) (lf 8560289168072744091736) (lf 112160387203096) (lf 112160387203096))) (node (node (lf 15839133869) (lf 1080990365949755494) (lf 15839133869) (lf 15839133869)) (node (lf 1558297154224275482) (lf 1103463281693196296) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 2056379) (lf 7010555456314998652936) (lf 2056379) (lf 2056379)) (lf 14631256154))) (node (node (node (lf 319495) (lf 954865385785163800) (lf 319495) (lf 319495)) (node (lf 1613893) (lf 8486457137089800208438) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 138004682096666) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195173) (lf 8560262110191096102934) (lf 3195173) (lf 3195173))) (node (node (lf 18143619751945) (lf 126455918067814) (lf 18143619751945) (lf 18143619751945)) (node (lf 1062970472298815684) (lf 1144050657277231224) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16175177901) (lf 1130534360165761072) (lf 16175177901) (lf 16175177901)) (node (lf 3408225) (lf 936856486981271620) (lf 3408225) (lf 3408225))) (node (node (lf 2886000675) (lf 123157383315552) (lf 2886000675) (lf 2886000675)) (node (lf 122610110881943) (lf 9150593984532266614870) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056419) (lf 7010429355525432049672) (lf 2056419) (lf 2056419)) (lf 128653330300935)) (node (node (lf 1369155862660497424) (lf 112162669756492) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1826911) (lf 1103490769484300296) (lf 1826911) (lf 1826911)) (node (lf 141304358887647) (lf 7305793433487435923464) (lf 141304358887647) (lf 141304358887647)) (lf 136353133035596))) (node (node (node (lf 2214731789) (lf 8412670144302153367576) (lf 2214731789) (lf 2214731789)) (node (lf 12027736546106338197510) (lf 8634112154473037873206) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266394310) (lf 1103473179177041956) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359031) (lf 8560226086891635212320) (lf 3359031) (lf 3359031))) (node (node (lf 119309428007063) (lf 117660227698774) (lf 119309428007063) (lf 119309428007063)) (node (lf 12396716473473078771728) (lf 9150593979034708475980) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 110621361574202983892762670) (lf 1130511271360757822) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3285391) (lf 1044957171689521246) (lf 3285391) (lf 3285391))) (node (node (lf 11879637157) (lf 123157785968736) (lf 11879637157) (lf 11879637157)) (node (lf 53332287348761) (lf 8634085152666482901082) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523800679) (lf 747672307484540936) (lf 8523800679) (lf 8523800679)) (lf 16644407416)) (node (node (lf 1098979476296204436) (lf 1144026467618766924) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1144037465621479638) (lf 134701985955852) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3219847) (lf 12348637196) (lf 3219847) (lf 3219847)) (lf 131956025983066))) (node (node (node (lf 1243039678052057092) (lf 8412724187497681911832) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 14564335813) (lf 1053958873520357460) (lf 14564335813) (lf 14564335813)) (node (lf 136905372803303) (lf 1103496269055787046) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342663) (lf 972878685722574886) (lf 3342663) (lf 3342663))) (node (node (lf 155037179559963) (lf 1026937273742819412) (lf 155037179559963) (lf 155037179559963)) (node (lf 14698586323) (lf 8412679184486756958292) (lf 14698586323) (lf 14698586323)) (node (lf 1657386792662138928) (lf 138001997447238) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 3539321) (lf 8191327250706466537534) (lf 3539321) (lf 3539321))) (node (node (lf 12416589961) (lf 1080980470345105492) (lf 12416589961) (lf 12416589961)) (node (lf 16711885015) (lf 9371981940512506298464) (lf 16711885015) (lf 16711885015)) (node (lf 206716307161192) (lf 8191093033839028895752) (lf 206716307161192) (lf 206716307161192)) (lf 16644472952)) (node (node (lf 9076653869361651826838) (lf 1008926175378800730) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890961617) (lf 1103500665894404116) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293449) (lf 7969849205141493235732) (lf 3293449) (lf 3293449)) (lf 136355146301546)))) (node (node (node (node (lf 872488965) (lf 102266662223896) (lf 872488965) (lf 872488965)) (node (lf 139650796044470) (lf 1026922981836488758) (lf 139650796044470) (lf 139650796044470)) (node (lf 15772459235) (lf 138000520839194) (lf 15772459235) (lf 15772459235)) (node (lf 3326231) (lf 7674701301061115166742) (lf 3326231) (lf 3326231))) (node (node (lf 12215058583) (lf 125355869569124) (lf 12215058583) (lf 12215058583)) (node (lf 12175328519692063694914) (lf 1080989267377651812) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1630361895557480490) (lf 1130507971886301232) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3227993) (lf 1071965570347876394) (lf 3227993) (lf 3227993))) (node (node (lf 2214797329) (lf 1144039660147687524) (lf 2214797329) (lf 2214797329)) (node (lf 9003002017000365523092) (lf 8855491114249139077204) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 811091) (lf 1130534363252768862) (lf 811091) (lf 811091)) (lf 125354526933016)) (node (node (lf 3288719399) (lf 1144050656337707128) (lf 3288719399) (lf 3288719399)) (node (lf 137453719216338) (lf 1103469878763061256) (lf 137453719216338) (lf 137453719216338)) (node (lf 2105589) (lf 891813890416492552) (lf 2105589) (lf 2105589)) (lf 128655343566855))) (node (node (node (lf 9739988966106397196292) (lf 1053944577587494936) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 55530505150469) (lf 9371900852629469298742) (lf 55530505150469) (lf 55530505150469)) (node (lf 61029942616103) (lf 137999447048224) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227943) (lf 1071947978161569818) (lf 3227943) (lf 3227943))) (node (node (lf 10330573015638421454868) (lf 139650057601150) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 7449747535) (lf 8486457149184428113996) (lf 7449747535) (lf 7449747535)) (node (lf 8855504637150434525356) (lf 138001998348358) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3539297) (lf 1044943977549987910) (lf 3539297) (lf 3539297))) (node (node (lf 15369347237) (lf 136351522848888) (lf 15369347237) (lf 15369347237)) (node (lf 122609976533143) (lf 8855464093750886432854) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859763) (lf 6124994647185017716744) (lf 1859763) (lf 1859763)) (lf 1474732)) (node (node (lf 3691405347) (lf 123157786034272) (lf 3691405347) (lf 3691405347)) (node (lf 69825498701911) (lf 1103496267042521096) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881521099734106302) (lf 8191246156226359771144) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 126458065109076))) (node (node (node (lf 3288473609) (lf 9150539907251877609496) (lf 3288473609) (lf 3288473609)) (node (lf 15503909063) (lf 954875283671515212) (lf 15503909063) (lf 15503909063)) (node (lf 9076870068535266164902) (lf 1130507971080994852) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506497) (lf 828753601907441700) (lf 3506497) (lf 3506497))) (node (node (lf 119307280490633) (lf 126456320720998) (lf 119307280490633) (lf 119307280490633)) (node (lf 16175079633) (lf 9150611993433217990732) (lf 16175079633) (lf 16175079633)) (node (lf 140203773485287) (lf 1130517868430622782) (lf 140203773485287) (lf 140203773485287)) (node (lf 3457393) (lf 8560172060188781084734) (lf 3457393) (lf 3457393))) (node (node (lf 12416589991) (lf 131953878990960) (lf 12416589991) (lf 12416589991)) (node (lf 66526426865689) (lf 8855473103149164445786) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114800375) (lf 855758700152045576) (lf 17114800375) (lf 17114800375)) (lf 112162266251271)) (node (node (lf 11437512784544503578662) (lf 1026937275353432148) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843297) (lf 16844931084) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 972881979022753804) (lf 3293443) (lf 3293443)) (lf 126458870415456))) (node (node (node (lf 117110136348821) (lf 8486529178191163850776) (lf 117110136348821) (lf 117110136348821)) (node (lf 14564237449) (lf 1008923976758198358) (lf 14564237449) (lf 14564237449)) (node (lf 16712016103) (lf 1130531060959739942) (lf 16712016103) (lf 16712016103)) (node (lf 3260747) (lf 7305766428382346068006) (lf 3260747) (lf 3260747))) (node (node (lf 120957017759892) (lf 1144030864054665300) (lf 120957017759892) (lf 120957017759892)) (node (lf 48933972369477) (lf 9150548947436481200212) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192074417) (lf 1130531063107223622) (lf 132507192074417) (lf 132507192074417)) (node (lf 3359103) (lf 8781695118660283990078) (lf 3359103) (lf 3359103))) (node (node (lf 828759099600830600) (lf 1026938374328189014) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 136904298930389) (lf 8855473108646722584676) (lf 136904298930389) (lf 136904298930389)) (node (lf 141303956299961) (lf 7010510420318724866056) (lf 141303956299961) (lf 141303956299961)) (lf 112162400469046)) (node (node (lf 136901614297269) (lf 1035951071677956192) (lf 136901614297269) (lf 136901614297269)) (node (lf 141302345375905) (lf 137998775828502) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244301) (lf 7010483406417541988374) (lf 3244301) (lf 3244301)) (lf 94568470216728)))) (node (node (node (node (lf 1409392645) (lf 981883685014552600) (lf 1409392645) (lf 1409392645)) (node (lf 516145) (lf 1116994974384062518) (lf 516145) (lf 516145)) (node (lf 57731139018789) (lf 138001863180314) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162395) (lf 8781505945485701529622) (lf 3162395) (lf 3162395))) (node (node (lf 14362787991) (lf 100067639001142) (lf 14362787991) (lf 14362787991)) (node (lf 42336231399437) (lf 1080990366889279590) (lf 42336231399437) (lf 42336231399437)) (node (lf 137454793089250) (lf 138000521052208) (lf 137454793089250) (lf 137454793089250)) (node (lf 3391835) (lf 7969849220534656024624) (lf 3391835) (lf 3391835))) (node (node (lf 123705863938201) (lf 1080992563899269226) (lf 123705863938201) (lf 123705863938201)) (node (lf 52232775720983) (lf 8412697199984778100822) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056437) (lf 74768535617544) (lf 2056437) (lf 2056437)) (lf 136349643374616)) (node (node (lf 4228243499) (lf 963870387895713846) (lf 4228243499) (lf 4228243499)) (node (lf 14832853197) (lf 1130494775062216712) (lf 14832853197) (lf 14832853197)) (node (lf 2007261) (lf 1044936277747367944) (lf 2007261) (lf 2007261)) (lf 17047175294))) (node (node (node (lf 1253513) (lf 7896125281440327368728) (lf 1253513) (lf 1253513)) (node (lf 14295867589) (lf 9150548930943806783542) (lf 14295867589) (lf 14295867589)) (node (lf 108203214782563847118798886) (lf 1130512368859136032) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195179) (lf 936849888300892192) (lf 3195179) (lf 3195179))) (node (node (lf 88520954929301) (lf 963870386285101110) (lf 88520954929301) (lf 88520954929301)) (node (lf 6375989319) (lf 8265105227498765598796) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929839) (lf 138002669437008) (lf 62129856929839) (lf 62129856929839)) (node (lf 3457381) (lf 122058139484234) (lf 3457381) (lf 3457381))) (node (node (lf 1368103) (lf 954863188104085558) (lf 1368103) (lf 1368103)) (node (lf 9076770979996205891734) (lf 9150621006130030886998) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007269) (lf 7231799291609604079624) (lf 2007269) (lf 2007269)) (lf 13691617356)) (node (node (lf 12550856883) (lf 139650460450942) (lf 12550856883) (lf 12550856883)) (node (lf 69825364451407) (lf 1130525561388253192) (lf 69825364451407) (lf 69825364451407)) (node (lf 17249067249) (lf 8560262102494514708488) (lf 17249067249) (lf 17249067249)) (lf 125358687682646))) (node (node (node (lf 5436219409) (lf 8412679151501408124952) (lf 5436219409) (lf 5436219409)) (node (lf 15637995717) (lf 1053954475473846348) (lf 15637995717) (lf 15637995717)) (node (lf 66527500755045) (lf 1130500274633703462) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195205) (lf 891803990382428198) (lf 3195205) (lf 3195205))) (node (node (lf 119309428072601) (lf 963882480913006668) (lf 119309428072601) (lf 119309428072601)) (node (lf 6107603027) (lf 9150621000632472748108) (lf 6107603027) (lf 6107603027)) (node (lf 139654084813030) (lf 1130525565012131902) (lf 139654084813030) (lf 139654084813030)) (node (lf 3506547) (lf 8191246185913173721150) (lf 3506547) (lf 3506547))) (node (node (lf 15637880999) (lf 981896880496263244) (lf 15637880999) (lf 15637880999)) (node (lf 12691900403601495457816) (lf 9372026973210245202010) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 17114783975) (lf 999873890375385096) (lf 17114783975) (lf 17114783975)) (lf 117659824472071)) (node (node (lf 101717107957911) (lf 1144030865665278036) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287299617) (lf 138004682096652) (lf 53332287299617) (lf 53332287299617)) (node (lf 3482023) (lf 1044953867785797644) (lf 3482023) (lf 3482023)) (lf 128658162139236))) (node (node (node (lf 116560313417877) (lf 9371972893730832941080) (lf 116560313417877) (lf 116560313417877)) (node (lf 15638077577) (lf 1117010367815286870) (lf 15638077577) (lf 15638077577)) (node (lf 16175145189) (lf 16443179050) (lf 16175145189) (lf 16175145189)) (node (lf 3244369) (lf 891803990651093030) (lf 3244369) (lf 3244369))) (node (node (lf 2214846491) (lf 1053959971018719318) (lf 2214846491) (lf 2214846491)) (node (lf 1531272257522515988) (lf 8634085149367948017748) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 132507057660081) (lf 138003205521482) (lf 132507057660081) (lf 132507057660081)) (node (lf 3473791) (lf 8781623065464292442182) (lf 3473791) (lf 3473791))) (node (node (lf 1044936280432230536) (lf 1080983768879988826) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 16711950553) (lf 9372026978707803340900) (lf 16711950553) (lf 16711950553)) (node (lf 9445854497302812360920) (lf 7969741112153366380552) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 128655075131446)) (node (node (lf 16711622837) (lf 1080989266974998628) (lf 16711622837) (lf 16711622837)) (node (lf 9445746397716005126304) (lf 138001058545686) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211535) (lf 8560027923010472411158) (lf 3211535) (lf 3211535)) (lf 1026906487148806168))))) (node (node (node (node (node (lf 155653) (lf 954857689203769368) (lf 155653) (lf 155653)) (node (lf 16778772667) (lf 1144040761269928038) (lf 16778772667) (lf 16778772667)) (node (lf 7181475939) (lf 1130517865746268182) (lf 7181475939) (lf 7181475939)) (node (lf 3227925) (lf 855785094336987158) (lf 3227925) (lf 3227925))) (node (node (lf 47830836387863) (lf 9372062965723380514840) (lf 47830836387863) (lf 47830836387863)) (node (lf 1044953874094915720) (lf 1026943872825852000) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16712081641) (lf 16844931114) (lf 16712081641) (lf 16712081641)) (node (lf 3473749) (lf 1071947978161864742) (lf 3473749) (lf 3473749))) (node (node (lf 4228112411) (lf 1026943870812586080) (lf 4228112411) (lf 4228112411)) (node (lf 117112149942421) (lf 8634103163766457532500) (lf 117112149942421) (lf 117112149942421)) (node (lf 8892402629997261095088) (lf 1103503968455868496) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 100065759117336) (lf 1071984262045827146) (lf 100065759117336) (lf 100065759117336))) (node (node (lf 1342130966160039970) (lf 1035953270164340836) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 1794139) (lf 9372063010803357253738) (lf 1794139) (lf 1794139)) (node (lf 2089211) (lf 891787497708011528) (lf 2089211) (lf 2089211)) (lf 14228602964))) (node (node (node (lf 4630814725) (lf 7822239225953552613400) (lf 4630814725) (lf 4630814725)) (node (lf 4765294659) (lf 8633995060882726027318) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 138003608223770) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178785) (lf 936831191234461718) (lf 3178785) (lf 3178785))) (node (node (lf 18143619768329) (lf 119858848301146) (lf 18143619768329) (lf 18143619768329)) (node (lf 129756332400836) (lf 1144042960695836778) (lf 129756332400836) (lf 129756332400836)) (node (lf 15906726061) (lf 1103509463866605616) (lf 15906726061) (lf 15906726061)) (node (lf 3318163) (lf 1044939579503476798) (lf 3318163) (lf 3318163))) (node (node (lf 123156108116120) (lf 112162267037772) (lf 123156108116120) (lf 123156108116120)) (node (lf 103367511405016791359471638) (lf 8486511197877514797142) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023651) (lf 999873890375270408) (lf 2023651) (lf 2023651)) (lf 1523868)) (node (node (lf 1450033) (lf 1053942380443287606) (lf 1450033) (lf 1450033)) (node (lf 14832804045) (lf 138001058430984) (lf 14832804045) (lf 14832804045)) (node (lf 1720444884563640414) (lf 8191210127429340741640) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 126457528238156))) (node (node (node (lf 385041) (lf 9150503878454858579992) (lf 385041) (lf 385041)) (node (lf 1630279) (lf 8412724203990356328502) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 1130525562998865952) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211569) (lf 7969849211738563002400) (lf 3211569) (lf 3211569))) (node (node (lf 101715631349911) (lf 1080963976596946998) (lf 101715631349911) (lf 101715631349911)) (node (lf 12396644407632502292496) (lf 9150548943038434689100) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 61030076833871) (lf 134706147819630) (lf 61030076833871) (lf 61030076833871)) (node (lf 3441003) (lf 999917876880851032) (lf 3441003) (lf 3441003))) (node (node (lf 88859811120685952352403462) (lf 116560716202068) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 66526426882133) (lf 9372026971011221946454) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147495) (lf 8559964864919107715080) (lf 8121147495) (lf 8121147495)) (lf 15436447846)) (node (node (lf 1098979476296319140) (lf 1026932877306921036) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 140202833862871) (lf 134701180551180) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162371) (lf 101166210138124) (lf 3162371) (lf 3162371)) (lf 125358956118106))) (node (node (node (lf 1220629) (lf 9371909843336049639448) (lf 1220629) (lf 1220629)) (node (lf 15638143175) (lf 1008922877246570580) (lf 15638143175) (lf 15638143175)) (node (lf 136904835916005) (lf 1103490771497566246) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227975) (lf 891813892429758502) (lf 3227975) (lf 3227975))) (node (node (lf 7969822190145161560200) (lf 1144026466008154188) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 5839151123) (lf 9372026965513663807564) (lf 5839151123) (lf 5839151123)) (node (lf 62129856716849) (lf 138001863229508) (lf 62129856716849) (lf 62129856716849)) (node (lf 3449251) (lf 7969930293024530235454) (lf 3449251) (lf 3449251))) (node (node (lf 12416491657) (lf 1026937274816561236) (lf 12416491657) (lf 12416491657)) (node (lf 15101272279) (lf 9371972933313251541088) (lf 15101272279) (lf 15101272279)) (node (lf 16577650871) (lf 7010501413119470108680) (lf 16577650871) (lf 16577650871)) (lf 15436513382)) (node (node (lf 9076653869361651925158) (lf 1080981570393604182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025179297) (lf 1103489670777962516) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211529) (lf 8560009907512451268628) (lf 3211529) (lf 3211529)) (lf 136354877866086)))) (node (node (node (node (lf 548883) (lf 1116987275789402136) (lf 548883) (lf 548883)) (node (lf 8523341879) (lf 954865387798429750) (lf 8523341879) (lf 8523341879)) (node (lf 7181459523) (lf 137999715434522) (lf 7181459523) (lf 7181459523)) (node (lf 3227927) (lf 1044936278686892054) (lf 3227927) (lf 3227927))) (node (node (lf 84023517438318590189256710) (lf 116559776546900) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 58829979639883) (lf 1144037463137697888) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076604459) (lf 134705744511018) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424599) (lf 8781650069469870669862) (lf 3424599) (lf 3424599))) (node (node (lf 6375858207) (lf 1035953269090599012) (lf 6375858207) (lf 6375858207)) (node (lf 9003002018649834406084) (lf 8855473099850629562452) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974947) (lf 1103503968992739416) (lf 974947) (lf 974947)) (node (lf 116558433779736) (lf 8781695136252470034526) (lf 116558433779736) (lf 116558433779736))) (node (node (lf 15839109284) (lf 1117019162968784998) (lf 15839109284) (lf 15839109284)) (node (lf 1558295504352788506) (lf 1103464381204840456) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2105595) (lf 792708306174345224) (lf 2105595) (lf 2105595)) (lf 15033909344))) (node (node (node (lf 581639) (lf 963872585039921176) (lf 581639) (lf 581639)) (node (lf 55530505150531) (lf 8634031089679745056822) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003074085041038983332) (lf 1103472079396962336) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3309861) (lf 8781623039076013375510) (lf 3309861) (lf 3309861))) (node (node (lf 48930482233365) (lf 128654941323370) (lf 48930482233365) (lf 48930482233365)) (node (lf 5436465227) (lf 7896161338824648720460) (lf 5436465227) (lf 5436465227)) (node (lf 15906676941) (lf 138001461477438) (lf 15906676941) (lf 15906676941)) (node (lf 3440993) (lf 999906881764573252) (lf 3440993) (lf 3440993))) (node (node (lf 1351717) (lf 125356406571108) (lf 1351717) (lf 1351717)) (node (lf 135804250415303) (lf 9371954913417183887446) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056403) (lf 7305577260705321746440) (lf 2056403) (lf 2056403)) (lf 131951865233415)) (node (node (lf 16174686381) (lf 116560716267604) (lf 16174686381) (lf 16174686381)) (node (lf 53332690034775) (lf 1130512367248523272) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304358887615) (lf 882780298721918984) (lf 141304358887615) (lf 141304358887615)) (lf 117661971955796))) (node (node (node (lf 3288473613) (lf 8486457120597125791768) (lf 3288473613) (lf 3288473613)) (node (lf 12027736550504384708614) (lf 9371981917422762115126) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266394278) (lf 137999715483684) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424567) (lf 8191327234213792120864) (lf 3424567) (lf 3424567))) (node (node (lf 88520954912905) (lf 119859250954330) (lf 88520954912905) (lf 88520954912905)) (node (lf 15101206733) (lf 8486529206778466173004) (lf 15101206733) (lf 15101206733)) (node (lf 132507192090855) (lf 1103490773108179006) (lf 132507192090855) (lf 132507192090855)) (node (lf 3309935) (lf 1071978769453793374) (lf 3309935) (lf 3309935))) (node (node (lf 12416508069) (lf 125356809224292) (lf 12416508069) (lf 12416508069)) (node (lf 66526426882073) (lf 8855446081551400173658) (lf 66526426882073) (lf 66526426882073)) (node (lf 8523800663) (lf 74769609474056) (lf 8523800663) (lf 8523800663)) (lf 17047060606)) (node (node (lf 1499191) (lf 963886880570130516) (lf 1499191) (lf 1499191)) (node (lf 139653010940122) (lf 138000520839180) (lf 139653010940122) (lf 139653010940122)) (node (lf 3227907) (lf 114361557975052) (lf 3227907) (lf 3227907)) (lf 136354072559706))) (node (node (node (lf 99516339658901) (lf 8486511163792654336024) (lf 99516339658901) (lf 99516339658901)) (node (lf 15638077637) (lf 1080980471284629588) (lf 15638077637) (lf 15638077637)) (node (lf 16175145191) (lf 1130517866820010022) (lf 16175145191) (lf 16175145191)) (node (lf 3162443) (lf 999900283486847014) (lf 3162443) (lf 3162443))) (node (node (lf 1270064574955216914) (lf 1035944472997576788) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 14698602707) (lf 8486466160781729382484) (lf 14698602707) (lf 14698602707)) (node (lf 1657386792661942320) (lf 1130517868967493702) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 3187075) (lf 8560262132181328658494) (lf 3187075) (lf 3187075))) (node (node (lf 15637881009) (lf 1117009267364134996) (lf 15637881009) (lf 15637881009)) (node (lf 14564384921) (lf 8855491120846208843872) (lf 14564384921) (lf 14564384921)) (node (lf 206716307161176) (lf 747672307753074696) (lf 206716307161176) (lf 206716307161176)) (lf 17047126142)) (node (node (lf 9076653868811560468630) (lf 1026940573888315482) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890896033) (lf 1103509461987557396) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326217) (lf 855766396733440022) (lf 3326217) (lf 3326217)) (lf 136355548954736)))) (node (node (node (node (lf 1409359877) (lf 918833290231250968) (lf 1409359877) (lf 1409359877)) (node (lf 17047216314) (lf 1035930181091246134) (lf 17047216314) (lf 17047216314)) (node (lf 15772475619) (lf 16443179034) (lf 15772475619) (lf 15772475619)) (node (lf 3408153) (lf 7969849206241004863510) (lf 3408153) (lf 3408153))) (node (node (lf 14362542231) (lf 126455381196902) (lf 14362542231) (lf 14362542231)) (node (lf 1679437) (lf 1117018064396681316) (lf 1679437) (lf 1679437)) (node (lf 131407546245347) (lf 1103489672657010736) (lf 131407546245347) (lf 131407546245347)) (node (lf 3277145) (lf 1044953867785797674) (lf 3277145) (lf 3277145))) (node (node (lf 6509830169) (lf 1053968767111741542) (lf 6509830169) (lf 6509830169)) (node (lf 9003002018649834291348) (lf 9371999948313946046548) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 679987) (lf 1103512766159634536) (lf 679987) (lf 679987)) (lf 126454038577176)) (node (node (lf 4228259887) (lf 102266796671030) (lf 4228259887) (lf 4228259887)) (node (lf 137453853434066) (lf 1130491476527284232) (lf 137453853434066) (lf 137453853434066)) (node (lf 2105581) (lf 101164197167112) (lf 2105581) (lf 2105581)) (lf 15704997994))) (node (node (node (lf 1188959098322862084) (lf 1116994972370796568) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 55531042021381) (lf 8265105215404137693238) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731273252903) (lf 1130500274231050272) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260711) (lf 127555697704986) (lf 3260711) (lf 3260711))) (node (node (lf 10330573011789929414664) (lf 102266796474422) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5302214727) (lf 8634031101774372962380) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 16443179082) (lf 1957999) (lf 1957999)) (node (lf 3375461) (lf 1071965575314260038) (lf 3375461) (lf 3375461))) (node (node (lf 15369412773) (lf 139650057732222) (lf 15369412773) (lf 15369412773)) (node (lf 9076798002144061571270) (lf 9150611998930776129622) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1728691) (lf 675614713715015688) (lf 1728691) (lf 1728691)) (lf 12215222326)) (node (node (lf 3691405331) (lf 125356809289828) (lf 3691405331) (lf 3691405331)) (node (lf 53332690001951) (lf 1130517864806744072) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445881521099733975230) (lf 8781541966586139164680) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 128657088397396))) (node (node (node (lf 5435957257) (lf 9371900836136794882072) (lf 5435957257) (lf 5435957257)) (node (lf 15436792007) (lf 963882482926272588) (lf 15436792007) (lf 15436792007)) (node (lf 9076870067985174806694) (lf 1103496268921569316) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522881) (lf 972878685588357156) (lf 3522881) (lf 3522881))) (node (node (lf 119309428007061) (lf 128655343976554) (lf 119309428007061) (lf 119309428007061)) (node (lf 131956429430988) (lf 9371972922318135263308) (lf 131956429430988) (lf 131956429430988)) (node (lf 1144046262788374758) (lf 1103500668712976446) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3482023) (lf 8781532989073698357310) (lf 3482023) (lf 3482023))) (node (node (lf 11879637129) (lf 136351925502072) (lf 11879637129) (lf 11879637129)) (node (lf 66526963769369) (lf 9371981937213971415130) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130791) (lf 891787497707880456) (lf 16712130791) (lf 16712130791)) (lf 13691682892)) (node (node (lf 11437512784544503578646) (lf 1035944474608189524) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690018385) (lf 138002668584972) (lf 53332690018385) (lf 53332690018385)) (node (lf 3318163) (lf 999903577189629964) (lf 3318163) (lf 3318163)) (lf 131956428636256))) (node (node (node (lf 98966516727957) (lf 8634103130781108699160) (lf 98966516727957) (lf 98966516727957)) (node (lf 15637979273) (lf 1026938375267713110) (lf 15637979273) (lf 15637979273)) (node (lf 1908967) (lf 1103512761730449446) (lf 1908967) (lf 1908967)) (node (lf 3342667) (lf 7674701309857208188966) (lf 3342667) (lf 3342667))) (node (node (lf 14765260957) (lf 1008923974744932438) (lf 14765260957) (lf 14765260957)) (node (lf 46734814781461) (lf 9371909876321398472788) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419363537) (lf 1103512763877933126) (lf 141303419363537) (lf 141303419363537)) (node (lf 3383707) (lf 1044943972181033030) (lf 3383707) (lf 3383707))) (node (node (lf 1044936280432230564) (lf 1117010366875762774) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 123709622493337) (lf 9371981942711529554020) (lf 123709622493337) (lf 123709622493337)) (node (lf 136905775325369) (lf 7305658325498614562824) (lf 136905775325369) (lf 136905775325369)) (lf 116560447045686)) (node (node (lf 12416639129) (lf 1117015864970772576) (lf 12416639129) (lf 12416639129)) (node (lf 9445746397716005191888) (lf 1130491477466808342) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3260685) (lf 7969714098252183502870) (lf 3260685) (lf 3260685)) (lf 98966516727832)))) (node (node (node (node (lf 2483134469) (lf 1008905282778824728) (lf 2483134469) (lf 2483134469)) (node (lf 516129) (lf 1144016572148334646) (lf 516129) (lf 516129)) (node (lf 1603338648727339076) (lf 138001997414426) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3195163) (lf 882787995303313430) (lf 3195163) (lf 3195163))) (node (node (lf 1253401) (lf 12483723420) (lf 1253401) (lf 1253401)) (node (lf 44535388872717) (lf 1117019163908309094) (lf 44535388872717) (lf 44535388872717)) (node (lf 137454927306978) (lf 1103496269726875696) (lf 137454927306978) (lf 137454927306978)) (node (lf 3440987) (lf 8781505959779352690736) (lf 3440987) (lf 3440987))) (node (node (lf 10805805208) (lf 1144042958682570858) (lf 10805805208) (lf 10805805208)) (node (lf 48934106488855) (lf 8486484176279750525014) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007267) (lf 747672307484426248) (lf 2007267) (lf 2007267)) (lf 139648178307096)) (node (node (lf 7449468971) (lf 981884786405228598) (lf 7449468971) (lf 7449468971)) (node (lf 14832853149) (lf 137997836435464) (lf 14832853149) (lf 14832853149)) (node (lf 1941725) (lf 1071957875511640072) (lf 1941725) (lf 1941725)) (lf 117661435084876))) (node (node (node (lf 147335631970308) (lf 8265060162915189489688) (lf 147335631970308) (lf 147335631970308)) (node (lf 15369609413) (lf 9371909859828724056118) (lf 15369609413) (lf 15369609413)) (node (lf 108203214755541699262988326) (lf 137999447310368) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244331) (lf 972878685319921696) (lf 3244331) (lf 3244331))) (node (node (lf 84122774184073) (lf 1008906382558887990) (lf 84122774184073) (lf 84122774184073)) (node (lf 7449731143) (lf 8412679180088710447180) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574823) (lf 134704671424600) (lf 69826572574823) (lf 69826572574823)) (node (lf 3506533) (lf 127555697705034) (lf 3506533) (lf 3506533))) (node (node (lf 56628540137507) (lf 1035927981396901942) (lf 56628540137507) (lf 56628540137507)) (node (lf 9076798002144061472918) (lf 9371981935014948159574) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007253) (lf 7305586267904576503816) (lf 2007253) (lf 2007253)) (lf 14362706006)) (node (node (lf 102266796671155) (lf 954875283268862028) (lf 102266796671155) (lf 102266796671155)) (node (lf 105784551419033653416149022) (lf 1103509461182251016) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17249067233) (lf 8781650052977196253192) (lf 17249067233) (lf 17249067233)) (lf 126458199326806))) (node (node (node (lf 1543675923) (lf 8486466127796380549144) (lf 1543675923) (lf 1543675923)) (node (lf 13356277897) (lf 1080976073238118476) (lf 13356277897) (lf 13356277897)) (node (lf 66528037642343) (lf 134702523793446) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227973) (lf 1071947978161602598) (lf 3227973) (lf 3227973))) (node (node (lf 119309428007049) (lf 1026932875696308300) (lf 119309428007049) (lf 119309428007049)) (node (lf 5704933443) (lf 9371981929517390020684) (lf 5704933443) (lf 5704933443)) (node (lf 139654017663206) (lf 1103509464806129726) (lf 139654017663206) (lf 139654017663206)) (node (lf 3252619) (lf 8560181067388035842110) (lf 3252619) (lf 3252619))) (node (node (lf 15637733513) (lf 1008918478260535372) (lf 15637733513) (lf 15637733513)) (node (lf 123709622509781) (lf 9372063002007264231514) (lf 123709622509781) (lf 123709622509781)) (node (lf 17114783959) (lf 828750301493461000) (lf 17114783959) (lf 17114783959)) (lf 14362771542)) (node (node (lf 105015777091751) (lf 981902378591273046) (lf 105015777091751) (lf 105015777091751)) (node (lf 1585320401457315920) (lf 1103472078591655956) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3514795) (lf 828744804740546580) (lf 3514795) (lf 3514795)) (lf 136354743648356))) (node (node (node (lf 954862087519273109) (lf 8855473066865280729112) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 15638143113) (lf 1144031965579558998) (lf 15638143113) (lf 15638143113)) (node (lf 16712016101) (lf 16845832234) (lf 16712016101) (lf 16712016101)) (node (lf 3342673) (lf 7969885243834116915238) (lf 3342673) (lf 3342673))) (node (node (lf 2214846487) (lf 1080981568782991446) (lf 2214846487) (lf 2214846487)) (node (lf 12544182333624451366932) (lf 8855446078252865290324) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 141303419314385) (lf 138003608223818) (lf 141303419314385) (lf 141303419314385)) (node (lf 3506559) (lf 8560289158177139441734) (lf 3506559) (lf 3506559))) (node (node (lf 1044936280432214152) (lf 1117012565899018330) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15101272217) (lf 9150639029324633423974) (lf 15101272217) (lf 15101272217)) (node (lf 9445854497302812360888) (lf 8191102041038283653128) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 131953610063926)) (node (node (lf 136901614280857) (lf 1117018063994028132) (lf 136901614280857) (lf 136901614280857)) (node (lf 9445746397715736690848) (lf 1103486372377247766) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3244303) (lf 828753600967917590) (lf 3244303) (lf 3244303)) (lf 1035913686403563544))))) (node (node (node (node (node (lf 286725) (lf 963864888458526744) (lf 286725) (lf 286725)) (node (lf 16778748082) (lf 1117021362528911466) (lf 16778748082) (lf 16778748082)) (node (lf 7181492323) (lf 1130525562327777302) (lf 7181492323) (lf 7181492323)) (node (lf 3277077) (lf 101165136691222) (lf 3277077) (lf 3277077))) (node (node (lf 47832447000599) (lf 12081004700) (lf 47832447000599) (lf 47832447000599)) (node (lf 1044953874766020744) (lf 1035951072080609376) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1974505) (lf 138002668585002) (lf 1974505) (lf 1974505)) (node (lf 3490133) (lf 8560262118987189125158) (lf 3490133) (lf 3490133))) (node (node (lf 6375596059) (lf 1035951070067343456) (lf 6375596059) (lf 6375596059)) (node (lf 121510599237781) (lf 8855464092651374805076) (lf 121510599237781) (lf 121510599237781)) (node (lf 9445818464107209818288) (lf 1130525566220091472) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 12483493912) (lf 8560262142076933308496) (lf 12483493912) (lf 12483493912))) (node (node (lf 11812577444) (lf 1080989266438127716) (lf 11812577444) (lf 11812577444)) (node (lf 52232909840411) (lf 9372063014101892137072) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056427) (lf 74771757088776) (lf 2056427) (lf 2056427)) (lf 14362820694))) (node (node (node (lf 73735) (lf 7896026202248525037592) (lf 73735) (lf 73735)) (node (lf 5033730115) (lf 7896161326730020814902) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041039229092) (lf 134705744511002) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244321) (lf 8560226081394077073430) (lf 3244321) (lf 3244321))) (node (node (lf 48930482233367) (lf 123157383184480) (lf 48930482233367) (lf 48930482233367)) (node (lf 129757137731789) (lf 1117024661466447984) (lf 129757137731789) (lf 129757137731789)) (node (lf 16175177957) (lf 1130531061630828592) (lf 16175177957) (lf 16175177957)) (node (lf 3342687) (lf 1071961177267748926) (lf 3342687) (lf 3342687))) (node (node (lf 2617548835) (lf 116560313548884) (lf 2617548835) (lf 2617548835)) (node (lf 119311441748167) (lf 8634085150467459645526) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023635) (lf 6124985639985762959368) (lf 2023635) (lf 2023635)) (lf 15033663584)) (node (node (lf 7583703087) (lf 1080963978207559734) (lf 7583703087) (lf 7583703087)) (node (lf 14832803997) (lf 1130507969201946632) (lf 14832803997) (lf 14832803997)) (node (lf 1720444884563640382) (lf 8560145008904202862600) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1053954470104891399))) (node (node (node (lf 9961593105864873607174) (lf 7896161310237346398232) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 56630687948871) (lf 8486511180285328752694) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805726941383) (lf 1103509462792863776) (lf 135805726941383) (lf 135805726941383)) (node (lf 3244337) (lf 8191210140623480274976) (lf 3244337) (lf 3244337))) (node (node (lf 119307817394327) (lf 112162669559884) (lf 119307817394327) (lf 119307817394327)) (node (lf 12396716465226540220432) (lf 8486484170782192386124) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 61030076833839) (lf 138004682702958) (lf 61030076833839) (lf 61030076833839)) (node (lf 3457387) (lf 1044953873154637912) (lf 3457387) (lf 3457387))) (node (node (lf 15503646887) (lf 117660227829846) (lf 15503646887) (lf 15503646887)) (node (lf 48934106603545) (lf 8412724223781565628506) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121147479) (lf 8781325793804024987656) (lf 8121147479) (lf 8121147479)) (lf 15704883306)) (node (node (lf 1098979476296319124) (lf 1035940076561678412) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 140202699612375) (lf 134701314785292) (lf 140202699612375) (lf 140202699612375)) (node (lf 3187075) (lf 1071947978161569804) (lf 3187075) (lf 3187075)) (lf 126458467762266))) (node (node (node (lf 1243006692703223812) (lf 8265123213309972791320) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 14564253833) (lf 1026937275756085332) (lf 14564253833) (lf 14564253833)) (node (lf 15638257893) (lf 1130512369261789222) (lf 15638257893) (lf 15638257893)) (node (lf 3260743) (lf 101166210433062) (lf 3260743) (lf 3260743))) (node (node (lf 155033153003538) (lf 963886878959517780) (lf 155033153003538) (lf 155033153003538)) (node (lf 6107586579) (lf 9372062994310682837068) (lf 6107586579) (lf 6107586579)) (node (lf 62129454063665) (lf 1103500669115629636) (lf 62129454063665) (lf 62129454063665)) (node (lf 3473785) (lf 8191291221909447508030) (lf 3473785) (lf 3473785))) (node (node (lf 15637880997) (lf 1035944474071318612) (lf 15637880997) (lf 15637880997)) (node (lf 136904298930391) (lf 8634112177562782056544) (lf 136904298930391) (lf 136904298930391)) (node (lf 2039929) (lf 7305649318299359805448) (lf 2039929) (lf 2039929)) (lf 15704948842)) (node (node (lf 9076653869361651925142) (lf 1117010367412633686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025113761) (lf 1103490770289606676) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227913) (lf 8781370836397368541204) (lf 3227913) (lf 3227913)) (lf 139653412798566)))) (node (node (node (node (lf 548899) (lf 1144008873553674264) (lf 548899) (lf 548899)) (node (lf 140200551866551) (lf 963872587053187126) (lf 140200551866551) (lf 140200551866551)) (node (lf 7181459491) (lf 137999849668634) (lf 7181459491) (lf 7181459491)) (node (lf 3277079) (lf 1071957876451164182) (lf 3277079) (lf 3277079))) (node (node (lf 84023517546408279781031942) (lf 117659288174678) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 58829979607107) (lf 1035953271103864932) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630363545429098570) (lf 138004682096682) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3490135) (lf 127555697705002) (lf 3490135) (lf 3490135))) (node (node (lf 1318945) (lf 1053967667600113764) (lf 1318945) (lf 1318945)) (node (lf 9003002018649834406036) (lf 9150621005030519259220) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974931) (lf 1103509466550960216) (lf 974931) (lf 974931)) (lf 119856968712216)) (node (node (lf 129754184655012) (lf 1144040760733057126) (lf 129754184655012) (lf 129754184655012)) (node (lf 1126021967399051474) (lf 1130485978969063432) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2056429) (lf 8191147077034557440008) (lf 2056429) (lf 2056429)) (lf 15302344804))) (node (node (node (lf 1122313) (lf 1026922979823222808) (lf 1122313) (lf 1122313)) (node (lf 55531042021443) (lf 8855392018564662329398) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 1103473178908606496) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 101166210138138) (lf 3162407) (lf 3162407))) (node (node (lf 48929945329673) (lf 131953476206704) (lf 48929945329673) (lf 48929945329673)) (node (lf 5436465223) (lf 8043735291414593568844) (lf 5436465223) (lf 5436465223)) (node (lf 15906676909) (lf 134703329247300) (lf 15906676909) (lf 15906676909)) (node (lf 3490145) (lf 972886383511928902) (lf 3490145) (lf 3490145))) (node (node (lf 160531180961796) (lf 126455918198886) (lf 160531180961796) (lf 160531180961796)) (node (lf 119311441649815) (lf 8486529212276024311894) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056371) (lf 675614712641273864) (lf 2056371) (lf 2056371)) (lf 16644276344)) (node (node (lf 16107577516) (lf 117660227895382) (lf 16107577516) (lf 16107577516)) (node (lf 69825498701915) (lf 134699301814280) (lf 69825498701915) (lf 69825498701915)) (node (lf 140203773386943) (lf 891787497976676360) (lf 140203773386943) (lf 140203773386943)) (lf 123159530176596))) (node (node (node (lf 5435957261) (lf 8634031073187070640152) (lf 5435957261) (lf 5435957261)) (node (lf 12027736550504854511622) (lf 8855491097756464660534) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 8781695141208057757862) (lf 1130500274499485732) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522871) (lf 8560262115688654241824) (lf 3522871) (lf 3522871))) (node (node (lf 101715631349909) (lf 123157785837664) (lf 101715631349909) (lf 101715631349909)) (node (lf 16174948557) (lf 8634103159368411021388) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735787) (lf 1130512370872401982) (lf 140203907735787) (lf 140203907735787)) (node (lf 3375473) (lf 1071984267011932264) (lf 3375473) (lf 3375473))) (node (node (lf 11208532105) (lf 126456320852070) (lf 11208532105) (lf 11208532105)) (node (lf 66526963769429) (lf 8486529214475047567450) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523800631) (lf 792708304429334536) (lf 8523800631) (lf 8523800631)) (lf 12215287862)) (node (node (lf 34638307581975) (lf 981901279079645268) (lf 34638307581975) (lf 34638307581975)) (node (lf 139653010940118) (lf 16443179020) (lf 139653010940118) (lf 139653010940118)) (node (lf 3252619) (lf 118759604551692) (lf 3252619) (lf 3252619)) (lf 139652607492186))) (node (node (node (lf 117108525703317) (lf 9150593950447406153752) (lf 117108525703317) (lf 117108525703317)) (node (lf 14027366537) (lf 1117009268303659092) (lf 14027366537) (lf 14027366537)) (node (lf 16175145191) (lf 1130525563401519142) (lf 16175145191) (lf 16175145191)) (node (lf 3195211) (lf 1044936279760633894) (lf 3195211) (lf 3195211))) (node (node (lf 121506840682645) (lf 1053958871507091540) (lf 121506840682645) (lf 121506840682645)) (node (lf 119861130461395) (lf 8634040113371674230868) (lf 119861130461395) (lf 119861130461395)) (node (lf 1657386792259289136) (lf 1130525565549002822) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 3219847) (lf 8560289153779092930622) (lf 3219847) (lf 3219847))) (node (node (lf 15637815433) (lf 1144030865128407124) (lf 15637815433) (lf 15637815433)) (node (lf 136903762043033) (lf 9372026976508780085344) (lf 136903762043033) (lf 136903762043033)) (node (lf 206716307046488) (lf 6494001586253917896712) (lf 206716307046488) (lf 206716307046488)) (lf 12483739702)) (node (node (lf 12416639157) (lf 1144034164200161370) (lf 12416639157) (lf 12416639157)) (node (lf 141302345441489) (lf 1130531059751780372) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178765) (lf 999881586956779542) (lf 3178765) (lf 3178765)) (lf 139654083887216)))) (node (node (node (node (lf 2483101701) (lf 954862087250280472) (lf 2483101701) (lf 2483101701)) (node (lf 17047216310) (lf 1053944579600760886) (lf 17047216310) (lf 17047216310)) (node (lf 128658297356515) (lf 16845832218) (lf 128658297356515) (lf 128658297356515)) (node (lf 3490073) (lf 8191210135125922136086) (lf 3490073) (lf 3490073))) (node (node (lf 117659959230615) (lf 128654404452458) (lf 117659959230615) (lf 117659959230615)) (node (lf 44535388921925) (lf 1144039662160953444) (lf 44535388921925) (lf 44535388921925)) (node (lf 1126030764565946594) (lf 1103490772168654896) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3342681) (lf 936849889374634032) (lf 3342681) (lf 3342681))) (node (node (lf 6509830161) (lf 1080990364876013670) (lf 6509830161) (lf 6509830161)) (node (lf 1761367) (lf 9150666041026793046100) (lf 1761367) (lf 1761367)) (node (lf 1666396739890462770) (lf 1130534363923857512) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 128653061865496)) (node (node (lf 7449485359) (lf 918834391621926966) (lf 7449485359) (lf 7449485359)) (node (lf 15101305051) (lf 1103472077786349576) (lf 15101305051) (lf 15101305051)) (node (lf 2105565) (lf 972878683709308936) (lf 2105565) (lf 2105565)) (lf 16107651184))) (node (node (node (lf 1188963496369373188) (lf 1144016570135068696) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11953868503918561476612) (lf 8412679167994082541622) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61029808136231) (lf 134702523744288) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309863) (lf 999903577189629978) (lf 3309863) (lf 3309863))) (node (node (lf 10330573015638421454856) (lf 918834390011314230) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 6375989323) (lf 9150539935839179931724) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929895) (lf 16845832266) (lf 62129856929895) (lf 62129856929895)) (node (lf 3391845) (lf 114361557975114) (lf 3391845) (lf 3391845))) (node (node (lf 125906229502117) (lf 102266796605494) (lf 125906229502117) (lf 125906229502117)) (node (lf 8191327264458147414166) (lf 9371972927815693402198) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9224480056518695862450) (lf 828744803935240200) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 12483657735)) (node (node (lf 12282405043) (lf 126456320917606) (lf 12282405043) (lf 12282405043)) (node (lf 69825498701903) (lf 1103500665089097736) (lf 69825498701903) (lf 69825498701903)) (node (lf 9408965512754617893054) (lf 936823494653067272) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 136353669906516))) (node (node (node (lf 3288604689) (lf 8043744270026546003992) (lf 3288604689) (lf 3288604689)) (node (lf 14027382981) (lf 981896881435787340) (lf 14027382981) (lf 14027382981)) (node (lf 1908841) (lf 1103509463061299236) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 8781505953182282924068) (lf 3547567) (lf 3547567))) (node (node (lf 101715631349897) (lf 131953878859888) (lf 101715631349897) (lf 101715631349897)) (node (lf 1728595) (lf 8634112166567665778764) (lf 1728595) (lf 1728595)) (node (lf 131957436268774) (lf 1130522266477199422) (lf 131957436268774) (lf 131957436268774)) (node (lf 3359091) (lf 7674737351848366751806) (lf 3359091) (lf 3359091))) (node (node (lf 15637815463) (lf 139650460385406) (lf 15637815463) (lf 15637815463)) (node (lf 12691900407449987498068) (lf 8855491117547673960538) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16712130775) (lf 74771756957704) (lf 16712130775) (lf 16712130775)) (lf 116560312827911)) (node (node (lf 11437512780695877238806) (lf 1080980470881976404) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690018337) (lf 138003608223756) (lf 53332690018337) (lf 53332690018337)) (node (lf 3350935) (lf 1044939574134423564) (lf 3350935) (lf 3350935)) (lf 136354475212896))) (node (node (node (lf 116558702772373) (lf 8855464059666025971736) (lf 116558702772373) (lf 116558702772373)) (node (lf 15638143185) (lf 1035945574522470486) (lf 15638143185) (lf 15638143185)) (node (lf 136905372803301) (lf 1130534359494672422) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178833) (lf 8560145025396877279270) (lf 3178833) (lf 3178833))) (node (node (lf 14765236372) (lf 1026938373254447190) (lf 14765236372) (lf 14765236372)) (node (lf 48933972254741) (lf 8412724220483030745172) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507191877809) (lf 1130534361642156102) (lf 132507191877809) (lf 132507191877809)) (node (lf 3408255) (lf 1071965570347909190) (lf 3408255) (lf 3408255))) (node (node (lf 1044931881714614408) (lf 1026940573351444570) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 16711885013) (lf 8855491123045232099428) (lf 16711885013) (lf 16711885013)) (node (lf 141303956185273) (lf 747672309900558344) (lf 141303956185273) (lf 141303956185273)) (lf 125356540198966)) (node (node (lf 16711622839) (lf 1144037462735044704) (lf 16711622839) (lf 16711622839)) (node (lf 8302034753247350751392) (lf 137998775959574) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326221) (lf 8560009908611962896406) (lf 3326221) (lf 3326221)) (lf 102265051611160)))) (node (node (node (node (lf 4630618117) (lf 1026919681288339480) (lf 4630618117) (lf 4630618117)) (node (lf 4228259873) (lf 7822338321638029361206) (lf 4228259873) (lf 4228259873)) (node (lf 1603338648727339044) (lf 16844931098) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244315) (lf 7674728322658879438870) (lf 3244315) (lf 3244315))) (node (node (lf 18143619768341) (lf 112162266906700) (lf 18143619768341) (lf 18143619768341)) (node (lf 130306155323589) (lf 1144040761672581222) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177963) (lf 1130517867491098672) (lf 16175177963) (lf 16175177963)) (node (lf 3473755) (lf 8560262124484747264048) (lf 3473755) (lf 3473755))) (node (node (lf 123156108116120) (lf 1144046257217454192) (lf 123156108116120) (lf 123156108116120)) (node (lf 52232641372183) (lf 8855419057754612645974) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007251) (lf 855758700151930888) (lf 2007251) (lf 2007251)) (lf 1409180)) (node (node (lf 4228243495) (lf 1008906384169500726) (lf 4228243495) (lf 4228243495)) (node (lf 15101305045) (lf 1103478674856214536) (lf 15101305045) (lf 15101305045)) (node (lf 1153058959936815324) (lf 7305766411889671651336) (lf 1153058959936815324) (lf 1153058959936815324)) (lf 119860458373196))) (node (node (node (lf 1207006482650996740) (lf 8412634115505134338072) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 15369674949) (lf 8412697182392592056374) (lf 15369674949) (lf 15369674949)) (node (lf 131407277777095) (lf 1103496268653133856) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309867) (lf 1044936279357980704) (lf 3309867) (lf 3309867))) (node (node (lf 101715094462613) (lf 1026920781068402742) (lf 101715094462613) (lf 101715094462613)) (node (lf 1712209) (lf 8486466156383682871372) (lf 1712209) (lf 1712209)) (node (lf 62129856897103) (lf 134705074077790) (lf 62129856897103) (lf 62129856897103)) (node (lf 3457383) (lf 130854232637514) (lf 3457383) (lf 3457383))) (node (node (lf 56628540203047) (lf 1053942379906416694) (lf 56628540203047) (lf 56628540203047)) (node (lf 9076798001593970114710) (lf 8855491115348650704982) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007221) (lf 675614715862499336) (lf 2007221) (lf 2007221)) (lf 14631141466)) (node (node (lf 101716973740181) (lf 963882482523619404) (lf 101716973740181) (lf 101716973740181)) (node (lf 105785658223678075989245982) (lf 1130534357481406472) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 17249018097) (lf 882787994900283404) (lf 17249018097) (lf 17249018097)) (lf 131955757547606))) (node (node (node (lf 1812111379) (lf 8634040080386325397528) (lf 1812111379) (lf 1812111379)) (node (lf 14564335815) (lf 1117004870257147980) (lf 14564335815) (lf 14564335815)) (node (lf 66528037642341) (lf 138001058676774) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342661) (lf 828759099599880230) (lf 3342661) (lf 3342661))) (node (node (lf 7969714099905612644488) (lf 1035940074951065676) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 5704933395) (lf 8855491109851092566092) (lf 5704933395) (lf 5704933395)) (node (lf 1974385) (lf 1130531062570352702) (lf 1974385) (lf 1974385)) (node (lf 3375481) (lf 8781541996272953114686) (lf 3375481) (lf 3375481))) (node (node (lf 12416589989) (lf 1144026467081896012) (lf 12416589989) (lf 12416589989)) (node (lf 14564384981) (lf 8486529217773582450784) (lf 14564384981) (lf 14564384981)) (node (lf 17114783927) (lf 7010483398720960593928) (lf 17114783927) (lf 17114783927)) (lf 14631207002)) (node (node (lf 105015777091735) (lf 1008923976355545174) (lf 105015777091735) (lf 105015777091735)) (node (lf 1585320401457315872) (lf 1103473178103300116) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3547567) (lf 7010438369321756573716) (lf 3547567) (lf 3547567)) (lf 139653278580836))) (node (node (node (lf 1237015) (lf 9150620972045170425880) (lf 1237015) (lf 1237015)) (node (lf 1044953874766020804) (lf 1008926175781453914) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16712016101) (lf 134702925594666) (lf 16712016101) (lf 16712016101)) (node (lf 3375445) (lf 8191246172719034187814) (lf 3375445) (lf 3375445))) (node (node (lf 4228128799) (lf 1144031963566293078) (lf 4228128799) (lf 4228128799)) (node (lf 1531270608053633044) (lf 9150593983432754987092) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 141303419117745) (lf 134705744511050) (lf 141303419117745) (lf 141303419117745)) (node (lf 10470227992) (lf 8781650087062056714310) (lf 10470227992) (lf 10470227992))) (node (node (lf 163830319898658) (lf 1144034163663290458) (lf 163830319898658) (lf 163830319898658)) (node (lf 136904298930329) (lf 9150666050922397696102) (lf 136904298930329) (lf 136904298930329)) (node (lf 9445854497302812229816) (lf 8781397851398063046664) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 136351656640566)) (node (node (lf 16711622809) (lf 1144039661758300260) (lf 16711622809) (lf 16711622809)) (node (lf 9445746396616225063072) (lf 1130507970141470742) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3260687) (lf 7305658333195195957270) (lf 3260687) (lf 3260687)) (lf 1053928084913078296))))) (node (node (node (node (node (lf 548869) (lf 1008900884732313624) (lf 548869) (lf 548869)) (node (lf 1564735) (lf 1144046258828066928) (lf 1564735) (lf 1564735)) (node (lf 6913024067) (lf 1103509462121775126) (lf 6913024067) (lf 6913024067)) (node (lf 3162391) (lf 972878684648833046) (lf 3162391) (lf 3162391))) (node (node (lf 47832447049751) (lf 100067102130230) (lf 47832447049751) (lf 47832447049751)) (node (lf 1044953874766004360) (lf 1053965470590124128) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 2040041) (lf 138003205521450) (lf 2040041) (lf 2040041)) (node (lf 3539285) (lf 8781623047872106397734) (lf 3539285) (lf 3539285))) (node (node (lf 4228112407) (lf 1053965468576858208) (lf 4228112407) (lf 4228112407)) (node (lf 119311307415701) (lf 9150611997831264501844) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445818464106941382832) (lf 1103509466014089296) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 918817891967762439) (lf 8560289163674697580624) (lf 918817891967762439) (lf 918817891967762439))) (node (node (lf 129754184655012) (lf 1117018063457157220) (lf 129754184655012) (lf 129754184655012)) (node (lf 1558297154224275530) (lf 134699301306376) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2056411) (lf 999873890375516168) (lf 2056411) (lf 2056411)) (lf 119859250413575))) (node (node (node (lf 188423) (lf 9150404799263056248856) (lf 188423) (lf 188423)) (node (lf 5033746499) (lf 8412670160794827784246) (lf 5033746499) (lf 5033746499)) (node (lf 9003056068993060733092) (lf 138004279394330) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277089) (lf 8781587010278994346006) (lf 3277089) (lf 3277089))) (node (node (lf 48929945346057) (lf 125356406440036) (lf 48929945346057) (lf 48929945346057)) (node (lf 129757137707204) (lf 1144046259230720112) (lf 129757137707204) (lf 129757137707204)) (node (lf 16175177933) (lf 1103512762401538096) (lf 16175177933) (lf 16175177933)) (node (lf 3375457) (lf 107764488159300) (lf 3375457) (lf 3375457))) (node (node (lf 2885984291) (lf 117659825176662) (lf 2885984291) (lf 2885984291)) (node (lf 122610110881991) (lf 8855446079352376918102) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023603) (lf 828743704423596040) (lf 2023603) (lf 2023603)) (lf 15302099044)) (node (node (lf 7583703057) (lf 1144014372990861366) (lf 7583703057) (lf 7583703057)) (node (lf 14832738461) (lf 1103489669972656136) (lf 14832738461) (lf 14832738461)) (node (lf 1720444884563509310) (lf 8781505937789120135176) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 131955086458956))) (node (node (node (lf 1140957193) (lf 8265096191712208519192) (lf 1140957193) (lf 1140957193)) (node (lf 12027664488512300269574) (lf 8634103147273783115830) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407143297191) (lf 1130534359092019232) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309873) (lf 8560145022098342395936) (lf 3309873) (lf 3309873))) (node (node (lf 101715094462601) (lf 116560716070996) (lf 101715094462601) (lf 101715094462601)) (node (lf 101553901350691461298487312) (lf 8634085144969901506636) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 69826438291503) (lf 1103489673596534846) (lf 69826438291503) (lf 69826438291503)) (node (lf 3244399) (lf 1071975470918910040) (lf 3244399) (lf 3244399))) (node (node (lf 15436529831) (lf 119859251085402) (lf 15436529831) (lf 15436529831)) (node (lf 66526963769431) (lf 8486511200076538052698) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 738665108095582216) (lf 8121147447) (lf 8121147447)) (lf 16107536496)) (node (node (lf 1098977826827436180) (lf 1080976072835465292) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123160269373654) (lf 16844668940) (lf 123160269373654) (lf 123160269373654)) (node (lf 3195139) (lf 107764488110092) (lf 3195139) (lf 3195139)) (lf 128657491050586))) (node (node (node (lf 10182981044251920580612) (lf 9371927857734559154200) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 15637995657) (lf 1035944475010842708) (lf 15637995657) (lf 15637995657)) (node (lf 15638257893) (lf 137999849963558) (lf 15638257893) (lf 15638257893)) (node (lf 3293511) (lf 936849888703545382) (lf 3293511) (lf 3293511))) (node (node (lf 1270064574955216914) (lf 1008922875233304660) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 14430150867) (lf 8265105231896812109908) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662138960) (lf 1103509465208782916) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 3506553) (lf 8560226103384309628990) (lf 3506553) (lf 3506553))) (node (node (lf 15637717129) (lf 1053958872580833364) (lf 15637717129) (lf 15637717129)) (node (lf 123709622509721) (lf 8855473106447699329120) (lf 123709622509721) (lf 123709622509721)) (node (lf 1693419988264484952) (lf 738665110645800968) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 16107602032)) (node (node (lf 9076626847213796245654) (lf 1144031965176905814) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 141302345490593) (lf 1103496267847827476) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260681) (lf 828753600833699860) (lf 3260681) (lf 3260681)) (lf 131957099724906)))) (node (node (node (node (lf 9518817198302440767492) (lf 819754098428919832) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12819316918) (lf 1008908583326974006) (lf 12819316918) (lf 12819316918)) (node (lf 15504023779) (lf 16844668954) (lf 15504023779) (lf 15504023779)) (node (lf 3293463) (lf 7305766419586253045782) (lf 3293463) (lf 3293463))) (node (node (lf 118209782161559) (lf 123156846313568) (lf 118209782161559) (lf 118209782161559)) (node (lf 12175256455500821782594) (lf 1053967669613379684) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 1630363545429098538) (lf 134702523875376) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3178841) (lf 1044939574134423594) (lf 3178841) (lf 3178841))) (node (node (lf 2214846489) (lf 1080989265364385892) (lf 2214846489) (lf 2214846489)) (node (lf 9002984002601856041108) (lf 9371981933915436531796) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974899) (lf 1103509466953613406) (lf 974899) (lf 974899)) (lf 123155503644696)) (node (node (lf 3288719403) (lf 1117024660526923888) (lf 3288719403) (lf 3288719403)) (node (lf 137453853442267) (lf 137997836304392) (lf 137453853442267) (lf 137453853442267)) (node (lf 2056413) (lf 855785093397463048) (lf 2056413) (lf 2056413)) (lf 15436562534))) (node (node (node (lf 9739988966106397196292) (lf 1035930179077980184) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 55531042086981) (lf 9150539923744552026166) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616135) (lf 1130494776672829472) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211559) (lf 891803990382395418) (lf 3211559) (lf 3211559))) (node (node (lf 48930482233353) (lf 136351522717816) (lf 48930482233353) (lf 48930482233353)) (node (lf 6376005711) (lf 8265096220299510841420) (lf 6376005711) (lf 6376005711)) (node (lf 15906480301) (lf 134703463465030) (lf 15906480301) (lf 15906480301)) (node (lf 3514795) (lf 999907981276201030) (lf 3514795) (lf 3514795))) (node (node (lf 12148121765) (lf 131953476337776) (lf 12148121765) (lf 12148121765)) (node (lf 122609976631495) (lf 8634103164865969160278) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859795) (lf 5903633718300100444168) (lf 1859795) (lf 1859795)) (lf 17046929534)) (node (node (lf 1466419) (lf 119859251150938) (lf 1466419) (lf 1466419)) (node (lf 53332690001999) (lf 137997836697608) (lf 53332690001999) (lf 53332690001999)) (node (lf 9445881521099734106334) (lf 7969885227341442498568) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 125358553464916))) (node (node (node (lf 2214731785) (lf 8855392002071987912728) (lf 2214731785) (lf 2214731785)) (node (lf 98531217821735768159698950) (lf 9372062982216054931510) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076843046387410583718) (lf 134702523777060) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3350935) (lf 8560289137286418513952) (lf 3350935) (lf 3350935))) (node (node (lf 101715094446217) (lf 125356809093220) (lf 101715094446217) (lf 101715094446217)) (node (lf 132506252353741) (lf 8855464088253328293964) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735783) (lf 138001460576318) (lf 140203907735783) (lf 140203907735783)) (node (lf 3408241) (lf 8191237178713918963774) (lf 3408241) (lf 3408241))) (node (node (lf 15637733541) (lf 128655344107626) (lf 15637733541) (lf 15637733541)) (node (lf 53332287332377) (lf 9371972930014716657754) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986667575) (lf 101164196773896) (lf 7986667575) (lf 7986667575)) (lf 1523892)) (node (node (lf 11437260579116744491030) (lf 1008922876843917396) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 139652943790294) (lf 138001460477964) (lf 139652943790294) (lf 139652943790294)) (node (lf 3260675) (lf 127555697704972) (lf 3260675) (lf 3260675)) (lf 125359358771296))) (node (node (node (lf 117110136316053) (lf 9371954879332323426328) (lf 117110136316053) (lf 117110136316053)) (node (lf 15638143173) (lf 1144030866067931220) (lf 15638143173) (lf 15638143173)) (node (lf 16712016103) (lf 1103509463195516966) (lf 16712016103) (lf 16712016103)) (node (lf 3244363) (lf 1071957877524906022) (lf 3244363) (lf 3244363))) (node (node (lf 10738704532) (lf 1080980469271363668) (lf 10738704532) (lf 10738704532)) (node (lf 1744981) (lf 8855401042256591503444) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 1103509465343000646) (lf 132507192074449) (lf 132507192074449)) (node (lf 3416479) (lf 8781650082664010203198) (lf 3416479) (lf 3416479))) (node (node (lf 15637880969) (lf 1008923975818674262) (lf 15637880969) (lf 15637880969)) (node (lf 15101272277) (lf 8634112179761805312100) (lf 15101272277) (lf 15101272277)) (node (lf 141303956299993) (lf 828753600028393480) (lf 141303956299993) (lf 141303956299993)) (lf 918834384642424839)) (node (node (lf 101717107974297) (lf 1026943872423198816) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622460577) (lf 1103512760522489876) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195149) (lf 828750302432985110) (lf 3195149) (lf 3195149)) (lf 139654620758136)))) (node (node (node (node (lf 4630585349) (lf 963869286505037848) (lf 4630585349) (lf 4630585349)) (node (lf 139650796044470) (lf 1080966177365033014) (lf 139650796044470) (lf 139650796044470)) (node (lf 1876069) (lf 138001460477978) (lf 1876069) (lf 1876069)) (node (lf 3522841) (lf 8560145016600784257046) (lf 3522841) (lf 3522841))) (node (node (lf 117659959230615) (lf 131952939335792) (lf 117659959230615) (lf 117659959230615)) (node (lf 44535388921869) (lf 1053968769125007462) (lf 44535388921869) (lf 44535388921869)) (node (lf 137454927315179) (lf 1130512369932877872) (lf 137454927315179) (lf 137454927315179)) (node (lf 3359067) (lf 1071957878195994672) (lf 3359067) (lf 3359067))) (node (node (lf 10625756950164884619280) (lf 1144040759659315302) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 52232775721031) (lf 9372026969911710318676) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023669) (lf 675614712372756488) (lf 2023669) (lf 2023669)) (lf 131951596797976)) (node (node (lf 3154468903) (lf 954863188640956470) (lf 3154468903) (lf 3154468903)) (node (lf 14832853205) (lf 1103473177297993736) (lf 14832853205) (lf 14832853205)) (node (lf 2007277) (lf 999900281473581064) (lf 2007277) (lf 2007277)) (lf 16644522104))) (node (node (node (lf 1188963496839159814) (lf 7822338305145354944536) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11953940561512599404548) (lf 8486466144289054965814) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 108203214782563847118798918) (lf 1130507970812559392) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326247) (lf 828753601639006240) (lf 3326247) (lf 3326247))) (node (node (lf 10330573015638421438472) (lf 954863187030343734) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 7449731147) (lf 9371900864724097204300) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574827) (lf 134704134553680) (lf 69826572574827) (lf 69826572574827)) (node (lf 3424613) (lf 118759604551754) (lf 3424613) (lf 3424613))) (node (node (lf 125356406571173) (lf 918834391085056054) (lf 125356406571173) (lf 125356406571173)) (node (lf 9076798002144061571222) (lf 8634112172065223917654) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2040053) (lf 7010438362724686807048) (lf 2040053) (lf 2040053)) (lf 1523884)) (node (node (lf 12550840499) (lf 131953879056496) (lf 12550840499) (lf 12550840499)) (node (lf 69825364451415) (lf 1103503963624030216) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249067257) (lf 999873890375778312) (lf 17249067257) (lf 17249067257)) (lf 123159664394326))) (node (node (node (lf 5436088337) (lf 8265105198911463276568) (lf 5436088337) (lf 5436088337)) (node (lf 14564253893) (lf 1035940076964331596) (lf 14564253893) (lf 14564253893)) (node (lf 62129454243941) (lf 137999849701414) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178821) (lf 101166210170918) (lf 3178821) (lf 3178821))) (node (node (lf 119307817394313) (lf 139650460254334) (lf 119307817394313) (lf 119307817394313)) (node (lf 5839167571) (lf 8855473095452583051340) (lf 5839167571) (lf 5839167571)) (node (lf 139654084813034) (lf 1103503967247908926) (lf 139654084813034) (lf 139654084813034)) (node (lf 3391859) (lf 7969885257028256448574) (lf 3391859) (lf 3391859))) (node (node (lf 12416508041) (lf 954875282731991116) (lf 12416508041) (lf 12416508041)) (node (lf 12691792317210438565912) (lf 9150666044325327929434) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16712130743) (lf 936823494652674056) (lf 16712130743) (lf 16712130743)) (lf 14228553812)) (node (node (lf 11437512784544503480342) (lf 1117009267901005908) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332689952801) (lf 134705744510988) (lf 53332689952801) (lf 53332689952801)) (node (lf 3449251) (lf 118753161986060) (lf 3449251) (lf 3449251)) (lf 139653010145376))) (node (node (node (lf 116560313385109) (lf 9150611964845915668504) (lf 116560313385109) (lf 116560313385109)) (node (lf 14564335753) (lf 1053959973031985238) (lf 14564335753) (lf 14564335753)) (node (lf 16175145189) (lf 138000520839210) (lf 16175145189) (lf 16175145189)) (node (lf 3211601) (lf 8781505954281794551846) (lf 3211601) (lf 3211601))) (node (node (lf 120957017759892) (lf 1035945572509204566) (lf 120957017759892) (lf 120957017759892)) (node (lf 1531272257522516036) (lf 8486511196778003169364) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 132507057856721) (lf 138002668585034) (lf 132507057856721) (lf 132507057856721)) (node (lf 3441023) (lf 8560262136579375169606) (lf 3441023) (lf 3441023))) (node (node (lf 1044936279761125512) (lf 1035947772606201946) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14564368537) (lf 9371999957110039068772) (lf 14564368537) (lf 14564368537)) (node (lf 141303956054201) (lf 7674593206973476683784) (lf 141303956054201) (lf 141303956054201)) (lf 126456051843126)) (node (node (lf 12416622745) (lf 1035953270701211748) (lf 12416622745) (lf 12416622745)) (node (lf 9445746397716005191840) (lf 134702523662358) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3162383) (lf 7969732112650693017622) (lf 3162383) (lf 3162383)) (lf 918820096091717656)))) (node (node (node (node (lf 2483200005) (lf 1080962876816883736) (lf 2483200005) (lf 2483200005)) (node (lf 401441) (lf 8043699250522946633782) (lf 401441) (lf 401441)) (node (lf 1603336999258325028) (lf 138002668584986) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277083) (lf 8560181045397803286550) (lf 3277083) (lf 3277083))) (node (node (lf 13745439023113) (lf 116560313417812) (lf 13745439023113) (lf 13745439023113)) (node (lf 1062970472298815684) (lf 1080992565912535146) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 15906726117) (lf 1103503966308384816) (lf 15906726117) (lf 15906726117)) (node (lf 3490139) (lf 891817192172601406) (lf 3490139) (lf 3490139))) (node (node (lf 15033704604) (lf 100067639132214) (lf 15033704604) (lf 15033704604)) (node (lf 103367511432038939215151174) (lf 9371927891819419615318) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007219) (lf 891787497707765768) (lf 2007219) (lf 2007219)) (lf 12080873479)) (node (node (lf 7449468967) (lf 1026920782679015478) (lf 7449468967) (lf 7449468967)) (node (lf 15101305037) (lf 1130500272620437512) (lf 15101305037) (lf 15101305037)) (node (lf 2089087) (lf 855758700957646856) (lf 2089087) (lf 2089087)) (lf 123158993305676))) (node (node (node (lf 1207006482650996740) (lf 8486421091800106762264) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 125908377247941) (lf 8855419040162426601526) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777063) (lf 1103500666699710496) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326251) (lf 1071957877122252832) (lf 3326251) (lf 3326251))) (node (node (lf 119307280507029) (lf 1035927980323160118) (lf 119307280507029) (lf 119307280507029)) (node (lf 62128917192781) (lf 8634040108973627719756) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856897071) (lf 138003608961118) (lf 62129856897071) (lf 62129856897071)) (node (lf 3342697) (lf 1044949475108126800) (lf 3342697) (lf 3342697))) (node (node (lf 10846928735012479320070) (lf 1116992774689718326) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1777753) (lf 9371999949413457674326) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 7674521149379438624776) (lf 2023543) (lf 2023543)) (lf 15033794656)) (node (node (lf 99517816152213) (lf 981896881033134156) (lf 99517816152213) (lf 99517816152213)) (node (lf 123710025195735) (lf 16844537868) (lf 123710025195735) (lf 123710025195735)) (node (lf 17249018081) (lf 82468338319372) (lf 17249018081) (lf 17249018081)) (lf 136353804124246))) (node (node (node (lf 1812127763) (lf 8855401009271242670104) (lf 1812127763) (lf 1812127763)) (node (lf 15638077639) (lf 1144026468021420108) (lf 15638077639) (lf 15638077639)) (node (lf 1621357445551800420) (lf 1130507971215212582) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3162439) (lf 855785095410728998) (lf 3162439) (lf 3162439))) (node (node (lf 7969822186296669536392) (lf 1053954473460580428) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 6107619411) (lf 9371999943915899535436) (lf 6107619411) (lf 6107619411)) (node (lf 62129856913489) (lf 1130534361105285182) (lf 62129856913489) (lf 62129856913489)) (node (lf 3408249) (lf 972881979022852158) (lf 3408249) (lf 3408249))) (node (node (lf 11879620745) (lf 963886880033259604) (lf 11879620745) (lf 11879620745)) (node (lf 136903762043093) (lf 8634103170363527299168) (lf 136903762043093) (lf 136903762043093)) (node (lf 16577781975) (lf 7305631303900850290696) (lf 16577781975) (lf 16577781975)) (lf 15033860192)) (node (node (lf 105015642742935) (lf 1026938374865059926) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401054597152) (lf 1103478675661520916) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3383707) (lf 828750302298767380) (lf 3383707) (lf 3383707)) (lf 128658296356966))) (node (node (node (lf 47830433718291) (lf 9371981900930087698456) (lf 47830433718291) (lf 47830433718291)) (node (lf 972891882010476680) (lf 1035947773545726042) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1908965) (lf 138001460477994) (lf 1908965) (lf 1908965)) (node (lf 3391829) (lf 8781541983078813581350) (lf 3391829) (lf 3391829))) (node (node (lf 6375612447) (lf 1026940572277702746) (lf 6375612447) (lf 6375612447)) (node (lf 1531272257522401300) (lf 9371954912317672259668) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 9445818464107210014928) (lf 138004682096714) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 11543969816) (lf 1044953867785797706) (lf 11543969816) (lf 11543969816))) (node (node (lf 1342130966160039970) (lf 1035951071141085280) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 16711884953) (lf 9372063008604333998182) (lf 16711884953) (lf 16711884953)) (node (lf 9187586568371679461560) (lf 101164196904968) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 112162668904455)) (node (node (lf 1116994424628740248) (lf 1080990366486626406) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1859683) (lf 1103489670912180246) (lf 1859683) (lf 1859683)) (node (lf 3293455) (lf 8781397859094644441110) (lf 3293455) (lf 3293455)) (lf 1080949682677350424))))))
set_option maxRecDepth 524288 in
private def p26234 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17ec37686db0c3618e43318631051a40ac6768ff11f5231b2815c0250491407e02285f70dd619d416250198b06406480f502987ae1e2a813c5850b06135c27a858d0b12409a80cc5830b1a16142c4901909ae13d4813c1890e6d406680c8199070a041401285830b0a33dc02982af008a17dc2fd86eb0db619d4331863109ae136c26e842d204e33a47f88fa918cd409e1578053004a0b241d5824ca04b026c0494fc7804a3f1a811c21319b1407e1c2901ea043160c80fc5890426333a7b7c5290a42160c2c285891ede085c26d81df089d407626d901b885a3e1a80cc3851905405e63b84f51909405602f80ea980b30141c28c00a02734441c28cfe9f1f3e3c0cc819b199a3fc466f4f8f98fe32047f88f8ea023320c15b8c8c9ff700947fd500f99b20e14667500d99060e14644500b804a028c0454fcd95423f34614500989160a427c7c1991f1d401e2f286788303122c0c04ff18b0616147f8428d8332002c00680eb051a060a2e6c0250b9917562ea8cf5056633fa802c5f70089400e7f9819318fd400615a8c1c9fff329421e8c969ffb3ff40cf81a118bd3ff663a819d19bd3fee02285f70dd617840194f879f0e0502377c00700651b5e37786d70a2919162f28644806f3df401b4ff9804a00da7fbc31507a20f227fac0a3009e06440174ff38332063c6484ff1888e136a7f7c025002e00c27c7c1a1191900be012802f0d4618d409f8009000a3e3a017c0250bd2183c01745ff8bfe05f431ec6a30c793fb633182469fd70ca4049465b8db6196a334c64f0cd13e4e0228f9301c93fa60128047007600c47f3c5e50be13f9602f80889fc719ec32785f49fc31a8c2e84bf39fc22fcc0578b8c9fc3029c0528b929fbf13d426b4fdd85b20d447b94fdb8a8215a234cc6ef0d311b8637186e09faf17fc022468d8d1a1abc37d467f8dde19fa550caa11fad3f560b78cdc9e6316142c48fd51e613f662718a9e9faf16342c281890e892a862c28589129e06ac54f8f831e621464294858d0b0a162460b820b142a30540ae816b03ea309c2128aa108ba2a3a7eac20b14293f4e2a583b10b4d3f4666782b719bd3f3e22c8f229edf160c2c284ef09ad1bc637986f11edd3f36607848b18393cb67968b8e92f725ec1db89729f97161c2c1858b0b1a1614793850909ad3f2629485210b06161426d84d708da113a7e3c00500653eee7dd8bf101f22fca7e2c6db0c613f0e31285e58db617927e0c027008a3e8c0464fbf80b20112678c431086a33c2671c25b19c53ef61f781209f7703ec0808c088c8718e432181a89f73319c21a8ce88bdf1bb42f746418c8206a27dbcf130d653ed66758fa51a093ece01481291f5205fc3178f9f8dda18e2316c0291f5118062c485850b062a7425b8a968bab0adc15d8ce88ba719a402285d50c01171631686350b8a174c2f086671f3d3ec62fd80448b9b01142fb85fb0b8a17342f086631f3f3e7c0194faf808a09242fd8fad8db6198a7d5c6350d46199a7d4c12902813e9e113831d049d3e962c3858306620f3a017c02f00060222321c6ed0c853e8e30586db0bf5191e2e986469f4304040828c049f3f001c1244f9d8dd6181a2e4c0270b913df60228f7d0bc1187e364861e9f3716242c181db04213e367c6862c9f331bac3164f978dda186a7cac6eb0cbd3e4e30d86ed0bf1172602f80450bee17e42fd85c50b921734311861b0c16045c07383ab01153e4630686c90c653e3e044802f0c0e3e3637585e09f17174c31a4f898dea1b0637786c09f0f18d402285d30bfd3e162c4858303ba08427c1c5891f03160c1094f7f825204fa320c0450c823df637585f69ef7162c290851908fa07d42bd46d1860e01da2ecc5d90da13c662a08f189ef311c42254f778b72133c2d8464d8a7608e41d1830a8bbb17743264f758a6e0dd423785789ee70be42edc6850ad6176c37345df8bbe1bc27b8c08f03cd3dbe2a085a69edb14f47b645df8bbe1b742b54f6d836a07127b5c5370b7a120c2bd44698a6e16f42344f698a8215aa7b3c68105f13d962a685a68c931bcc3244f6387b63d8633f86ef0d513d7e29d82e706c20e94036830c9eb707dc7ad4f5d80720a127adc53b036e01bc0e24f59890e3cd27abc08503a51a0637186808c2b176c30a46978de61a5a234c4690af1120629b84810af1175e2eb864b03a51a2637986889eab153c1a4808506411b362d184e70de21bcc3664f538ace3d461ed8f4f8dc21b8c3554f4d8a72108c2cd830a9e9716dc2bd41d18a9a082c0e84ad185ae0bda567cacf15a2115c22e8ad895a32b8422c8ad6959f2b44567845b159516062df8580840b16241024f4986620f1a000c00700060004156831b048e022c7a3c6651e8b1b243064f43836e070a7a0c5790aa615541294f3f8a4614bc19b4f3d8aa615fa163c2ab058d3cee1c185831e4e3cb279cc39f05513cde1bc85809e6b14dc2c04f338a6e15442be4f318b0616142c48aa28677197c3758674866b0cec29283349e5f0fc41f5859c9e5b2ebc1c28bb89e5714f4099842a9e53095419a4f2787ca0f2a792c3a70b393c8e2b4841d1e431b7c35ac6ef0d693c7e295851d095e3c761cf859c9e3714cc29281f3028a079a1c5c28907153c662b48f178b4a3c5636e8f138de61bc2788c545069615aa787c5470ad53c361d582df070d) (q (ReplayFast.packedGroup 6 0x161c2c68bbf054a19b460e4f6f833a315a67ccff11835335629580091542163c2c68589183a0a941448780990b3e542f04c2f8216308a5f9cf970cc12f4e10e8c4696a3161c2c184e30b422d62305c5830b1616342c2860a8f3b161c2c1858516b22d542608b508cdb0a5c3ce4623844e4022303c103020a3362300c1971efd14ae2c185851fbd10f6057811683bf161c2c185a10f990686376866c8013002401bc5870b121e22004c5830b1200240d08037009e014c1098c6a806f3e0c00481a10b0e160c1e783cb006e077c1e88315005a33346688f9b18d63e947938bf301f22ff402f900b0c0e1bac3118116806f3e0c0d081df087a14ac66f82b11f1e00da295c5830b123fc47d4443d834210f466f82b11f063ff401b443f808a3e8c045443d857a077c00485830b1616342c2843f0a56135c26d850908aa10f47ff819118c914ae0d08f83006e0aac667403783be00242c38583079e06840128ccd1f4a0c9c5fe8cd50202029c01b443f8b0e160c1e7858509e2094426d41df8012161c2c183cf062a0f2c0d080250c0230bc5e981df19be3e0c15d8c911f3631ac0ca80f9015e01142fb85fb0dd61b6c2f086630062001c12341df8486161c004858307960f3c0d085210b1616342c2852b09ae136c642842d087e14247e583e103be0ce47b78c911fe617346674bd3985e18040d08009004a321c66f82bb19f22f4c33186db0bf6011407c8f8318d7161c2c18c6a9f3733441f08cd4990f090c7e446ef808a17dc2fd86eb0db6178433186ef048d31ae6688f27186d197e2c185850cbe199c37586a30cea18d4164814109ba10b426946018486161c004858307960f3c0d080250a4216242958601185e31ac6438cdf0baa32140cd81df008a3e846678f9b19ed077e2c1858901f23eec61b81df042d3e861138315004a17ec36d8fec990b161c2c183cb079e14842c4852b190a31fc7cdc3e1042e077c19c4c878b06161426b84f51f3530be0d09021004a00242c38583079e0c541e583d1055a16142c48227048e197c3758675154e0b0a19dc2ad0b06161426b84db09ba10b419d460184860684004802509e2337c15d86011f4233e433186db0bf6011407c8c2f187631ae2c385831e4e3e0c6684c2f8342090c2788cdf057618047d08025001233e433186db0bf6011407c865f0dd617b42c785870b0616142c48c2f190e004401e828918d6234c79380f299f30aec12185870b060f3c18a802519f2089c7da4fa18b0616247d04cf98576405a300c1a1048613c466f8cf91f72009400485870b060f3c18a83cb07a2068412184f119be148429484530c013ee61218fb88c030aec300833b849a0cec1644fb59f72093267cc1a1048613c466f82bb0a4214a422985870012160c1e583d1079e0c540128227048e197c375867505920b0c1448ceb89ba160c2c28589154612ec62cc5890c022a625e9c195033e31620d0c0090342013c023805317a532760e6848b14292f4e2c3858317a63c9c5e04c2f8486161c29485210b0616142c484f108a632747938c3b188e30bc245828c993b33dc684848b18d5325e2c3858318663c9c64e4c878b0e160c5e98f27186113c629485210b06161427841818c720602635c2430a5214842c28589203231aa305cc8709ad06860818009004a161c2c181a1079e0c547da8c9719d23e941938c0119f2017c053808b0c161b6c30e80e4992f06842c2858905161e4a61cc5870b0633ac64b8f27043a30e27dac24305660ab42ea902719ed300e7da8c029f8f009480d4fc18b06161480e41a1834206640818025008a17e437686390bee1bac2f08fc702f906060cc8180990f136c21f850899030f441644aa785121e4a278c4d709b613c422741a180122a9c8088fc10342040c00480250b0e160c02285fb0db6198c3058c83205632047d28bf5079e017c18a83270116029c643502b844e405e01285870b060f3c18a82469f8300246468aa7820600942c385830b0a0f2c1e88aa71fe2135c640902f09ba40ac32f86630dd61b6c33a85fb059201140c99016954f161c2c183cf02063f048168aa7205e3e941938c57190e2fd4818c0a7005f0734017502f99020acc641502d8326067462c4aa78206009402285fb0db6198c8158c810b0e160c1e7831502063e9462b8aa717e940ae2c38583079e0c540128c83044e091a7e0c5870b060f3c18a81030a5214842c281a309ae136c278844f1f4a320c62b901717ea06741558aa780be07347e046318b06162c2c685850b120af42718505154e130454f40098c6200240238bd499db31b468885290a4216142c48ced2033114c146c435152d00263188cfb20560a343188d11056e009408181a1008a17e4376861b0c7232242458183001203927cdccd11f3632e27d4c21319993e861098ffc99bf3e0c66f4f85896a245a318c385051a408467f85830b1216843cc44ef99ee163c2c1858b0b120fe461d83d715150a36146901919f600b42c185850b12135c27a84ef1942322431881031f4233647c2821703be05e2318c18f00a2160c2c284db085a00942e68ced1fe231b40948fa91f0e18c414586db0c76060a2e6c05105661732811c4d309ba1902146d0191a0a160c2c48c89051a040c811428da03233ec146902b9f063362146c5830b0a136c21682ab00a600940cc80450bf2) (ReplayFast.packedGroup 6 0x2e3c60f80590bf217dc3758675182a03542148c2709ca18e2214c00902de2e3a145c07d0b0e160c2c5858d0516333c62f8c91152e04342148cdf1fa2181c7938c6b0a0a0164229865f1955114e66f8c5f0a5214840808bfd1f4a114c666843518b1197e0048ba502c63144092819100523e1c2188fd48c0f1e74214c10d18be32440048ba5085231ac3038c5102c632aa303c5870b060f3c18a83cb07a20164155819100520494303810117fa3e9466682270cbe091a303c12500b20aac0c880291f8110a662f860719b20ad41c28cab00122e9428c85290b1a058c551826d199210a46288009174a161c2c6818712ea10647ea4aa3992206440148cd1192201640048ba50c8213947ea4a97851601f461b821f19211e760048ba519b20e143ce816f19551e7666f8c910a5214842c5858d0a02112c66e84e10f391cd62c1858509ba135a31ccc810241186e00485850b122e6c5d9848b1fb1060600481808c1b061c4a34605864e3cc20a0c02902810ee62728d14851701f481681030516319c641802902520ee42ff44ef89de04822fcc059055e01121dccc83193200245d7858f0b0e160c2c6858903122f44025894702fa255431c86ed0bf201141dc8cfb1e4e33dc15282ad128233a414d8ce28bff326410e8c3a89df14a429085830b0a098413c82d10c190a2e03e85870b06181450a8f270c362a5c03e902d0206161c2c685850b1206242ff804b128e1cd44a78385051613bc6364a978b0e160c793858919420e143c4461b8b0e160c793902d020631dc62b8c8900520ad41c28bc7009601142fb85f90dd61bb42f6861b0096039c001803a942b01f42c7858d031203cc50a4a7d84da0a9a50dc009043a2e4a50ac589111117f62fe80448f3f163c2c6818901e61e7c50a8385043a310a50ac5870b12251a3cfc5870b1232841c288ca8c6731dc10e8c308c0b01f4302460f85563efa306c44f09a518162c3858f0b1a16142c48189054a253c4a38289128117fe2c681890b0e16245ea84f1870a251a277c1290bfe0112146c58b0b1a13fc6848bd91a2a0a5c56741df80122ef40c0cf2d03be2ee20a1c37b07f902362c5858f07f200242c385891e5a2ee45d98b9307ae29f203ec5290a4216142c4807d011a3f3408181010c0e333c62f8c7f19be2ff47d2848b08a60a34666408d8286305c0838c2f011a2fc20a1c1030202181c5fe808d9f4a13c203ec00900fa06047e6860d09de14b429081eb0c0a161c2c185850b1218cc6338c0119fe00a4094805f039a286c50a85a1098233ec0a183cf0c6a0c54351860f011918ce296852103d618cc54b879f039a05a45fc4a978b121db2277c4ef17492a0610588b28f3f31d4336c48b1e6118ce00485850b122e645c68c9d177918360c08fcd0a5a148403e81eb0c0a00242c38583173631fc62b8bf5191a00a402f81cd0cda0f3c18a808d0c1a1b24319815f1896049409f466d8b0e160c644900d0b4229020c0c52d0a4201f40f5858f0b1a14ac3368aa1182e30746068bf1183e07340c08bbe8cdb01f42c385830b0a13c426d866d04a20f3a336c52b0a5a14840f5858f0b0e1634152879f199e403c668866d179d1e7e2c385850b121db43c487930f02301414481cd18cd13be0b48caa83030a94144877080fb163c2c58c0f0f3e3f3467c8a971f4a01f40608c09065a048413083f280fb303c3cf8fcd152e3e9467c860500fa333c8078cdf0916098466c8c370b1e161c2c5858507f233441eb8b4880fb3e947e68aa300fa33ec2d0826109dd01f67d2824300fa161c2c28589056e122c3c88a81070a060462186ed0bf2011402b826118052a8e7d2901304c234442c7858b188d2a5e67c852d0a422a5c060816903c6024254bc5210a52114c67c8585152e333c62f8ccd19be10d424587de952f148429484530b122a5c6338ce919fe10d43c74a978a4214a4229858f0b0e160c2c585850b122a8c1e583cf06520ff40b68ced09162a5c6788c65085e31c2676c5210a52114c2c385850b1231d467a8d15086629fc54b82890596295a551c5830b0a1624682848b154616846764d058a4214a42298cf51a220e140b68d04988f0fe468485870b12077c53e83d7188d34162c3858903be29fc63a84331a2933e600485870a5214842c2858917322ebc5de848b15023cb47d28453051a2eaa3cfc5830b0a1e7c27884db1f4a33e41288c0899f300242c385891e5a1e22604c0c10a5a148404b816903c51e7e295858f0b16163467c8aa1183a307c60484f11f4a2efc1fc8c23054a0a241eb879e99f314ac60786050b06161427884db1f4a10b467c8c6d19f6310c682802902520aac02b8f8699f314ac2c5858f1f4a0fe42c48037070a33dc8148c3a99ab33dc02b8c3a990f00245c980571765303e0048b9b02d231ea302c6050332065c62f46059ede31fa07ec6c90c0900262c48f810012305c07e8f7e864f326463b848b195103f600480fd19f203f466a8326866312142844327a05a00242c385831822306c6068051181e0f3c198832717e230840839030981f002460781291822014401285830b0a30bc61190011f8e408a2e6c3e3067103f666a80090b0e160c2c28c11183a064c643860b09b610b42e680fd185e3c9c6044f8f9fe6400c63b4cd599aa3dfe0048fcc99ab14ac0048c1f19aa14ac0048bbf8b1e))) (q (q (ReplayFast.packedGroup 6 0xa025c9c1991f25003e302800e864f07341938f91027d2e3e0da81c2971b0f940904b518ab616ec1e1857e9693004414d8aa380622a867f3803c952f17ac30682c89437127427ec4cd092d13e627e84f90b3928560238011006125d61d1859c8f3f084c10a879d837208123c8c4a903151e1e26c84d70eff104c24c473586ba0b9c32646f38446091a376c41109311bae30185f08dc7104c22746db893a126236ccfc3022d1b562d684d889f70a6c01e44f789f613dc2ce46d381fa173a365c205041d1b2601986c59f1a17da35fc01500651af629e853703fd1ae611182488d6f128c0c346af85a21422356c121074203d2321c2cd0a1105fe0c7864302fd1a962d682148d471a5c1c345ab8b56085234fc5b71e651a562dd855b0786163a342c051031e0054093817f0d0a18ea349c5bd1e691a4631a83da83d301dc1d280f283c3078429381e88d173eac12446858bca00ca2e4c1050b9119ee0148f868b8b00ac2e2467580a60b0a339c2b51f4d19b629b8f408cd703ec7fa4663832e3eca32fc5371e6d00ce0128032806b009401a4031804a00c209fc029027d092e015824a849300ac12442478056091a127c02b049d0936015824c8117009c0454089804e02221dcc53707711976371868a8c971b8c32546598dc61ada2e5c6db0b95195636d86908c071b6c30146538dd640122e1c6eb0b85193e375866a8c73195432946178caa185a31ac6af0d5918ce357869e8c631abc342462b8da61b12314c6d30d79189e36986b88ba31bcc2e8461b8c9e1afa30cc64f0d49183e32786948c1b193c33d460b8c9e1972303c6a30d951816351862a8c031b2434945ff8d92189a2e3c6ed0b8d17ee37686588bf31bb431445158db214522e8c6d50a29003e2e8800e8b9f173c00745cb8b96003a2e3c5c7001d170e2e1800e8bef00a4300445381f2114a2eac5531ee916d62c18f768b6714dc7a544818b7a12022c0c5370b0116c629b8f3c884b14e421241c78a7a071a2d7c5830b6916862c185b08b1f160c2d7457f8b0616ca2bcc5370af10c3629d830c8933161424c438f8b0e0e3a1c8c58707210e362c3838c884714e4211442b8a7210aa213c539084d0c4e29d8312861f14ec187430b8a760c2a188c53b0621125e2c284968937161424d44958b0a12520e2c53d0389072629e81c8838714f40e1457b8a6e15ea2bec5370afd14ae29b857c8407162410142018b1208021c9c587072511a62a984688a3314f47a1400980122eaa282c5bb0b3913c6061809089df02e4048445380ba0392225c0c1012110a6257818687730da42aa8578867712bc14f4327820600a40e68fe4851b0f941e3428b87960f34175839083bf128c0c441818c9e19ca0adc2cd053d0236375861880fb012c19d4055801e3f8431a4045801201f40228b8f02ae3052022c07d00120154022810d00fa161c29685210b06162c2c6808d03be06040ad8157029a061c65a828d1e4e14247e583270772079414543b98b1616342c385831e4e142429085291f4a11246628cb90c623162193c5850b1232941938ca9192e137c54f428d8b0e16242788cbe83030234022807d0012060414683b902962e8a1dcc5870b1a1624306428d80123cec305418180122e7c5d785870b06162c2c68bbd03023c9c282861a83bf01f40048b9b02ae31ea046c07d02a600240a88ba2808b011403e800900ab2e940ab8caa808b02342ff808d03be0114130807d011a077c02a86331f1e175408185290a42056c0ab814d089210a42258bd31951011602a804505560adc68440458b1e161c2c685850b120a9402287870f220a243bf404580fa02342c581df029a14640ab852102b615ec02a863302063e3c1468045028a181433683b919710a3629485190b1a10942c782a5051a112e022848b19d50a2e3368cc480ab01f404681df02063e3c2c185851fe20a2c15e84d709ba1e7c0ab814d0852112c022c04500aa30cc0258bc080ab01540248bca88970acc61c4429805632c2022c0450bee1bac2f68641189a2f2c19dc01b00750a2e03e808d0c15077e0048a1b173d023603e800903be023403e815305150b1e1288338851700242c28589177a2e6c2458792811b01f4004828b00fa160c2c2808d09b610b426b84dd1fe214ac2c38103058e320c67b8cd519d2066401582ad008a17dc2fd86eb0db619d433182c91fee0932163c10300fa160c2c284db085a3fc4295815300122e6c6438bb317560664155802b044e3eba046c07d00120234145c1531749077e0a98bae811b01f4046815303bd023603e852b02a6023203ec5870b06162c2c6807d0516307450a82c71e4e0cec2828c15185230340048b8f0a5214840b7844b184e10c462c433b9822161c2c18f27183e01646068029182e40b41e583cf07a20c54214860f020e2fc47d2833b183510a62c385831e4e307c02c82ab00122e3c2fb86eb0cea1cd460a80d50c710b1e50a828b181a00a403e8c17205a30bc6118453185216841638c15185230440048b8f0a3214a42c1858b0b1a058c214826d1816140461384251832138420c8b78858f30a42d08c1d182200245c78aa10b1e160c2c5858d0a0a307c5a880590bf2138c14485f715c61bac14f867504e20b1c1e98c2088a7114c60a8009171e035427744539846400460b8c2f181a00a48168c110012) (ReplayFast.packedGroup 6 0xeb47b785110a1a12347c485a29edf0eb42b78f6e883f15042b342f38a220bcc20f4423881e108a7b9c56306651966201865909193dbe1d683869ecf12d4202848c9eaf12bc0c44e6f83ee00e406f4e579cae39942458e6e9e9b12b409a818a9e9704bc0c24f33825e072270ec229061d370625d84c10f2a3ccc3c944658a46154c2a88f368847119421145b58ab216d26dec39b071d1f5e3eb8dc1052a36f23ebc297053238723e6c5530af51f063eb87c107621f323ebc3ab076e1f5a7a1c5250aa20f341c9452b86ca14aa6f5c39f1bd53cc62508f308a2b14547a0c63105ed3cf6252859c9e1b0a247864f3b874e0a9279bc4990936127426c4d11872a3442799c49d092d37ae2538dea9e630b2c1524f2d86de0c2a793c131030938d62cd81889c43157c1634e1f873a0d6c6104ded8a8e150c3bb4deb859e0a9268ac403083934461e0838e9a13160c10b80449a0b0a241c34cff85b20be267dc39719e933e62a78f5699ef0b5c1a282f883d307a40774cf585d20e42678c59b01e533b60c2874899d707f42954ce989520622671c011178f0acc5e34cdf825e062a2eec5470bb9175e2eb86f68bbb074c2b585dd0dd1337631886e71e1d33661e183f687130eb41c44cd585d60e42668c0111545333e1d0811901e51e2e04880990e46333c66880bd09de1e2c3cb852b0b2a03ca3c5c72301223344277806301323d7c3c1876d0a8e03cc1cd83a10f121e2c16c834d1ee533460488723199e02647af878301de13c408c878b01ea166c2ca83a707361e043c48cd1038a1d3a295c5550a55334629385310a5612643cb8793069a0a2475b4ccf817e03140774ccd831e3f5a664c3e3079910fe02f843e998b04940964cbf8a921692378c6f10db932e62018f22996b3c842b44bd187420d6c1738bd0994b100c20f4ca1994207fc65286ca99632f542474cab89d232a62ec86e4994b06dc1074ca182420d942df8ca08a1f183c2f541d79c3e38842188dfc839f073c28781d6994315546484c9d80220a5c01e4c99888e051a648c4870af1323630f85f300792a76080805f01c929fe0298030935f0bd41ab49218b8e178a34ec013006110fe013843e8d03049c0be4633857610bc124456f8c661bec34e862b096e123428585a287b706e410040f7874e03da1bec5530d0229fc2938c990aae15542a8853f0a2e148429282111372248444d89ad1326082c1be89b107623f4c37a86fb0cfe1a6431a8a9d07b616742b78571061a26ac1a08ea087b70e941d3839b135626a41ed89ae953b12a425784ad136e26a464889b286fb149c3408c99113624842a889b90aa629fc29f85170a420df42df83a102322a742ce83fd075212a425682bd136e32344d94c9188ae32421edc2d706820bdc786829507b532660fd81c4992f31ec1d88c878cfa29d678985a28d031a042a88c87137229d403185570aaa14fc28b8521135a264c4db820b09761694490889b0dea01b433f89ab18f60b5c4d882fd0b7e0e842ce84af095a26a411789b28d03154464389b900c6155c2aa85170a4216f44d689930416248444d84a900da16744d583a10d0226c2648c4bb057e1b32646c4bb08ae1b32643c52703f6321c0e18889825e2222644c401083931ee16b834105f11a0616b868098ef0d041d88fd318e30f7431a86fa8d030d047e982f90d021bda54ec37d07420fda53ac553136a154c53a806f14cd29fe53f8c7114cd29fe4da8a758a4e29d40fc81c494eb31dc2aa8a7505ae155c5098551153a018c17c867d1e2629fc542c20b1ec929fe2aa8a750aa22a7429283a9076e0ec453f8a85072a0e32638c37518e131de63d8a9b067e149c4688c87105e31dc533807118e1321e0fd8c8380d6071263dc52718f6299c1a8882f136a31fc4684c81825e070a63fc06b03ee071263dc9b5067e149446883a517a131de1a883451536155453a4c75873a1672638c525061a0e944684c6d873a0c2a635c5bd0af5319e2a08fdc98cb12dc2d24c5f861614bc2114c5985d20c2a361c49d0b39196620d86590d85315e252850898a315e42918424989b0eb41ee4c4b836e0812623c67f0d6a106c28882f698870ba41884c3b88ee108a61cc1b7038d30de1cc80f49867158c0f24c3185ce0c3a617c13302f530a611e8312984f17042ce40e38072038a611c5c105a20ff2610c2e70619307e2b1808f03c9307629e859c9837104424a4c19840e080260bc399071930561cd838c9823158c0478361066d303e11e8f4c981b00e4143469b9ece1a6a605c5fb0ced302608983de85530d3417c82f700c608a407b82a9021a0af41ef4c0585d20e32601c071038d300609981c297fb0dbc1f94bf984aa0c2a5fac41108492fc60db820097b30dd42404bd58dc21b0a5e9c6e10ad51246201849097a301c418645af8ab616ba2e9c0290ba50ade15b8652979f2f440808bce97a32f446f581091c692f460838103021637b25e7c105020638525e5c5ef0cc12f1e1138bc184922efe6428032977b005c5dcc05100652ece1d080f6975f13d426a4bab85d60e325d2c4af054d0fee20984d687eb0fec2ca83f48113041c0e68088973f0bac1ca83bf071913ee026801d09f51bb624f86ec888b13d40d644438886111429a41838252065c0c1863b1f8a2e7a5d1c4150a692e7e0e685f697370e942ce4b9984a6)) (q (ReplayFast.packedGroup 6 0x438625b8f18a1bf150c5014f099e0a39341eb8f08a1bb15042a385431495436e03680f4a1b301b486850d78a8e15144cc50d589ae11222b7c2890add434e864806d00e2434240bc81710360d2c4ee481786a60d1c40b4f01875a13041448f00a1a304840f44e419c823b941ec8e449c830f541e98e40a19f390c77183d71dd1433609080f2a19721741448838a1930e9407a4c3b894a30ea813c2e7074a409a7b7c2891edd431e0a5857a8b6307f42d84cbf8982306465f50c585ce409a861c3a500da0ddc18950c185aa0c2a85fc2e706be0c2a834c4ab20d115be16f83b70ade0e1a85ec4710af542ee1b690b988e216c285bc1b9041a080285ac37f0b61163e2db858ea16712a47c7507b875a41ea858c20b1fa542be1db8b20a15b08a465a50ab9e42159a7b9c1f31ee542a61bb830c9e8308541004cb5996a3dfa35dcf410d75181e3038666a14f162479250a5845e311a7b9c1451ee5428e28b851b089142860d782048c6318c435d509f8762168a84ec15d0a113f3e20085431f9d426e2a189a093e30d344f850998a6208127ffcfff0af5425e2b081e6a12316f484850958d0e424e30b80b0a123155c241908f83ea15ea2c7c5510b1d421e2a19086a11b0d0c1a68b20a1170b4427f4f738ac23dca844c1a3030d41fe0d5907e8c6318c417f4461881e118421242f385e60bda843c4590ad12d86106855d0afd2cce5b08341166542161178ad0a107157c22450818a66080283fc131030d23ce1a188f2a0fb00e40394f4f87ba3d3c2b3507b87622c625e9c54117a540de2db90368b5f081c2d7507985b241de1a682a90ad9402e29b900aa0eb0af419d50738a9a082c2d242a9874e1b7c373867f0c6a0aa2838c229067541be2af83329fbf10142a18fdea0db18c435d4bd58a862f547b3506b88b6418c823d0470ded41a611d8422a0cf117427450658dbe15b2231c463081e4182831c5490976168a830c5530891417e0b4818c96cf12dc2608b66a0bb12dc26089fe96470edc591505b988e1b7a82cc4850a0540861289020a0af0d3417f505581320382829c3df1e9e15b2828c6f10ad5413e1d883dca09b0b2c1bc83f2a0973c4c822504988ce1092823c6e11fb5411625d8cbea08711e42125041826210aa81fc5411e4540f636f8566a07711cc226503982261fca06ec03901b940de2a8857e908b0d1c4225035988a343c1eb8d06987f30fc1e983d9188140ce4ff84c1140d27961a6834113c930fe61f83d71a152e4e0818b929f2711647c9466f844a19ba21ec04f0879325e2a58c96864f0674193501b8a8a406a01fc01b007d3dbe25b8f6e9f4304147d04cc5802a331266cc5bb19b11abe2e086ae8c87129c3214b49809a2d22818c19902f9188e15986228ce700ac3394f2d873a3cb2602c3971809404e155901286770e9c19d4f31873e3cc27a1c5551e852fe62ad8bf89913115c6444bab87362eaa32fc5bf0cbd306e24f8c1a9fc316dc7f0452b8b7e14aa7bac06b1ee93e362dc8f8c9a131624684502f82d205bc281502d886a1712815c53304092ff62cd859317f940a61b783fc9ee706e40f14f2984aa3ca47b984eea04f0d741854bd597aa15aa5e0c531089d1046208849f084917165e085c4a04716b41e550218ab60bac1e28332a03b0f145d54ca5845e329280dc34305ae0c8a80cc39d06193fa60088fe8865f0cbc1e7413f824a067409f5017817601d2809c225052a0a3a808c205042d403e0118419046d3f9e1d085c11fcd302e14d801d009a0ab41118c0b0de619847d685fb0cf208d41a782c298170a6c00e804d068a0d2411a8c0b05852bf61a2834906962bf2806cfad048d3e4e2a184011f2615a27efcfdf0ad13e9e21a8fa6a01716fc2ce50098a3a145c19e5005873e14162c18504a0070b6417b4ccd85aa0bda2efc5df0b4519461c183c68c7b05f431e8ccc87db18d432843e987da0fa42ce500182120c740454fff82ba1092017c107005d3ff61d28c208dd7006402486ea9fef049409f4ff58a5e148c19e4ff38976082c65f4ff1825219ea316c1970c593fb63788fda9fcf12a42ce4fe5841e36727f0c5510af13f7e2e886dc9fb3103c21244f98a5e148c19c44518a7a3c92017c19d005d11362288523089913de27b84f902f13f562a085a29fa3089c147443f820210fa7e6c3970b393f2e31a83dc8dd700f43758066978300340028bc08b6715442d94fc98802106a7e3cbcb00793c2e256859c8c8b19140d44c918aa2324277ec5fb04690fee22783fb08a132462db8c909df7121c2be4d359b2a029469a4ddf813a34d26edcddf014602a46ed4ddf9bbe027c6f74e8994ea3a2473e842f1d1529d653a8efb08623bf253ac433086a3c2a353ca750d4d1a462d386910df53f161cd80f09f833ecc7aa4fbf894e25d27ddcf6305ed3ee62a884870b653ed6207844e9f671a2435345c58b8a05027d5c8f5068e240a7d4c1251f4f067c0a04fa580ee01cc1d2830a8cdf0aac14a828f046a196c3374dc18966122c6e087930f1e3e8e209849a9f430e140754f9b8172024a283c241060e0a12281c5030b26141a5fcc3c30b760d6c1f982e717f20cca7c9c6df0d6a106a7c8c403080a2b2a7c7c5890b393e362678f898ab2163a7c3c5430acd3e0612982828c9b0dd43264f7f8806106a7bbc3a107f13dd60f78f6c9edf) (ReplayFast.packedGroup 6 0x147c102878aa3b70d4442c51d98b321474433c391078d2196432886710dd32c620284b508b632c28ebc1a323312e6e29d8b9aa3ab311c81e51d3882609442688473210547462688448a39f04c42568424a11f155c84751cd82e605d401c81fea3970dbc12051c98ac6023c19c4fcd8a76161c7e64fd5875a3f527a9c54507563d4a608c2e71821176e1a685daa38f150465a46a385b2100c117841b05121a8a682c2df1a0931662098c58a38b18bc2fc812c885712ac2154f39874a0c4274fc1ed171d1b3622b84bb0a921b3272fc2cf1e712ce674f84331cbd220e8d28882961b2ce443e8345161945ee292917aa3870aec8164f03808e00ca208c47908213bd61d1831283a7192c32e81d31de7144c1914e838b7e0dc42bc4e819cf23a0477984351e0539e677a8e79085e3a0a77ac43308623bd2371c4d70dc61362345c2bb024a088c34551c185761a2a654cca909d934d669a80af0146381a8dfc05f0115365e1c28d96a37b36c41c28dac8b8b10cc2e251bb86360d5a8dcc227056609228dbc60b0be93bee2ab81f51df5433e25191729c83241408987fa8c373904867445f88623ea431b861b08bd174e2e98249001a19ea824c40f209146d6013802903a946ce1ca83c1071946c605e809481c3023c07051af80de07228d6c0510c8a00ca162c2ab05890d962df8364a23f155488f51ab83f204cc0e185270a6215ec2c9842497a70d1c5e951938072464a8d4c06f06ee0c3a8d3c0711ed9201e8d38807069a200a405c96b13020d3c40551a786a60d444b05161900a45828d2d0451f6e32228ccc4030c4e466420e51458b7e45128d1c0e721b200c28d0c2b90de5467e1598227048d2a8e14c8aa297eb0f5407f843c893f127c23f8bf49fa7104c24a45d78a96175c7e9501f8562045480f413d827a10e2854c3a500da42a2030c06100b60be2001c003011532a66548568a33b014c02b80b4a33706bc2e84921924200ca8ccc12b030d465e2668c1a892b128c24a519583de0712826c39f2099461e04e919486cb15541b24c59893a461a01fc04b007d2fe61cb8c5885470e745fc42a18546166c150468b886a1a2c7d3519581f6444a8c9c25106d60a121b2c3650af11b1e26486c71f5a092266cc36719b1464601c90548de31bc420f4f65875a3d928c7c79f040546363c580e0a31714c429181e4a1b33e5c2f14f83874a436407a4f7185ae168a6efcf830089376e0dc8f709a4f376c6ad8ddf1a4d46262c48c26a30f132c24a5043894a410a49ac20b12694616145838ea3070ea47f6511380b6022a0f3c09303cd13e629884f91906024221fc31d087d37a68898de89e2f150478b45df8a82177a8c0c0710391309e1d08c269ee3158c7b8517f811e07828bec06b039145ee29981e2a2f3082c506517782320fd2889ce13013e3682432d11310ca0edc42b486790ce45d61d588629433082c50c51738742402a33bc5410ced45c61d38ba4a2df1654078516d9b723fa46ec516b824203ba8b4c20b1329437e2b48fdb21bd459e098818aa08f411c7ea51658946126260ccc1918c9458e8b1834306a221725a0c34b109d2c5658a8881068a2d02870c20b08ba4382402d16506860d44402516592be0d2c401516395da0d2c426516192d625cc1a2880aa2bf024419c515d88b211744ff515b84720b2c1d082a0a2b314941855157880612328aad0dd0acd454e0428e06a2a309441b18282a0b30b4482c514f86c644ca8a6c2291f25308e1bd8c22a2970e841c84c1580ee03d2346c3c118290efe1df8baa8b47152c34685a28cef152c2a68a388343068433b51478aa616fc8a3514988de15e28a3c471228b0de42bc514386f232420a1c2cb028545061a38ae8a27f01c41d2913696570d0c5955135874e44d2860c229218144f62a58085150a1a363468320a2770d7419b50518a8241425e9cfd317a61bda89cc347069a257a89bc35d1841430e11490c2a26b129c0ad513384a209f2652c22f0c6232927f1cfe3058518f60c7863c8c83016427181950c813c862b38f211a2944c61a8834310ad44be36f91218d6a19fc68a912105f144b634486dca25702144b946a38d461aca894c6f50cfe33da87ac37519212d9e5b390f516d90b9617281b30dad449e1af8c2098e331c42d3512586824212675c36d19d5448e089834f07b94486031812b038d12062aa83690901447e1b4857ca23b07e477d511b83fa15f288cc54b096e1a9e35383dc963b0eb41d88b1ca22f152c2a68998a22b428436b5113875a0ec442a448f8806123a888c39b07213ee60fc8fb8a21f08e48614cf5874a33d2886c1fd0b65442e03182fea213121c1dc509d87560f7284ac50902be0a0261dc4a518761094134909c98f7021463d81132129441e15f8c089e2f3c5c2b5510598961cc22c7c4b30752163a63fc1b718fd440e03181c6884f04cc2135101840e2fc287fc1f90af53d8e7b1900282ef09c40bb4f5585be0eac7aa50fd8452400a87dc4b720e543e60fa857ca1ef052c22750f5896a2da2879c4b70a9a168a878c3a917551b4e0d981b10da60192873c55f21cd43be1288284a1db049c2e5863b02f9170e2e18657046d43ae128908288c3129423050e9894a10aa873c251089d176e2a385db20053d467a8856a87130b641c450e5878a2eaa658ccb10ad1438e57f835310a5)))) (q (q (ReplayFast.packedGroup 6 0x16b46b88199077a0c5418d8d7908920f1c1c180eb0c42187c0c085fd0522012c02684891ada2ebc6bb444987c235dc0268b92877b3524080805f1aea467c3308f9701c90c9e6ba822705663524075900d0c39093e6a481011aea089c159831d070a0ef480686a081d31e2c0a3848909b603a408384330f1d041e6b5848b1af903a60a38d9f1a7a35d473c81cd0eed00fe074803f0f3d03a601f842d0012115412783270dfe1c243678bcf020e34b468b8d331a8234f41c281990572089c2248d3f01d2188c148828f1a8a122414c920304d234e2074c3850ce2187c0744449805601347d7424d87960d941e7410788aa0c9c32186ff0e1210b40838d59049a19847cb8a9c849b46e46db4107820e154c21682b9063a11246c28199049a361469082b9005619847d68f9f1f621a040258d6702ba362a224c42d0ce619847cb84eb0892346402f8fa089d7352c02f84ea889310b43398fad0572041c015819908923ec4025804d1a9a355c0a8844d09ea1b8a384c42d1b3e35443678d370892368a37fc2030f151b3e8a3804508aa0a2c1e685950771112602f84488c87154c02284550af6164c2ca85bf0b7a1e1c145820320c211341c7878b0a5e0cf40bd81490312190c6d38d8909c21d1a321cd7f0f3245e43e08db71b8236ea0bdc17b0c5b062c0d643278aa611540fa8326849f093c240c3db0f2d093e240803f0fde10b4004877d04161da46cf82270566360468e877d17e207dc3c587191a6e021412786610cce17e47c5862d1ae2052c6b1801b024e04b2240c03f0fde11542408561064d12063be81db8416363a01fc03f03b50c9e0a2844f0a62078a0edc4550b9216dc7f085b303f211548a383b906fe07d4090875f01321d6c380874d02260214697403f88aa120401f85b30fd235fc6c981db0916366a0edc03f1b26353c22a85b30b5a133c1938d970f9500fe0ed803e89d7352c6998d87089319cc5f98fa083b711542ac81db089e14c40fa86ca83b7076c0a58151041e0614882403f88aa120421680090fb61fa420186ff096616b426787eb007e35546908d85091a36dc360810505721b3c3998d75032e04a433d804b009a13aa01fc4810fd21bfc2d684cf064e1f2c21682b3044e092433086670bde3e2c224862d0512190c1c28d231af6052c0a88d69007e3632321cd491a32052c0a88d47007e3532193c327071d11266a58d8708920e1432146ff8e661132240c55908264742224cf8d0fd6166c3bf87e9064e1f2c224839d07461f5416987a9057e0a246da444988920e9c39644498f6a1f6c3d48241045e0a246d54327872a33ec1cc811585a60904140400988aa36b46c18d53022a00243ed8d910892166c3bf85c90fd2122c1938db30b5a46f43e58cfb073212043da44498dfe1c242ac84490b5a1722384c6ff0e120e441e7855f0f2e0814298844f0e67052c0a88cec8e13149429785330892113c39985ad0e111cce10087968e13076c80846ffa416354a321c38f0f95172610187968893360c6d68db30892122c20987e889031ea49099210864f360c6d6848b1b66483c8e587868013354c6c18dad001211542a983270b6615ec2c985950b7e16f43bf8787051636cc8de838f24110c9e2a9845503fa07d4240815102960c9c0c286fe890310b46c18d73089e04a431685310c5e3e7c10290311fc90c9e0fa81fd012234ec0fc845502a2052c0c28d650e661d0404284190e7636a41b283270242357a08ac455240a190c90384810e1207f40fc81f50122051c69d8d73086236cc08a83271abe472c0904327813a029469586d11b5d04566c18129032e024469d8d531b5a0c9c8e58d9d02421c3c3528d5f1b62045415a85c88e13481c22a877103fa07d43888091028e1dd469d8d73039a02142188d9d0e121ee23b8d20708aa115c0fe81f501221c5c0a3877b1a7635cc0e68085086236743de87099b6616ac1dc44819a3e36b46d4829909021c2420c8d6503f2057409b8e3517491c2622a828306fe0da40fa871101221ee4906877489031e8422b87a703fa07d424080910e121dc43cd920d810a34ea321cd1f1b5a11543ed84570fd648348e5920f14361fa43218da905020a6416687a88c87484c3218748a4271ea4120828919f61f2a8e5c2d11bd60a148e58280a41f1fbc3ed80090faa483c14583cb073233ec3d482410f6a48461178da8a41f354c6d891bd07621f2c3df82eb072548366a980090b2a16e42e0828b24170e3c8de87caa40f354c6c18dad001211542d992070af6164c2ca85bf0b7a1e1c145838f1b66125c8de920989161f1a903c4650aae136c0a38db3086235ca902c4550fc648147f087e5240e15f42c085550fa20f343dd83b11b61481e22a92051fc21f940fa82150eee082c6ce520586fe0da438980930f7634ec042877703ea3642901cfe109ae11a426d5201890e423a8ffc12f22f942ae8558f7ea3fb08e415351fb825e061a071c36b01c547e61178f7ea3ef139462243318b22165c19851f580a6014464d51f39f2a1a3a8f8c03523df32148cf4643890a06ac3214ca7833e064465351ed990a00d2681c33f187e340c61e51eb9f2a195a681c3d507b2340a8f4c25504be339a7e3c04d233e0a5c7e34fef80a63fba8f3c51f0d95479657b83531095478e1a6835110d5478603191df8b3214f407a8720a3bb) (q (ReplayFast.packedGroup 6 0x5740c542a188aa0024077825303f2447a03cc55500f207ee2ca90cc80f30db47af85790afa16540fd807901e907262c9818a81df154c22a80ef0392165487f41c980120ef412880ef07b6097412b82a106fe04841ba855308aa03cc03a81f90b6615ec1e685930b7a0e3c3bf8787038a07242988f79029247ec1fd43db8aa64472077c553077a11540778cfb0baa0dd45ec85930b2a16dc2be83db0efe47f47c1842500e60c342978f7902a206241fd442581de11541ba85b081df154c22a80ef066b0dfc88d407980f2033407940ef866a0ef4090807701de226a19ac55308aa0cd4882879d0406081410a85310b663de40a8814b03090cd61de845507b60dfc625833487b7154c7f0857908d2164c3c343bd801211540758365228e094a0edc1ab0a0105ee251877e807f12bc7924009807e00241de81b503da11542ab828b03b607947b680bf223e024a004c009007e312c22a8147041e1e5c3c781f90b661e6410b8b38801300fc6258009005a11541de81f90aa615ec2c985bd02f604bc39b43bd81d200fa1c9c1ab19d100fe004803f0ed109363c38496842f082c3b6403f88aa00fc88681fd0e9e085c0ed83da807f1c840f4845502420d942df8093211e0e4c1de918f084a16042bc855308ca09340a384db079e00fc1e787850f121e643c783b714e9109609083a106e230521decfe107c640da1c9c3a1042a15447418c148517155c87c41db8b6606663ce8212807f154c2aa84650ae6136c01f8e7d1d1610bc3c7403f89b600fc3f287c5076e1eea01fc3bd1cf20ad401f8dc51cfe38c46ff8e771d0e011c0cc80a7087d00fe217848b1c5e0e143e340098726076c0048455007e423c7bd90910b2616542df85b705161bb4793838f07f608ec15343fb8e8a1d1c3a5873f0e7a3dbc39c43bd877a10c42178e58807f00241c9803e877b3a442198e5a8727076c004845507260ef426481ac8727423c848859322ce06b20edc0090dda11541c9842503b6057c0a9846107f5076e20791cf035a076c230814908910fee7da844d0ab2135a0edc1ad08c216d40ae83fb0efa076c3f7442589d61cdc00484eb072606b42528455084a172410085bd0a4e14c47ff4425801211542758393035a129410a846302ba4264212446380120e4c231814708aa16cc3f18d6f08663642275c4c90011118e23184c9895a459a231c15f02d211540d684a5084a14c4291820518d61e5a224cfb5049e1564808439380120e4c7939105041d0e4e1c9800887f71bb423184d7094a16f42078553089e431c7ec43939e4e080c39b409182ae113a01fcf270e910026004803f01221f6c1c987e3028e115c1fd85c9041e1fac6258449090333a409b4449989611548e643fb81221f6c1c987e308ae1fac1dec1ab0e910e4e04884550b920e4c0a983bc87270e4c1dec24f0d950e4e0a68cec849f149c5e04091807202442de8455049e07e47dc857b1e6a149c2a9846504ee136c281815f0385093e22a824f0cbe0c9e8688720849f024422a8721064e01dc1ba8bd9074a1494232824f06150c9e35680ee849f480c136902e8123115404885511fc20ef42d9424d8a4a0c9c7a1409188aa02442928555049e09341e68327872a0e42127c0910aa6051c23284d30a4e4044100852508aa0e4c12783fb02d2058c2b881fd03f20614193904d0f1e3a04224848105121f0c22b87c889031f6422b87e6864f14941c984650a4e40441008553064e048432680770f1e1d1c07784570e4d0fee292839308ca154c22a85811e6a0c9c2c9859514fa0a92127c5250726154c0a3852708ca11542b9865f08aa0c9c127859b095e06b40b98137038a0344866837500e9093e12783a3074e0fec0af8189026e0714068807487f718b40b9432789a60c9a048cd0908aa0244240857b0b2616542df8787092e0a2c127838f064e1154240857b0b7e16542c98787092e0fec86a814d0a62070c01c90cd0e4112060488455077b036c0fc9145066b0dd40908077020f03bc390409188aa085429b8d090afa15e40fc81570dfe164c2ca85bf07f61b8c1458203092e0e3c19a81bb082a14d417691fd064d00fe004803f012242442ab8455211e07d42c9858b0b2a16fc2be87870516125c1c78107049e0c9e19383bd08931e8422b87a6877b0ef43f687d30fce3c043e443bd88ae1f743e787d91ede1f0a193c7e10fa21f7c3f287c51ede1e8a127c2770549041e0a283fa81d71da4074cc4b0f2d024601f879f090100fe85b879708aa16dc8474009807e02443c7809100121e3422b879721221e52048c79d001300fc0048091020e10cc12780eb0fbe03a410bc215040503a610b80e881d710cc075424f89b63cdc298901104021e3a083c147020e136c79b8531202235c4100876d04161e62083c1471aea041c6be842f0fbe03ae24b84a30e8502460a3859f012203ac6b58d75020e35f41598227085e066c36340eb8b3e115421987e30eee16dc7f080eb062a02641bf8713010a34cc69e8d45032e0acc113848b0992181c31940eb886611541dc87ba8123024421987e3086611542d981f90ec502460a38d4901d634c4048824f00ba349405e8d6e849f051c0758d3101320c546a48d75049e16b46bd8385020a0c9a127c14701d61bfc69840eb828e35d411382b31a3635246b5859f0056017c080824f1af6) (ReplayFast.packedGroup 6 0x25d2512cf0f1e2a41ca4c7c98f1c920f4c784498f87aa3c22413c085114120964f3834313b1208e411898f104e0d0c412498f868a0d4451c4823904628941a58a2e9317262c4c78457130d30ee18d919e98673d1c5c04b7f857230ca3f6cec71ca63ab45bf8e688fd71fb43f54c338de6005c8f64631845e18c43be4c2f862e0c6470745a78a920eb42d340e180720dac0704c29811e07cc6194a038c3e280a611c55b0786083a610cd29014e377260fc2e718d9305e08d83f69327082c4c946639cea198c7474509859e1422602c113119907ae0ab81ea96f72dec483432b86562a523e0c4d109350c7e67d87c085bf151416f83ab0ace44b418f4a3b8a8e150451d4a4f8a763efa33bc6770a9e293a378c6f104363d3a024c0f900910b1e2af82c683b7120c0ed46b7802e1ada5fac2b31fa121b6257886c97e70ab43794bd983fa42ea266c5b909992f3e22384d4978f07dc8ff4bc1817601ca5d2c4a71cbd2e6e2c290ce972700447814b8f862e4682320c47d23550ac61588640970b11dc61d4b8380a22f1a0a1c39f0285045e256907e8093012408b4b81820246fa5bfcdcd024a006c7d34b7d873a0dc42df83f296f7044c3fe4b59845e0d348ea473380de1cca5a5c3a500da0ddc6144b47843e414a5a1d05b0ad90aa616b82a8834b069425f84e896730f146024b1b83460af42764afd8802449422b906d0ef91a461d8869095cf12a45cd45c3895e429a204c4010812170a554c0850eed2a9e1b59020952f14e479e4a7d84a60a1253ac2e9215128660d786d6926b32ac2b4486d8476218623f904090a309442af82e70665211e2a99148908b12bc7c748358a723c2a410c34b22a5168629d85a0901711bc85a47ed8fda2df42608b808fdb12dc25d8b7a8fd72dfc5c284b51705006e092801b23891f9e16883808fc316540fc857b0a4e07123eec479239d1f66579835110c51f4e1d1830a8fa338dc6fd80a31add07c60f88b8e8f9f412c35947c9878a0bac60b47c7803a08d48db803c804f009c01280b48f871f0c07947c581f6045a3e1c39b0742408a0edc5bd03b510ae11d842a8f7b1f5c70d47bb838201da3dcc2b907aa0c5c12391f306ad083e107857e8d6f1adc5fa47b7977e467a361c5c10d851eb60918e3a858f0dac16346a7875a1a9a3d1c45d1e311e8600e8049191a039a37dc1f722f9168e2a5909f0b46325c37d809d1f951e7e251818a8f330afc2734789894e170478e45a18b8231d2266c4cd0b411b0e2c286c28efb08bc20d41ef836a07bc60f477b84a2051481d47778ada02c430a86e68eeb06ac25486ae8ee304bc74f474f95fa1d3c1a8835315cd1d8e8f191e48e9f2bf45948afd069e2bc23a5c3ab16851d0658d83b1168d1cfe5a58b1d16b11cf639e886d10a20d04430473d8e7a44c4423473d869a211239dc83710760d344214197832e3fc2399c36118411c6611c8ef48e1308a48b84621895e3cea30fc4ad02624122147c09b00f6349a0c0c821041620d2003c2af009a0a5c1c280e70c42187c0c085f3051e001c01e46ff802e1732367c0c501251b2e54b85cc8d8f18142f446b9855a1ae235bc6250bca18da356c3e3024118de02780af006100d631b8f990cd21784124800700691a860628fbc827f073409f469b80a63fea162c05909ca0b122e6c0530065067e0cf91c2867b173419e468180ea3db2339c2e7227519c61a8835315e90cae1058a10864b0cac19285348c9b24d44aa464394322aa2319c807101518b62b183368c47344c677843518dd181e0238cd0858b0a54162438f871e062a2fec5fd086210cc67945fd98e610bc63145d5a3c22e222e4c0d3174116d600582468b6304ac35b458b85b21a6c1c344618416283a077c0ef0795002600484610e6115461d081191845118662580090e6d0f6e03890c880130e4c00483db08c10026264800908aa1544398457380d603d22a8c1ad007207dc61744ab826e0e3c674446388c60d0c1a687b688c71eac1a387ac83cb0afc1ef410785ae0d0c17c400983ca00242318106801315cc2a881e500121154625879508b61e3c0998fd919e21c8a083c1e5020d11a625584688ae715442b983db98960f6a2b9c55100121d9c22e87608aa3154427a855118961cda2a8c1e503d213aa281c1ed1ed913d62548cde89d71c84240cc4b0e4511a61d1823f054d118e0f48072842f0e8428241e5842e0794230c00908aa1d9c22e845b0ec21d8c20791cf0e61112611e90c4887f0e741b78c28884b1e245538780842f04840f28425042e0e3c3c88730884b085c0f2848103ca0fee0c28730842f046c25283a10a7214142528539023646241d085c1042601142ce41e583ca048408d83a101ea018c0388c4b00121e0c3828789042e1e647ee85450a861e143c78695099e1cdc7a683db80121e341dec45d0f29085e3c1870518ce1e220f2c11b19f60e6c60a8009024234448c78dbd07360ea466a8cfb077a07943cc8217100a41420f2c39b024234448c78213072214cc2928cd5012607921dec39b072236f409083e707c60f9467d8f1f1e9a09041de41e583da07921dec53308aa04bc640818502d20a1a075c39b01e5002600480ea871f06ac09b42a184524312077c587230901e615282a7057a08a47dd400988aa0024077825307720ef403c8593223e0a84442818906db))) (q (q (ReplayFast.packedGroup 6 0x1a2436f86b5119e234c7bf8229072f233445988c90fea3d5460288cb072e2aa2233c00915f228ac42681131551072600481c918961e4c2138e15081d109e2b081b5182d103e3918a0d0ace1b7c33f8e2b1296119c207842704520f6c717c94315a22512715c723141a42ac1148f210256349c20185670dba1b7c4a189451c470b5c8cd91209c371fc41a5888c9aa32234443888b1e1e0b5c8974c17828a07b40f341c98a7a312c51c81c91c2a354460b4e159c1e0f6c70a834306a220aa70ac82906962982707c7f50696232260bc7711896187c60b878d1c1e28362a285471419383e00487831bbb351c3c04dc5918a351c4634c17989628e40e480091b8a305c1ed88c508e60dbc77f82891195305e1ed88d2947311b43ba41c998961dc430f81c9182e372c51c4c17968235c460b9162947328ec00485670dba3c4c6ee8a391c07380c5358d4714b5380e6ff8d47141236c452f4dff94de36c45054ddd801228ec52c8a691a8e2a3a51cca39152107261ed81c894730cac6328a9483931dc451d8c4b0c3e002446788d30392231c239877511aa305c6e58a38982f15943ec90e1104528e66a388c4839304bc30f8c4b119e1dc451d800914720cfc46990ad073a2fe40e483cf182d28e63b88c4b00120844239836f14723baa2d0c4a90b41372e09786969b93159419f87d910460fcc10591829b8f29bc1058a0a8283008c0a04d4d9a9a1bea6e2c2e9236537062dd8c229b7f02147798cf8812311cc048828092cf259c6d8896c9b77440c67b4a9190ea2c145988f110dbe2614548867f025e34ec67b4db786de2082666c34d0ad61b7c33f803906d609448c98283057a08a47a883a9199a41ba53ad10f14ea270c78689ea9b6b27bc01c836b1ebe09448c98283057a08a42a389d1069a176c7a890f113d536ce5e3862e9043025c410487983463d2a317d1051295171e1028722833b21cc87d8878828319240428cf903aa04940ce81410c5e171c20582e10ba136c625b8a249b5f01bc70f4b7996ea2dc45bc8dad898228926d5d0330ec921461ae88509b5323a41a188f496832d04577835110bd368630f8884872f018c1cb4d9f933a0d344cb4d9d869a0d0c4ee4d9791d2041c47a4d9389aa1a526c7c23d10c130c6292852f21a92f4e70180a71b1d2e661ae8c3088bf086c5e944198832117a595c4590f1d2c7e67f8107163d23ce479834d16550a1e120828695eb423457a4b238a8e426a51bc543146d1d063a083ad164527c6606803906d62e62434c9f113a519c633888689b233d7c6c6c55f04a20d74173915e9b170ddc5fc4a378a8a151c51b4d89895e25d26c3c1330df536165a783ab1669360e1058c649b030ea415e91768a13170428447d780d61f5a430c4ad10c135fe0da806f232904d6256813495ff04cc74f4ab9869a0d0c55c48f395fe0d1c57948e791e6239a6b8cd7123b62ba242dc85b15d60d2c4254d538b12354a42dc3510686216a6bec2d106f6094c7ae4d7b9eea1c8a434c869069a21225a2d1a70e4528be5178b449af30d7417390c51e5244da188c30d04d20c426bbc22915a12bd68a08af49aeb0cb41274d738a820eb47a847d98fb20d0c1a588529ae30d2c1a188489adb1b74789910118c935ae8388c468a13129c2844c1f86b6307a167c5c1059e0e7c1fe4d69894e11422ebc0850bad359e25b86589acb384c6d080a31c85358e57391049abf357c6b18297052a371a6b1cea7053637226afcdcb1d6a0a647544b1b96360cea6acc0710a05355e1d2806d1aab04640784d538a7a1e22106c20d16a1354625790049a9f06dc0fb8c80985306e41068c289a9b04ac68a4d4b83ba025a6a4c1a31ead34fe22e8d3e96b301ac07b46bb845e2d64285850d0d76106a6a3d0a520793516114907507bd35061a88d3e8d4706ac7ab4697895e062a32cc5d923ae13a20edc4a903b5163e1448658870f0a2411782d90d4611547f0833f20061a0c33e862b0d2e455c2c783868d4708bc14486a30b1e196269fd0a520c934f60958d3b80c630e269cc20d1ee513462688fd29a67128c2ce4bcb863a2f2a698c5c1211534b6111823495530d2c5544135826a0632695c1b10dad34a61a38f529a4f01c460185331e7134960388c030a660c322eec08102161772621cc43038d348e29d839d0a09310e2999018872f0e5c6214d219d060dc429290189a3f3e642f08bb89a3b0ab4123493588b624d268dc12f18713466099849e9a2f14e42568f2e99e73bc473b84331db933b62428282926b150c25a893498d731ac70a4ce9895a45ca1f6c3ed04410106020803099bb0d3466e905699a3018c0834c1d89523072204c4b509cd101e203840899630c747154cab98d6384a2d5c40108ae106a24ac58909460814101851f0a6206e42ce85ab0929317e23d823d06ea15e42c9859518bd325e25a848d891a139a607c5230a4a0dd4607448b9de23b842458e8e899b08342664961a27225bc1a18960991b16442cc83f298eb393c1ec8f0698e7312c1094a3b8a8a28ea3a7c36f073a0c4a39ec74f0e7931ae635831d06323b5a635ced906363ba2633c2f50f711f5e08c8bb28f7b1f5c3de8dbf0536388a631c54319612dae5b38b6a96830d0c5a04bcb97e62f2c27d4a8186322e02322c0510c8a2ef251cca8111ad28be8578b62891b0a5424649758a76) (ReplayFast.packedGroup 6 0x13740428f0f0dce185436e86890a8e002407e832306420ae41d480b511d600247ef81af1aa2258a05ac3d1010a3ddc0868aa9016a025c0098e25233a1b2a07ecf0f0dba19242898cf9040e151c8da82e3001203f479090ab00d2050207ecbf114c901a62a380851e1e1b74324851303aa04ec37286290fea33e410491b505c20b8c37386151e4242ac0118b0d0b9e03f403444398e02173421c856503fe0024042863d08e6298a31ec0850012298c78786df001211fc410826f04ea18f408788a9136a27dc85291050676271231ec009115a26dc4fc90a5220a0cec4e345cd8aca07fc03f8009090a3b141c087750b9a18ee88288108b9b002453844398aca07fc03f8009087211cc04b8e0b010a205221cc07f00122b9c40a89d513a6043e0428f0f0dce185437285d90c52151c202813d0fea318c25a8935081210e40d38029027618f40be810f0c762aa405a85e500261732573c56503fe01fc00484851d8a0e043ba8924954712947954a958dba298436f48e5812a38a240cc53d184d05de0bb8ec4898b4414715408788f243a203fc07f047a218408884c500ff021c03f88c100fe0e5e1ed876480ff0e5c03f80870e9f312c459439787b601fe03f8087113101fe043899f0e62021c4728a370012159c36f86b51a2a04ac34b89a10012239451b85670dbe1ad47bf8403010e239451b80090ace1b942ec86df0d8201fc4ca8485192e2692043c087072e131611e83db10c21cc21cbc39721a6021a1cbc08711ca15941ed81ff0012456c51b85670dbe1ad43b28009072e36dc26282291efe2072262c36f17f23adc409828910310e5e1cb82291efe277a1cbc36f17f23adc4de828913b5021e043823d10c204462408730810f04440438a9511ca00244468891146e159c37286290fea04f437386150dba1a2436f86b51a2a3dfc095802304520e5c3f88c0511090e5e2b386df0d6a3dfc1148d1500461b9431487f5027a1b9c30a874f00c62c343f84111912a021e043800911ca2a545518111114d021e2b2800911ca2a54551811103fe28dc2b386e50c5204f436f86b51a2a3dfc01188a10fea0e5c09188311c7638f413a827b1c72356c34d8087012e37ba1cbcdb70fe504460978a370ace1b94314813d15ce1fd426287f9012a159c37386150dba1a2404281110246239c5548df31bea018c1378396822302141b78c431bee018c55480b3021e044400a8ffa898b28dc2b386e50c521fd4097813d0dce185436e86890bb21b7c36086b51a2a3dfc1148023098a3014097840509ea1ffc49a8c9703461fde21487f6980b2c34031839798720e5a586c085155202cc08781111ff51fd620284c3048a10da262c5670dbe1ad468a8f7f004608a4796874f05aa018c7ef81b30362312c3db87f4827b1014262813c95cf312c3c24aa39156312c4694a9591ca2a5445447b78ace1b9c30a86dd0d12021455483230166044411187b6952b239462588d0950f160c2dc8ae69507352449a492198722962464c8d91aa623223bbc0470eed216e2c48d628d770d3435d46778a8a19da16fc34705bd1dd62428774901f0e94692447b88f6303a2c6c58d03151bbe01586ee8f6f009449041d38a9e074a3bbc01d1545039e00b87b6800f0414003408390b62c3203fc56503fe0024762836f0ada1b9c31a876521ae2664407899d022642744cd82e900fe3ce4114823d196a267a03fc56d0dce18540318777016e373c719807f01062e4c86c80e694e30214531c0951c1528e60d584a9233123961d9856503fe00242398ec506de434c4724a0da20a253a472c3b30aca07fc00488e508e63b141c08a0d0eea2212506c3b311ca002423988ab1b42229c2b686e50aca07fc762838119822214456889f1a7e22741cf84af1ace141445848e78ff2044c48148e587660024239856503fe3b141b781231c7a20c681c88a4905722b46d888b0905327f44cf8db113f11e362e090b28f03271c4ca8db113911566473834d068e23921d9c55907660cfc62587231eea01ac37dc78b1cdd0ece2ac80090766312c39187931b0e3dd437d894b0eda04ac2a38f20876715640fb861f025e2f1c6a784f5235e231c46783b311a919be0388ffc8ab30b2c213d1050e6d0ebe4a1835110010b2e16583af081f337c0908cf0875f312c3fa83af118e0d4420784f511a90ebe3b88d8d03910b2e62581c9075e0b2c3c183510e090b2e0e48c4b075e28e430f80090ada1b7c3c687710012109c62390a5045211cc8a782cb0f01109e5348a6b1b8237fa207cc4b118e187c46783b39a7e372c46243af8ee236320e4c00903920ebc62587230f26109c20790d310090ebe0e4856518960ebc39e90d31c1d0ebe60b81c90c3e04bc3b88c4b180a002450685670dce18d436e86891e261b7c33f83af150629944168a1114e62b4408382d7022642c4042822900c60c8c1ef8a951e66071c12182bd0ab214c404843af801228342b386e70c6a185436e86891e261b7c36086b5105620c47bf8d150046298453188291416044c85880851eaa3d3c1ef80b514de0ea41d783b30cde1a6c7c69157097229aa530c4031c4520c60048a8714d220c435d8c470226351452c482b8d6a29dc4158a6114e23dfc08990a504520f7c83a8a52982f072430f8771189630140048a0d119e372c6e24c05a1a6002450685670dba)) (q (ReplayFast.packedGroup 6 0xf7c040869a848b01fc12283db0e3909161ed82450012151c2b386df0d820ecc034873509ea236c487890b1b623d9c4888289167223fa122c009048a01a217dc8dd197e238a122c54704890b061608db11f0a1962160c91d1b5a2452122c5670dbe1ad47bf8229218a166c66f407f8eae01a417380090aca07fc1ae8ec5090a01fc45385470ace1b7c35a8f7f04523cb441887ac80ff15940ff835d1d8a0b9c2a385670dbe1ad41d290c5045209648af8f7f0ab620a2034c07f00d21de203fc07f05f601a4625894e80ff0bec7a6807e846735dc43041c99fe62c4a03fc069141a01fc03482fb039204bc0048a370ace1b9c31a86150dba3c4c37285d90dbe1ad429e824509ea102c59b885d165e2cf48528ff3034a16ac55f8b3f046612bc8028b2514ee044c8918c3907be018c15782c1016202dc0408ffa881701fc03482fb0392002451b8567048a1b7c09786970cfe0024083806318722a3c8528a58848b002451b85670dce185437285d90c521b7c35a812f160621345768b09080229a461c806308ce1dd458881a50b5632240118b0d048a12f421b42fb80d21d9209dc16b085101a6034813b081905de23f840a827704ec215817700120724034812f1e9a1a5c51b82fb0ace1b7421c86de85f728dc2b386e50c521b7c17d8a34887319fc0838a6100c630e4508442b80d204ec27a840da20a1db2205c133085505de09d81c900d201fc5148405001228dc2b386e50bb21b7c3608177145a24e47a68a83144e287464b90aa82ef13d449c413b80d226642b281ff00d2002409d80b5123d04ee09d8545001201a40bb8731133e0c8e79082e182561a5a0bbc56d0dbe267c8528994827701a403f8996816b11fc30f813110c2051c0bb406980d23c3c37285d90dbe1b0435a807f001202d40e4813b05c20c8c2058f4d1119102e0e48f0f0dca18a436f85470012102c44684af11f623dc47a84b50cb1102e00482fb11e90c8e004807f1e1e1b7c35a86c10dca176403480b5039204ec17083231e9a312c4a243238646102c5988b2d150625c2205c54700123c84095869709890c8e78786e50bb218a436f86c10cfe151c00482fb16622cb455d8db1080a12d47b38c970f320a2459a82f716422c6416a868c85f71b047908403215642941198ac1157a318c25a8f67024e10dc8cf82e3825a181433342e195de2bac202893512be068c097842923f62aac2568c971efe2ba209dc0b500d201fc3d58481090a3c3c36f867f00fe04ec08b8aa3220a08a4717413b80d204ec6258a728277151c00490ab045244d40048f0f0dbe42943cd40b580d23c3c36f854700fe00242b281ff016a04ec4f18db113ce22842c1820913be11fc76283810b760e8441a89268413002479090a5025607564de8697124d04ee034807f139502d62b281ff00d201fc00484851d8a0e043ba892680d33c3c37285d90dbe1b0435a807f001210e40e48069016a04ec08741419e1e1b7c2a380090ffe1fec3fc89351e4242943f881a302561fda09dc2d71e1e1b7c33f8009027604cc0a081af1fbe1c4a0a0ccd1038d04ee78786df0a8e002409d88711e42100c85590a5045a08cc36b882f036606c40079104827700247ef81b3036204ec43a893510f2202209dcf0f0dbe151c0048f2121564294116823301fa003e0958697025a1c1c007410f9096213c20289351006068c097842923f620dc2568c971efe212205ac70b016a045c07ed1050e0902d600485471e1e1b7c36e80b514c220b205acf0f0dbe19fc36e8547001229840838063187204bc4044069816a3c3c36e8689010a01a480d82d70872072436f867f0012043c07e8133027605040d781b30362071c03181d482772a646688c3881fb00240e480fd1e1e1b74344808520360b5c36f854702762a340a081b3036207540318d1b1305043e05a806905ae10e478786df0cfe00247ef810f035e04cc6dd41d585ae021478786e70c2a1b7c33f854705f602cc00b87b68283151c0428f0f0dba1a2419082b90c921b942ec86df19f21b5c0ea85dd0412102c20691c10ba6069c274413b80122a645b88f21214a4414095869715ad043e03f8009021e2a4407ec547152a3c3a05acf0f00d210e436f867f090a02d46bb8aa2816b002403f8f0f0dce185421c8547010a1b74344806905ae0c8480d82b90752121405a81c90dbe03f4530890a81fb12142a380851e1e1b74344806905ae0c841d4901b057210e4373861500fe00242b28fdf036606c405a80fd0702239207ec7751bd6224416b8f0f0dbe151c79090ab214a08cc09588c51a761eda05ac08511ca13742b283810fce170405a4069810a3c3c36e843903921a242a3807f001203f4034847f026604ec191832105721ec40428f0f0dce185437286290a8e04f40878a6b1872018c04a8b0d016600546fc413b9e1e1b74324851319f2081c0a0810f027505065f88a6a80d301a478786df0a8e05045338b01036e3c8420190ab02561b5c01181c7036606c403187b68283151c0428f0f0dba1a24190832305721b9c30a86e50c5204f40878fdf160a06bc79090ab0256008c0e38063161901a678786dd0c92144c67c820700d204ee5f88a6680d3043c0348b0481fb0214004848511ca1594004807f087202142428a6303920e043f385c10eea03f42528b850a52206444540fd8b82) (ReplayFast.packedGroup 6 0x144c0d981b10452008c1158bf90b96276c30e828907162a74702413d86a6151c2b486df0d6a0cfc40b82e7061608a47bf89ee825b15a436f8403196a1b5c114812c810324bc04089d4825b0b5479640b78012151c4ea89f90103351c19189c680d3273c6a389c080c308244e54027804e0184460802700c2020403483b3149202dc7a6893c816f150c52680090ada1b942ec86df0d6a291c64485ab025608a41ed8a2b1a8e288c49e80b5963610a2040c02700c224f427a8069804e268c030c02700d201844434069804e02d404083b3025e01a42568061117e230c844893480d3009c05a8081076601840348009062a15b436f86e50d6a18a42ec88bf117a230c2a184050b56049c64440b589ea0206013889900c3009c20680b500d2018404083b3004e04bc7a680091b26455486e8bd1016e28441918e02816f1b7c33f8bd1077e30e403180b719fe28fc6b68a40816f28b46b68a308103009c20680b50102009c03083b300123d346258a111416283c5098a170d762a0c50440b5804e103427a80608103018489f806880c3009c48f8009004e15b436f856503fe018405a86b50012267c2018d1502561a5c4cb877d13290186004856503fe02d40348009004e267c1d2856d0dbe1ad41508f7e804f009c0a088950282009c09e8069062a04b41d9812f02ee018400485470ace1b7478989191226364c7f9891a80c32dec48c88d31872018c00485470ace1ba431c86e70c6a185437285d90c521b7c33f87fd12261ca448388ed016e02c40d281e519ba005c0308407010105de09683b300d20504013813d02ee0a8c60f82291e9a00242a3856712261b747898f9305c505de0968f4d004e04f40a08069025a04bc48c83b311a60c5461c80630012151c2b386e90c721b9c31a86150dca176431487fd12261ca4483890d080206940404141804e28340968f4d025a04bc1d9814100d2009c09e80090a8e159c36e8f130dbe19fc0bb8d9303920b8c6a382c10852068c2048ca9057a35aa204ca9f18720efc0318cff16a90b8e5ba8b6f1fe62dda160cadd15aa3fcc56f41c9962207245844177825e0ecc18a8dcb0012151c2b386e70c6a05dc160887316ea2d7c8838acc858300242a385670dd218e437386350c2a1b942ec86291a8e21043d28add15aa2b1c0d284010102018c4904177909a2c44559910715f105061ed812c827b009c50684f5025b1d94013c027090204f2013c0270a8e01a4004812d0ace1b7c372867f0bb204f47a682c107b604cc1d98009028205dc61c83bf00c60b8c6d8896719fe25f2171c96919fe25e2160c00900d2009c096813d07663d342a385670dca17646c981778e8e44144a6894908120afc0bb89408497134c76342218742305209ec7310aca07fc00480b5004d04b60138479094a04f478786df0cfe04b40998f2b208608a4298910b038d04f60138117220a04b41ed8942825b009c088c1170e6101fe0048885112e0ecc0938892804f009c3178027220a01fc034831500121cc41d984030a8e25344a885671e4242ac37286290bb2049a03fc07f004e044203fc07f004e04b409e9105076605064a68dad12a904f609e862f220a151c0048d47128104f62dc85831ad104b6398802780d2002478786e50bb204b411083b305c6009c5bc8db116e612d45ea8a8305821e641448b63173e2d3a013c2e3044204bc1d9812d00fe01a418a8009081605046c98f0f0dd218e437386350c2a1b94314854711ce009c48588cf1206101409e824a88170b8c11083b300d2364c207822087bf32a449a82bf16b90b8e27a822085832b4c6d68aca84431d84096cf0f0dca1764314806900fe151c18a80090806351c79090ab025a0ecc17184f50282102c25782c1062a151c78786e50c5217642018d471e4242ac20584af0a7a1ba431c86e70c6a401421589151c82241432c83df224612cc27183a90b5e0882215c12b1e1e1ba431c86e70c6a185437285d90c52151c09e81270e56242412588d48817237409388e085c704b42a390ab1e42351c201831506460b8c27a840b15b636c456b440b9e1e1b942ec86290a8e36b40938ae285c73c3c36f8547064604b48558f211a8e100c3728a3905c6295c0db90e522420b6456242e39e1e1b942ec86290a8e0c543d38127804612d46318409086e049c1718bf2849734ec040412d9e1e151c6a386e50aca07fc096889d095e28e441588ad0cb212cc25a86951152048c41884731c7904b62a38d471e1e1b94191812d14721e02096cf0f0dbe151c191856503fe42ac1168f210046351c20186e50bb218a418a8a39081610b4872847304a23ac412586610bf226fc09682d91a55102e2a38315138a05f609e89c7096a318c2048437024e05f42158bf2848b0bac888407f848a01fc158d105128507362c185b9183901fe03f824508161eba040c113016202dc1ef83dd0102014c15786ef087610dc0e682b10441102e00483b31e1e151c85584f50dbe1b0419184030dba3c4c37285d900d20c542058d931c0606dc21c8b0b1b622c3a21cccbf156e325c58b440b8a8e3c84855802308063c3c37386350c2a1b942ec86290dbe1b0435a812f021e10e42058063187229ac64b8a5088732c2c558910715ed102e201813d0816123c8ab8437024e05f48cf842b8cd218fa205c4b509862bec08980b1016e))))) (q (q (q (ReplayFast.packedGroup 6 0x6cc0ce82c186860b0446c41b3801201bc62181b305ab04ac65c42cf91920b068fc88f48563009c030800f00d2071c2ac42a187b62bd2013c0270e46312c030402780c2003c6c3800f00c2009c5e391050a8e00242b486dd0dbe250c3178a61128903f600480fd0c5d066e8ab8491033643b20d9c3db0e4d009e0078061004e041e5a581b2804f009c030800f1eb61c8a034c00f178e0182013c00f0a8e01840048db32156009c790406180d2018400782a10562041c44f83431141041e15085390a8e00242b486dd1e261b7c34c8107068615444f1892721f612b410b88248563333c11e8f2d0a660b52150c08116960ac2104caaf068e2aaa088c119059d01a6030811100d20e7c1608deb041101a6088806900c2151c00485690dbe1b0433f800f0582227c1508885115a227410488a1095a0e5456888a304520a2421182cb9ece22a2150c4a508ee0a84357815d209235f2160c00f199e04460888061047721b439841118e62018408880690a8e00242b486df0cfe2184114822d15a227744de814313c508b64e789bb028627520eac47720d208ec16689f082230444030406980c2003c0348ccf03aa0e74104c539110a20ac256850483ab018429c8069073a003c66782c1110901a6030800f00d211a42a38009169622b4452889d02870afc16f406980c211a403084a5001201a42a385690dba3c4c36f8699114a228444e90b1116216e47e68f0d114501a60308b4b001d018600780090412018403489df06862742034c5470ad21b7c35a84031e4604ac03483430efa0752034c54708063c8c65a80230ad21b7c36e8f130d32026c03481079396020419f8119074215444ea90fb104a16ec1fb814307520f044dd8d05139902066ce89cb068e273a030c2090012003c03088a701360202030c061199e003a040c547080642ac790802300d3151c2b486df0cfe1b7444f871f020e2282030c7610412151c00485690dbe19fc36e800f0136100c8558f21004604ac03082cb0e62020434b806905be0afc4dd8751020f0b5c11681070da61742165c547001215a43728a390e61082600782cb05c6355c4538009001e0b2c1718d57073a0cfc2a385690dbe1ad436e8209035e0b52171c2b1067e151c00485690dbe1a6403683a5062608a465a89df14ea27ba165c2e30596003c6ab88a685c70b2c1ce800f06e6151c00485690dbe1ad436e90ab041208a40d7831300da0b56102889a8597002400782cb13de277c45385470ad21b7c34c8a748597151c85582cb0452229416a88a085bf2d1c65442d580720ddc6c588a31a520b7c15e824304fd0b2e2a390c321550b063c6889a856322941a388a085430dec23b8ec48443121460642098806106c86085d0839b003c0e3c06f03ee3cca0d9c06f06ee08f418785330b8d06966a788ce833b353c463417782ee04ac0d781c682ef100c35a86d71efe0b5470e41279b0e1cc2087cd87001d03f62a385670dbe1ad46a64027825608a4693400f804e003c38a4027801e009c1a8810f11da043c07e802706a6003c4838c1f04520e746c6844912263e4c486410f801e009c1a887b3001e0e5a07ec02706a20d2c0078aed072e23e2007c0fd001e1c0a07ec00f004e0d4407e88b701fa009c1a9800f024e043c45d839d0891049e07e802706a6003c004810f1176307c11482a31b1a437465a88bc821f0d2c45c40fd804e0d4407e800f0ee503f6013800f06960e941ed80fd0892266207ec02707b60e94004800f06960d4c07e810f183e0a8c114899f238e269a087c34b133103f65218a331b1a43148a68a44801f003c07e802706a2043c00782b0821f043c0078027033a1fc419f866f0c75043e007802706960d4c0878127073a1124013800f0696386c1ed8926824f25bc11e9027111d043e0078547001215a436f86b5024e0f6c0bb810f033b009c09383db001e386a0bbc027024e0f6c1a9800f111d049e0078730821f307c1148f7f1121003e087800f0df9043e0878f4d004e151c0ce817706a20d2c087800f001215a437285d90c5223a42018cb51e460b2c3ba88eb024e23ba0cec10f1e9a151c00485690dbe1ad40bb800f033a307c1148f7f0e4d0676013810f001e312c7074177804e0d4c0078724821f043c00787f2821f003c0138351113e043c013834b001e363c2a380090ad21b7c35a88a1025b307c1148f7f114d043e0138353114a003e0968f4d021e05dc2a380090ad21b747898027025a0f6c0d2877503920734007819d10e9003e2a385690dbe100c65a8f23045e008c11682f10dae06cc0d8800e839b214c6c1884e8393312c6e041a5874200242b486e50bb21b7c360802707b635c42018cb51e4604ac34b81a503920d0c11788388393159401383db1682002441b8c970766020a0d2c5c105a207346e4410f82ee151c00485690dca176436f86c10d6a1594013812d07b63d343388403196a3c8c09586970e7608bc1658a39021d05de096802706a20f6c6258782825b04b43804141902a0d3440d412d804e04b4110813d86a60d444e7412d804e0d2c09683a508921d6a096c3a5004e0d2c2a380090ad21b7c35a856503fe0cfc09e814122b604b460f82291efe26ca0a0c009004e0e9409e834b0aca07fc19f915b025a0a8c8c7412d8a8e00242b486df0d3202544ef89bd0eb2100c0968cb51e46) (q (ReplayFast.packedGroup 6 0x2f1c01340619416283c50886bb1411009e011889900460024013899f132e267435d8994804f008c00780091ebe247c0138999133a26544d28cf5057e34a44cd4027801e3d7c0118009150e28ec4cc899d134e0d1c1d886f08047008c506802300c2009c0078d4f11a501fe35a867f0836144417e4061804622ac013c00f178e1d94011c0230902045a011c00f004602dc09340238a8e00242b486df016e018401380230dca176431486b5062a22442018cb500fe3452011c023001e0e9c08b806b1aaa003c01380230a8e00242b486dd1e26018405b811718fe3d7c1d3874721f6250c2b486df129601a44aa812d05b240744a341178e6202de011886d016d04463849002816f008c01380610012003c05b81110286151c2b486dd1e2614f42578117026a401446a90fb11ad04d646385470ad21b7478986e5119e235409a90fb0cb212d446b8aa711a1050e08880b71135044600781111a9e02dc01184af00c20024013800f02b6050c2a385690dba3c4c45690fb1161056e2a385690dca22b445288a70cb212d40d988a88223003c6a780b70046009c2a380090222003a0a1c4af200a479c5a84111913e229c8568110816f008c004800f016e2f1c004854702ee26ca05bcc4b0a8e05dc3b04061801e008c0ea8061220a1c8c01183a700c2002431784a70a8e32d4114815a80c3008c0048027001e018405b84f5113504d62a388cf1196233416c834d026902de0078d4f0012003c013802300c2151c45380b7196901862a3817700c22f1c4d9406180c23d7c2538245189627444f7907913d504d62b386df025b100c50c9120822f0e8c399411186c20b9c3e9410785c2345205bc22906d60b34110406186ce0442011c023001e01843eb848080c302dc442800f004e008c05b810702320e8466c83670a8e0024499892f00c215a2083c0b7110a008c2a8800e816f009c0078023020e04b46c381170a8e00242b486df173e1b7478986e50bb21b0405b81350286238a09ad0fb0269050e48e89010512187c7b38916816f02dc09acd4f11a904b60838547001215a436e8f130dbe1b040118117025a227445690fb1162344445182890c3e0b2a096c0270046045c08384ad0a72085c2a380090ad21b7478983bf0286151c00485690dba3c4c36f86c1025a41cc87d861f1b5504b650389ed05123d9c5014117822e041e2a380090ad21b7478986df0d6a009c0078023025a36bc0838135033a07240be91f911c243ec471417d922243ec4874135801e2f1c0964107825a0024013800f004612a45e381350a8e15a436e8f130dbe1ad4083817d118a238c0db82fb20e611ac2598d3082fb47e439341078b82041a09ac00f025a009c0118bc71b5e0672096c547001215a436f8023004e003c0968135001e333c0114143939243ec4e3412d8d6a3d7c0964135913e22742a385690dbe1ad48fc88a681fb12a407e41078ab60f0c625820e81fb0e3c0c440b78d2a12cc27481a30269018636e8f130dca176425b90f31b02139a011c00f00c2008c05b88850e46223c1a68f5b111502de0118061004e003c8828f5f00d3250c1a68948804701a40118061001e073405b8d4f119902de1a6819c80d3008c0308027001e002444e88a5069a227c0348d8f114d01a62a385690dbe1b0435a871f082e100c65a8d15033608c4115817c8047003c5e3854700c2003c0138f5f001215a436f80690046091430f8869080a1d5c1a689b113d20b6488a406993760d344e040238a8e15a436f86b500460d348fc89ee8047151c2b486df0d821d544e889ab080632d47918023045601a408389cc80d343948c7406180c21c74030800f00d2361c07e40698e6201862a380b700c201a40d28143189623120a1c0090286045c62588d4834b312c466406980c202dc0344061816e151c0308009114a22740a181171159018605b8027001e0024030419b86c2151c5fc8229196a229a030cf0f0dbe1b042a3889d114e1c7c201806121563c841b58229004608ac5fc817d9146041e14482e5033502de0078bc7016e041c01340b7801e009c7af83150a8e00241c980b7045a05f400780270a8e00240d289c1036711cc66641a588e606920becf0f0dce18d437285d90c52151c0d989c3138a3e44855817d1e4106ce6a383df13de087c0f241a58a8e351c6da41078012003c1b5809b08fe00e48b64069801e00240d28547038e353c6e24061913e351c44e4027801e0184013833f00d2041c11f81b31b0e0a820d9c33f047e2f1c6a788c706861e12083c00f00c2009c03481b30012041c16082a1001e01840138069056206ca167c11900d603c2160c547056215a436f867f0d6a1b941678da90ad21b9465a82f505810b3e257853d200a365c1608343059e23f46b388fa858312bc29e9005118e23c46a98d6711dd0ac608c8b5883670cfc00481b308c608fe037823f1de906ce08389610a8e041c57a817788060b847914107867e01bc38c4069804e01a40078061020e1f5c0bb81b30543222c1a1888c836701bc21f410780d2009c4b0817700c2041c007417780d2009c19f80610a8e00242b486df001e05dc0d987d711161ad4160417792c20cfc2a380090ad21b7c03782a11f56100c0bb8f2285430cfc2a3800905420b54407406980c23d340308027067e151c00485690dbe1ad400782b100d2) (ReplayFast.packedGroup 6 0x37c09a83a10a7a1b0c0078211038614b43c485c1152e149c7b5864323020b4424285271ed6090400482c10f5104d6625813482cf3b1471e80a51c1504d609a80df0422059c00784d3022e08fa0b3c0df022e08c415281c500e2018c0e181330256320c6408211026a037c1d08245012a00247988f37048214bc1278391079e059c0e6816c82cf018c0df812b042211540b382cf05120a840b98284859f09d46af8940848b08c415281c500e2018c0e181330256320c108813501be0e84004878b19aa3cc479b80f30a5e148c0ce8363037e091414482671d45091638b871b0e26469438841bf8c86437432182451b8e06041a881be854b04d4178429d87de33c20e6c1cd02e70b540418b410fb212ec17241359896037c0a68135046205cc6408c83038a30040388473035a3cc43a4800904223a8c51d80091b8e0cac14e8ddc82db05b477641c992a211744a541c78c860cac0e481bf8ace0a9436f417381be08c41d082cf08e614cc06f814d026a08c41d0809507b603d41c880f3037e0f3c0d686ed02e6071a0d6c00f09ae0b8a0b9cfa302f632640d68172838f00242988527042243540bd8f310482071c326916107de3baa172cb411ae21e8c3ec42d5853a190a0e4c45d12a105362df8026826b312c06f823117a20e8409a81c3038a300423980f304a2157c0ce852f1862113c798814d0482454209ac23101be157c128853307421e2c19e80f281bf312c118821101be0024869878b041e166c2ca83a719be125c00782d5026a13fc1718f3506fe09dc7de81c90302122c38a42e3801208443f48643091504d606f823121a6083c1d3859b19be125c00782d5073616543c582d30e92190488f80271e6a0904129833f02690b56108848508e6121c23f87eb0c8609043ed8ed314da08bc4a041a580c604ac0d241b3886210bc73841a5867e0b7a09ac3c904220b5403182e3026a06cc76c8ee51d9e3bbc6e9842f09be0a6c56b413587923bc476d8ee71da237547768e1700560aec02684fb034a04d408485ed097e194a171c32b1b8e1e3c20082e308ae2542171c63112810b563f080f485833754773829b1da1073686e8285039a2542152c67f0656371c8528cff14a90a168aa86df1296250c852894084570e9c10740df8462037c107859b0b2a1e1c66f84850456003c26d80270e9108ae107839b0796166c3c3878b0012316436d82531e7e0dac132812103922002107c5732199054e27982a481bf08c406f83a702a506be1d390cc82a708c42b990cd0461037e11880df0c82054c11d8f6b067e149c2918c8103860714095806300e21b6c16f415381be08c416a80df042201141188487035e054c10785250af6164c24c84d682a7148c0a9420f8a7a14d42a9846509a906be293815383f615ea08ac4d30926083a06fc23102a601ac37d823102a6320c2988bc701be1b6c00786431b0e06bc19f803906ee0dac24282c112d629e433b82d7022a08a428a84030f25045614082bd0455037e1188153022a037c01c828481bf45f403581670f16037a08ac23102a6361c171803906ee0452171c23102a6320c29884731e6e134a0a9c2fb09ea0b8c17d8c81025e0b94142818502a6136217dc23105c60bec24283db05fa1cf427c86db001e03a217ec0091d890bee11882e307b60b9414282fb04da0bf4099824085fb08c41ed81c30a66149c8af873d0422193476f8ee31ba20a5c39c42fb85a609f2142c2d305090b9623984d305ca059c0e182f18a623cda172c47f04620b8c1ed824105a609fa171c23105c3434c3c590cd0702166c1cd8787079603a40078ff50db50b56641852705a90b7e31789430f2632944a042d9a2f229ea0e3c2110c9a385c7738edb1da23bb45e58dd4834b071c0d242d586fe4472165c4a319bd0b0600789868563117435d42a1910221f44418876853b208c10587d885132f4c750424f8656190c7e7878e8497115c440424586562cac321423198962224118423f8c861fac752423b89061a4a118c5190e4506ce0d98134845b118c3da87d506821efa115c973130224fc4c8854f0d2108867c3841f0fc9083e26c849683ab0d4443741cd88ba116c4388b011fba2d320e4cd991c7a028c70541b38366071c22b907b1b09071e3a08b5307562cea0d9c1a508ae28ba0d2c74116d1060e7428e931c52060c775419d89de0cf20cdc5850abe104c192844e82db25ec4c8415382da054c127417d9cd2029c6fd41778d8e33120adce4d1b72028c7144143853a25d209ac135164e2db41db873e826b2c743a5873e80eb01d40e2412d9f663d52093c7eb0495045e243865e821f0e741bc836505ce155485f825922bd041e22b84010c61009e2a981f92179008e14a829b1bad003e00780230ef1003e0078023004e041c3eb810f110d041e0078023004e333c44c40b7845e2652013c107004602dc013410f9a9e22ca013c107004e008c0078009081a07340878bc71175043e087874f095e01ac83b90790a1a05dc61b8a3c821f2f1c45b4107820e08ec0134107821e008c6cf8106821f009c011800f221e2262083c027004600242b686df0d6a267c0838730816f3d342064027816e009c011810f1e9a221a087c0b7021e009a05bc0230e99009e05b80230012045c0138886822f22ec45a88bd0d7622da013c1cd004d02de011840d001e))) (q (q (ReplayFast.packedGroup 6 0x9c03b41c98a66079a0e3c487223d07163e785aa83873edc2d541c193e627944eb41bf957208220dbd1eb1a5906be2c28d32828305142b18367011e45fc6ed8f1b066e0f0c109413b82763cc4007413b804e0024193809b0526003c09d81df0f3e05740b0815f035d04ee275910f027624a41a68924827713ac887809b09d600e40a081b7037e45b40b2813a837f036406980f6836f13ac2b686df001e12841d38925188e08a415341418072026c14984eb0e6206bc0a08d950c0e37320d7cd990c0e373a0d6c22f05e6415a03ac07521c505061378275067504f609e8140827304e4121844c834b26c41a689aa83073b6c21a8e7482ff12cc7e94153804e054c3ce889a82ef15742664153804e003c3cf888481c307cc070414d88f6317a09ac54f1b7d04ce1d4898e81f303e43d0412f896e1232094c177084d037e013889e80e301c43cc4075869a0752038c4b3183501a62dc84cf08d63e2487583c6808b0114564404b96662c1a022c3411585009e025806900e207e4013814d17b242e42db835f008a06d40fd807480d3012c03881f9004e154c85c85b7008a06d40a290971eda02fc0f3404b80d2012c2aa911d00d20da4025cc4b00d207e40258723074e037c0da8f7503e205fc10740e986ea3bea06fc0691f720112034cc4b0096372c034404b989604a409780df0096155c88e8129025e037c2408e9f0a061dc457f8d5901d20692097cfb90097012c3cb40e9890204a4025812f02a604cc06f81c51d3e158c09a814f03f615ec0744133859604ca0a9c12f0252012c295815301be1dc44a9412f890204a409780df1eea06fa097ca1b030606b40258d191f7204ba0c1c4810252012c0a980df0ee206d47ba8e9f12a605fe2ab85bf0af6053c0f34153890214f410b84a30267012c7dc8952825f2a6c53c8a5d15262a945448afd14d904a602581f901d101c602580e880d3254c025c04b0ee20b2c007404b80962bfc0258133093e003a025c071009631641d9404b836e012c0da8204809701c40258deb036e012c3918f75035d012e0db8183168a012c0db81c102561c8c7ba850300c60ebc16f404b809604a40e081c300e212742c281b7030601a409783a3149e054c24b412f826a053c0a4850904561a02034c129038606dc0c181be8097312c0978183036e070c034804b026b06d42b18c7303c5012e03881c1048201a409480090aca05fc24e848909ba121435781350e7a012a0bfc15f02c212747c0813587021f9c2e0813480d3312c034812f825e06da034cc4b0382070c79b83ff029e05240958071093a1abc034800904421b7c35a841d129504a66258d7b036d012e7428dd91d263a74025812902fd071663981ee8387286c03841c19d3e06de03881b7001d04be0c18b4480e3060c038812f234e12020dfcc731e6e024c8c541bd84e60c2a097cc4b025e0ebc6bd8070825f01c40da8183025e15840a283b303c6104c3e08c72825f312c03881b50306070c095800920ca1ad44a8894b19122532038cc4b008a04bc29e87230fae0f6c038412f989612040d6822b025d06de50d8044835b0f6c24041839896060c1ed8722830707b402281831436003a0c1c1ed189601140fb81830a7a01c62dd800f12a2252c4a18071128234fc61188048307312c391822b189604be0e489491296250c35d894080e31284802404581be07e40388c4b008a04cc208800f025e254a022c07103061dd4625821100e2037c0fc89530e46003c24e80451031060e625807101be07e40c1800f09ea254a0c1c07109ea060a0d3c4611515066e23681a68307037c0fc8c4b12a61204625819b0305069e265841321d5060e0c1848100e23164625894b129a11641ed828483370f6c034418381be01c424081f7093a16140fd8450825f13d4038c12f00e2037c0fc8c4b1e9a066a0bbc4ad031504be68c807181be07e40c1800f02e62a940388183001e037c0fc87eb02e6084432184d3033604bc72a81ad036e115c778816b02b205bc74d8e771b4e069c00a8177006506de0078a9a835b003c549419b801e254a0c1c2cb01be07e46258953189601c44aa819b21ba15a437286dd0bb23c4c4a8894b030625320cdc19b08ba11644c4419b9306116c4c241838976411410c906682e706dc7a0407181be07e40388c4b08e606b2075c0eb015e029469b40eb9aba029c6f8407180e2120407a859b0efd01c60bd81bf01be07e42408071037a018c209847303ee14f40c1833f01d6055c138827704ca066c048844d012a0e04292853f0966312c8a581c704623c5c2b586df0cfe2c7c4a140eb830606fc240807101be11cc0fb81f901d60734625824100e2161429e828102e60e0414e83e882e7104c841915105c103ae0df848100e2090424080df03f207dc0c180710a7a11cc0de819b070207040e2828102e636f41f180ea84631db44a0883322561ef20c1c1bf090201c406f81c108261224239842d03ee07e462582110462055c11f8261089e157c0c1423f80e209041088071091210b48998183812a00240c182d50cc508c60388473050e07140e682410505073664c8fa2838b11cc0ba84451f4506fe250877e82e7104c2c282ed0886126a0b6cb411629028e0518e16826b094c84a4115822a125a06fcc4b026a037c11883a10a7a1b0c007811702da04bc3a4416d8462) (ReplayFast.packedGroup 6 0x1c3bb8e64803b01bc18d8e631c5a007414d803d0bda023454e429b800e0a6c73382611fd235ba037c01d00de17cc01e82991cc901be003806e839b467c73241c1942a011c550408181020702036c03903dd002e01c873c8003002c730806d000206f46b7801701a339940038dc3142a011c14c8aa08003399400080071bf602a413a825f04f239a47318d6f06360b52045c66500df3d145c08e2c80170b3c000c06d1cce01bc734800107b238dc00580b90399002e0688e6100de39a40038dfb0012370c7328e6d04e609646b7829d1cc5000673380070116002c6fd8001036f0aac732400b81721c3a000c0d11cc201bc73480010636002c7314001836e398c00081011c5909fe14b8dc2836f0344076ce6100170964054400180de39a473380070002002c2f080ed14fe35ba076c27f011706dc076400b9f2a3e74123800b011503b66b78e371b86001c50a85e70bfe0b92068ce2d01a239ac0378e691cce03b46fd8319055e0f4c00381051502184430c83bb03430e1473240ed80da06f407640d181a238dc0d0827f819604820d0ce6701db03b46b740d1845201bc7348e6700da0f640688dfb037a35bc13f8f490706068473241bd81760732068c0d11ade06de01c806d03990346733806f1cd20f6402b80071fde179c2ff87c480df03e40db8e6701a235bc003806e836f399c0db82cb1add06de00381bd00df01bc73040f984de02a2076c00700df2d246e1406d80de39a40368e6705de02a407682ed1cc22fe407c8e6304fe092c0db8dc284970c6c12580bb1bf503e600382671ade3fbc2f5860d01f2083c73240f987a603e2176c0ed015201bc734806d1cce09cc12c8d6f1cc60b7e6e18007142a179c2ff82df063637ec7cd8e3707b20b960248e2c85bf001c16f40ed80da02a40768e63062a399c17780071b8606dc73082731ade0b7e0be8e64836f2fcc00e829b036d03b673382ef000e099c12c8d6f1cc2005c7f785e31cca357c2fd80ec84970c6c0498dfa821b20f44218459107d027622c824a80df0c1c730806d1cce0bbc003809d1cc6088c16f810d1ade005c0378fee821b0c14180810c85bf0c1c73082358536370a04ec263015101be77e85e280db0b3c7308e65044a0bbc00382e31cd20274037806d1b86007414c82350cae182c7ca85eb142a35bc1308bc11cc630ec6fd409d859e399417682e317f239a4730809d000e0b7c172869f05e2370c14c883b068e210a178d0cb10a90bb6730822505de001c18a8dc3003a0a6411a86570c163e542f5919f142a398c1308d6e85cb0b7c50d82d285c709d405442e18532370a16fc0070792219473542d582fa370a167c26b0151027604e82c59cc6050e12f80a881db089411a409d81da39a41778007013a38dc11c8e610fa62fe411182e70f7203e61e38e6a813b03b404e8c5d028603e214ec31b02fb47bc50a40f99cd2001c73087d317f20b9c1468f9b1cd638b46fd831918662e3a076c29305de001c13b83071ade398400b825d1cc634b430585eb015b28546e1409d8b260e8c8fe402d824238da003c02d1c6e02746b780ed02fa39a40568de71f36001c733809b01f20f941f58d79023604760138c1481f300b471b809b024103b60038e67005a38dc04d83ef023a00b471b80071cce0fbc6e1809d1ade00440238c5b18ba03e407684f71726178c2f7803d05260b4a07cc02d1c6e02746b78de7013e37ec00386a11ccd03960138072813b001c733805f84f202a2003c0e5013a398407c80e51bf6370c0168e37013604841f18e2d1cd6017c0038e64837b009c36840f982fa0a746b740e5a04a0c5404e8e611b8602a41398e651ade013464e85f11f5a09648cf8e6281570a74730409d9b8602746b786ff0bc617bc27d40a58d9e37ea04ecdc3015209ec1338e691816398a016c02d1ade02ac6fd80a5013a39a4132827104ee398c7308e6704460ab413d80571cda38b402f8dc305360b0427d81bd01f203941eb85f50b16397430682c481cb02ac6fd802d1ade029473482711cc2099473182231c5a017c13d8e6d01f6057c728900f0cae023407241bd85361f1a055c02d1ade06f46f380ab1cd20b2e13d80a8837b00b46b781bd053b09cc05441bd8136009c0398077204e024a086c1bd01530024736402d821a026c01680af0fa239a416580a883df009c03d40a9805a04340578e69053a07bc73180a91bce1f44027809b01260c5401386d11cc2005c5df86f285970cb404942c185363f8c27d42bb84b6398a152c6d914290a8612d8d6e853b026c7f587d085132fb45f5859c850f134c766415582d605543f6424981b2048a0fcc0271401021e0fc8caa806b315c2de8087094a09a4628400d83f6048a002c2bb086a00d47d3800d000a47b4124428587060f22140cad915c2418c572424f801240fa122c317063a38a2121d0d3023d01160228ab4847f39ec18c8dfc84270ae4109402b80560acc7d8423183223fda115c59b20bd088605280a71ac1070e0e19062843308142989164842f0d041d882d70b45068610781a12025084e02881910b89083e15582950ce908267ce8f95063a0ae42da900081d703ac6b241f9985e31aa0fbc3d510ad07c66f48c21015a028469b41bd84f606f20e4c525039107be73182b91cd507b645688b1097622a20f3c54918e10756089881c839b)) (q (ReplayFast.packedGroup 6 0x156c33940a5804e26c201ac4750b7a06ac01a40a3825a427204ec0270e0102361cf884481173b8470b8da51baa3b6c14e8eea80df2d8444d406d8fc61fbc26087e880cf072c6cc8dcf1d1a004c0004065801e22ba02fc027134901761a483b12231015e0138998809b1e7400740438eca002465a4041a2ca04da016cda50146391a015c027139d00761cd849480332ba442c834f1641004e3628b92800f04cc63a8f088003001c07680011bce00646b7801301a1006600382670151001e02b805f1ade00046f3801300323994731800723e1006600e8e370032047c731802d1cd20c5c7358019003a38dc0158e6505660f441f28e67008635bc0608040808739940008de7000e004c02980310bd6183414d4041803a046c71b402d862a007471b86cf0055006618a801d1c6e00ac73280011bce001c0208d6f00260064062804d1c5a00b41f183ef1cd6399c082838500a6468a016c01d0059006618a802b01320c540208e631cd20c5c73580431ade01748bd8dc3003a38dc7328e63044e0acc0038019142a0a341e685e1070616b43278e57052101767318e69062e39ac18a801d1c6e370c00c91110519010e00e8e37005604640494041862a007471b802b0182024a015ce63003a38dc6fd802b00820c7418d8e6b1cd2035c35640419bf63994731919f000e022a015cdfb1cc639940008de7000e35bc009802b0082467a015cd6f005637ec7318315063a0c6c7358e69003a38dc1f180011bce004c7328e63000e0b8c733805300621784327865117e900ae732802b05c23982010c0210de6010633286691e8a17ac0209112805737ec0158e671cc6370c0808e65000e09a414e8e68805709fc732401d80ae007407f8e650002379c00380651cc20084021805d04ee09746b78e63009e00c42f2802a80bb39a473280651cc2007415a80ff008601746b780011bce0bd4112800704c21ee47314043808600740a18e63062e0b8c73440438086019c6b780011bce019473080211cca007415a8007006217842f38f950c021bcc731825d1cd20f544d740679cca01947308225003a00046f3800704c209dc7318c671cd1019605f801d01fe00046f383d50202004c31b8fc308790176012804f1efa02aa00ec0011bce007473480651cc20bd473280071b860a6402e86ea80cb015c080804f0002379c009801d1cd218dc2f185ef0076370a02bc0191b85007673580671cc639940008de701f2007403683150652467c0328dfa803b00046f380f91cc2008473280671cc6089c159800707a20f841bc837b1cce015c14a801d058635bc33c827b1f5a196c73686b9046e10b420b809d174a0432036c2e31cc239940038e67015209ec6b78fef0bc2193c328901280cf00046f3800704ae398412e8e6704ca35bc7f785e1011a114c71640659e8e461a026c0011bce016c05240198002379c02e806d1cce01340008de70032001c7328297007a17c4301806700ca001c0008de70032399c7348e65052e07046b7804d007a17d430682ab05860d047e382ba80db01b46b780071fd101b613880659cce398427d85f10c06001c0008de7003201940008de700bb017471640498b7a11b43e6401d9fde401c1074001800200740d0806d1cc201bc73180491bf602b473382350176405c06540bb873a307c1858bf91f360fd41fe85bb065d02b603782c48093007471680ad009235bc013907c809338dc0368e61034239a400083d1000e012405540ad80da398400e8001015a39ac1f28e67046a02ec065cd6f036e370a05dc0cb01c902b671681a11cd2007400083d1000e0c6454086111e8a183c2f3835705de02b46b780cb03dd02b600380ac8157005c31b406f834239a400083d1000e01bc17780ab1bf60c6c0e491ba81570004037806d183e39841e880071f3638dc7168093017635bc00b804f006201262f385ff0092370a037c06d1cc200740038dc31cca01bc6fd90170eee35ba037ce65056601b473081a11cd2001c18d808b0de501b60d08e6900020f4400380ab1cc601b47338dc31cca01bc6b78a1502fa179c18b85ff1cd60f941728e3680df01bc036c0ab1cc601b433c824b1cc901b60558e63055a01b46b782a11cc901b605581cd003a01b2150c00107a2014c14dc27f0585092e0d08e69000e3eb42f2919f062a092c0568d6e839b398c14d81cd1ade068416f8e68839b0bbc73181a11cd200041e880070496073214dc2ef1cc60684734800107a2001c18a81cd86ae07263478f95039902ae15080ab04aa399a055cdc3015606de0038a150bd61834023800107a206dc16141a180020dbc00e837b03dd007600e8dc2820309b46b740bf84d239a200ec01d00020e84079401d803a35bc0088001000e38b40808dfb1f362e7c0d080bf1ccd068608c800707ca39ac73283850e190406003810103920f941f78e6b1cd22a043048f97034240520e4cd6f1cce004400380bf838202ae14b8e64803b0074055406f84da399a00ec01d009a011c733805f1add007600083d1003a39a40378dfb017e09dc1328e671cc60ab416040bf87a2001c6b78b491cce0fbc71b81c90f8901be00e8e6900020f4400380bf1fd639ac0378d6f1692399c1f78e3701fe0a920e4c6250bca2852037c36f03790076114800107420cfc00e8dfb00de35bc0de80bb183e02540e4830a80df) (ReplayFast.packedGroup 6 0x23c07180090ada0cfc07c405581c6047408185bb0786009c02a806e81c7040c01380ed0a86038c081802701da150c004856d0ec630a44da4103820a00242b6812506a23f6c081871b199e1cba092c0091fb60492081c0090ada0cfc7ed810300e9049601389d8823b07cc0a041058012009c86f4103811e03e678d8e2081c708344da40e1882e03f2068cccf182902ee013875c815347845f04073839603e2030c0611d2e1394760406189be138474a40558742047200ec4eb21a6002400e401f804e249a00ec01d004e04ec007875f00e6007c10c89a8803f435c2b486dd1e26003c35d89cb132e42c44ec84d1143604c200ec00f01520384081801d003e066c02a80d11fb61b7c36e8f1300c2009c3b389250176265a030c22f0d7601843af40d181520384081800f003a007c0cd814880ab009c02a406181a2029202ac75f140e0ac44ec401d9f2608bc00e8a6f02e6276200ec02b210e1b7478984590276003c2758417003a265c0b98060803b082c7b28027124a273400e89aa803f040c07080a901c6007c1178114803f003c275801f161e2da452585db16a6009c00e89b8803f04cc00f80271341007e86e8115069a33747b48a250dbe1b7435a867f0c9206b417b801f0a260b7416d81d1236a3ea4092805481c7040c07080a909d6038c4b2898d12760d34117820b0bb641448788976820713ac029913f204e36441148f931259038609d84eb01c2014c89f892281c304cc054813b01c2049c275813b020a003c0818ab1143a11641058fed075a2ab400e8a50820704ec00784eb069a3da436f86dd0dce1a64789863502be28843b7817d143e0eb47ea83891ae631342d3906b098e040c80f417d803a28220afc34d1ed21b7478984eb0276082c5428f65075236f44df817314a904164ae893712ae082c1a6905107520eb45d5895881c304ec082800f033602a409d812701c2052622e8142824f27240b98a5e81c33f6c36e8f1301c2009c4ca40e182fe41ca054c0270ebe003c07080a900a6474c0938027001e13f4098c00f16461d9c8ae82bf0d7632a44e981a30b623f3a093c13b004e1d4a054c0a90276041601389228153003c8e980e3004e02a2071c13b09d6256c4bf8f93045208bc813802a81c3003c01384a3125204ec013800f23a6128c49180a9925a13ac22c8f930d7608a4813892480e724a449286bb124501b65f38bdf09c62fba032c4bb042d014e03380651b1a0384013806d047a019c07180530152003c4fd405380e6038c2d082a301c2019403380f900da0d741778053015314ec1ce81af00e61684054405387a20c5400781270fd6134c0fc83550d1e19547ca86791d7a467c759825904aa096c7668ec11b36115c02982ab0591039601380fc81c7019427583a521990386013806500ce043c884859502b644da062ceff1bb20a5c782406d804e2e64173806506ba3e92032c0c500da43142ca82e723523d7c0338ceb00c903160368c1f06ba019c06280e103be090c10c815f2319038603680e12189031603690c50b360db40ef406d818a0c241ce806d0946077c0c5824302ba038a062c23d0e6603f429d806d035e02a625180670432125c24c80c50f1616a4054406d81ca01cc033823d04520d7439a82e719f6080c3c58e21020a003c036410585ce14ec082406d801215542ad806d0f521f6c3e5858f0fd104165d18027037503967af835d00ce03940138c9100c90396033821480e73424033cddf0292019c6c781050262158c173853b174601cc89f83a509561dec26b82a3219901ce082853b0292019c6c781310ac60b9c1ae8ba30e6a039401382a300e603f489b847305a638d40af90ee81cb14ec0a480671b1e04c42b182e7174633ec42883cb01ca387a098c08f1b1e019c0a4856305ce14ec1638ddf174504166c780670292158c173853b020a023c1638130820b363c03381490ac60b9c29d8105026310542c68534820b0944082913f1b1e158c07e90d105461dec0a284730dc50416072913701c3166c0c54067836a041400480e103d201cc89b859b1c6a019c0c540e181c20416121852d0262362429d8c1f05460e74114859d106a12a40d083a90292135c67d8009037206d4074877b0f2a05f408241a1873a35e45fe417d93720024823906b096e1f7a098c1b9036a0524173859304860d6c70f8b9f07e20f9c608862d00e60764310818b0312058409841498946062c00481df00cf05740a4815f02c2019a0add0d100e502be0ad8221015d04c600484251d75037e129846f0cd902be6a180af1be901360be80df0342355c007817d01be35fc026889a81bf003c01380df06861e744d540df804e068406f8ccf02f9037e4d680df02fa277c098812b02a504c64558403001e3f3c12788a91a7222c206fc1ab02a6037c013813081bf06ac1a180de835705f466781a0826304c449341a1804e1d6c1a3875e82fb009c007870106961e744d64143804e1d9a099c0270ebd04b63b280091a29045601389d2821b2d9c5b2410583f21fac4fd8fc90d663c4c14081050b1e2812082cb5703862d6a080c1dd1942352a07cc02703fd03b6004856881af009c40840d18d6a01fc69e84208197117427340c588260452060c5d70a2644f205fc0151a3e08c201ac131006902ee87d907302fe1d92056c67f022102ae2d982868153)))) (q (q (ReplayFast.packedGroup 6 0x54039809b197609741348caf16fe32b2039c5370a761f9c65d40158022145c28e8bb7002a2e2c0398bb5066e0c648f08b89000a006c29c85370a760b440258ba1019a2e441ea8b2903e60072039cbb7002a2e2c0848011000a14dc29d80730fce026c12e826917522e9c18e82b90de619947a291130b922e22039c015007b004412e9008802b005429d853d23c201dc5c4401b8a6e14ec168873c802b2e8405e85d4802300140098330800b039c0088005019a477a002c013011200540028011007a006c8fa809b1ff2178c2fc821f00e630b200ac0e7000a005401e8165043e47dc61e4073998a30aa008c03d000a02240088c6901ce006c29b80091a0e05940398c528077305403d4011807a005427280e7000a006c044814f0022004c8fa80330bc617bc01d8c4900fa2f1201dc01323ea00cc2f185ef007614dc5e1807380e602fa0a7c16518de053c2f08b9317ad053e7cc81650d7a072c2fb8c8a81cf006c29d853d01ce04de03b80a881cf026c7f48bcc802b14f43b34011802200545e140598a7614f403b401b8a7a1d9c0028bb1007a13945dd8ba102ca00145d8801b174e2eb414a85970b320a7c009853d031a248a00dc0130b2e006c0c4853d0a7204da00dc089002605d4137825900b22ed40098089172a2e5c01e80050b32145c2c885370a76165c28e818d170e006c319916104620ff40e5819d0ba90166044801302ea09645d4826f02e200145d882ad007a02245cb8191005201645d68227029e478468e8b891f5a033405e80e71f61053e5da85990b22147418a831b062e2e2c5db80c307fa219a01ec0050026326c5ce91f5007905060048ca2807b05042f185ef002614e429d8bc9002213ec01e8c93052609020a0c01317262f22073cb8b01f62e42044c0050112039c0048d0681cf056465b4089828205640098089029e00246518c8b031e039c62a80150d0a12248d684e309aa344a0a0c14f0026039c0448c8f189e31e40a086851986122426a414f8296053c0aec009198104a60048bba811311cc00980890012165c660814b031902260948009000a039c0448441088e341c689814118aa052c6604141802a138c0ca91ac8113039c0948009085a14e429e847319de04dc0448c5481cf002407341298012004c2398ca281cf2eec0ac8ba08113014435f85e11f2a46e467e4047808e00ca002c0050111011e0098051008e2f22044c0130a7a0fea002c51b02ba001412a80e702ca052c29b85170a36113c04481f909aa027e2fe86228113039c002814b0a2e059428d8255089e004c29d806f02c200242698cef19fa2eec6518c6f1a26329c15980512059016e5f2843317b9001600480e7002616642c8853b0b2e001412f825d23d22eec6518d0d002e47841448bb90bc21eec7ce8013194602f4603814b18de0334622866b0396014404d802f19b603ec0c8802500b62e04612405b8632343c67e86a5056e344a002c0e70b3216442cb812902820a0c673801700b60a240028c070296004c65180510b3231bc64586c9039613c407984ea80b714ec06987ba800b33bc0b58005029631ba002c09f0026328c028869d0bc208246878f9d00b600140448d130daa336a0b5c51b0a2e43da0a0c16501cd04a607381651775039e0738ba1195a04a40a78cc104aa32bc0a0842d085e330c26a81618a3605762cb8498828332b412a8caf0026323c0288bcd19c632ca094c0e7195a004c135817881cf039c0098c8f1742330c0ca80170252330427091ac82532e84073814f0002097c0098c8f00a2330c0cf8cae81cf004c0a081790252145c28f8c8f174232bc00b8bb908e609d42f08cbb1f2a2e3c65e86d503c632ec5d08013191e014465980e7062a0c6c04c8bf68283053c0948141028e10b40098c8f174232bc65980171705050611485990b2e0a9c29c8537028a33045e68cb305322b3a094c0130a7214f412f8179179e077c09b40138b2e002400981410252062a0a0c0130b2e146c24c8009034614dc660848508e61d243a38743126a1d12009c5970a361264004853702a205a40b5815d18de2eec6458bd703161d2400981cb001d012e57a804a8253058466040d186d6472205ac53b100d02b61d08589201501c637b8c1880df13ac0378071015a003c013814100de034400e8071015a009c094892a815b086400740718e6e1324068806f003a009c4d9406f81a202d4037807102ee1a8c8cb802702f901c603780b502ee1cda037d0b7004e26ac03880270e620344013875f069a02d425080550dbe02b415480bb0f9201ba038c02713521e0c01380d10ebe02d400486bb1366015437285d9001201c43ca40e5804e26a205ac067084e034401380e5216e1e540d280b481cb0394213417d8ebe26cc00489ab0d7626a205ac0550dca176400489ab136634fc5a1822902be04ac05a89a882bf015436f86b50259034601384eb074203420a4cded0ad105063768136827b0e840d74131804e2742093cdbd0175049623f91ce808b06fc022411d88e6439a082c317196103b604380f901da33ca01ac035084d040e84c87dc81f3009c4f040ed8366060a071c059055e3f5a047ceed07aa391a033c4c9084d0156076806700aa1514037c027216e26b2033c02700aa00247ed80ed0a8a279a02ac055004e019c3984055801215b40138055027a) (q (ReplayFast.packedGroup 6 0x1467e280ba809702ec2c38032808f1b0435a8403025e3dfa022d14701f10016002813c807f00147f3403d800a211201dc0050b8500ce002803e805f08e41d182a7004e12bc3984029873202ea012c5570af5008675882451d91005622f904e802712841264011800a0232005c02713f9001628e85970a76164428b8599000a004419f801504f209840108005002a09e400582612146004c2cb85910a0200e400885370a7605b4041809f02ae330c64784e11981005600280390b3214ec29e803b000a005400580130b3216442cb91e101522fbc5f1806d02c6055c0b78bdb17ba10641444015800a09cc12d8011067e166428b85910a76165c28e801500430ce48f08044802b001401c82730016096c85180130b2e1644280826d002214dc29d816d0106027c0ab806119810046008807d000a05740b1800504ca09c400580091a2600146778ce718aa055c3458c6e8023001413d800502de32ea005c005002a058c8f08015002200840128059000a00540ab800b0b32146c28b85910a6e165c1448be904ee0994138809100b607e2010c00501b60082012c01502de0012008c015000a05bc00880590b2e004c0c680110016005400285990a72146c2c885370a760a24319916102ae1abc08e898a80170024002801500160354017816f004a14ec037853d1a1e00cc01e8d0d0052099466d8cef02024024603831d13cd00f629d806f0b32164419f83f300e900ce29d806f000a145c28e827704c2343419987d8805f005400584b3005e177c78b80090053042c0028163002605bc0ab8d0d194631546378277032600a468380e31f1604fc7fb8c070396112a017c025002a001400580d5096600247ed86e50bb200bc00a80050016058c06a80130b2e063405a402f867e001429c85170a6e14ec28e8c8d057a0b44130833302da032c6b8402589660ea40128009208d00960098597002a00140058163030e035429d802500de20341a8896c804b0054002802502de01f2012c015000a002c06a86ac801714ec03784b30b3214f400583a9004a018c004904701e222c2012c00b075214ec0378015096600142cc85910b2e00f4019802f17d200940048289208e09e41fe8074804b0054019802f007a00940024033807a00540028033018e033c06e40338016001400a85990b2214ec2cb803302de011600481bd051100f600a80050a7614f406d827b00ee16442cb859900e500ce00a80050a2e147c3e181eb0d79002e005859901e500860678be88037018c078400b8036005400285170a3a00bc010827704c20ccc8f0800a804b031c06e400b800a14dc29d800b17d1008600d8005004209ec29e8009206a1d7a010c015005e006c29e8021004a00cc6808c3f0ebd00ce29d82f51a0600aa012c02f000a00e45f480050b32145c2c885370a76165c28e873d0666002413382888043008401291e117c500be002853b0a7a033c03d40258a76001428b85370a3a096c199800a80430014672827300f9006e00285990b220fe413b83f6802b14ec29e8137002300e4002c005090a001400980110a7214f425581748023001400882d1002a4764010801b000a004416880150a360f1403481468043001400882d1002a1664077401b800a004416880150b3203bc01085990a6e14ec29e851d00de006c0688c150e59006e2cc801500360012010c005090a04a400880b90042004412f80130281008600b8599002a001400882d10026165c2c8825f0a0200940288021006500962d680ee804317a432380510042001426e81a88043064c0c78c7c803714741688866802b00f400a8011000a006c13a80210012343a010c01304d2097426e85370a7600843f38315201202fc0128c93192a005c11182b9048e19a42f58046804b009415c802f198e1bcc6428bbc805f0ae4028810b03261bba012cce11996064c322402184ea09a412e809b0192034c00485990b22165c6778ce7180e0a2415c831d0041006e00d8005004a08a467640258a3a145c00d83330a76001400882d10a6e00241168ce504d6343200dc011000a022400d80b9040e145c28e83370026165c2c8825f0a0212cc16682d10a7214dc29d80091a1a343c603804b008a0c641178af100de3c64479401b8a2e147404483370022095400282cd05a200f429c85370a7602040128bfb198e334c18c804b0036011411781f3003a2bc2012c5170a3a022419b80050026165c2c8801104be140412a803d002a00945ff8c9319ca0144053801b005e07cc64c8c60804b0014008801504be0224040810b0b22145c2bf851d066e0b341688025002614e429b853b002e00246868c0719460c64053804b008a01440c9822f00622bcc01585e1076a194a040c5170a3a0cdc29d82d10a6e14f40408d0a81130014009801105a200f405f8089193e335c10e80bd188102fe0ee91dc8113004400a8089000a004412f82d1007a002462280bd81860482044c25f011202e600491e881131adc03ec0091a1901ce0048288807b00440028cbd007a30d4168807319760f5403e825f02b901f629e8cbb197a145c28e8caf06660c5c4ee407384ea057201ec005002200f42cc82d10242047c05c80f4807b145c28e8073007a0cda039ccbd17ee00440398319063a32ec12e8cae80e7005403980a7179a28542f08f9d1502304a039c0050022) (ReplayFast.packedGroup 6 0x20c084813d000e13640a380010862020471f4083827603041e64039827603040a082bd0072025c1e6815f027a04ec04480f9021e1364041410f857a00e403880c1021204f40af810f09be059a087c2bd10f621ac26f8006821301c4084812101b6043c09d814901b6149c7a0416b828e094c0114125811a036c2938205011a036c29181250e6d008e108802281db264c4dc402381da1e3c16c80231d11059600d8252800b450c0024025804a0012056c0ad000900d601a8004815702ac002404980920012021c0430009058e0e3800482c33dac002415f847600120aec387000905666908004829b0534002415799d200120aad1090009054e5be8004829f076c0024149851600120a1d2010009050677d8004827f2e6c002413da172001209dc69f000904de8a28004825f0d94002412da2e60012095d147000904a681b8004823b16cc00241199fc2001208bc4650009043e1be800482170ee400241098b020012082c37f0009040e1bc800482030da400240fd9e6a0012078c579000903be2ba800481d316dc00240e78b7e0012072c5710009038e2ab800481c3154c00240df86ea001206ec57b0009036e2be800481af15dc00240d586e20012022c00506ca0112069c1fd000903461d68050819f016c07a4031804e1d7c00285bf018607d401880cb06f244241058005090e030c0fe870103ea015c1a280091e09032e1058996806300142df9109006103263808827113100c60028031018607f438081f50b7e167c1bc8847090e15e42938a7d02ae40447718ee71ce60d1407c843304a63b52018c0310742227a018c005090e0de42df8847018607f438081f5132e272c04283f3012e29f47128e1102d21a9482c8e011c4e13844ea40138062143c00940c790be03e43668862818b165402c4039800a121c0e3837f0072202c53e40c3800a121c0048ebe8183045c00240bf800a006c06f40bd804e27d205dd0f5000902e60158077220d02d60fa8004815300a401e40a787520eb404fc05b00b102462a4854b01f1023623e80048117278c50380691349022601389fe8107383476583191d8d020676383d51d9501fe435887f076203e2036c06d22ea21ba036c3b700d901f607c8a450762292a03bc349068a00aa036c3ad10ad014e013806d000a0e9403885950af214940298f3480eb0d241d58e4a80e711c4002406d874a2212029c06d000a121c002839d03fa07d42ca801b0af2149c039825504da00240028fe10246085404b820100a501ce00285950af2154c53e806f82c608aa036c00500360c2c2ca806f00da01c42bc855304563e02038c487000901be00285951eb101b6002816302ca15e42a98f8080a702bc0c0808a8083152c6438cf68037009c02080530035010602091270b2a4422020c5550082009c036810f02b501b6074800480d7420402c406986920ec410580c080cf0e0c1e74061872202ea02dc39b017501561ca80ba809b0bac05d4043a2860482020c487066900fe775831b1c2d008e01f80410046075a020c42f048900fe08281d706323be2011c23f063210c477b401d803a009c3988027020603f200ec3930e6d001601380050ed1006e0028930802b00141aa4013800a0d62007c2e901750016013800500ce1d82002c427002a14bc8b2800f0012015436f86b5000a054c0958d15002a14cc10288d2800b003c02a86df0d6a001400a8427003600fc0028015084e0e9407a8301025606140d1800f0f3a0074254801b05ce013402a86e50bb21b7c35a8009002601047bf802309da1e52020c0150a6600140958c03084e006c3b2401d884e0074095818a803b003c02a8005002a109c00d86df0d6a00fa00dc52f22c9003e00a852f084e45940074015800a109c00a815300a60e9401380130012062c0c2879101ea436c25181a302b6003c02680550f3a1b943ca85d920ce13b425982bd1e5a0dbc062825902a900560138427082e04ac00a8009008205ec1ff841d0c4e1b9402a8148802b009c0af800e802701840098005002a117400d800f00aa06e436f86e10d6a007468a80710256054c60190b713910076002801b001e015436f86b503720074021812b18061d92021c005007f0f6c096401d8026237a00dc015084e128c26e80050036348c126401b8f3a007200ac015004e00143b38427150e13aa00ac015002601a200ac03f0b0a006c0028013084e296c2d0801b014a00240098005084e014c52983471fb61b9c31a8014807f006c0098a59003600247ed86df0d6a00140098d150256054c1ed89a8803700143ce84270b12167c00e81730b421d9a002c043084e003c10c80610086003c2138219000a009c4d54005808613ac213800f003a00fc6a080d7003601ac002811922dd00fe02184eb084e003c00e8585007e0ef200dc04309d6109c007801d045e161401f83a100de26e43ca854108ba15a46a086df01ae01fc08c801a808701bc213805b00da010a030c01301c9010e009805b00aa01bc03080430dc2009c4d481b90eca1d9c4e480718a8201c2021c0550dbe1ad4004877d0a16010a036c4a30499010e1178027008501a601389c880c31e743c1405b804e016a009c0270276015436f86b5002604b40958697084d016e07084268027109c0138417002603f40a14013802600bc037401389ba004a02cc38d0175))) (q (q (ReplayFast.packedGroup 6 0x272c49389bd135a057410c8764801f000c1d5909d0d5619747aa8997132a08bc0324009800a009c4f7802700120eac4ef4009800604c400380270e02267c00c89de8007037c015807101e2149c10280bb000e000c1e8824300060f4400d83cd01be000c108800f00e20022007c00f00060f4400d831f05b1003e06f8013001e0172009c0df0006084400d80130136025400a861b005a03aa00ac01b01be004c00182d9022601d2009c0030422008c06f805307a2006c177861b1dd239140168da3009e002413583131d9e016400b803f002500260048014805b037c029802b04f209b48ac80f0802b023c77540038006069c00a802f01aa00ac00d807101e2056429280591e5a002413680af0045005600181a701aa0e7400a4023804a0602001c003004600bc052402381be014c00ac02b00ce015c1854003806a084403880df00a600ac00d82ef01e21494188830b00b2008c004826d005a3bac70b8da51c8e005402780fb0d1e004c7ce8002807f037c00d803f04be0f34043403f81be014c01580f10a4a0c2c12a8009007d00d601a8043026500fe01f8eda808708440218061001209ac06a801b02b23b6c02c803e80c303540158c6d00af149403880f08087035401580be806b010c099807101aa00340b2803504f9010e099802f80560e74814402b800e01fc02b8025005e01f4021801b004e018407380e9050a00bc015821101da186a030c595001e018203fc025005e009c2ca80e72056056c186405780fa009401780430036001c04a805701d2039c1e6825504da002410a80af00fe080c0c0407f810e3bb472381f71dd501f6073802f0b2a0c4c012802702b501e608983ed181101ce38089e3068a0b5c456913d07520edc04f406f896612ec0138731029e1d9a036c34f0ebd019e0128043804600d48b58122806b008c029830d0a4a01c409b40238036003412980350606008c136804300ba019c0a9812080cf006c033405d80a60182000c06f000101668d8800080af03bc000405582d2000201ac0cd000100be06b800080470004066802300e2045c01a4023800200bc0a6801b00aa05440388001019a010c7cd800d0a0e2e3401a8baf0a4e038c7a0802280ab00040178ddf029a006c7cd80cd001a01c408c8507171a00d407180e500aa0b44091885b09b605aa02ac001019a00bc01a80e30a4e2e340a6801b02420004066811b0002003408c84d31f3604b42588205030a052c0114035826e0482006c0730002003406c802702564344124400d8002034c07080f101ce0032015c0e70ebd009606980008043039c2ca80f5023d001e05a80018056030400081050042001c0a2807303320084071800103c2078c6ba8092800f00040808001020a00840a18595004a03cc00340258042048c0fd8142800f00840718161004e22b4003802508ae048c01a80711c7900d60138830804b009c454400780aa00d40138007115a008404680250002037c01385951829001e0038057004e01b402c809d022601743b2406d804e1daa032c2bf1ec5001e05e8055006a023402c8007001202aa02cc6ed00a9015e02a8057004e277202bc02713ce009c3808113012203e401a8001067e009c4f184bb0d4e1bb42698e3f024633240934055804e277c02b80010042038c0b08055004e332426c89fd004e1d7c4fc84bb03aa38fa02bc02700ae002c1d889ee80af01c4010805500ae3abc07181611d9210bc26c8eca80af0004013802104c6097412b80251d72030c75585930b2a0a5414f89c280ab009c4fb4021800204040008105012a00040828163013a009c060875f00aa0084034807880430304013806d0ebe008402a805900ae009c2cf89a1132e0194045406d82c2149c02c80550182009c3af89971332044c63b82070402264a02cc0df000101560608001004e058c038810501be04743af870113ce269c4ec801907520eac09388b0805701c408e40218042009c02c816300e6047402a89a7010a0024705402180b200ac00080df02c60084036805700f3044c0138001067e15341058c71135a228481580a680db01a43b983b101c201cc06e85950b26000419f82d700f10166013800100930414380402b80e604740008027018201240108163020a037c01580c3024209dc07080dd013a07ec147402b80560afc40982bf137a272403489948057022c3804021818204ca00cc2d71f82448a003c10d09762daa000c00700323b0c0388ec5005605040608163027a057c09d84d9012e051c7638e07000210c407c807d010a01fa00cc0c102c604ec1e64007827603040b183cd027a058c129813b02c603040a0807101fa165406d85250056009c0af813d024a008402c809705de001c00c405985de01dc1a789dc803301647048eaf0636031c00c405980da0162015c14102c604248c8402180e20bf403880db0a4a03f42ca81410182058c00380c3021204ec013802113960c2c00483cd013209b471e8ec91a6a41540fb402180e203040b180070212049409e815f0276009c010802b0106045404083cd1d91020604089d50d9a2742041c3d5076238f45878081962e115c098402180e2036c29280fd0b2a05040608163000e030c09d830b079a095404c80090041015601389e680730ea41db805501ce0fda003c163004e03043af813b02be050403882bd0072) (ReplayFast.packedGroup 5 0x22640718136801f1bd4073800f0023001c44c400f8cfe0444025400b800600042138007004e003c3b28013025e00540059117002226944cb899922523192008c003002604bc01380070002109c0078765002a002c88b801113aa272c63286f70c9633e485089aa8023004c0978027000e0004213800f0eca0054005911700220d140428cf70cfa3c4c32486890b4a073c09a84b302724172008c013025e009c0038001084e003c3b280150016445c07389e318ca1bd437c85d9135a22842c4801102ae26f44ef804708ae0112005ca07134e279c001808513b20b5c1a2854f01ce33dc45889b90d0619f434380ad007618ac32486890c2e12b44e48cf9039e04d419080b10166002c0d882b901fe013c083867b032e12e424740158eca006400a89a713ce0d1416b808505f21a1c10d9092802b039c0768011002e12dc00c80ed040e082c00a8999008215bc44c83a900b601aa00bc20b00bd004e0008027000e005c009401b800e005a00cc0030196276200bc207040603b200ad1691391004e013809b21a2000c04d8001000e003c26b8121004e1d7c03d889f069e044c6f08de31bca040404584e109be01e2007c427094600041264009800e247a002c04d018a0552000c0030002004c074810b02320cfc0028007004e160c3af8009134a26644cb811319ee19fc35481e5123e003c4ca4009804e00143af80010026002408c80e902160cfc00a8027000a1d7c074810b02320cfc2c18113002e006433f86a903ca249c4de8029006600f444d40198006009c074810b0b06001408c833f002e272c17f8229003e21844ef822f137a02a44d6401780061d7c08980850162184c30b867f0d6233dc05c8925113e00cc4dd40158006275463d89e28003002401380630002033c4564001800600540098005004e1d7c0318009000e046408280e90216025c19f8583019e048c44f80c91142044c00c8df511360ea40948207110a005c0148001113a34bc15f81e500f21aac32581d30426073a00bc003113e00f441a889d114e07947b09124802b009c0318009000e033c44c4013804e012408c4009804e0464082870100120464074810b067e001401385830ebe044c00980a3003e00cc4504013800e009c2c180e9123e003e01988988013046408280e902160cfc0138009103e0014013875f004e044c00780a313c5003e003805e80130014013875f0012046408280e902160cfc01387010006001c0138113001e427435486ab0cfe19747aa891f0466265a007c113004e000c4e589bd03ca249c35488610cfe43f2004c0030232041400380e902160cfc002802700121c043af8113001e)) (q (ReplayFast.packedGroup 4 0xc000801a80070004005809b000e00140068009001e04dc29280130022000c2698721027e1cc2001c015014204dc29385210136072c04b8003068a0bd44508045038a249c0ab89de8007000c00689d300de404470c4015800627641a289e68023000400381cb042a0042009c003140e01cc4ea40118006003c09b852102060f4404d8005000e072c00480970016018c00081f11dd6384c02a80851d32279c4f1804509ca115c01889271a2e277a007c09b02420012004c0050016018c010810a800b000c0058063001204bc085800500da45bc44f40058012042c097875f000e002c031800122de22c4089854d000a31c2004c00700160004004875f0022003c458806911410046001806d00ee272a007c0630226003c4f3854d01a231c2007c11301460142004c0070396000409581030012000c04d88b1113e03240f688a100720d147b840098016018c5d9400780160004004800700061d7c03189a71132265c089834f18ee247c4cc800f18e20f740f3850d0d52268433f800d0c3e0bdc07b80b7133d003e3af800587520eb40024009801204bc008800f000e2662008c001000e269a007c003001e001c4cb400f801e1d9409f8010801f152c0078c65000e2692007c3450dea19fc0078013000e26944ca856f210a00dc0ab899e8027) (ReplayFast.packedGroup 0 0x1d00e200940138701004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26234 : (runProg 6 (evenMask 217) (s26234,get4 s26234 0) p26234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h64 h69 h84 h96 h100
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s26234 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4770 u22 22) u29 29),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5410 u26 26),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u57 Z2509 57),(R Z6212 u101 101),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3390,Z7243,Z3390,Z3390⟩⟩,⟨⟨Z499,Z4901,Z499,Z499⟩,⟨(R u100 Z1867 100),(R Z5562 u29 29),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u100 Z2709 100),(R Z6468 u85 85),(R u100 Z2709 100),(R u100 Z2709 100)⟩,⟨Z3710,(R Z7621 u101 101),Z3710,Z3710⟩⟩,⟨⟨(R u7 Z716 7),(R Z5035 u14 14),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2166,Z5774,Z2166,Z2166⟩,⟨Z2926,Z6674,Z2926,Z2926⟩,⟨(R u69 (R Z3988 u26 26) 69),(R Z7841 u101 101),(R u69 (R Z3988 u26 26) 69),(R u69 (R Z3988 u26 26) 69)⟩⟩,⟨⟨(R (R (R Z1047 u5 5) u22 22) u29 29),(R Z5296 u22 22),(R (R (R Z1047 u5 5) u22 22) u29 29),(R (R (R Z1047 u5 5) u22 22) u29 29)⟩,⟨Z2291,Z5869,Z2291,Z2291⟩,⟨Z3123,(R Z6820 u85 85),Z3123,Z3123⟩,(R u69 (R Z4380 u29 29) 69)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4799 u29 29),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z5459,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6280 u77 77),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3449,Z7277,Z3449,Z3449⟩⟩,⟨⟨Z550,(R (R Z4943 u14 14) u26 26),Z550,Z550⟩,⟨(R (R Z1972 u70 70) u101 101),(R Z5582 u29 29),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R u126 Z2806 126),Z6524,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3753,(R Z7737 u28 28),Z3753,Z3753⟩⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z5194 u22 22) u26 26) u29 29),(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,⟨Z2212,Z5796,Z2212,Z2212⟩,⟨(R u121 Z2954 121),(R (R Z6725 u70 70) u101 101),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R u69 (R (R Z4060 u14 14) u26 26) 69)⟩,⟨⟨(R u7 Z1149 7),(R Z5322 u26 26),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2390 126),(R Z5990 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3231,Z6852,Z3231,Z3231⟩,(R u69 Z4532 69)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4855,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5487,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2649,Z6338,Z2649,Z2649⟩,⟨Z3545,Z7456,Z3545,Z3545⟩⟩,⟨⟨Z577,(R Z4962 u14 14),Z577,Z577⟩,⟨Z2050,Z5722,Z2050,Z2050⟩,⟨Z2836,(R Z6562 u28 28),Z2836,Z2836⟩,⟨Z3803,(R Z7762 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5224 u22 22) u29 29),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2243,Z5814,Z2243,Z2243⟩,⟨(R u57 Z3019 57),Z6761,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R u69 (R Z4232 u22 22) 69)⟩,⟨⟨Z1328,(R Z5366 u26 26),Z1328,Z1328⟩,⟨Z2430,(R Z6044 u70 70),Z2430,Z2430⟩,⟨(R u126 Z3304 126),(R Z6912 u70 70),(R u126 Z3304 126),(R u126 Z3304 126)⟩,(R u69 Z4624 69)⟩⟩,⟨⟨⟨(R u1 Z402 1),Z4874,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u100 Z1851 100),(R Z5542 u29 29),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2693,Z6418,Z2693,Z2693⟩,⟨Z3644,(R Z7589 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z597,(R Z5009 u14 14),Z597,Z597⟩,⟨(R u57 Z2097 57),Z5750,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2885,Z6602,Z2885,Z2885⟩,⟨Z3860,(R Z7785 u101 101),Z3860,Z3860⟩⟩,⟨⟨(R u84 Z1009 84),(R Z5270 u22 22),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2272,Z5841,Z2272,Z2272⟩,⟨(R u121 Z3059 121),Z6791,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R u69 (R Z4292 u26 26) 69)⟩,⟨⟨Z1388,(R Z5385 u26 26),Z1388,Z1388⟩,⟨Z2485,(R Z6130 u28 28),Z2485,Z2485⟩,⟨Z3351,Z7078,Z3351,Z3351⟩,(R u69 Z4700 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4778 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u32 Z1558 32),(R Z5420 u29 29),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u57 Z2522 57),(R Z6236 u77 77),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3424,(R Z7254 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z514,(R (R (R Z4923 u14 14) u22 22) u29 29),Z514,Z514⟩,⟨Z1879,(R Z5570 u29 29),Z1879,Z1879⟩,⟨Z2719,(R Z6484 u85 85),Z2719,Z2719⟩,⟨Z3716,Z7630,Z3716,Z3716⟩⟩,⟨⟨(R u7 Z723 7),(R Z5039 u14 14),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2180,Z5779,Z2180,Z2180⟩,⟨Z2930,Z6688,Z2930,Z2930⟩,⟨(R u69 Z4008 69),Z7849,(R u69 Z4008 69),(R u69 Z4008 69)⟩⟩,⟨⟨(R (R (R Z1126 u70 70) u85 85) u94 94),(R Z5304 u22 22),(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R (R Z1126 u70 70) u85 85) u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5958,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6830,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R u69 (R Z4392 u29 29) 69)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4816 u29 29),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1712,Z5468,Z1712,Z1712⟩,⟨Z2611,(R Z6292 u77 77),Z2611,Z2611⟩,⟨Z3489,Z7288,Z3489,Z3489⟩⟩,⟨⟨Z557,(R (R Z4947 u14 14) u26 26),Z557,Z557⟩,⟨(R Z1976 u70 70),(R Z5586 u29 29),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R u126 Z2813 126),Z6532,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3759,(R Z7743 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5201 u22 22) u26 26),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2222,Z5800,Z2222,Z2222⟩,⟨(R u121 Z2958 121),Z6739,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4105 u14 14)⟩,⟨⟨(R (R Z1205 u20 20) u22 22),(R (R Z5329 u26 26) u29 29),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2401,Z6002,Z2401,Z2401⟩,⟨Z3245,Z6856,Z3245,Z3245⟩,(R u69 Z4548 69)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4862,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1788 u36 36),Z5499,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2660,Z6350,Z2660,Z2660⟩,⟨Z3572,Z7481,Z3572,Z3572⟩⟩,⟨⟨Z582,(R (R Z4970 u14 14) u29 29),Z582,Z582⟩,⟨(R Z2055 u36 36),Z5736,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2851,Z6572,Z2851,Z2851⟩,⟨Z3823,(R Z7766 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u84 Z997 84),(R (R Z5228 u22 22) u29 29),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2249,Z5819,Z2249,Z2249⟩,⟨(R u57 Z3029 57),(R Z6766 u77 77),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R u69 (R Z4248 u22 22) 69)⟩,⟨⟨(R Z1340 u94 94),(R Z5372 u26 26),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2450 u79 79),(R Z6058 u70 70),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3320,(R (R (R Z6995 u28 28) u70 70) u101 101),Z3320,Z3320⟩,(R u69 Z4640 69)⟩⟩,⟨⟨⟨(R (R Z465 u14 14) u26 26),Z4883,(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨(R u100 Z1855 100),(R Z5547 u29 29),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2697,Z6430,Z2697,Z2697⟩,⟨Z3651,(R Z7593 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z623 u5 5) u14 14) u29 29),(R Z5015 u14 14),(R (R (R Z623 u5 5) u14 14) u29 29),(R (R (R Z623 u5 5) u14 14) u29 29)⟩,⟨(R u121 Z2115 121),Z5755,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6632 u101 101),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨Z3864,Z7791,Z3864,Z3864⟩⟩,⟨⟨(R u84 Z1013 84),(R Z5274 u22 22),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u100 Z2276 100),Z5846,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6803,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R u69 (R Z4308 u26 26) 69)⟩,⟨⟨Z1392,(R Z5390 u26 26),Z1392,Z1392⟩,⟨Z2491,Z6154,Z2491,Z2491⟩,⟨Z3357,Z7141,Z3357,Z3357⟩,(R u69 Z4716 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4785 u26 26) u29 29),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5425 u29 29),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u121 Z2538 121),(R Z6252 u77 77),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3430,Z7260,Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),(R (R Z4931 u14 14) u22 22),(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,⟨(R Z1897 u5 5),(R Z5574 u29 29),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6500,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3727,(R Z7672 u85 85),Z3727,Z3727⟩⟩,⟨⟨(R u32 Z775 32),(R Z5046 u14 14),(R u32 Z775 32),(R u32 Z775 32)⟩,⟨Z2187,Z5783,Z2187,Z2187⟩,⟨(R u57 Z2945 57),Z6708,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R u69 Z4028 69)⟩,⟨⟨(R u7 Z1135 7),(R Z5312 u22 22),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2346 u77 77) u101 101),Z5970,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨(R u126 Z3200 126),(R Z6841 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4405 u29 29)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4822 u29 29),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1731,Z5472,Z1731,Z1731⟩,⟨Z2620,(R Z6304 u85 85),Z2620,Z2620⟩,⟨Z3501,(R Z7331 u77 77),Z3501,Z3501⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4951 u14 14) u26 26),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u7 Z1987 7),Z5712,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2821,(R Z6544 u28 28),Z2821,Z2821⟩,⟨Z3764,(R Z7752 u28 28),Z3764,Z3764⟩⟩,⟨⟨(R u84 Z903 84),(R (R Z5206 u22 22) u26 26),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2233,Z5804,Z2233,Z2233⟩,⟨(R u121 Z2962 121),Z6751,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R u69 (R (R Z4192 u22 22) u26 26) 69)⟩,⟨⟨(R u57 Z1250 57),(R (R Z5333 u26 26) u29 29),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2407,Z6010,Z2407,Z2407⟩,⟨Z3259,Z6866,Z3259,Z3259⟩,(R u69 Z4572 69)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4866,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u100 Z1799 100),(R Z5532 u29 29),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2664,Z6368,Z2664,Z2664⟩,⟨Z3618,(R Z7491 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z587,(R (R Z4974 u14 14) u29 29),Z587,Z587⟩,⟨(R u100 Z2073 100),Z5741,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2862,Z6584,Z2862,Z2862⟩,⟨Z3829,Z7774,Z3829,Z3829⟩⟩,⟨⟨(R u84 Z1001 84),(R (R Z5232 u22 22) u29 29),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2258,Z5829,Z2258,Z2258⟩,⟨(R u121 Z3045 121),(R Z6770 u77 77),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4269 u26 26)⟩,⟨⟨(R Z1363 u28 28),(R Z5376 u26 26),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2454,(R (R Z6080 u70 70) u101 101),Z2454,Z2454⟩,⟨Z3325,(R Z7005 u70 70),Z3325,Z3325⟩,(R u69 Z4656 69)⟩⟩,⟨⟨⟨Z485,Z4889,Z485,Z485⟩,⟨(R u100 Z1859 100),(R Z5552 u29 29),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u84 Z2701 84),Z6444,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3666,Z7598,Z3666,Z3666⟩⟩,⟨⟨(R (R Z701 u77 77) u94 94),(R Z5020 u14 14),(R (R Z701 u77 77) u94 94),(R (R Z701 u77 77) u94 94)⟩,⟨Z2138,Z5759,Z2138,Z2138⟩,⟨Z2911,Z6648,Z2911,Z2911⟩,⟨Z3880,Z7796,Z3880,Z3880⟩⟩,⟨⟨(R u84 Z1017 84),(R Z5279 u22 22),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2280,Z5854,Z2280,Z2280⟩,⟨Z3104,Z6809,Z3104,Z3104⟩,(R u69 Z4328 69)⟩,⟨⟨Z1424,(R Z5398 u26 26),Z1424,Z1424⟩,⟨Z2500,(R Z6172 u77 77),Z2500,Z2500⟩,⟨Z3375,Z7193,Z3375,Z3375⟩,(R (R Z4734 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4791 u26 26),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5429 u29 29),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2576,(R Z6264 u77 77),Z2576,Z2576⟩,⟨Z3441,Z7264,Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),(R (R Z4937 u14 14) u26 26),(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨Z1931,(R Z5578 u29 29),Z1931,Z1931⟩,⟨(R (R Z2770 u85 85) u101 101),(R Z6512 u101 101),(R (R Z2770 u85 85) u101 101),(R (R Z2770 u85 85) u101 101)⟩,⟨Z3735,Z7701,Z3735,Z3735⟩⟩,⟨⟨Z797,(R Z5051 u14 14),Z797,Z797⟩,⟨Z2196,Z5790,Z2196,Z2196⟩,⟨(R u121 Z2950 121),(R (R Z6715 u70 70) u77 77),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R u69 Z4044 69)⟩,⟨⟨(R u7 Z1143 7),(R Z5318 u26 26),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2382 126),Z5980,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 Z3205 126),(R Z6846 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R u69 (R Z4420 u29 29) 69)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4850,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u100 Z1749 100),Z5479,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2635,Z6324,Z2635,Z2635⟩,⟨Z3519,(R Z7448 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z573,(R Z4957 u14 14),Z573,Z573⟩,⟨(R u7 Z1995 7),Z5718,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2829,(R Z6552 u28 28),Z2829,Z2829⟩,⟨Z3780,(R (R Z7756 u28 28) u101 101),Z3780,Z3780⟩⟩,⟨⟨Z917,(R Z5212 u22 22),Z917,Z917⟩,⟨Z2239,Z5809,Z2239,Z2239⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6756,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R u69 (R Z4212 u22 22) 69)⟩,⟨⟨(R u121 Z1274 121),(R (R Z5339 u26 26) u29 29),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2415,Z6020,Z2415,Z2415⟩,⟨(R u126 Z3292 126),Z6879,(R u126 Z3292 126),(R u126 Z3292 126)⟩,(R u69 Z4600 69)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4870,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u100 Z1847 100),(R Z5538 u29 29),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2668,Z6408,Z2668,Z2668⟩,⟨Z3633,(R Z7571 u85 85),Z3633,Z3633⟩⟩,⟨⟨Z591,(R Z5003 u14 14),Z591,Z591⟩,⟨(R u57 Z2089 57),Z5745,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2876 u87 87) u103 103),Z6592,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,⟨Z3840,Z7779,Z3840,Z3840⟩⟩,⟨⟨(R u84 Z1005 84),(R Z5260 u22 22),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z2266 u36 36),Z5836,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u121 Z3055 121),(R Z6776 u77 77),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4277 u26 26)⟩,⟨⟨Z1370,(R Z5381 u26 26),Z1370,Z1370⟩,⟨Z2472,(R Z6100 u70 70),Z2472,Z2472⟩,⟨Z3335,(R Z7032 u70 70),Z3335,Z3335⟩,(R u69 Z4680 69)⟩⟩,⟨⟨⟨(R (R Z491 u66 66) u73 73),Z4893,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R u100 Z1863 100),(R Z5557 u29 29),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u84 Z2705 84),(R (R Z6454 u28 28) u85 85),(R u84 Z2705 84),(R u84 Z2705 84)⟩,⟨Z3691,(R Z7612 u101 101),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z707 7),(R Z5025 u14 14),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5770,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2920,(R Z6660 u101 101),Z2920,Z2920⟩,⟨Z3884,Z7829,Z3884,Z3884⟩⟩,⟨⟨(R u84 Z1021 84),(R Z5289 u22 22),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u100 Z2285 100),Z5861,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3118,Z6814,Z3118,Z3118⟩,(R u69 Z4356 69)⟩,⟨⟨(R u84 Z1435 84),(R Z5405 u26 26),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2504,(R Z6196 u28 28),Z2504,Z2504⟩,⟨Z3384,Z7213,Z3384,Z3384⟩,(R Z4745 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4774 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1497 u77 77) u85 85) u94 94),(R Z5411 u26 26),(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R (R Z1497 u77 77) u85 85) u94 94)⟩,⟨(R u57 Z2512 57),Z6216,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3415,(R Z7248 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z500,Z4903,Z500,Z500⟩,⟨(R u100 Z1868 100),(R Z5566 u29 29),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u84 Z2710 84),(R (R Z6472 u85 85) u101 101),(R u84 Z2710 84),(R u84 Z2710 84)⟩,⟨Z3712,(R Z7622 u101 101),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z719 7),(R Z5036 u14 14),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z2171,Z5775,Z2171,Z2171⟩,⟨Z2927,Z6678,Z2927,Z2927⟩,⟨(R u69 Z3992 69),(R Z7842 u101 101),(R u69 Z3992 69),(R u69 Z3992 69)⟩⟩,⟨⟨(R (R Z1049 u5 5) u29 29),(R Z5298 u22 22),(R (R Z1049 u5 5) u29 29),(R (R Z1049 u5 5) u29 29)⟩,⟨Z2295,Z5871,Z2295,Z2295⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6822 u85 85),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R u69 (R Z4384 u29 29) 69)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4803,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z1663 1),Z5460,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,(R Z6284 u77 77),Z2607,Z2607⟩,⟨Z3469,(R Z7278 u101 101),Z3469,Z3469⟩⟩,⟨⟨Z551,(R (R Z4944 u14 14) u26 26),Z551,Z551⟩,⟨(R (R Z1973 u70 70) u101 101),(R Z5583 u29 29),(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨(R u126 Z2807 126),Z6526,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3756,(R Z7739 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R (R Z5197 u22 22) u26 26),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2213,Z5797,Z2213,Z2213⟩,⟨(R u121 Z2955 121),(R Z6728 u70 70),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R u69 (R (R Z4068 u14 14) u29 29) 69)⟩,⟨⟨Z1182,(R Z5323 u26 26),Z1182,Z1182⟩,⟨(R u126 Z2391 126),(R Z5992 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6853,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R u69 Z4536 69)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4857,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1765,Z5488,Z1765,Z1765⟩,⟨Z2651,Z6340,Z2651,Z2651⟩,⟨Z3546,Z7457,Z3546,Z3546⟩⟩,⟨⟨Z578,(R Z4963 u14 14),Z578,Z578⟩,⟨(R Z2052 u36 36),Z5723,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2837,(R Z6566 u28 28),Z2837,Z2837⟩,⟨Z3805,(R Z7763 u28 28),Z3805,Z3805⟩⟩,⟨⟨Z943,(R (R Z5225 u22 22) u29 29),Z943,Z943⟩,⟨Z2245,Z5815,Z2245,Z2245⟩,⟨(R u57 Z3020 57),Z6762,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R u69 (R Z4236 u22 22) 69)⟩,⟨⟨(R Z1336 u94 94),(R Z5367 u26 26),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2433,(R Z6046 u70 70),Z2433,Z2433⟩,⟨Z3317,(R (R Z6961 u28 28) u70 70),Z3317,Z3317⟩,(R u69 Z4628 69)⟩⟩,⟨⟨⟨Z440,Z4875,Z440,Z440⟩,⟨(R u100 Z1852 100),(R Z5544 u29 29),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2694,Z6422,Z2694,Z2694⟩,⟨Z3645,(R Z7590 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z598,(R Z5011 u14 14),Z598,Z598⟩,⟨(R u57 Z2099 57),Z5751,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2888,(R Z6608 u101 101),Z2888,Z2888⟩,⟨Z3861,Z7787,Z3861,Z3861⟩⟩,⟨⟨(R u84 Z1010 84),(R Z5271 u22 22),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u100 Z2273 100),Z5842,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u121 Z3060 121),Z6797,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R u69 (R Z4296 u26 26) 69)⟩,⟨⟨Z1389,(R Z5387 u26 26),Z1389,Z1389⟩,⟨Z2487,Z6138,Z2487,Z2487⟩,⟨Z3352,Z7080,Z3352,Z3352⟩,(R u69 Z4704 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4782 u22 22),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u32 Z1560 32),(R Z5421 u29 29),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 Z2524 57),(R Z6240 u77 77),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3425,(R Z7255 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z515,(R (R Z4927 u14 14) u22 22),Z515,Z515⟩,⟨Z1885,(R Z5571 u29 29),Z1885,Z1885⟩,⟨Z2735,(R Z6486 u85 85),Z2735,Z2735⟩,⟨Z3719,Z7631,Z3719,Z3719⟩⟩,⟨⟨(R u7 Z725 7),(R Z5042 u14 14),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2183,Z5780,Z2183,Z2183⟩,⟨(R u57 Z2939 57),Z6690,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R u69 Z4012 69),Z7852,(R u69 Z4012 69),(R u69 Z4012 69)⟩⟩,⟨⟨(R (R (R Z1127 u70 70) u85 85) u94 94),(R Z5305 u22 22),(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R (R Z1127 u70 70) u85 85) u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5962,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u126 Z3195 126),(R Z6833 u101 101),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R u69 (R Z4396 u29 29) 69)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4817 u29 29),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1718,Z5469,Z1718,Z1718⟩,⟨Z2612,Z6294,Z2612,Z2612⟩,⟨Z3495,Z7289,Z3495,Z3495⟩⟩,⟨⟨Z559,(R (R Z4948 u14 14) u26 26),Z559,Z559⟩,⟨(R u7 Z1981 7),Z5708,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2815 126),(R Z6536 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3760,(R Z7745 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z864,(R (R Z5202 u22 22) u26 26),Z864,Z864⟩,⟨Z2223,Z5801,Z2223,Z2223⟩,⟨(R u121 Z2959 121),Z6741,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4109 u14 14)⟩,⟨⟨(R u84 Z1221 84),(R (R Z5330 u26 26) u29 29),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2402,Z6004,Z2402,Z2402⟩,⟨Z3246,(R Z6857 u101 101),Z3246,Z3246⟩,(R u69 Z4556 69)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4863,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1789 u36 36),Z5502,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2661,(R Z6356 u85 85),Z2661,Z2661⟩,⟨Z3575,Z7483,Z3575,Z3575⟩⟩,⟨⟨Z583,(R (R Z4971 u14 14) u29 29),Z583,Z583⟩,⟨(R u100 Z2067 100),Z5738,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2852,Z6574,Z2852,Z2852⟩,⟨Z3824,(R Z7767 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R u84 Z998 84),(R (R Z5229 u22 22) u29 29),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2252,Z5820,Z2252,Z2252⟩,⟨(R u57 Z3030 57),(R (R Z6767 u77 77) u85 85),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R u69 (R Z4252 u22 22) 69)⟩,⟨⟨Z1341,(R Z5373 u26 26),Z1341,Z1341⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z6060 u70 70),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3321,(R (R Z6996 u28 28) u70 70),Z3321,Z3321⟩,(R u69 Z4644 69)⟩⟩,⟨⟨⟨Z478,Z4884,Z478,Z478⟩,⟨(R u100 Z1856 100),(R Z5548 u29 29),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u100 Z2698 100),Z6432,(R u100 Z2698 100),(R u100 Z2698 100)⟩,⟨Z3661,(R Z7594 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R (R Z625 u5 5) u29 29),(R Z5016 u14 14),(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,⟨(R u121 Z2121 121),Z5756,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6636,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z3866,Z7792,Z3866,Z3866⟩⟩,⟨⟨(R u84 Z1014 84),(R Z5275 u22 22),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u100 Z2277 100),Z5847,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6806 u85 85),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R u69 (R Z4312 u26 26) 69)⟩,⟨⟨Z1393,(R Z5391 u26 26),Z1393,Z1393⟩,⟨Z2495,Z6162,Z2495,Z2495⟩,⟨Z3359,(R Z7179 u77 77),Z3359,Z3359⟩,(R u69 Z4724 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4788 u26 26),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z5426 u29 29),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R u121 Z2544 121),(R (R Z6254 u28 28) u77 77),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3433,Z7261,Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),(R (R Z4932 u14 14) u22 22),(R (R (R Z541 u67 67) u73 73) u79 79),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,⟨Z1924,(R Z5575 u29 29),Z1924,Z1924⟩,⟨Z2746,Z6502,Z2746,Z2746⟩,⟨Z3729,(R Z7683 u85 85),Z3729,Z3729⟩⟩,⟨⟨(R u32 Z777 32),(R Z5047 u14 14),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z2188,Z5785,Z2188,Z2188⟩,⟨(R u57 Z2947 57),Z6710,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R u69 Z4032 69)⟩,⟨⟨(R u7 Z1137 7),(R (R Z5313 u26 26) u29 29),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2347 u77 77) u101 101),Z5972,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨(R u126 Z3201 126),(R (R Z6842 u28 28) u101 101),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R u69 (R Z4408 u29 29) 69)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4824 u29 29),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1732,Z5474,Z1732,Z1732⟩,⟨Z2623,Z6308,Z2623,Z2623⟩,⟨Z3503,(R (R Z7360 u28 28) u77 77),Z3503,Z3503⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4952 u14 14) u29 29),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u7 Z1990 7),Z5713,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,(R (R Z6546 u28 28) u101 101),Z2825,Z2825⟩,⟨Z3775,(R Z7753 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u84 Z905 84),(R (R Z5207 u22 22) u26 26),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2236,Z5805,Z2236,Z2236⟩,⟨(R u121 Z2963 121),(R Z6752 u85 85),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R u69 (R Z4196 u22 22) 69)⟩,⟨⟨(R u57 Z1251 57),(R (R Z5334 u26 26) u29 29),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2408,Z6012,Z2408,Z2408⟩,⟨Z3260,Z6868,Z3260,Z3260⟩,(R u69 Z4576 69)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4867,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z5533 u29 29),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨Z2665,Z6382,Z2665,Z2665⟩,⟨Z3619,(R Z7527 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z588,(R (R Z4975 u14 14) u29 29),Z588,Z588⟩,⟨(R (R Z2080 u72 72) u103 103),Z5742,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2872 u103 103),Z6586,(R Z2872 u103 103),(R Z2872 u103 103)⟩,⟨Z3830,Z7775,Z3830,Z3830⟩⟩,⟨⟨(R u84 Z1002 84),(R (R Z5233 u22 22) u29 29),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2261,Z5831,Z2261,Z2261⟩,⟨(R u121 Z3046 121),(R Z6772 u77 77),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R u69 (R Z4272 u26 26) 69)⟩,⟨⟨(R Z1364 u28 28),(R Z5377 u26 26),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2459,(R Z6084 u70 70),Z2459,Z2459⟩,⟨Z3326,(R Z7006 u70 70),Z3326,Z3326⟩,(R u69 Z4664 69)⟩⟩,⟨⟨⟨(R (R Z487 u66 66) u73 73),Z4890,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨(R u100 Z1860 100),(R Z5553 u29 29),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6446,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,⟨Z3670,Z7600,Z3670,Z3670⟩⟩,⟨⟨(R (R (R Z702 u70 70) u77 77) u94 94),(R Z5022 u14 14),(R (R (R Z702 u70 70) u77 77) u94 94),(R (R (R Z702 u70 70) u77 77) u94 94)⟩,⟨Z2145,Z5760,Z2145,Z2145⟩,⟨Z2912,Z6650,Z2912,Z2912⟩,⟨Z3881,(R Z7821 u101 101),Z3881,Z3881⟩⟩,⟨⟨(R u84 Z1018 84),(R Z5283 u22 22),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2281,Z5856,Z2281,Z2281⟩,⟨Z3107,Z6811,Z3107,Z3107⟩,(R u69 Z4332 69)⟩,⟨⟨(R u84 Z1428 84),(R Z5401 u26 26),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2501,Z6176,Z2501,Z2501⟩,⟨Z3376,Z7198,Z3376,Z3376⟩,(R (R Z4735 u14 14) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4792 u26 26),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5430 u29 29),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6268 u77 77),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3443,(R Z7266 u101 101),Z3443,Z3443⟩⟩,⟨⟨Z546,(R (R (R Z4938 u14 14) u26 26) u29 29),Z546,Z546⟩,⟨Z1937,(R Z5579 u29 29),Z1937,Z1937⟩,⟨(R (R Z2771 u85 85) u101 101),Z6514,(R (R Z2771 u85 85) u101 101),(R (R Z2771 u85 85) u101 101)⟩,⟨Z3737,Z7704,Z3737,Z3737⟩⟩,⟨⟨(R (R (R Z805 u72 72) u79 79) u96 96),(R Z5053 u14 14),(R (R (R Z805 u72 72) u79 79) u96 96),(R (R (R Z805 u72 72) u79 79) u96 96)⟩,⟨Z2198,Z5791,Z2198,Z2198⟩,⟨(R u121 Z2951 121),(R Z6718 u70 70),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R u69 Z4048 69)⟩,⟨⟨(R u7 Z1145 7),(R Z5319 u26 26),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2384 126),(R Z5984 u85 85),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3207 126),(R Z6847 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R u69 Z4520 69)⟩⟩,⟨⟨⟨(R (R (R Z268 u5 5) u14 14) u22 22),Z4852,(R (R (R Z268 u5 5) u14 14) u22 22),(R (R (R Z268 u5 5) u14 14) u22 22)⟩,⟨(R u100 Z1750 100),Z5480,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2637,(R Z6328 u101 101),Z2637,Z2637⟩,⟨Z3521,(R Z7449 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z574,(R Z4959 u14 14),Z574,Z574⟩,⟨(R u7 Z1996 7),Z5719,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2830,(R Z6554 u28 28),Z2830,Z2830⟩,⟨Z3782,(R (R Z7757 u28 28) u101 101),Z3782,Z3782⟩⟩,⟨⟨Z932,(R Z5217 u22 22),Z932,Z932⟩,⟨Z2240,Z5810,Z2240,Z2240⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6757,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R u69 (R Z4220 u22 22) 69)⟩,⟨⟨(R (R Z1282 u73 73) u81 81),(R Z5363 u26 26),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z2423,Z6022,Z2423,Z2423⟩,⟨(R u126 Z3293 126),Z6882,(R u126 Z3293 126),(R u126 Z3293 126)⟩,(R u69 Z4604 69)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4871,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u100 Z1848 100),(R Z5539 u29 29),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2671,(R Z6410 u28 28),Z2671,Z2671⟩,⟨Z3635,(R Z7577 u85 85),Z3635,Z3635⟩⟩,⟨⟨Z592,(R Z5006 u14 14),Z592,Z592⟩,⟨(R u57 Z2091 57),Z5746,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z2877 u87 87) u103 103),Z6594,(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,⟨Z3854,Z7780,Z3854,Z3854⟩⟩,⟨⟨(R u84 Z1006 84),(R Z5261 u22 22),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2269,Z5837,Z2269,Z2269⟩,⟨(R u121 Z3056 121),(R Z6783 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R u69 (R Z4280 u26 26) 69)⟩,⟨⟨Z1372,(R Z5382 u26 26),Z1372,Z1372⟩,⟨(R (R Z2475 u46 46) u64 64),Z6114,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3337,(R Z7043 u28 28),Z3337,Z3337⟩,(R u69 Z4688 69)⟩⟩,⟨⟨⟨(R Z492 u66 66),Z4895,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u100 Z1864 100),(R Z5558 u29 29),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u100 Z2706 100),(R (R Z6456 u28 28) u85 85),(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3696,Z7614,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z710 7),(R Z5026 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z2160 u58 58),Z5771,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2921,(R Z6664 u101 101),Z2921,Z2921⟩,⟨Z3885,Z7830,Z3885,Z3885⟩⟩,⟨⟨(R u84 Z1022 84),(R Z5290 u22 22),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u100 Z2286 100),Z5864,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3119,Z6815,Z3119,Z3119⟩,(R u69 Z4360 69)⟩,⟨⟨Z1436,(R Z5406 u26 26),Z1436,Z1436⟩,⟨Z2505,Z6198,Z2505,Z2505⟩,⟨Z3385,(R Z7217 u28 28),Z3385,Z3385⟩,(R Z4746 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4775 u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),(R Z5413 u26 26),(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨(R u57 Z2518 57),Z6224,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3417,(R (R Z7251 u28 28) u101 101),Z3417,Z3417⟩⟩,⟨⟨Z503,(R (R (R Z4921 u14 14) u22 22) u26 26),Z503,Z503⟩,⟨(R u100 Z1869 100),(R Z5567 u29 29),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u100 (R u84 Z2711 84) 100),(R Z6476 u85 85),(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩,⟨Z3713,Z7628,Z3713,Z3713⟩⟩,⟨⟨(R u7 Z720 7),(R Z5037 u14 14),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2175,Z5776,Z2175,Z2175⟩,⟨Z2928,Z6680,Z2928,Z2928⟩,⟨(R u69 (R Z3996 u29 29) 69),Z7844,(R u69 (R Z3996 u29 29) 69),(R u69 (R Z3996 u29 29) 69)⟩⟩,⟨⟨(R (R (R Z1123 u70 70) u85 85) u94 94),(R Z5300 u22 22),(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z1123 u70 70) u85 85) u94 94)⟩,⟨Z2310,Z5872,Z2310,Z2310⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6823 u85 85) u101 101),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R u69 (R Z4388 u29 29) 69)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4804,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z1666 1),Z5464,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2608,(R Z6286 u77 77),Z2608,Z2608⟩,⟨Z3471,Z7285,Z3471,Z3471⟩⟩,⟨⟨Z553,(R (R Z4945 u14 14) u26 26),Z553,Z553⟩,⟨(R (R Z1974 u70 70) u101 101),(R Z5584 u29 29),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨(R u126 Z2809 126),Z6528,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3757,(R Z7740 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5198 u22 22) u26 26),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2217,Z5798,Z2217,Z2217⟩,⟨(R u121 Z2956 121),Z6735,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R u69 (R Z4096 u14 14) 69)⟩,⟨⟨(R u32 Z1191 32),(R Z5324 u26 26),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u126 Z2393 126),Z5996,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6854,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4537⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4859,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1782,Z5489,Z1782,Z1782⟩,⟨Z2656,Z6342,Z2656,Z2656⟩,⟨Z3547,Z7458,Z3547,Z3547⟩⟩,⟨⟨Z579,(R (R Z4968 u14 14) u29 29),Z579,Z579⟩,⟨(R Z2053 u36 36),Z5727,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2838,(R Z6568 u28 28),Z2838,Z2838⟩,⟨Z3806,(R Z7764 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z5226 u22 22) u29 29),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2246,Z5817,Z2246,Z2246⟩,⟨(R u57 Z3021 57),Z6763,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R u69 (R Z4240 u22 22) 69)⟩,⟨⟨(R Z1337 u94 94),(R Z5368 u26 26),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2439,(R Z6050 u70 70),Z2439,Z2439⟩,⟨Z3318,(R Z6970 u70 70),Z3318,Z3318⟩,(R u69 Z4632 69)⟩⟩,⟨⟨⟨(R (R Z461 u14 14) u26 26),Z4876,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R u100 Z1853 100),(R Z5545 u29 29),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u100 Z2695 100),Z6424,(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3647,(R (R Z7591 u28 28) u101 101),Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z620 u5 5) u14 14) u29 29),(R Z5012 u14 14),(R (R (R Z620 u5 5) u14 14) u29 29),(R (R (R Z620 u5 5) u14 14) u29 29)⟩,⟨(R u57 Z2102 57),Z5752,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2897,Z6614,Z2897,Z2897⟩,⟨Z3862,Z7788,Z3862,Z3862⟩⟩,⟨⟨(R u84 Z1011 84),(R Z5272 u22 22),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2274,Z5843,Z2274,Z2274⟩,⟨Z3071,Z6799,Z3071,Z3071⟩,(R u69 (R Z4300 u26 26) 69)⟩,⟨⟨Z1390,(R Z5388 u26 26),Z1390,Z1390⟩,⟨Z2489,Z6142,Z2489,Z2489⟩,⟨Z3353,Z7081,Z3353,Z3353⟩,(R u69 Z4708 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4783 u22 22),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1592,(R Z5422 u29 29),Z1592,Z1592⟩,⟨(R u57 Z2525 57),(R Z6244 u77 77),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3427,(R Z7256 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z519,(R (R Z4928 u14 14) u22 22),Z519,Z519⟩,⟨Z1888,(R Z5572 u29 29),Z1888,Z1888⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6492 u85 85),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3722,(R (R Z7650 u28 28) u85 85),Z3722,Z3722⟩⟩,⟨⟨Z758,(R Z5043 u14 14),Z758,Z758⟩,⟨Z2185,Z5781,Z2185,Z2185⟩,⟨(R u57 Z2940 57),Z6694,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R u69 Z4020 69)⟩,⟨⟨(R (R Z1128 u70 70) u94 94),(R Z5306 u22 22),(R (R Z1128 u70 70) u94 94),(R (R Z1128 u70 70) u94 94)⟩,⟨(R Z2342 u101 101),Z5964,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R u126 Z3197 126),Z6836,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R u69 (R Z4400 u29 29) 69)⟩⟩,⟨⟨⟨Z141,(R Z4820 u29 29),Z141,Z141⟩,⟨Z1720,Z5470,Z1720,Z1720⟩,⟨Z2613,Z6298,Z2613,Z2613⟩,⟨Z3498,(R (R Z7322 u28 28) u77 77),Z3498,Z3498⟩⟩,⟨⟨Z561,(R (R Z4949 u14 14) u26 26),Z561,Z561⟩,⟨(R u7 Z1984 7),Z5709,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2816 126),(R Z6538 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3762,(R Z7750 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z5203 u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2224,Z5802,Z2224,Z2224⟩,⟨(R u121 Z2960 121),(R Z6748 u77 77),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R u69 (R Z4116 u14 14) 69)⟩,⟨⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R Z5331 u26 26) u29 29),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2404,(R Z6006 u101 101),Z2404,Z2404⟩,⟨Z3257,(R Z6863 u101 101),Z3257,Z3257⟩,(R u69 Z4564 69)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4864,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1790 u36 36),Z5503,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2662,Z6360,Z2662,Z2662⟩,⟨Z3579,Z7484,Z3579,Z3579⟩⟩,⟨⟨Z584,(R (R Z4972 u14 14) u29 29),Z584,Z584⟩,⟨(R u100 Z2068 100),Z5739,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2853,Z6576,Z2853,Z2853⟩,⟨Z3826,(R Z7768 u28 28),Z3826,Z3826⟩⟩,⟨⟨(R u84 Z999 84),(R (R Z5230 u22 22) u29 29),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2254,Z5823,Z2254,Z2254⟩,⟨(R u57 Z3031 57),(R Z6768 u77 77),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R u69 (R Z4256 u26 26) 69)⟩,⟨⟨Z1358,(R Z5374 u26 26),Z1358,Z1358⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z6062 u28 28) u70 70),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3322,(R (R Z6997 u28 28) u70 70),Z3322,Z3322⟩,(R u69 Z4648 69)⟩⟩,⟨⟨⟨Z479,Z4887,Z479,Z479⟩,⟨(R u100 Z1857 100),(R Z5549 u29 29),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u84 Z2699 84),Z6440,(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3663,(R Z7595 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z691,(R Z5017 u14 14),Z691,Z691⟩,⟨(R (R Z2131 u73 73) u97 97),Z5757,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6644,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨Z3868,Z7794,Z3868,Z3868⟩⟩,⟨⟨(R u84 Z1015 84),(R Z5276 u22 22),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2278,Z5851,Z2278,Z2278⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6807,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R u69 (R Z4316 u29 29) 69)⟩,⟨⟨(R u84 Z1422 84),(R Z5396 u26 26),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2497,Z6164,Z2497,Z2497⟩,⟨Z3372,(R Z7185 u77 77),Z3372,Z3372⟩,(R u69 Z4728 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4789 u26 26),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z5427 u29 29),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2556 u81 81) u97 97),(R (R Z6256 u28 28) u77 77),(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,⟨Z3437,Z7262,Z3437,Z3437⟩⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R (R Z4933 u14 14) u22 22),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨Z1925,(R Z5576 u29 29),Z1925,Z1925⟩,⟨(R Z2766 u101 101),Z6506,(R Z2766 u101 101),(R Z2766 u101 101)⟩,⟨Z3732,(R Z7692 u28 28),Z3732,Z3732⟩⟩,⟨⟨(R u32 Z778 32),(R Z5048 u14 14),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z2189,Z5786,Z2189,Z2189⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6712,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R u69 Z4036 69)⟩,⟨⟨(R u7 Z1139 7),(R Z5316 u26 26),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2377 126),Z5974,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3202 126),(R Z6844 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R u69 (R Z4412 u29 29) 69)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4825 u29 29),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1734 u36 36),Z5475,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2632,(R Z6310 u28 28),Z2632,Z2632⟩,⟨Z3505,(R Z7367 u77 77),Z3505,Z3505⟩⟩,⟨⟨(R Z571 u28 28),(R Z4955 u14 14),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u7 Z1992 7),Z5715,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2826,(R (R Z6548 u28 28) u101 101),Z2826,Z2826⟩,⟨Z3776,(R (R Z7754 u28 28) u101 101),Z3776,Z3776⟩⟩,⟨⟨Z908,(R (R Z5208 u22 22) u29 29),Z908,Z908⟩,⟨Z2237,Z5806,Z2237,Z2237⟩,⟨(R u121 Z2964 121),(R Z6754 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4197 u22 22) u29 29)⟩,⟨⟨(R u121 Z1265 121),(R (R Z5335 u26 26) u29 29),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2409,Z6014,Z2409,Z2409⟩,⟨Z3263,(R Z6869 u101 101),Z3263,Z3263⟩,(R u69 Z4584 69)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4868,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u100 Z1845 100),(R Z5534 u29 29),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2666,Z6394,Z2666,Z2666⟩,⟨Z3620,Z7538,Z3620,Z3620⟩⟩,⟨⟨Z589,(R (R Z4976 u14 14) u29 29),Z589,Z589⟩,⟨Z2083,Z5743,Z2083,Z2083⟩,⟨(R (R Z2874 u87 87) u103 103),Z6588,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,⟨Z3833,Z7777,Z3833,Z3833⟩⟩,⟨⟨(R u84 Z1003 84),(R (R Z5234 u22 22) u29 29),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z2263 u36 36),Z5832,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u121 Z3047 121),(R (R Z6773 u77 77) u101 101),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4273 u26 26)⟩,⟨⟨(R Z1365 u28 28),(R Z5379 u26 26),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2461,(R Z6092 u70 70),Z2461,Z2461⟩,⟨Z3328,(R Z7007 u70 70),Z3328,Z3328⟩,(R u69 Z4668 69)⟩⟩,⟨⟨⟨(R (R Z488 u66 66) u73 73),Z4891,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨(R u100 Z1861 100),(R Z5554 u29 29),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2703,Z6448,Z2703,Z2703⟩,⟨Z3689,Z7603,Z3689,Z3689⟩⟩,⟨⟨(R (R (R Z703 u70 70) u77 77) u94 94),(R Z5023 u14 14),(R (R (R Z703 u70 70) u77 77) u94 94),(R (R (R Z703 u70 70) u77 77) u94 94)⟩,⟨Z2151,Z5768,Z2151,Z2151⟩,⟨Z2914,Z6652,Z2914,Z2914⟩,⟨Z3882,(R Z7822 u101 101),Z3882,Z3882⟩⟩,⟨⟨(R u84 Z1019 84),(R Z5286 u22 22),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u100 Z2282 100),Z5857,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3115,(R Z6812 u101 101),Z3115,Z3115⟩,(R u69 Z4348 69)⟩,⟨⟨(R u84 Z1429 84),(R Z5402 u26 26),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2502,(R Z6188 u85 85),Z2502,Z2502⟩,⟨Z3380,Z7200,Z3380,Z3380⟩,(R (R Z4737 u14 14) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4793 u26 26),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1614 32),Z5454,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z6272 u77 77) u101 101),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3445,Z7267,Z3445,Z3445⟩⟩,⟨⟨Z547,(R (R Z4941 u14 14) u26 26),Z547,Z547⟩,⟨Z1962,(R Z5580 u29 29),Z1962,Z1962⟩,⟨(R u126 Z2800 126),Z6516,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3738,Z7728,Z3738,Z3738⟩⟩,⟨⟨(R (R Z806 u72 72) u79 79),(R Z5055 u14 14),(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨Z2207,Z5793,Z2207,Z2207⟩,⟨(R u121 Z2952 121),(R Z6722 u70 70),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R u69 (R (R Z4056 u14 14) u22 22) 69)⟩,⟨⟨(R u7 Z1146 7),(R Z5320 u26 26),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2386 126),Z5986,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6849,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩,(R u69 Z4524 69)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4853,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,⟨(R u100 Z1752 100),Z5482,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2645,Z6330,Z2645,Z2645⟩,⟨Z3524,(R Z7451 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z575,(R Z4960 u14 14),Z575,Z575⟩,⟨Z2030,Z5720,Z2030,Z2030⟩,⟨Z2831,(R Z6558 u28 28),Z2831,Z2831⟩,⟨Z3789,(R (R Z7758 u28 28) u101 101),Z3789,Z3789⟩⟩,⟨⟨Z935,(R Z5218 u22 22),Z935,Z935⟩,⟨Z2241,Z5811,Z2241,Z2241⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6758 u101 101),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R u69 (R Z4224 u22 22) 69)⟩,⟨⟨Z1317,(R Z5364 u26 26),Z1317,Z1317⟩,⟨Z2427,Z6028,Z2427,Z2427⟩,⟨(R u126 Z3301 126),(R Z6909 u70 70),(R u126 Z3301 126),(R u126 Z3301 126)⟩,(R u69 Z4612 69)⟩⟩,⟨⟨⟨(R u1 Z392 1),Z4872,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u100 Z1849 100),(R Z5540 u29 29),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2677,(R Z6412 u28 28),Z2677,Z2677⟩,⟨Z3641,(R Z7578 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z594,(R Z5007 u14 14),Z594,Z594⟩,⟨(R u57 Z2093 57),Z5747,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2878,Z6596,Z2878,Z2878⟩,⟨Z3858,Z7781,Z3858,Z3858⟩⟩,⟨⟨(R u84 Z1007 84),(R Z5267 u22 22),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u100 Z2270 100),Z5838,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u121 Z3057 121),Z6784,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R u69 (R Z4284 u26 26) 69)⟩,⟨⟨Z1373,(R Z5383 u26 26),Z1373,Z1373⟩,⟨(R (R Z2477 u46 46) u64 64),Z6118,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3339,Z7044,Z3339,Z3339⟩,(R u69 Z4692 69)⟩⟩,⟨⟨⟨Z493,Z4896,Z493,Z493⟩,⟨(R u100 Z1865 100),(R Z5559 u29 29),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u84 Z2707 84),(R Z6458 u85 85),(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3707,Z7615,Z3707,Z3707⟩⟩,⟨⟨(R u7 Z713 7),(R Z5028 u14 14),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5772,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2924,(R Z6666 u101 101),Z2924,Z2924⟩,⟨(R u69 (R Z3976 u14 14) 69),Z7831,(R u69 (R Z3976 u14 14) 69),(R u69 (R Z3976 u14 14) 69)⟩⟩,⟨⟨(R (R (R Z1044 u5 5) u22 22) u29 29),(R Z5291 u22 22),(R (R (R Z1044 u5 5) u22 22) u29 29),(R (R (R Z1044 u5 5) u22 22) u29 29)⟩,⟨Z2287,Z5866,Z2287,Z2287⟩,⟨Z3120,Z6817,Z3120,Z3120⟩,(R u69 Z4364 69)⟩,⟨⟨(R u84 Z1440 84),(R Z5407 u26 26),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2506,Z6200,Z2506,Z2506⟩,⟨Z3386,Z7220,Z3386,Z3386⟩,(R Z4747 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4777 u22 22),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1553,(R Z5416 u26 26),Z1553,Z1553⟩,⟨(R u57 Z2521 57),Z6226,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3422,(R Z7253 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z512,(R (R Z4922 u14 14) u22 22),Z512,Z512⟩,⟨(R u100 Z1870 100),(R Z5568 u29 29),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u100 (R u84 Z2712 84) 100),(R Z6480 u85 85),(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩,⟨Z3715,Z7629,Z3715,Z3715⟩⟩,⟨⟨(R u7 Z722 7),(R Z5038 u14 14),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2177,Z5777,Z2177,Z2177⟩,⟨Z2929,Z6682,Z2929,Z2929⟩,⟨Z4005,Z7846,Z4005,Z4005⟩⟩,⟨⟨(R (R Z1124 u85 85) u94 94),(R Z5301 u22 22),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5954 u70 70),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6826 u85 85),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4389 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4811,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z1672 1),Z5467,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2610,(R Z6288 u77 77),Z2610,Z2610⟩,⟨Z3472,Z7286,Z3472,Z3472⟩⟩,⟨⟨Z555,(R (R Z4946 u14 14) u26 26),Z555,Z555⟩,⟨(R (R Z1975 u70 70) u101 101),(R Z5585 u29 29),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨(R u126 Z2812 126),Z6530,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3758,(R (R Z7742 u28 28) u101 101),Z3758,Z3758⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5199 u22 22) u26 26),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2220,Z5799,Z2220,Z2220⟩,⟨(R u121 Z2957 121),(R Z6738 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R u69 (R Z4100 u14 14) 69)⟩,⟨⟨(R u32 Z1202 32),(R Z5326 u26 26),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u126 Z2394 126),Z5998,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6855,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R u69 Z4544 69)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4861,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1787 u36 36),Z5495,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2658,Z6348,Z2658,Z2658⟩,⟨Z3550,Z7459,Z3550,Z3550⟩⟩,⟨⟨Z580,(R (R Z4969 u14 14) u29 29),Z580,Z580⟩,⟨Z2054,Z5734,Z2054,Z2054⟩,⟨Z2843,Z6570,Z2843,Z2843⟩,⟨Z3821,(R Z7765 u28 28),Z3821,Z3821⟩⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R (R Z5227 u22 22) u29 29),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨Z2248,Z5818,Z2248,Z2248⟩,⟨(R u57 Z3022 57),(R Z6765 u77 77),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R u69 (R Z4244 u22 22) 69)⟩,⟨⟨(R Z1339 u94 94),(R Z5370 u26 26),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R Z6056 u70 70) u85 85),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3319,(R (R Z6993 u28 28) u70 70),Z3319,Z3319⟩,(R u69 Z4636 69)⟩⟩,⟨⟨⟨(R Z462 u14 14),Z4882,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u100 Z1854 100),(R Z5546 u29 29),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u84 Z2696 84),(R Z6428 u101 101),(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3649,(R Z7592 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R (R Z621 u5 5) u14 14),(R Z5014 u14 14),(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,⟨(R u121 Z2112 121),Z5754,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6622,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨Z3863,Z7789,Z3863,Z3863⟩⟩,⟨⟨(R u84 Z1012 84),(R Z5273 u22 22),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2275,Z5844,Z2275,Z2275⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6800 u101 101),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R u69 (R Z4304 u26 26) 69)⟩,⟨⟨Z1391,(R Z5389 u26 26),Z1391,Z1391⟩,⟨Z2490,Z6150,Z2490,Z2490⟩,⟨Z3355,(R Z7097 u28 28),Z3355,Z3355⟩,(R u69 Z4712 69)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4784 u26 26),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z5424 u29 29),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R u121 Z2535 121),(R (R Z6248 u77 77) u85 85),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3428,Z7258,Z3428,Z3428⟩⟩,⟨⟨Z529,(R (R Z4930 u14 14) u22 22),Z529,Z529⟩,⟨(R Z1893 u5 5),(R Z5573 u29 29),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6494 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3725,(R Z7658 u85 85),Z3725,Z3725⟩⟩,⟨⟨(R u32 Z764 32),(R Z5044 u14 14),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z2186,Z5782,Z2186,Z2186⟩,⟨(R u57 Z2941 57),Z6702,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R u69 Z4024 69)⟩,⟨⟨(R u7 Z1132 7),(R Z5310 u22 22),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z5968 u77 77),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨(R u126 Z3198 126),(R Z6839 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R u69 (R Z4404 u29 29) 69)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4821 u29 29),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1729,Z5471,Z1729,Z1729⟩,⟨Z2619,Z6300,Z2619,Z2619⟩,⟨Z3500,(R Z7325 u77 77),Z3500,Z3500⟩⟩,⟨⟨Z564,(R (R Z4950 u14 14) u26 26),Z564,Z564⟩,⟨(R u7 Z1986 7),Z5710,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2818 126),(R Z6542 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3763,(R Z7751 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u84 Z901 84),(R (R Z5205 u22 22) u26 26),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2226,Z5803,Z2226,Z2226⟩,⟨(R u121 Z2961 121),Z6749,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R u69 (R Z4120 u14 14) 69)⟩,⟨⟨Z1235,(R (R Z5332 u26 26) u29 29),Z1235,Z1235⟩,⟨Z2406,(R Z6008 u101 101),Z2406,Z2406⟩,⟨Z3258,Z6865,Z3258,Z3258⟩,(R u69 Z4568 69)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4865,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1791,Z5508,Z1791,Z1791⟩,⟨Z2663,(R Z6362 u28 28),Z2663,Z2663⟩,⟨Z3613,Z7486,Z3613,Z3613⟩⟩,⟨⟨Z586,(R (R Z4973 u14 14) u29 29),Z586,Z586⟩,⟨Z2070,Z5740,Z2070,Z2070⟩,⟨Z2856,(R Z6580 u101 101),Z2856,Z2856⟩,⟨Z3827,Z7773,Z3827,Z3827⟩⟩,⟨⟨(R u84 Z1000 84),(R (R Z5231 u22 22) u29 29),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2255,Z5827,Z2255,Z2255⟩,⟨(R u57 Z3034 57),(R (R Z6769 u28 28) u77 77),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R u69 (R (R Z4260 u26 26) u29 29) 69)⟩,⟨⟨(R Z1362 u28 28),(R Z5375 u26 26),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z6068 u70 70),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3323,(R (R Z6999 u28 28) u70 70),Z3323,Z3323⟩,(R u69 Z4652 69)⟩⟩,⟨⟨⟨Z482,Z4888,Z482,Z482⟩,⟨(R u100 Z1858 100),(R Z5550 u29 29),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u100 Z2700 100),Z6442,(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3665,(R Z7596 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),(R Z5018 u14 14),(R (R (R Z699 u70 70) u77 77) u94 94),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,⟨Z2136,Z5758,Z2136,Z2136⟩,⟨Z2910,Z6646,Z2910,Z2910⟩,⟨Z3875,Z7795,Z3875,Z3875⟩⟩,⟨⟨(R u84 Z1016 84),(R Z5278 u22 22),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u100 Z2279 100),Z5853,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3103,(R Z6808 u28 28),Z3103,Z3103⟩,Z4325⟩,⟨⟨Z1423,(R Z5397 u26 26),Z1423,Z1423⟩,⟨Z2498,Z6166,Z2498,Z2498⟩,⟨Z3373,(R Z7192 u28 28),Z3373,Z3373⟩,(R u69 Z4732 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4790 u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z5428 u29 29),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2560,(R Z6260 u77 77),Z2560,Z2560⟩,⟨Z3439,Z7263,Z3439,Z3439⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z4934 u14 14) u22 22),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1928,(R Z5577 u29 29),Z1928,Z1928⟩,⟨(R (R Z2769 u85 85) u101 101),Z6508,(R (R Z2769 u85 85) u101 101),(R (R Z2769 u85 85) u101 101)⟩,⟨Z3733,(R Z7696 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R Z780 u14 14),(R Z5050 u14 14),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z2194,Z5787,Z2194,Z2194⟩,⟨(R u121 Z2949 121),(R Z6714 u70 70),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R u69 Z4040 69)⟩,⟨⟨(R u7 Z1141 7),(R Z5317 u26 26),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2380 126),Z5978,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3204 126),(R Z6845 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R u69 (R Z4416 u29 29) 69)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4849,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1735 u36 36),Z5476,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2634,Z6316,Z2634,Z2634⟩,⟨Z3506,(R Z7413 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R Z572 u28 28),(R Z4956 u14 14),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u7 Z1993 7),Z5716,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2827,(R Z6550 u28 28),Z2827,Z2827⟩,⟨Z3778,(R (R Z7755 u28 28) u101 101),Z3778,Z3778⟩⟩,⟨⟨(R (R Z915 u66 66) u81 81),(R Z5211 u22 22),(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨Z2238,Z5807,Z2238,Z2238⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6755,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R u69 (R (R Z4200 u22 22) u29 29) 69)⟩,⟨⟨(R u121 Z1268 121),(R (R Z5337 u26 26) u29 29),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2413,Z6018,Z2413,Z2413⟩,⟨(R u126 Z3291 126),(R Z6871 u101 101),(R u126 Z3291 126),(R u126 Z3291 126)⟩,(R u69 Z4596 69)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4869,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u100 Z1846 100),(R Z5537 u29 29),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2667,(R Z6404 u85 85),Z2667,Z2667⟩,⟨Z3632,(R (R Z7568 u28 28) u85 85),Z3632,Z3632⟩⟩,⟨⟨Z590,(R (R Z4978 u14 14) u29 29),Z590,Z590⟩,⟨(R u57 Z2086 57),Z5744,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2875 u87 87) u103 103),Z6590,(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩,⟨Z3835,Z7778,Z3835,Z3835⟩⟩,⟨⟨(R u84 Z1004 84),(R Z5258 u22 22),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2264 u36 36),Z5835,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u121 Z3048 121),(R Z6774 u77 77),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R u69 (R Z4276 u26 26) 69)⟩,⟨⟨(R Z1366 u28 28),(R Z5380 u26 26),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2463,(R Z6094 u70 70),Z2463,Z2463⟩,⟨Z3333,(R (R Z7023 u70 70) u101 101),Z3333,Z3333⟩,(R u69 Z4672 69)⟩⟩,⟨⟨⟨(R (R Z490 u66 66) u73 73),Z4892,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨(R u100 Z1862 100),(R Z5555 u29 29),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u100 Z2704 100),(R Z6452 u85 85),(R u100 Z2704 100),(R u100 Z2704 100)⟩,⟨Z3690,Z7604,Z3690,Z3690⟩⟩,⟨⟨(R (R Z704 u70 70) u94 94),(R Z5024 u14 14),(R (R Z704 u70 70) u94 94),(R (R Z704 u70 70) u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5769,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2916,(R Z6656 u101 101),Z2916,Z2916⟩,⟨Z3883,Z7828,Z3883,Z3883⟩⟩,⟨⟨(R u84 Z1020 84),(R Z5287 u22 22),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u100 Z2283 100),Z5859,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3116,Z6813,Z3116,Z3116⟩,(R u69 Z4352 69)⟩,⟨⟨(R u84 Z1434 84),(R Z5403 u26 26),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2503,(R Z6194 u28 28),Z2503,Z2503⟩,⟨Z3382,Z7211,Z3382,Z3382⟩,(R Z4740 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4796 u26 26),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5456,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6276 u77 77),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3446,Z7276,Z3446,Z3446⟩⟩,⟨⟨Z548,(R (R Z4942 u14 14) u26 26),Z548,Z548⟩,⟨(R Z1971 u101 101),(R Z5581 u29 29),(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R u126 Z2803 126),Z6522,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3739,(R Z7734 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R (R Z5193 u22 22) u26 26),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨Z2210,Z5795,Z2210,Z2210⟩,⟨(R u121 Z2953 121),(R Z6724 u70 70),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4057 u14 14) u26 26)⟩,⟨⟨(R u7 Z1148 7),(R Z5321 u26 26),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2388 126),Z5988,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3211,(R Z6850 u101 101),Z3211,Z3211⟩,(R u69 Z4528 69)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4854,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,⟨Z1755,Z5485,Z1755,Z1755⟩,⟨Z2646,Z6334,Z2646,Z2646⟩,⟨Z3525,(R Z7452 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z576,(R Z4961 u14 14),Z576,Z576⟩,⟨Z2044,Z5721,Z2044,Z2044⟩,⟨Z2832,(R Z6560 u28 28),Z2832,Z2832⟩,⟨Z3800,(R Z7761 u28 28),Z3800,Z3800⟩⟩,⟨⟨(R Z938 u20 20),(R Z5220 u22 22),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2242,Z5813,Z2242,Z2242⟩,⟨Z3018,Z6759,Z3018,Z3018⟩,(R u69 (R Z4228 u22 22) 69)⟩,⟨⟨Z1322,(R Z5365 u26 26),Z1322,Z1322⟩,⟨Z2428,(R (R Z6040 u70 70) u77 77),Z2428,Z2428⟩,⟨(R u126 Z3302 126),(R (R Z6911 u70 70) u101 101),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R u69 Z4616 69)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4873,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u100 Z1850 100),(R Z5541 u29 29),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6416,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3642,(R Z7588 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z596,(R Z5008 u14 14),Z596,Z596⟩,⟨(R u57 Z2095 57),Z5749,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2884,Z6600,Z2884,Z2884⟩,⟨Z3859,(R Z7783 u101 101),Z3859,Z3859⟩⟩,⟨⟨(R u84 Z1008 84),(R Z5268 u22 22),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2271,Z5839,Z2271,Z2271⟩,⟨(R u121 Z3058 121),Z6786,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R u69 (R Z4288 u26 26) 69)⟩,⟨⟨Z1384,(R Z5384 u26 26),Z1384,Z1384⟩,⟨(R (R Z2480 u46 46) u64 64),Z6126,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3341,(R Z7072 u28 28),Z3341,Z3341⟩,(R u69 Z4696 69)⟩⟩,⟨⟨⟨Z497,Z4897,Z497,Z497⟩,⟨(R u100 Z1866 100),(R Z5561 u29 29),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u100 (R u84 Z2708 84) 100),(R Z6460 u85 85),(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩,⟨Z3708,Z7617,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z714 7),(R Z5030 u14 14),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5773,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2925,(R Z6672 u101 101),Z2925,Z2925⟩,⟨(R u69 (R Z3984 u22 22) 69),(R Z7838 u101 101),(R u69 (R Z3984 u22 22) 69),(R u69 (R Z3984 u22 22) 69)⟩⟩,⟨⟨(R (R Z1046 u5 5) u22 22),(R Z5293 u22 22),(R (R Z1046 u5 5) u22 22),(R (R Z1046 u5 5) u22 22)⟩,⟨(R u100 Z2288 100),Z5868,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3121,(R (R Z6819 u28 28) u85 85),Z3121,Z3121⟩,(R Z4377 u29 29)⟩,⟨⟨(R Z1443 u96 96),(R Z5409 u26 26),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2507,Z6202,Z2507,Z2507⟩,⟨Z3388,Z7226,Z3388,Z3388⟩,(R Z4748 u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26234 ok26234)
