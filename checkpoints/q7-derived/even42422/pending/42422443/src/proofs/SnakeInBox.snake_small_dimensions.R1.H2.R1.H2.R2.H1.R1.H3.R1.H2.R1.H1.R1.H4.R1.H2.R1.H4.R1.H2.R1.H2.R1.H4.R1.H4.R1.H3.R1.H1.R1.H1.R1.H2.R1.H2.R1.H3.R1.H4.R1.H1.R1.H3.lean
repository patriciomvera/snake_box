import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s25631 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 57349) (lf 57349)) (node (lf 6912548903) (lf 1008923977362178134) (lf 6912548903) (lf 6912548903)) (node (lf 5436465223) (lf 9298194943326812946490) (lf 5436465223) (lf 5436465223)) (lf 8389566565)) (node (node (lf 10738606222) (lf 1134990678310223896) (lf 10738606222) (lf 10738606222)) (node (lf 7583834153) (lf 774711504548495400) (lf 7583834153) (lf 7583834153)) (node (lf 1007707) (lf 15972884590) (lf 1007707) (lf 1007707)) (lf 1139548161054703804)) (node (node (lf 50031738724379) (lf 810740301231980584) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711688377) (lf 6862999526919656341528) (lf 16711688377) (lf 16711688377)) (node (lf 8634112179769926238370) (lf 130851816718356) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424537)) (node (node (lf 8191210140077751713934) (lf 878304193998700596) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341883) (lf 9150539909450900865052) (lf 8523341883) (lf 8523341883)) (node (lf 139104396091621) (lf 1071934784022282254) (lf 139104396091621) (lf 139104396091621)) (lf 3260747))) (node (node (node (lf 1597575) (lf 107213927612460) (lf 1597575) (lf 1597575)) (node (lf 11342766245) (lf 1144037463741677664) (lf 11342766245) (lf 11342766245)) (node (lf 1513271053890756686) (lf 9298240000213807661152) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2023543)) (node (node (lf 46732801155093) (lf 864776899690758172) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337380) (lf 1116988374764159022) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8389402709) (lf 135800692441124) (lf 8389402709) (lf 8389402709)) (lf 70927023841393)) (node (node (lf 33537051025429) (lf 1080971124227833896) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548349) (lf 6641539521041959993372) (lf 1548349) (lf 1548349)) (node (lf 16443547813) (lf 129753110380576) (lf 16443547813) (lf 16443547813)) (lf 3326241)) (node (node (lf 123705863954589) (lf 1144013270727770164) (lf 123705863954589) (lf 123705863954589)) (node (lf 8657575997) (lf 8855211861385427648542) (lf 8657575997) (lf 8657575997)) (node (lf 110621361578709332567834702) (lf 846758098370002964) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3277149))) (node (node (node (lf 1105927) (lf 131951060148336) (lf 1105927) (lf 1105927)) (node (lf 4094009381) (lf 1144046259834699888) (lf 4094009381) (lf 4094009381)) (node (lf 1761367) (lf 16576446472) (lf 1761367) (lf 1761367)) (lf 2039993)) (node (node (lf 1237015) (lf 1135014318951071772) (lf 1237015) (lf 1237015)) (node (lf 516119) (lf 1116998270368809024) (lf 516119) (lf 516119)) (node (lf 140202833862875) (lf 573448) (lf 140202833862875) (lf 140202833862875)) (lf 70926621089857)) (node (node (lf 103364831715476) (lf 1008913530458210348) (lf 103364831715476) (lf 103364831715476)) (node (lf 68723570745373) (lf 8855211860285916020764) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892521) (lf 573508) (lf 1892521) (lf 1892521)) (lf 3424565)) (node (node (lf 7084274890716363292816) (lf 954868683447631936) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1859779) (lf 9298113868637915480104) (lf 1859779) (lf 1859779)) (node (lf 70926084202605) (lf 87969520812064) (lf 70926084202605) (lf 70926084202605)) (lf 3506535))) (node (node (node (lf 1171471) (lf 878297595049787416) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 864776900026302492) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761433) (lf 2023492) (lf 1761433) (lf 1761433)) (lf 9372081034554964132026)) (node (node (lf 31338296188937) (lf 963857191004717086) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362543157) (lf 1135039057157390448) (lf 4362543157) (lf 4362543157)) (node (lf 6510338129) (lf 9530015758) (lf 6510338129) (lf 6510338129)) (lf 3178761)) (node (node (lf 105014166282395) (lf 864786795295408174) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472877) (lf 8486313007608072929308) (lf 139101174472877) (lf 139101174472877)) (node (lf 7449960547) (lf 130856782774366) (lf 7449960547) (lf 7449960547)) (lf 3326269)) (node (node (lf 55528894341157) (lf 1144019867797536832) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679555) (lf 8265096203806836424750) (lf 1679555) (lf 1679555)) (node (lf 111830139851395718072385586) (lf 122054381387856) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3391859)))) (node (node (node (node (lf 286739) (lf 3277185) (lf 286739) (lf 286739)) (node (lf 11745419427) (lf 1135024763170685014) (lf 11745419427) (lf 11745419427)) (node (lf 6375989319) (lf 9298167925027583557696) (lf 6375989319) (lf 6375989319)) (lf 7852564533)) (node (node (lf 1812111379) (lf 711654512359882780) (lf 1812111379) (lf 1812111379)) (node (lf 1369155863667130412) (lf 1008898685172187176) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 6376087579) (lf 2023552) (lf 6376087579) (lf 6376087579)) (lf 2089087)) (node (node (lf 10404369013426366930962) (lf 864783496760524840) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4094124059) (lf 9297969744653746339864) (lf 4094124059) (lf 4094124059)) (node (lf 64328745918533) (lf 10335322138) (lf 64328745918533) (lf 64328745918533)) (lf 3195163)) (node (node (lf 53328528793629) (lf 954870335466537012) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575599) (lf 8855446047466539712540) (lf 12953575599) (lf 12953575599)) (node (lf 139104127590573) (lf 693635711039127572) (lf 139104127590573) (lf 139104127590573)) (lf 3211601))) (node (node (node (lf 1335443) (lf 107214464483380) (lf 1335443) (lf 1335443)) (node (lf 1342104577880981538) (lf 1117018065000661092) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6107619411) (lf 9298276037806919712880) (lf 6107619411) (lf 6107619411)) (lf 974935)) (node (node (lf 99516071190675) (lf 963856091493089308) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447573) (lf 1080962876280012852) (lf 103916265447573) (lf 103916265447573)) (node (lf 1567320846489043028) (lf 130853897093188) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 70927023808609)) (node (node (lf 4093911069) (lf 1144006673658003496) (lf 4093911069) (lf 4093911069)) (node (lf 68723839311931) (lf 9150296715071022415900) (lf 68723839311931) (lf 68723839311931)) (node (lf 13208400242012121219110) (lf 11006410788) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457321)) (node (node (lf 106113677910161) (lf 963872584167505978) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691421857) (lf 9297969747952281223198) (lf 106115691421857) (lf 106115691421857)) (node (lf 140203907735783) (lf 738675005847797786) (lf 140203907735783) (lf 140203907735783)) (lf 3318163))) (node (node (node (lf 4764803079) (lf 138548129915004) (lf 4764803079) (lf 4764803079)) (node (lf 12617883812) (lf 1144052853146370172) (lf 12617883812) (lf 12617883812)) (node (lf 14967038163) (lf 16577101844) (lf 14967038163) (lf 14967038163)) (lf 8389615675)) (node (node (lf 2080563207) (lf 878294296917508126) (lf 2080563207) (lf 2080563207)) (node (lf 1564857) (lf 1135023663994601556) (lf 1564857) (lf 1564857)) (node (lf 140202833862815) (lf 15972810760) (lf 140202833862815) (lf 140202833862815)) (lf 116061638510494949099438144)) (node (node (lf 18144022421519) (lf 1080958477897957420) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187757) (lf 7084333436405832597532) (lf 106115557187757) (lf 106115557187757)) (node (lf 2040037) (lf 15972810820) (lf 2040037) (lf 2040037)) (lf 3359031)) (node (node (lf 8265006124671624741008) (lf 1008911878976176192) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11953940565910645915652) (lf 8265096202707324796972) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8657969263) (lf 90165322743844) (lf 8657969263) (lf 8657969263)) (lf 3244397))) (node (node (node (lf 9961593105864873598982) (lf 864774700667502616) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 130854635823270) (lf 1026906486611935260) (lf 130854635823270) (lf 130854635823270)) (node (lf 15101239449) (lf 2023494) (lf 15101239449) (lf 15101239449)) (lf 8389615677)) (node (node (lf 10330428900450345598984) (lf 1026907585788018718) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4362543145) (lf 6198808653873847435288) (lf 4362543145) (lf 4362543145)) (node (lf 53332689952801) (lf 129751902421006) (lf 53332689952801) (lf 53332689952801)) (lf 3293449)) (node (node (lf 105014166282383) (lf 1008901983371526190) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905971869) (lf 7822257242551085383708) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040960235) (lf 15972958318) (lf 16040960235) (lf 16040960235)) (lf 3178821)) (node (node (lf 99517413531813) (lf 1026937272601968724) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695939) (lf 7822257255745224917044) (lf 1695939) (lf 1695939)) (lf 2007219) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 107212585435160) (lf 1106053) (lf 1106053)) (node (lf 8486285992611741450374) (lf 1035951072684589152) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6375989263) (lf 9372026958916594040896) (lf 6375989263) (lf 6375989263)) (lf 16712114357)) (node (node (lf 10403094675) (lf 774704907143184412) (lf 10403094675) (lf 10403094675)) (node (lf 483379) (lf 864785696119324716) (lf 483379) (lf 483379)) (node (lf 14698569883) (lf 806232304161914900) (lf 14698569883) (lf 14698569883)) (lf 115457101795695841518534718)) (node (node (lf 8043492070650799079562) (lf 963877533915988008) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105016045559963) (lf 8855274908481676066840) (lf 105016045559963) (lf 105016045559963)) (node (lf 13134604257418382426148) (lf 129752707727386) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3490077)) (node (node (lf 53328528777241) (lf 1026927929504596020) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819325087) (lf 9150611967044938924060) (lf 12819325087) (lf 12819325087)) (node (lf 8855504637150434525356) (lf 6051252713483388846100) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3359063))) (node (node (node (lf 1089541) (lf 107215269789760) (lf 1089541) (lf 1089541)) (node (lf 1342130966965370914) (lf 1117019164512288870) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 5704933445) (lf 2023475) (lf 5704933445) (lf 5704933445)) (lf 2023639)) (node (node (lf 117110136316053) (lf 1026927927893983260) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859460773) (lf 1080966174814896186) (lf 134702859460773) (lf 134702859460773)) (node (lf 1567320846488993820) (lf 135804585246814) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 70927023611969)) (node (node (lf 103914654638235) (lf 878300894926897196) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064438813) (lf 7084306414808068325404) (lf 33539064438813) (lf 33539064438813)) (node (lf 1108016365720846502) (lf 130852890460196) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3309867)) (node (node (lf 123705863938201) (lf 1080966174479351866) (lf 123705863938201) (lf 123705863938201)) (node (lf 869299194305118368) (lf 9297996769550045495326) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 140203773452463) (lf 846761396904886298) (lf 140203773452463) (lf 140203773452463)) (lf 3391845))) (node (node (node (lf 11208351879) (lf 702645114081869848) (lf 11208351879) (lf 11208351879)) (node (lf 516143) (lf 864774701003046936) (lf 516143) (lf 516143)) (node (lf 1108007568553951382) (lf 16577200160) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17114833147)) (node (node (lf 10671562903) (lf 810734803673841694) (lf 10671562903) (lf 10671562903)) (node (lf 1564851) (lf 1144031962760986710) (lf 1564851) (lf 1564851)) (node (lf 140202699579551) (lf 84667093172232) (lf 140202699579551) (lf 140202699579551)) (lf 3195139)) (node (node (lf 17044242358287) (lf 1135001673426501676) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100906021045) (lf 8412499009715336232988) (lf 139100906021045) (lf 139100906021045)) (node (lf 16712081577) (lf 15838576710) (lf 16712081577) (lf 16712081577)) (lf 3506487)) (node (node (lf 319523) (lf 1035933476740448320) (lf 319523) (lf 319523)) (node (lf 12027736550504384708614) (lf 9150593961442522431532) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584194641) (lf 999889283538616356) (lf 7584194641) (lf 7584194641)) (lf 3162479))) (node (node (node (lf 113811198697607) (lf 963853892469833752) (lf 113811198697607) (lf 113811198697607)) (node (lf 3154485289) (lf 1134992877669023772) (lf 3154485289) (lf 3154485289)) (node (lf 2040033) (lf 2023504) (lf 2040033) (lf 2040033)) (lf 8658067517)) (node (node (lf 10805780631) (lf 1116999920575774750) (lf 10805780631) (lf 10805780631)) (node (lf 8120639529) (lf 8412417942723020161048) (lf 8120639529) (lf 8120639529)) (node (lf 8657838113) (lf 87970862596116) (lf 8657838113) (lf 8657838113)) (lf 3244303)) (node (node (lf 105014032031887) (lf 1035935128356700206) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401632412) (lf 9150422815860589019164) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16846282987) (lf 8781316789903305113614) (lf 16846282987) (lf 16846282987)) (lf 3293509)) (node (node (lf 6641602578041397330052) (lf 1080980471888609364) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1794243) (lf 9297996781644673400884) (lf 1794243) (lf 1794243)) (lf 2056371) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 107212988088350) (lf 1597573) (lf 1597573)) (node (lf 3825541157) (lf 1117015865977405536) (lf 3825541157) (lf 3825541157)) (node (lf 16040714383) (lf 8855446078252865290324) (lf 16040714383) (lf 16040714383)) (lf 16443547861)) (node (node (lf 14161240211) (lf 810733704162213916) (lf 14161240211) (lf 14161240211)) (node (lf 1532083) (lf 864786795630952494) (lf 1532083) (lf 1532083)) (node (lf 8389402715) (lf 98416223453204) (lf 8389402715) (lf 8389402715)) (lf 1148555360443678910)) (node (node (lf 1286173) (lf 1026927928699289640) (lf 1286173) (lf 1286173)) (node (lf 1126004373065261234) (lf 9150593950447406153752) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15906676963) (lf 10737975328) (lf 15906676963) (lf 15906676963)) (lf 3490079)) (node (node (lf 10625756967207516225560) (lf 1116991672963498036) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114325151) (lf 9298239962830412316700) (lf 17114325151) (lf 17114325151)) (node (lf 1957999) (lf 738671707447132180) (lf 1957999) (lf 1957999)) (lf 3490135))) (node (node (node (lf 4630683653) (lf 123154967126112) (lf 4630683653) (lf 4630683653)) (node (lf 892973) (lf 1117024662070427760) (lf 892973) (lf 892973)) (node (lf 64327135043605) (lf 974856) (lf 64327135043605) (lf 64327135043605)) (lf 1693419988264583224)) (node (node (lf 7822230220957885309074) (lf 1080971123422527516) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857885867424759956) (lf 963875883037933632) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825498701855) (lf 10737680392) (lf 69825498701855) (lf 69825498701855)) (lf 70926889525345)) (node (node (lf 87971467575444) (lf 954857688331354156) (lf 87971467575444) (lf 87971467575444)) (node (lf 35738221977629) (lf 9297915703657241051164) (lf 35738221977629) (lf 35738221977629)) (node (lf 1974503) (lf 12617121852) (lf 1974503) (lf 1974503)) (lf 3309873)) (node (node (lf 106113677861009) (lf 1135009370007896122) (lf 106113677861009) (lf 106113677861009)) (node (lf 1597507) (lf 6641611585233067819048) (lf 1597507) (lf 1597507)) (node (lf 9372026984762365821102) (lf 8707601881097975398432) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3359079))) (node (node (node (lf 1188972293469052934) (lf 878294296514854936) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 7449600047) (lf 774704907478728732) (lf 7449600047) (lf 7449600047)) (node (lf 1843415) (lf 16577232932) (lf 1843415) (lf 1843415)) (lf 17114816747)) (node (node (lf 7895918115861830975622) (lf 864777999202385950) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023615) (lf 1117015862554853472) (lf 2023615) (lf 2023615)) (node (lf 9371954918371161129118) (lf 81373390077966) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3449251)) (node (node (lf 86441664369572614550798358) (lf 810743599766863918) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115557138605) (lf 6862999529118679597084) (lf 106115557138605) (lf 106115557138605)) (node (lf 7449976939) (lf 15838576720) (lf 7449976939) (lf 7449976939)) (lf 3440955)) (node (node (lf 1351717) (lf 1116998270033264704) (lf 1351717) (lf 1351717)) (node (lf 876611) (lf 9372026947921477763116) (lf 876611) (lf 876611)) (node (lf 958563) (lf 103362683502652) (lf 958563) (lf 958563)) (lf 3309935))) (node (node (node (lf 7600842271574581174410) (lf 1080947482781679640) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 7583834159) (lf 1008893187614048286) (lf 7583834159) (lf 7583834159)) (node (lf 1117015867253227672) (lf 15838666860) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 114852675792889672658419772)) (node (node (lf 12416458905) (lf 774711504212951080) (lf 12416458905) (lf 12416458905)) (node (lf 12416622745) (lf 8264852997332330070040) (lf 12416622745) (lf 12416622745)) (node (lf 15101313184) (lf 9932685332) (lf 15101313184) (lf 15101313184)) (lf 3490067)) (node (node (lf 7010483411371519295630) (lf 1135002772938129454) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592287) (lf 9298023790048298139676) (lf 4362592287) (lf 4362592287)) (node (lf 68726792429613) (lf 693632413309550606) (lf 68726792429613) (lf 68726792429613)) (lf 3227975)) (node (node (lf 8412526040113556504708) (lf 1135023667417153620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925259) (lf 8486511182484352008250) (lf 1925259) (lf 1925259)) (lf 8389599349) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 6912598055) (lf 1080981567642140758) (lf 6912598055) (lf 6912598055)) (node (lf 6376005711) (lf 9298276008120105762874) (lf 6376005711) (lf 6376005711)) (lf 8389566549)) (node (node (lf 10738606222) (lf 1135014318682636312) (lf 10738606222) (lf 10738606222)) (node (lf 1369129474180087848) (lf 783718703803252776) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 745499) (lf 1048627) (lf 745499) (lf 745499)) (lf 139105000128700)) (node (node (lf 32437673615379) (lf 878300894658461736) (lf 32437673615379) (lf 32437673615379)) (node (lf 12416524441) (lf 8264952076524132401176) (lf 12416524441) (lf 12416524441)) (node (lf 1876069) (lf 9933160468) (lf 1876069) (lf 1876069)) (lf 3490073)) (node (node (lf 1318945) (lf 864790093830291508) (lf 1318945) (lf 1318945)) (node (lf 4228243487) (lf 9298113862040845713436) (lf 4228243487) (lf 4228243487)) (node (lf 132507057823917) (lf 5903651739295679725588) (lf 132507057823917) (lf 132507057823917)) (lf 3293515))) (node (node (node (lf 1204363) (lf 95667176431662) (lf 1204363) (lf 1204363)) (node (lf 12416524453) (lf 1080989264223535204) (lf 12416524453) (lf 12416524453)) (node (lf 184725470445649) (lf 9372026976508780085344) (lf 184725470445649) (lf 184725470445649)) (lf 991351)) (node (node (lf 46732801187861) (lf 878307490923020316) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337364) (lf 837768496401563700) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510256157) (lf 98417297195044) (lf 6510256157) (lf 6510256157)) (lf 70927023841377)) (node (node (lf 1946378261) (lf 1116999921246863400) (lf 1946378261) (lf 1946378261)) (node (lf 35738222026805) (lf 6862900449926877265948) (lf 35738222026805) (lf 35738222026805)) (node (lf 1099008066820260004) (lf 130852622024736) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3195173)) (node (node (lf 88521357598865) (lf 1144021519816441908) (lf 88521357598865) (lf 88521357598865)) (node (lf 70922862567457) (lf 6862999530218191224862) (lf 70922862567457) (lf 70922862567457)) (node (lf 110620845065368920025317422) (lf 1062930883168206868) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3293533))) (node (node (node (lf 1006706695) (lf 131954482741360) (lf 1006706695) (lf 1006706695)) (node (lf 7315234853) (lf 1135043458626453624) (lf 7315234853) (lf 7315234853)) (node (lf 52232641470535) (lf 130853897093128) (lf 52232641470535) (lf 52232641470535)) (lf 2056315)) (node (node (lf 2080579607) (lf 1144000076588236828) (lf 2080579607) (lf 2080579607)) (node (lf 319511) (lf 1135012668878323776) (lf 319511) (lf 319511)) (node (lf 140202833862871) (lf 655368) (lf 140202833862871) (lf 140202833862871)) (lf 70926620958785)) (node (node (lf 1302559) (lf 1026915282369413164) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899919622172) (lf 9297933718055750565916) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16712081637) (lf 655428) (lf 16712081637) (lf 16712081637)) (lf 3473717)) (node (node (lf 8264866511433774596240) (lf 954870336271843392) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1459221260487139394) (lf 8486511172588747358248) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 62129856946257) (lf 999887086797176864) (lf 62129856946257) (lf 62129856946257)) (lf 3539303))) (node (node (node (lf 1216014782356905990) (lf 810731505138958360) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 131403384938639) (lf 954848892573876252) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711868569) (lf 573491) (lf 16711868569) (lf 16711868569)) (lf 2072701)) (node (node (lf 10330320810210796666888) (lf 963877533244899358) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3825639465) (lf 1144046256412147824) (lf 3825639465) (lf 3825639465)) (node (lf 8657838175) (lf 9530032142) (lf 8657838175) (lf 8657838175)) (lf 3211529)) (node (node (lf 122606352326811) (lf 878307492130979886) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472861) (lf 9150395794262824747036) (lf 139101174472861) (lf 139101174472861)) (node (lf 8255299691) (lf 14899216478) (lf 8255299691) (lf 8255299691)) (lf 3350935)) (node (node (lf 88253503491431971867082756) (lf 1144021520621748288) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1794253) (lf 9298113871936450363438) (lf 1794253) (lf 1794253)) (lf 2023669) (lf 3473779)))) (node (node (node (node (lf 548883) (lf 3309953) (lf 548883) (lf 548883)) (node (lf 11745419399) (lf 1135024766928781398) (lf 11745419399) (lf 11745419399)) (node (lf 7449731143) (lf 9371954901322555981888) (lf 7449731143) (lf 7449731143)) (lf 7852433461)) (node (node (lf 1812127763) (lf 878288799225069596) (lf 1812127763) (lf 1812127763)) (node (lf 1369155863667114024) (lf 1080956279210246184) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 14967070931) (lf 806225706689396750) (lf 14967070931) (lf 14967070931)) (lf 70927023726687)) (node (node (lf 10404369013426501148690) (lf 878307491728326696) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4228341787) (lf 8264979098121896673304) (lf 4228341787) (lf 4228341787)) (node (lf 59930162274341) (lf 10335338522) (lf 59930162274341) (lf 59930162274341)) (lf 3277083)) (node (node (lf 35736342749209) (lf 1008905281906409524) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575583) (lf 9150593952646429409308) (lf 12953575583) (lf 12953575583)) (node (lf 139104127393965) (lf 693635711844433940) (lf 139104127393965) (lf 139104127393965)) (lf 3244369))) (node (node (node (lf 1597587) (lf 102264246198330) (lf 1597587) (lf 1597587)) (node (lf 1342130966160048162) (lf 1135032463510175844) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14698586323) (lf 9372063014101892137072) (lf 14698586323) (lf 14698586323)) (lf 2040055)) (node (node (lf 99516339626131) (lf 963877533110681628) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973625493) (lf 1135006071808557108) (lf 101716973625493) (lf 101716973625493)) (node (lf 1567305452923551772) (lf 135805658841156) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 70927023808577)) (node (node (lf 4093878293) (lf 1144021519011135528) (lf 4093878293) (lf 4093878293)) (node (lf 33539064504365) (lf 9297870667660967264284) (lf 33539064504365) (lf 33539064504365)) (node (lf 13208400238163494748198) (lf 11006427172) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3162411)) (node (node (lf 123705863954577) (lf 1008908580441292858) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115557171361) (lf 8264979101420431556638) (lf 106115557171361) (lf 106115557171361)) (node (lf 132507192058031) (lf 738675005982015514) (lf 132507192058031) (lf 132507192058031)) (lf 3514795))) (node (node (node (lf 1543626759) (lf 138551552508028) (lf 1543626759) (lf 1543626759)) (node (lf 15839109284) (lf 1144052856904466556) (lf 15839109284) (lf 15839109284)) (node (lf 14430134423) (lf 10737836064) (lf 14430134423) (lf 14430134423)) (lf 8523833435)) (node (node (lf 5838725143) (lf 774706006654812190) (lf 5838725143) (lf 5838725143)) (node (lf 1515687) (lf 1008923973939626070) (lf 1515687) (lf 1515687)) (node (lf 140202699612375) (lf 1048584) (lf 140202699612375) (lf 140202699612375)) (lf 116061638501487749844697152)) (node (node (lf 34636831121423) (lf 1080971124496269356) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557187741) (lf 7822203199355556839452) (lf 106115557187741) (lf 106115557187741)) (node (lf 16711983273) (lf 1048644) (lf 16711983273) (lf 16711983273)) (lf 3408183)) (node (node (lf 8265006124671490523280) (lf 1008913531800387648) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12027736550504854511682) (lf 9298113870836938735660) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584211025) (lf 999889283538518052) (lf 7584211025) (lf 7584211025)) (lf 3260781))) (node (node (node (lf 87420906365063) (lf 878307490654584856) (lf 87420906365063) (lf 87420906365063)) (node (lf 130853629116558) (lf 1035913685866692636) (lf 130853629116558) (lf 130853629116558)) (node (lf 2040021) (lf 655411) (lf 2040021) (lf 2040021)) (lf 8658067573)) (node (node (lf 10330428900450345582600) (lf 1080950781316562974) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4362543129) (lf 6641530511643681980440) (lf 4362543129) (lf 4362543129)) (node (lf 70925010329633) (lf 130851414065166) (lf 70925010329633) (lf 70925010329633)) (lf 3326217)) (node (node (lf 122606352326799) (lf 1008913530592428078) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100905906333) (lf 8264979100320919928860) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906726115) (lf 5682263785514463297550) (lf 15906726115) (lf 15906726115)) (lf 3195205)) (node (node (lf 125906229469349) (lf 1026937276360065108) (lf 125906229469349) (lf 125906229469349)) (node (lf 1794255) (lf 8264979113515059462196) (lf 1794255) (lf 1794255)) (lf 2056439) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 85771571781660) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 1080987065200279648) (lf 1384489) (lf 1384489)) (node (lf 7449731087) (lf 9298276011418640646208) (lf 7449731087) (lf 7449731087)) (lf 16980549861)) (node (node (lf 14161191059) (lf 878296495806578716) (lf 14161191059) (lf 14161191059)) (node (lf 417827) (lf 1008900884195442732) (lf 417827) (lf 417827)) (node (lf 16846119067) (lf 738671706172063764) (lf 16846119067) (lf 16846119067)) (lf 140204578824415)) (node (node (lf 8043618172539944263818) (lf 1008898684836642856) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 138001394393243) (lf 9150422813661565763608) (lf 138001394393243) (lf 138001394393243)) (node (lf 13134568224772871192612) (lf 10335813658) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3359007)) (node (node (lf 10625612834976808796184) (lf 1035935128759353396) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114325179) (lf 9371972895929856196636) (lf 17114325179) (lf 17114325179)) (node (lf 9298240007368015970476) (lf 720657308803399700) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3408215))) (node (node (node (lf 1409359877) (lf 116557897359444) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 1135033563021803622) (lf 1417261) (lf 1417261)) (node (lf 7852433477) (lf 1466487) (lf 7852433477) (lf 7852433477)) (lf 2039929)) (node (node (lf 117110136348821) (lf 1035913685531148316) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702859460757) (lf 1116994971833925690) (lf 134702859460757) (lf 134702859460757)) (node (lf 1826911) (lf 9529573384) (lf 1826911) (lf 1826911)) (lf 70926889590897)) (node (node (lf 103914386186389) (lf 878304193461829676) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860077) (lf 7822176177757792567324) (lf 68723570860077) (lf 68723570860077)) (node (lf 16175128805) (lf 11006902308) (lf 16175128805) (lf 16175128805)) (lf 3326251)) (node (node (lf 106113677893777) (lf 1080971125435793466) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115624304800) (lf 8265105202209998159902) (lf 106115624304800) (lf 106115624304800)) (node (lf 9372026984762366017742) (lf 8781496940485470027802) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3424613))) (node (node (node (lf 91269532598407) (lf 878287699444989976) (lf 91269532598407) (lf 91269532598407)) (node (lf 385039) (lf 1080947483117223960) (lf 385039) (lf 385039)) (node (lf 15101255893) (lf 11006271524) (lf 15101255893) (lf 15101255893)) (lf 16980599019)) (node (node (lf 10671546515) (lf 878300893987373086) (lf 10671546515) (lf 10671546515)) (node (lf 1466535) (lf 1026943870007279712) (lf 1466535) (lf 1466535)) (node (lf 9371954918371161194702) (lf 1062934181702746120) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3318163)) (node (node (lf 34636696870927) (lf 1135014320024813612) (lf 34636696870927) (lf 34636696870927)) (node (lf 103916399599773) (lf 9150368772665060474908) (lf 103916399599773) (lf 103916399599773)) (node (lf 1974441) (lf 15972810822) (lf 1974441) (lf 1974441)) (lf 3522871)) (node (node (lf 811043) (lf 1035935129564659776) (lf 811043) (lf 811043)) (node (lf 745551) (lf 9298167914032467279916) (lf 745551) (lf 745551)) (node (lf 8657969233) (lf 1062939679261327396) (lf 8657969233) (lf 8657969233)) (lf 3211631))) (node (node (node (lf 6420178585566483398790) (lf 1008889888743620632) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4362461229) (lf 1144000076923781148) (lf 4362461229) (lf 4362461229)) (node (lf 1843353) (lf 14899634270) (lf 1843353) (lf 1843353)) (lf 8389566573)) (node (node (lf 101715631349909) (lf 1134993976845107230) (lf 101715631349909) (lf 101715631349909)) (node (lf 8120639513) (lf 9150287705672744402968) (lf 8120639513) (lf 8120639513)) (node (lf 70925010214945) (lf 90169885884436) (lf 70925010214945) (lf 70925010214945)) (lf 3260687)) (node (node (lf 122606218076303) (lf 1080959577409585198) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298010295745849426076) (lf 9297996768450533867548) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1941613) (lf 6051225688587089690638) (lf 1941613) (lf 1941613)) (lf 3342661)) (node (node (lf 8412526040113757855906) (lf 1117009265149542484) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925315) (lf 9150620987438333214772) (lf 1925315) (lf 1925315)) (lf 1728691) (lf 3473785)))) (node (node (node (node (lf 1138823) (lf 92368641548328) (lf 1138823) (lf 1138823)) (node (lf 2751766537) (lf 1135030260728823904) (lf 2751766537) (lf 2751766537)) (node (lf 1513271053890756686) (lf 9150621006130030886998) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16443547829)) (node (node (lf 1220629) (lf 878300893853155356) (lf 1220629) (lf 1220629)) (node (lf 1466531) (lf 1026916382216585262) (lf 1466531) (lf 1466531)) (node (lf 8389353557) (lf 1112511164086730778) (lf 8389353557) (lf 8389353557)) (lf 1148555360443547838)) (node (node (lf 18143888236565) (lf 1035920282600914984) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224227824150620029082) (lf 9150620972045170425880) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15369789605) (lf 10737991712) (lf 15369789605) (lf 15369789605)) (lf 3522847)) (node (node (lf 10625756967207516209176) (lf 1116999922052169780) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1581121) (lf 9298275991627431346204) (lf 1581121) (lf 1581121)) (node (lf 69826572574823) (lf 738671708118220820) (lf 69826572574823) (lf 69826572574823)) (lf 3539287))) (node (node (node (lf 4630814725) (lf 123158389719136) (lf 4630814725) (lf 4630814725)) (node (lf 4094009381) (lf 1135039056821846128) (lf 4094009381) (lf 4094009381)) (node (lf 14295916693) (lf 2023432) (lf 14295916693) (lf 14295916693)) (lf 1693423836756623416)) (node (node (lf 7822230218758660702340) (lf 1116978478823964700) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002839869819446395028) (lf 1008911879311720512) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825364451415) (lf 11006148616) (lf 69825364451415) (lf 69825364451415)) (lf 70926889525313)) (node (node (lf 846764701413228692) (lf 954870334929666092) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 68723839311925) (lf 6420241642551826022428) (lf 68723839311925) (lf 68723839311925)) (node (lf 16175128745) (lf 122058407919676) (lf 16175128745) (lf 16175128745)) (lf 3326257)) (node (node (lf 123705863905425) (lf 1135014320964337722) (lf 123705863905425) (lf 123705863905425)) (node (lf 565315) (lf 8486313014205142695976) (lf 565315) (lf 565315)) (node (lf 9372026984762097385646) (lf 846764695439769632) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3408231))) (node (node (node (lf 1188972293469052932) (lf 774702708119928856) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 7449468943) (lf 783712106733486108) (lf 7449468943) (lf 7449468943)) (node (lf 16711950551) (lf 12617932860) (lf 16711950551) (lf 16711950551)) (lf 17114816731)) (node (node (lf 1253401) (lf 878307491057238046) (lf 1253401) (lf 1253401)) (node (lf 2023591) (lf 1135030261064368224) (lf 2023591) (lf 2023591)) (node (lf 9371954918370892693662) (lf 84671925010446) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3514795)) (node (node (lf 86441664369572614550765582) (lf 878300895061114926) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 106115557138589) (lf 7084360458003596869660) (lf 106115557138589) (lf 106115557138589)) (node (lf 7315742819) (lf 15972810832) (lf 7315742819) (lf 7315742819)) (lf 3506491)) (node (node (lf 29140078370853) (lf 1116999922857476160) (lf 29140078370853) (lf 29140078370853)) (node (lf 876635) (lf 9372062976718496792620) (lf 876635) (lf 876635)) (node (lf 958547) (lf 129749620490308) (lf 958547) (lf 958547)) (lf 3342703))) (node (node (node (lf 7600842271574514024582) (lf 1080971123154092056) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4362444841) (lf 1116979578671136798) (lf 4362444841) (lf 4362444841)) (node (lf 1794139) (lf 16577822828) (lf 1794139) (lf 1794139)) (lf 139105067180221)) (node (node (lf 828750302635278484) (lf 878296496611885096) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622837) (lf 9297870665461944008728) (lf 16711622837) (lf 16711622837)) (node (lf 1859683) (lf 9932767252) (lf 1859683) (lf 1859683)) (lf 3277077)) (node (node (lf 8191075032088930599054) (lf 1135014320159031342) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523358271) (lf 8265096193911231774748) (lf 8523358271) (lf 8523358271)) (node (lf 13429734148749317144620) (lf 8707556835206096961550) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3162443)) (node (node (lf 8412526040113757855876) (lf 1144030862913814612) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8634058124478226382986) (lf 9150593969139103825978) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 8121131109) (lf 3219847))))) (node (node (node (node (node (lf 155655) (lf 3408255) (lf 155655) (lf 155655)) (node (lf 11745435815) (lf 1080981571400237142) (lf 11745435815) (lf 11745435815)) (node (lf 7449747535) (lf 8855446067257749012544) (lf 7449747535) (lf 7449747535)) (lf 8389566517)) (node (node (lf 1310865) (lf 1143997877564981272) (lf 1310865) (lf 1310865)) (node (lf 11216124835161132335144) (lf 864783497096069160) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 6376087635) (lf 1466496) (lf 6376087635) (lf 6376087635)) (lf 139105000063164)) (node (node (lf 10404368998033204142098) (lf 837761898996252712) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9150449853405299277976) (lf 8486313005409049673752) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 59930162520133) (lf 87971265249306) (lf 59930162520133) (lf 59930162520133)) (lf 3522841)) (node (node (lf 18144022470681) (lf 878307492533633076) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341871) (lf 8412724189696705167388) (lf 8523341871) (lf 8523341871)) (node (lf 139104396091565) (lf 6051225691885624573972) (lf 139104396091565) (lf 139104396091565)) (lf 3342667))) (node (node (node (lf 1335435) (lf 107214061830190) (lf 1335435) (lf 1335435)) (node (lf 101166412513444) (lf 1080989267981631588) (lf 101166412513444) (lf 101166412513444)) (node (lf 5839167571) (lf 9298276029010826690656) (lf 5839167571) (lf 5839167571)) (lf 1040503)) (node (node (lf 83418980732527781374738436) (lf 954848892238331932) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93091568007182266614972436) (lf 864790094165835828) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8389402653) (lf 135802303053884) (lf 8389402653) (lf 8389402653)) (lf 70927023841345)) (node (node (lf 4093878299) (lf 1134999474403246120) (lf 4093878299) (lf 4093878299)) (node (lf 35738222026797) (lf 8264852999531353325596) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892455) (lf 10738466848) (lf 1892455) (lf 1892455)) (lf 3309861)) (node (node (lf 106113677910169) (lf 864793392365174842) (lf 106113677910169) (lf 106113677910169)) (node (lf 8657575969) (lf 8264952079822667284510) (lf 8657575969) (lf 8657575969)) (node (lf 110621361578709332567638062) (lf 8781650059574266019860) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3342685))) (node (node (node (lf 1543577607) (lf 136349106659448) (lf 1543577607) (lf 1543577607)) (node (lf 7315365933) (lf 1144050654123114616) (lf 7315365933) (lf 7315365933)) (node (lf 52232641372183) (lf 12013649934) (lf 52232641372183) (lf 52232641372183)) (lf 8523849851)) (node (node (lf 5838675991) (lf 1144021518205829148) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123072213014) (lf 1144019868133081152) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123710025162911) (lf 14898937864) (lf 123710025162911) (lf 123710025162911)) (lf 70926084087873)) (node (node (lf 18144022454287) (lf 1026927928967725100) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714830349899516968988) (lf 9371720694350722990108) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1974501) (lf 14898937924) (lf 1974501) (lf 1974501)) (lf 3506485)) (node (node (lf 8265006124671624773784) (lf 963875882702389312) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1459212463387459588) (lf 9298167911833444024360) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7584211053) (lf 846766894463025188) (lf 7584211053) (lf 7584211053)) (lf 3178861))) (node (node (node (lf 1216014783430647814) (lf 878300893584719896) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 131404458745999) (lf 963856091828633628) (lf 131404458745999) (lf 131404458745999)) (node (lf 1843413) (lf 1466438) (lf 1843413) (lf 1843413)) (lf 70926889607277)) (node (node (lf 10330428900450345598996) (lf 1008893187278503966) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3825639449) (lf 1135043455203901560) (lf 3825639449) (lf 3825639449)) (node (lf 6510338081) (lf 9530114062) (lf 6510338081) (lf 6510338081)) (lf 3227913)) (node (node (lf 88521357582479) (lf 954870335063883822) (lf 88521357582479) (lf 88521357582479)) (node (lf 103915996946589) (lf 9297969746852769595420) (lf 103915996946589) (lf 103915996946589)) (node (lf 909419) (lf 130857722298476) (lf 909419) (lf 909419)) (lf 3522881)) (node (node (lf 88255274378863047984037892) (lf 1008922874092453972) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1925325) (lf 8486511175887282241582) (lf 1925325) (lf 1925325)) (lf 2056437) (lf 3506547)))) (node (node (node (node (lf 548899) (lf 131950724382787) (lf 548899) (lf 548899)) (node (lf 15503581351) (lf 1144031966183538774) (lf 15503581351) (lf 15503581351)) (node (lf 5302181903) (lf 9150666030031676768320) (lf 5302181903) (lf 5302181903)) (lf 16980582645)) (node (node (lf 82814444134824463330082835) (lf 756690508633669660) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1466419) (lf 783720902826508332) (lf 1466419) (lf 1466419)) (node (lf 16846151899) (lf 1071955127135223822) (lf 16846151899) (lf 16846151899)) (lf 115457138711704186634747966)) (node (node (lf 102815008792731) (lf 954855489308098600) (lf 102815008792731) (lf 102815008792731)) (node (lf 8254873627) (lf 8412553050711841521688) (lf 8254873627) (lf 8254873627)) (node (lf 64328208785445) (lf 10335420442) (lf 64328208785445) (lf 64328208785445)) (lf 3293467)) (node (node (lf 53328528793625) (lf 1008913530995081268) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114341567) (lf 9298167905236374257692) (lf 17114341567) (lf 17114341567)) (node (lf 9298240007368016167116) (lf 8191048004439824875540) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3293521))) (node (node (node (lf 1597603) (lf 107214867136570) (lf 1597603) (lf 1597603)) (node (lf 1342130966965370924) (lf 1144039659006836836) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 8043744303020015894674) (lf 9372081028500401651824) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2089207)) (node (node (lf 99516339658901) (lf 1008892087766876188) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702591025317) (lf 864793392700719162) (lf 134702591025317) (lf 134702591025317)) (node (lf 1567320846489042972) (lf 12013142086) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 70927023743073)) (node (node (lf 10478020867438799962132) (lf 878297596391964716) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 33539064504349) (lf 6420223628153316507676) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040911075) (lf 11006509092) (lf 16040911075) (lf 16040911075)) (lf 3195179)) (node (node (lf 123708011454623) (lf 1008913531397734458) (lf 123708011454623) (lf 123708011454623)) (node (lf 869299194305118368) (lf 8486340030305348829214) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 140203907735759) (lf 738675006653104154) (lf 140203907735759) (lf 140203907735759)) (lf 3539297))) (node (node (node (lf 4764852231) (lf 139647641542782) (lf 4764852231) (lf 4764852231)) (node (lf 15839232173) (lf 702645114417414168) (lf 15839232173) (lf 15839232173)) (node (lf 14967038103) (lf 12013797408) (lf 14967038103) (lf 14967038103)) (lf 8523833403)) (node (node (lf 5838659591) (lf 878296495940796446) (lf 5838659591) (lf 5838659591)) (node (lf 1515671) (lf 1117010364996714582) (lf 1515671) (lf 1515671)) (node (lf 140202699612319) (lf 738671705165299720) (lf 140202699612319) (lf 140202699612319)) (lf 3162371)) (node (node (lf 52229017165839) (lf 1116987274916986924) (lf 52229017165839) (lf 52229017165839)) (node (lf 139101174472891) (lf 7895990175650529263644) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876137) (lf 655430) (lf 1876137) (lf 1876137)) (lf 3424567)) (node (node (lf 1335331) (lf 1026926277485690944) (lf 1335331) (lf 1335331)) (node (lf 12027664488512300269574) (lf 8855401020266358947884) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 70926084186193) (lf 1062939679261229092) (lf 70926084186193) (lf 70926084186193)) (lf 3309933))) (node (node (node (lf 96217938927759) (lf 954846693215076376) (lf 96217938927759) (lf 96217938927759)) (node (lf 130854635823246) (lf 1080949682140479516) (lf 130854635823246) (lf 130854635823246)) (node (lf 1745049) (lf 1466448) (lf 1745049) (lf 1745049)) (lf 8658067565)) (node (node (lf 88520954929301) (lf 1080971123556745246) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120705081) (lf 6862891440528599253016) (lf 8120705081) (lf 8120705081)) (node (lf 8657838161) (lf 9530507278) (lf 8657838161) (lf 8657838161)) (lf 3162383)) (node (node (lf 87421577519247) (lf 1026927929101942830) (lf 87421577519247) (lf 87421577519247)) (node (lf 7084401006900703232156) (lf 8412553052910864777244) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16846266603) (lf 6051198666989325418510) (lf 16846266603) (lf 16846266603)) (lf 3227973)) (node (node (lf 99517413499013) (lf 1035944475614822484) (lf 99517413499013) (lf 99517413499013)) (node (lf 1925327) (lf 8486340042399976734772) (lf 1925327) (lf 1925327)) (lf 2056419) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 107212853870620) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 1080987068958376032) (lf 2751782949) (lf 2751782949)) (node (lf 16040845519) (lf 9372062987713613070400) (lf 16040845519) (lf 16040845519)) (lf 16980549845)) (node (node (lf 10403111059) (lf 783712106397941788) (lf 10403111059) (lf 10403111059)) (node (lf 417811) (lf 1080958478233501740) (lf 417811) (lf 417811)) (node (lf 1126021967331868826) (lf 1112479277846396948) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 140203773386943)) (node (node (lf 8043618171440365453450) (lf 1008913530189774888) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001528610971) (lf 9297996766251510611992) (lf 138001528610971) (lf 138001528610971)) (node (lf 13134604253569890156580) (lf 90170691190816) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3408159)) (node (node (lf 10625756950164884652056) (lf 1080962875944468532) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819226783) (lf 9150620974244193681436) (lf 12819226783) (lf 12819226783)) (node (lf 9298226494919463764140) (lf 6936714443421567451156) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3424599))) (node (node (node (lf 2483101701) (lf 116561319952468) (lf 2483101701) (lf 2483101701)) (node (lf 368677) (lf 1144040762276560998) (lf 368677) (lf 368677)) (node (lf 5704818709) (lf 417800) (lf 5704818709) (lf 5704818709)) (lf 1693423836756623476)) (node (node (lf 6641530511650192507012) (lf 1035935127148740636) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702322458773) (lf 1135009370343440442) (lf 134702322458773) (lf 134702322458773)) (node (lf 69825498701911) (lf 9932275720) (lf 69825498701911) (lf 69825498701911)) (lf 70926889590881)) (node (node (lf 103914654638229) (lf 864785695783780396) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570860061) (lf 8264898035527627112476) (lf 68723570860061) (lf 68723570860061)) (node (lf 15504023721) (lf 12617023548) (lf 15504023721) (lf 15504023721)) (lf 3178801)) (node (node (lf 123705863938193) (lf 1116994971498381370) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115624272032) (lf 8486511167091189219358) (lf 106115624272032) (lf 106115624272032)) (node (lf 9372026984762366017710) (lf 84667764621338) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3457381))) (node (node (node (lf 1188963496369373188) (lf 711652313336627224) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 909359) (lf 711654512695427100) (lf 909359) (lf 909359)) (node (lf 1761493) (lf 12013830180) (lf 1761493) (lf 1761493)) (lf 16980599003)) (node (node (lf 10671546503) (lf 837756401438113822) (lf 10671546503) (lf 10671546503)) (node (lf 1564839) (lf 1035951069262037088) (lf 1564839) (lf 1564839)) (node (lf 8265145767599913156766) (lf 1071946878649925640) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3326211)) (node (node (lf 52228882915343) (lf 1144008872681259052) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021037) (lf 9297942725255005323292) (lf 139100906021037) (lf 139100906021037)) (node (lf 2039977) (lf 1048646) (lf 2039977) (lf 2039977)) (lf 3359035)) (node (node (lf 11208532131) (lf 1080969473014235200) (lf 11208532131) (lf 11208532131)) (node (lf 876623) (lf 9371954890327439704108) (lf 876623) (lf 876623)) (node (lf 16175194349) (lf 8781650068370359042084) (lf 16175194349) (lf 16175194349)) (lf 3260783))) (node (node (node (lf 7600770206283894702214) (lf 1008913529116033048) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4362461225) (lf 864777999537930270) (lf 4362461225) (lf 4362461225)) (node (lf 16711950489) (lf 15838576691) (lf 16711950489) (lf 16711950489)) (lf 8389566525)) (node (node (lf 10805780629) (lf 1135014319085289502) (lf 10805780629) (lf 10805780629)) (node (lf 12953526453) (lf 9297861658262689251352) (lf 12953526453) (lf 12953526453)) (node (lf 12987084341976450596896) (lf 103364025614356) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3293455)) (node (node (lf 122606218043535) (lf 1080971124630487086) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564735) (lf 9371783744745506291740) (lf 1564735) (lf 1564735)) (node (lf 68727060930667) (lf 6936669404126758780942) (lf 68727060930667) (lf 68727060930667)) (lf 3162439)) (node (node (lf 8412490009117514285188) (lf 1117009268907638868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925339) (lf 9298276004821570879540) (lf 1925339) (lf 1925339)) (lf 9224480056518695862450) (lf 3506553)))) (node (node (node (node (lf 1204359) (lf 107213659177000) (lf 1204359) (lf 1204359)) (node (lf 3825541129) (lf 1135030264486920288) (lf 3825541129) (lf 3825541129)) (node (lf 184724396580942) (lf 8855464099248444571744) (lf 184724396580942) (lf 184724396580942)) (lf 16443416757)) (node (node (lf 29139004497941) (lf 837755301926486044) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466515) (lf 1035923581471342638) (lf 1466515) (lf 1466515)) (node (lf 6107602973) (lf 1112479278651703328) (lf 6107602973) (lf 6107602973)) (lf 1148553160883421374)) (node (node (lf 33537319477275) (lf 1035935127954047016) (lf 33537319477275) (lf 33537319477275)) (node (lf 1126003273486450842) (lf 9298194924635115274264) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16443613413) (lf 10738073632) (lf 16443613413) (lf 16443613413)) (lf 3211553)) (node (node (lf 88521357631633) (lf 1135006071473012788) (lf 88521357631633) (lf 88521357631633)) (node (lf 4362592289) (lf 9372062967922403770396) (lf 4362592289) (lf 4362592289)) (node (lf 69826572574767) (lf 8191093040436098662420) (lf 69826572574767) (lf 69826572574767)) (lf 3178845))) (node (node (node (lf 11074183301) (lf 125357412974692) (lf 11074183301) (lf 11074183301)) (node (lf 7315234853) (lf 1135039060579942512) (lf 7315234853) (lf 7315234853)) (node (lf 16443416725) (lf 98416222961672) (lf 16443416725) (lf 16443416725)) (lf 2040053)) (node (node (lf 7822230220957683957892) (lf 1116999920441557020) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857884217955877012) (lf 1026926277821235264) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825364418591) (lf 12616957960) (lf 69825364418591) (lf 69825364418591)) (lf 70926889394241)) (node (node (lf 103364831715482) (lf 963877534184423468) (lf 103364831715482) (lf 103364831715482)) (node (lf 68723839311901) (lf 7822194192156302082076) (lf 68723839311901) (lf 68723839311901)) (node (lf 2040039) (lf 129754989428796) (lf 2040039) (lf 2040039)) (lf 3375413)) (node (node (lf 123708011454617) (lf 1144016569262653498) (lf 123708011454617) (lf 123708011454617)) (node (lf 581699) (lf 8486340035802906968104) (lf 581699) (lf 581699)) (node (lf 9372022478413690945710) (lf 87966299504672) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3424615))) (node (node (node (lf 1171595) (lf 878296495538143256) (lf 1171595) (lf 1171595)) (node (lf 3154436111) (lf 810733704497758236) (lf 3154436111) (lf 3154436111)) (node (lf 15101255833) (lf 16577429564) (lf 15101255833) (lf 15101255833)) (lf 17114816699)) (node (node (lf 18143619768329) (lf 954849991749959710) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361316282518) (lf 1144037460319125600) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371950412022486253726) (lf 87970459942926) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3547567)) (node (node (lf 88521357615255) (lf 837765197531136046) (lf 88521357615255) (lf 88521357615255)) (node (lf 139101174472885) (lf 8264952078723155656732) (lf 139101174472885) (lf 139101174472885)) (node (lf 8255283307) (lf 1048656) (lf 8255283307) (lf 8255283307)) (lf 3178813)) (node (node (lf 55528357437477) (lf 1135012668542779456) (lf 55528357437477) (lf 55528357437477)) (node (lf 1486246157188972610) (lf 8486313017503677579310) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1007699) (lf 130849266335812) (lf 1007699) (lf 1007699)) (lf 3482023))) (node (node (node (lf 10738606222) (lf 1116976279800709144) (lf 10738606222) (lf 10738606222)) (node (lf 7583670313) (lf 1134993977180651550) (lf 7583670313) (lf 7583670313)) (node (lf 778331) (lf 15972810803) (lf 778331) (lf 778331)) (lf 139104664527037)) (node (node (lf 1269787) (lf 783718703467708456) (lf 1269787) (lf 1269787)) (node (lf 12953526441) (lf 6862945483724127797272) (lf 12953526441) (lf 12953526441)) (node (lf 6913040483) (lf 122055723565076) (lf 6913040483) (lf 6913040483)) (lf 3375385)) (node (node (lf 8191210140627843104918) (lf 1144021519413788718) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341807) (lf 8412670146501176623132) (lf 4228341807) (lf 4228341807)) (node (lf 13429788193594314407980) (lf 8781343811501069385742) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3195211)) (node (node (lf 1368103) (lf 1144030866671910996) (lf 1368103) (lf 1368103)) (node (lf 1933517) (lf 8486529196882861523002) (lf 1933517) (lf 1933517)) (lf 8121131093) (lf 3375485))))) (node (node (node (node (node (lf 286727) (lf 3441023) (lf 286727) (lf 286727)) (node (lf 15503532199) (lf 1117010368419266646) (lf 15503532199) (lf 15503532199)) (node (lf 5436465167) (lf 9150593972437638709312) (lf 5436465167) (lf 5436465167)) (lf 7852564565)) (node (node (lf 1204243) (lf 1144021517937393688) (lf 1204243) (lf 1204243)) (node (lf 1369155862459154472) (lf 963862688898400296) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 8255168603) (lf 1048695) (lf 8255168603) (lf 8255168603)) (lf 139104597409980)) (node (node (lf 10404369013426501156891) (lf 878304193193394216) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1531963) (lf 9150395792063801491480) (lf 1531963) (lf 1531963)) (node (lf 55531981545509) (lf 103364428267546) (lf 55531981545509) (lf 55531981545509)) (lf 3162395)) (node (node (lf 35736342749213) (lf 954862086377865268) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575611) (lf 8486511165991677591580) (lf 12953575611) (lf 12953575611)) (node (lf 132507057627309) (lf 6936669407425293664276) (lf 132507057627309) (lf 132507057627309)) (lf 3178833))) (node (node (node (lf 1597579) (lf 98965711314996) (lf 1597579) (lf 1597579)) (node (lf 3959808045) (lf 1117018061242564708) (lf 3959808045) (lf 3959808045)) (node (lf 6107603027) (lf 9372063005305799114848) (lf 6107603027) (lf 6107603027)) (lf 974951)) (node (node (lf 83418980840616371454885892) (lf 954870333855924252) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916265447589) (lf 1008905282241953844) (lf 103916265447589) (lf 103916265447589)) (node (lf 8389304349) (lf 12013142084) (lf 8389304349) (lf 8389304349)) (lf 70927023808625)) (node (node (lf 2214830101) (lf 1135014319756378152) (lf 2214830101) (lf 2214830101)) (node (lf 35738222026781) (lf 8412426952121298173980) (lf 35738222026781) (lf 35738222026781)) (node (lf 61029808365639) (lf 103365099356196) (lf 61029808365639) (lf 61029808365639)) (lf 3375401)) (node (node (lf 123705863954585) (lf 878307492936286266) (lf 123705863954585) (lf 123705863954585)) (node (lf 96718788228421268288241696) (lf 8486313008707584557086) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 110621361578709332299202606) (lf 720660608143589402) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3162463))) (node (node (node (lf 2617319431) (lf 136352529252472) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884133) (lf 1144050657881211000) (lf 130304812884133) (lf 130304812884133)) (node (lf 12618104422856248672278) (lf 12013699092) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8389615707)) (node (node (lf 5838659603) (lf 756691608145297438) (lf 5838659603) (lf 5838659603)) (node (lf 1515699) (lf 1008922874427998292) (lf 1515699) (lf 1515699)) (node (lf 140202833862863) (lf 15838576648) (lf 140202833862863) (lf 140202833862863)) (lf 116061638510497148122693696)) (node (node (lf 52229017165851) (lf 1035935128222482476) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187765) (lf 6862972507520915324956) (lf 106115557187765) (lf 106115557187765)) (node (lf 16175112361) (lf 15838576708) (lf 16175112361) (lf 16175112361)) (lf 3522869)) (node (node (lf 8265006124671624773776) (lf 963877535526600768) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1459221259480481796) (lf 9150449846254446313516) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 70926084202577) (lf 90164651655204) (lf 70926084202577) (lf 70926084202577)) (lf 3195245))) (node (node (node (lf 1216014783430770703) (lf 837753102903230488) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 104465350049934) (lf 1008892088102420508) (lf 104465350049934) (lf 104465350049934)) (node (lf 16711950549) (lf 974918) (lf 16711950549) (lf 16711950549)) (lf 8389615725)) (node (node (lf 10330428896601853558792) (lf 1008913529518686238) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8120639541) (lf 1144050654458658936) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329681) (lf 122055320911886) (lf 70925010329681) (lf 70925010329681)) (lf 3260681)) (node (node (lf 122606352326807) (lf 963877534318641198) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100905971885) (lf 7084387479601361141788) (lf 139100905971885) (lf 139100905971885)) (node (lf 1007723) (lf 15838740588) (lf 1007723) (lf 1007723)) (lf 3547567)) (node (node (lf 99517413499043) (lf 1008922877850550356) (lf 99517413499043) (lf 99517413499043)) (node (lf 1679499) (lf 9298167915131978907694) (lf 1679499) (lf 1679499)) (lf 2007251) (lf 3539315)))) (node (node (node (node (lf 9518817198302440767492) (lf 83572548526104) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15503515783) (lf 1026943869671735392) (lf 15503515783) (lf 15503515783)) (node (lf 7449862223) (lf 9298239982621621616704) (lf 7449862223) (lf 7449862223)) (lf 16712114389)) (node (node (lf 10134659219) (lf 878294296783290396) (lf 10134659219) (lf 10134659219)) (node (lf 434227) (lf 810742500590780460) (lf 434227) (lf 434227)) (node (lf 14967070875) (lf 806229005626982420) (lf 14967070875) (lf 14967070875)) (lf 115457138711704186634616894)) (node (node (lf 6862900449933387776138) (lf 954870334661230632) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 94905178124558541550665754) (lf 8486340027006813945880) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13134604257418382426180) (lf 122056126218266) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3326235)) (node (node (lf 35736342732825) (lf 1026919680415924276) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819325103) (lf 9371954881531346681884) (lf 12819325103) (lf 12819325103)) (node (lf 9298240007368016167084) (lf 8781343814799604269076) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342673))) (node (node (node (lf 7158066364012550996100) (lf 105562781081664) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342130966965354530) (lf 1144039662764933220) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1744981) (lf 9372081032898448162936) (lf 1744981) (lf 1744981)) (lf 2023655)) (node (node (lf 99516071190661) (lf 1008913529384468508) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915996881045) (lf 1008908580776837178) (lf 103915996881045) (lf 103915996881045)) (node (lf 1567320846086340636) (lf 129754385449040) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 70927023743041)) (node (node (lf 88521223397525) (lf 810742500255236140) (lf 88521223397525) (lf 88521223397525)) (node (lf 68723570860085) (lf 6862945485923151052828) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040911015) (lf 129753378816036) (lf 16040911015) (lf 16040911015)) (lf 3244331)) (node (node (lf 106113677893785) (lf 1035930178205564986) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115624304824) (lf 9150422816960100646942) (lf 106115624304824) (lf 106115624304824)) (node (lf 140203907735727) (lf 8707601877799440515098) (lf 140203907735727) (lf 140203907735727)) (lf 3375461))) (node (node (node (lf 10134610055) (lf 139651064135806) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 774702708455473176) (lf 1433647) (lf 1433647)) (node (lf 122609976631447) (lf 10738393120) (lf 122609976631447) (lf 122609976631447)) (lf 8255266875)) (node (node (lf 10268893331) (lf 878297595452440606) (lf 10268893331) (lf 10268893331)) (node (lf 2023609) (lf 1135024763506229334) (lf 2023609) (lf 2023609)) (node (lf 140202699579599) (lf 1062930883167813640) (lf 140202699579599) (lf 140202699579599)) (lf 3187075)) (node (node (lf 52231030448159) (lf 1116999921515298860) (lf 52231030448159) (lf 52231030448159)) (node (lf 103916399665325) (lf 8264925057125391384604) (lf 103916399665325) (lf 103916399665325)) (node (lf 2040049) (lf 14898937926) (lf 2040049) (lf 2040049)) (lf 3473719)) (node (node (lf 303139) (lf 1026927930309902400) (lf 303139) (lf 303139)) (node (lf 12027736546106338197510) (lf 8855446056262632734764) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8657969261) (lf 1071946878650187812) (lf 8657969261) (lf 8657969261)) (lf 3342701))) (node (node (node (lf 113811198713999) (lf 954870333587488792) (lf 113811198713999) (lf 113811198713999)) (node (lf 1071961176664227982) (lf 1116978479159509020) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711852185) (lf 974928) (lf 16711852185) (lf 16711852185)) (lf 70926889492541)) (node (node (lf 10268893333) (lf 1116979578335592478) (lf 10268893333) (lf 10268893333)) (node (lf 3825541145) (lf 8264843990133075312664) (lf 3825541145) (lf 3825541145)) (node (lf 6510223393) (lf 84672327663636) (lf 6510223393) (lf 6510223393)) (lf 3211535)) (node (node (lf 122606218076311) (lf 1035923581135798318) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298023808194401697948) (lf 8486340029205837201436) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16040943843) (lf 8707529813608332689422) (lf 16040943843) (lf 16040943843)) (lf 3260741)) (node (node (lf 125906229502117) (lf 1080980468130512980) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695883) (lf 9150422829054728552500) (lf 1695883) (lf 1695883)) (lf 2056403) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 86871083409438) (lf 1335429) (lf 1335429)) (node (lf 2751782921) (lf 1117015862219309152) (lf 2751782921) (lf 2751782921)) (node (lf 14966972559) (lf 9372081002112122585152) (lf 14966972559) (lf 14966972559)) (lf 16980549813)) (node (node (lf 14161207443) (lf 878297595318222876) (lf 14161207443) (lf 14161207443)) (node (lf 1482931) (lf 1116987275252531244) (lf 1482931) (lf 1482931)) (node (lf 6510305365) (lf 98416223354900) (lf 6510305365) (lf 6510305365)) (lf 1148555360443678942)) (node (node (lf 8043618172539877081226) (lf 1026913083346157608) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855787295844221082) (lf 8486511163792654336024) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 13134604257418382180388) (lf 103364830920736) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3440927)) (node (node (lf 10625756967207516225564) (lf 1080971125033140276) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325167) (lf 9298194926834138529820) (lf 17114325167) (lf 17114325167)) (node (lf 9298240007367613317292) (lf 738671707312914452) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3473751))) (node (node (node (lf 4630585349) (lf 117660831580246) (lf 4630585349) (lf 4630585349)) (node (lf 499757) (lf 1117024658312331376) (lf 499757) (lf 499757)) (node (lf 7852433429) (lf 1466376) (lf 7852433429) (lf 7852433429)) (lf 13872528070710259515448)) (node (node (lf 7822122132367603810436) (lf 1080949681804935196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857885867424759972) (lf 954868683783176256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332690001951) (lf 10334978056) (lf 53332690001951) (lf 53332690001951)) (lf 70926889590849)) (node (node (lf 846764701413228692) (lf 878307491996762156) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 35738221977645) (lf 9150341751067296202780) (lf 35738221977645) (lf 35738221977645)) (node (lf 16712081639) (lf 12617039932) (lf 16712081639) (lf 16712081639)) (lf 3211569)) (node (node (lf 123708011454621) (lf 1116999922454822970) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115490054304) (lf 9150593953745941037086) (lf 106115490054304) (lf 106115490054304)) (node (lf 8855513644349823500462) (lf 1062934181703188506) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539301))) (node (node (node (lf 1188972292462395396) (lf 756688309610414104) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3154436111) (lf 756690508969213980) (lf 3154436111) (lf 3154436111)) (node (lf 14430150809) (lf 11006828580) (lf 14430150809) (lf 14430150809)) (lf 16980598971)) (node (node (lf 14429708439) (lf 878304192522305566) (lf 14429708439) (lf 14429708439)) (node (lf 1564823) (lf 1080987065535823968) (lf 1564823) (lf 1564823)) (node (lf 9371954918371161194654) (lf 103358656905224) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3416479)) (node (node (lf 52228882882575) (lf 1144021519279570988) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100906021021) (lf 9371729701549977747484) (lf 139100906021021) (lf 139100906021021)) (node (lf 1117024664420122792) (lf 14898937936) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3391803)) (node (node (lf 15235063971) (lf 1080971125838446656) (lf 15235063971) (lf 15235063971)) (node (lf 745539) (lf 9150666019036560490540) (lf 745539) (lf 745539)) (node (lf 16175186156) (lf 999889285820432420) (lf 16175186156) (lf 16175186156)) (lf 3285391))) (node (node (node (lf 7600842263877932630150) (lf 1035935126880305176) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583686697) (lf 963857191340261406) (lf 7583686697) (lf 7583686697)) (node (lf 2039961) (lf 15839158380) (lf 2039961) (lf 2039961)) (lf 8389500989)) (node (node (lf 12416393365) (lf 1144021518340046878) (lf 12416393365) (lf 12416393365)) (node (lf 12416622761) (lf 6862900447727854010392) (lf 12416622761) (lf 12416622761)) (node (lf 15101321377) (lf 9932668948) (lf 15101321377) (lf 15101321377)) (lf 3326223)) (node (node (lf 122608365592719) (lf 1116999921649516590) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592315) (lf 8855301932278463594524) (lf 4362592315) (lf 4362592315)) (node (lf 62129722662957) (lf 693632412638461966) (lf 62129722662957) (lf 62129722662957)) (lf 3211591)) (node (node (lf 8412526037914533249156) (lf 1135023663659057236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794187) (lf 8855301948771138011194) (lf 1794187) (lf 1794187)) (lf 2007157) (lf 3539321)))) (node (node (node (node (lf 1335431) (lf 94567664803884) (lf 1335431) (lf 1335431)) (node (lf 10920724715757726105608) (lf 1144037459983581280) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 184725470322766) (lf 9150666047623862812768) (lf 184725470322766) (lf 184725470322766)) (lf 9298276040562678857908)) (node (node (lf 46731190542357) (lf 878304192388087836) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 1080959577745129518) (lf 1482805) (lf 1482805)) (node (lf 8389353501) (lf 98417297096740) (lf 8389353501) (lf 8389353501)) (lf 70927023841401)) (node (node (lf 2214830107) (lf 1080956278874701864) (lf 2214830107) (lf 2214830107)) (node (lf 1126004372998078618) (lf 6420178592157042720796) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906676901) (lf 122056528871456) (lf 15906676901) (lf 15906676901)) (lf 3277089)) (node (node (lf 106113677910173) (lf 1135014320561684532) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362575905) (lf 9372080982320913285148) (lf 4362575905) (lf 4362575905)) (node (lf 69826438291503) (lf 8707601874500905631764) (lf 69826438291503) (lf 69826438291503)) (lf 3195229))) (node (node (node (lf 11007066245) (lf 126456924602470) (lf 11007066245) (lf 11007066245)) (node (lf 7315365933) (lf 1144046256076603504) (lf 7315365933) (lf 7315365933)) (node (lf 134154714497172) (lf 12013043720) (lf 134154714497172) (lf 134154714497172)) (lf 16712114361)) (node (node (lf 7822230220957885309060) (lf 1134992877333479452) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 466967) (lf 1080969473349779520) (lf 466967) (lf 466967)) (node (lf 105785658228184424664121374) (lf 557064) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926621089889)) (node (node (lf 103364630364308) (lf 1008900883859898412) (lf 103364630364308) (lf 103364630364308)) (node (lf 68723570810909) (lf 8264916049926136627228) (lf 68723570810909) (lf 68723570810909)) (node (lf 16711999657) (lf 12617515068) (lf 16711999657) (lf 16711999657)) (lf 3391797)) (node (node (lf 123708011454609) (lf 1144021520219095098) (lf 123708011454609) (lf 123708011454609)) (node (lf 1728707) (lf 8265096200508301541416) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 999887084515360800) (lf 1974385) (lf 1974385)) (lf 3457383))) (node (node (node (lf 1269899) (lf 783709907374686232) (lf 1269899) (lf 1269899)) (node (lf 7449468943) (lf 837755302262030364) (lf 7449468943) (lf 7449468943)) (node (lf 2040023) (lf 1466436) (lf 2040023) (lf 2040023)) (lf 16846250171)) (node (node (lf 18143619751945) (lf 954870333990141982) (lf 18143619751945) (lf 18143619751945)) (node (lf 1515577) (lf 1117024658647875696) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 90169483231246) (lf 1843297) (lf 1843297)) (lf 3383707)) (node (node (lf 88521357615247) (lf 878304193596047406) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557073053) (lf 8412526031313100505116) (lf 106115557073053) (lf 106115557073053)) (node (lf 893035) (lf 129757271130206) (lf 893035) (lf 893035)) (lf 3195197)) (node (node (lf 55528894308389) (lf 1135014321366990912) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695949) (lf 9150422825756193669166) (lf 1695949) (lf 1695949)) (node (lf 811091) (lf 1071986461069115460) (lf 811091) (lf 811091)) (lf 3359091))) (node (node (node (lf 1187982) (lf 1116999920173121560) (lf 1187982) (lf 1187982)) (node (lf 7583834157) (lf 1144001176435408926) (lf 7583834157) (lf 7583834157)) (node (lf 745555) (lf 15973376110) (lf 745555) (lf 745555)) (lf 139105000128748)) (node (node (lf 32437673631771) (lf 878297596123529256) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526425) (lf 8855211858086892765208) (lf 12953526425) (lf 12953526425)) (node (lf 7181475939) (lf 129752305074196) (lf 7181475939) (lf 7181475939)) (lf 3408153)) (node (node (lf 8191210140627843104910) (lf 837768496066019380) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341791) (lf 8855392004271011168284) (lf 4228341791) (lf 4228341791)) (node (lf 13429788193594314358828) (lf 738668408778031118) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3244363)) (node (node (lf 3154452519) (lf 1008923973604081750) (lf 3154452519) (lf 3154452519)) (node (lf 1695823) (lf 9150620990736868098106) (lf 1695823) (lf 1695823)) (lf 8121131061) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p25631 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c35486bf066218cc01180131d0224d44ea890913c2161417886510d0a19fc1b58e950c2a02d423c8d831c860712198ce3906623ab44ff8a2d93c21b0c50f49ff866213ec489827b13911fbe3f887ee93a30cdc74344fb9c723a04119805f0d7e1b0c4ea890909f6260c743832106560c744d244fb85e21944316862307ee0fbc14b86170cfe15cc2c08e3f139a17ec31c87ed0dae1ec428884fb09fa17d44e885a90d321a5c4dcc39908921352198ce39145a3a3419883211d163afc1a389b891cb031406189ff1c86239275fceb9143e1a7c50d4eb98d6a1aa452449b99d6a3ae435a89b91d56089c4bc4eab80ba3aaa75cc05d1356089c75589689d6f009400d85a90b5e084275aceb514261ad451d4eb58d661afc50d4e8f93721acc4d84a2d9c720cc41908233004a004c1b1835d069a07c45168eb51d1e3a1c4bf4eb58026008c05a8ea11d6a1aa44398ea913153ad644289a11d5302740ed8cf29d4322b435488c29d1f18b41c686510d323a1c4c586bf1d1e2652516ce3906620d3448986bf0d5224a41c686511d510cc6119805f004a004c7528eb50d7e1ad43548eb9145a249448289290d0e194475e85810d0604fc0fa89170c2e2234480833103c2349a516c2331d6a1afc35a86a91d723a9451689b9137a0e347504a2d84663ad435f86b50d523ae401280131d7e28b41c68ea1117e0cc41d782f503e23adc7444ea18c5a1a1c3288ea0945b08cc01280131186292419886870b0207d451681dd1a4d3afe02f813d0366213402f813d036604fc4248ebd8046004c32886830c2a185c05d4eb987f20f9c51f8a3b0d0e19442c886130d053ad61d98eb51d713aee50986a7143d3ae675289ab115a0cc475c82f5075e0e2411389689d73244c1198025002607c44c58eb783b6349a749c36306d63a4a75ac1b310713ace72287f4857b0a5c15e4eb1904e20ac757c32b1d0d3ab635486ab13913aae2d7826a9d53241448f89290c5a1a642d78ea7844e23f2752c05f1ceb0a6473a4ea380be2674524832b071a0edc4dc4ea18baa1a6274fc025002609242c481f69d3b28fc74d89549d330a5c17a82b89cff3a6473f4e9b8b0a093274cc6bf0d521b0c4f0893513aa19442c286809d2f16043404d838642017c02e8983126a278443488a1051e17fc1aa809d032226941518d830e7e03fc36b88d90dfe0e640bc80c101c93a561ae83671d2724d4361893e9d233a1c4c54e8f8b5e089c4ac4e8d92261ad44924e8b9d0e3a264c586b513393a1e1788623051e17fc0ed8e858c720a84741ce6b0fd93a0673f8a1b0d6e272273fc6b50d8627726c8c93f0d6a25420bfc1db1b2105ee0bd82d702fd39f60918d049c8f017c72340cf8c5a033a724c05f0272392445d4e7b8bda19fa721c3991c8539e630b86828ecb1b743b24e4980be128c50b84731c9221f273bc38d07691c063f887009ceb0e1c18b4e738c3a0d743414e4380be017406b8e429ce30bd430e8297004a004c1ae82b70d0e16042c281f48f2f1e5c3dfc7dd0f7d39be73680e48fbf1b7c3ef85e09cdb1bfc735c7ff0e7d39a616682c900be01740bc84f70301399e32e869a9ccb1b7c3a482c49cc7200c3dc4e5589da366a725c02500361a6434d85af0b5211347254e5381ca38161628e050df938e671c8e371035033e1c68651019e1a6a71cce391ca6395452286ad0d5e285c4ec88451cc3017472fc1bf0101397636286ad13c1396e1b1813c9cab017403f884d0d5a11c441c4e539c7216fc1fc83e700ba394c1c68e5500fe211441c86410c7a152435c83af10920d8432885910cfd39662f882dc819f0fdc1f7805f00ba009c012801b0026135406781a502f1395e0de8e109cab394c02e8e5700fa395272bc1bf1cab11c44224e539c72017403f8e51850220ba727c9d90d8a285a726c0d905b9392e10882dc9c93027c723ccef023e33c2722c6db0e05390e26881809be70a646f94e41853218b432e85f492870b442fa492f925e07740ed898e925f250c0ef892e9c7f27340ee89349c7b0a5c15b42bb852e0aea71dc6510cfd37ce32e8df29c7338cc2a7805d00fe211271bc05d00fd38ce02e8e329c6b1ee440186fc9c6701fc4204e318f72200c3934e2f8d622752716c8030f2109b6328869884d709ac16a826c9857075410846fb8fae1bea614c16102ba045414c83190bd60b72343c6870bca1a1218ec2990cae0c721dbc299062d0ece1db82c90765308e6058c230d82309a606cc0d18521a946154e2b871a1a6a3e4c7c90edb1fa43b64e2985aa0eba713c7f10e99033e06880cf09aa0fdc0174e2580ba01da711c7f90e5538863eb87a08e630eec285803b078d1b4e36987309c3f15a41fd47258ee21ea43924e1d891617d2396c7fb0e59386e12d80649bf337e43964e19891e0fea70bc03b1c2b086c02480569c27159412a822a9c230bfc1da4e0f888e17843c98e0d8ffe1f823bac7f90ee9382e2e2857a9c13157c2bd4e07858a1cf4702c8030e91380e02680649c030e643288df49bff01941ea822a8ddb1fe43764dfd8ff21c1a6fdc7091bf31fec3774df7884a111a6fac62d09921a6a6f9c393063d37c61c9865d063537be20c807a9bdb18b42d88deb841a14c26f4c4fd0a21379e170828f03c20cdc1504de58c4e18a460d4de389fa14a231ac6230c692c1e17082eb160d) (q (ReplayFast.packedGroup 6 0xdf4434885110463af2428c05f027222840c2882b9cfa391a411c86900be208c4c1836906a2228444e89a490470c840118013053e3a1c05a836b12691ee632880230026214449c882b0f721854739868311a20c841b18361016a208a428c651071a017c42d8ebd076204f434182f510a218544318e47014621b242dc32106ba0d8443188559d0e216a415c0c308ca1ee2411ca091d0e22423dcc6510c5a0e3434c859911e60bc4011801310560d8c1ae80b70e92208c14785ff141216c43dc88b290570e34328862300be3af41d8813d0d060bd42fb86390fd61b7c3c88749141222946fb88a89047017c09c835d11121d264c38e6911311b6602e86c11c6d1a16328862d1c561a6c1ba839307320e5c1be86d90d0a21a436088788db32424360891e8d0b030c17986850c2619fc2c486d90d8226c473089728db326944b0822712691a1631186d90d8226944b0868513991b6631189b112e6288c342c29103fe17ec745437d91b21b04475425d8ca218b401280230026097427b8e2b0d361a5c1ba839307320e5c2d48e3f0d0a360c1be86170c26231c46c88d511ba234405d88e903ee0c8c05089d103be232c6ca836b0b0a1b62342c85710d209d442f437d9c7e16640c186230046004c17980c31b06185c30980bb06fa23f4486891b122e2404050820309fa039471a852886fb009430b80130c2607dc2fb82f312b20df434286d9036a0dac758881e8db3092c1b6437d851e184c30b85f700be161433e892f027e0df404e8cf284bb194412e85f70bf617f433f858108ca27a21bec2f10c4622540ff8e8a84bb219c72686510c5a188c1be837507260e5c41186970966130c36c88571212241447e88c705e624e4148818b1c861c4c3a4815b04ba0b1236cc6510c5a0df4411869709860e5c1c9837510ce393431182f111c218e43f586df0e921b6442a885f10e207fc06582c48db3194431686970986393449c86d890471a5427c46d985e20e5c1ba862300ba18e43f586df0e920b140ff807d10450df64338e4d0ca218b431188f30d321a6c2cc85a90b5e12cc261882b05e624e436c837d11c30a444d2827512b91b6602f805d1212241447e88c712360a441bb818b04060b143a4874d0dbe1b6437e871701ca056404d80ff00fa04e440948679c9a16fc3288663071a3aac479886711c223e4753890491c318b471584c31d560e3447984b30d3216a4415893905e616641be828d051e27fc17a895886fb188c3dc896f135e07fc1be8e8a8f73188c10086390fd61b7c3a487910f720b1429485df088e26a41bf88e092b3188c4ac897f03fe0df41488e8a931f200c3f548678bee17ec2ff86830cfe0d742c0898e9057188c42b885510be219c43882f103fe0df414880cb058a1d243a886df0db61fac3cc86390bb6111a2f8c5f1105528ee3118a3a9cc3089c4a44e3780fa2102472c05d105e119422c807d138227140c181b5018a039404f88a0905738e471b88490d6e20ba394c7dd0e5117c6198805d0be220ac72f881e90570cc471c8e6111ca0cc44158e611d56208a415c3311cc220aa734c09f1c8d20ae1c688f3044e20aa726c05f00ba13240bd49ff8c5a008c00d86990d36392c75b84c91c9923ce02f88818532197418f45f18662008c009888106b20d7c05a85f110c621444078e4701461194436480f837e203a2f8c013004622041ac835f016a0d2419083311c720bcc2f88e8f052239a42ff8e93013a282415181bf0e7e1b5c3f6884113fe23ca749c8bf0d6622da734c99d0d6626522f8c01300460d641af80b506920e3402f8eab11e617c41da8e69111225fc4688899113b061407f8d0491130bcc311828f0bfe282444a889d111207fc1be80c31d170b143a48e438dbe28ee3f586389413027472345f180460e34316801b075613dc0d6869b0d3a17c475b82dd08b20362479c013004602d4480888d013a391c0df881a91030e3471c888111e624943598a09123d220644086b310f228264bc887291e738e41c68a09066223cc4bcc2f5075d24e606280c311c123ce439897903fe24e406280c311e61acc5018e4311d5282602e826705960eba4bcc9730d6625e2439c873049924e61788ea50c46017c747829106fa0b143a486df0e7a1fac49c813d13fe28ec4ca88b70bf20cbc04e82a293ff0bc431186b3133a17fc31c4939837e239642486b3108121ce01280130b0607dc12443319c72009400983311272244c439893f05e227fc4728a091d023ad41c68eab12d207fc745824d04920ebc2c182f503ed3a2e50d85f91d02188c190835906be0d2474488ad13560a3c04e837d1c0e0a8a504c93f13fe21cc48980250046004c3288a0913921b0450985850d0a19fc74a8e930c26262c45680b503ee283c04e81df19e528261b086870d06185c74f49ff9d7e287c3538ead1412284a49cc3311c721afc35a86a913fe23e449c8eb912aa0d8474e48f9924a23e448f8a0986c23a6a49cce390d6a24e402e807f109123ce06280c31412390c479493993fe38e435f833100be00940098651127225241b08ea50d0e3af4341813f1362162430b88b703ee288c4ca832d03be349a49cc9ff071a18b432886991c7218cc49c84791c7f18546c1c5d50cfd24e64ff838d0c5a194434c83311c72115449c85d50d0d24e674983611272128c44849ff9c72) (ReplayFast.packedGroup 6 0x1a0c33f885786ce164414b884d8a3217d2422c541104d20ce741882e8423009400d86c11066084240fc05f09ee17c4198881e906711c423284730a8227cc41384f70be23922413c6510c5a0fe41f7884c903f04e445d4749813a13ee737882e84231abc360801b0aaa2912012c74909f608441f7801b0e9213ec40f862b0c1a14fc01383f9004a152c280805d10ae16dc1cb886889f71d2400d88330a96211451b882709f5211600d88330a961d2441384fb10e1209e1fc83ef00ba18b41c6826d10d2209a419c7491c661d2441983e707f20d842c8801306ba00940fc8363069a0c8402f8889111a219c50b89b51176266451381e10aee36bc6e980ff09e623bc4228db890cf1afc4d5898b141e0a442ff8866911b253435f893e9113155400d4871948a1ab450b4863851e218a299c29106fe03fc29948638bfe218a299c62305e6030c29945e98c2617a2436c38b076921a61028266908b06a4422486783c2218e31182e71d09217e011801310b703d405a48578ca21a644a1865107ee0fbc40b89b90d3121562f786829067006c2aa8832909b1a6c40b8849872e16da419c01b0e92207c17e88491066285c356825d148920ce00d8749103e0bf4419484980361d2440f82fd146e20ce12e84fa903f207c5098a370d86275240fce4f103e1afc4e448278a6a16da40fc6c10d86284a407c6131d2d1ee617e825c8e93154c00d44fb9d761afc3548a3e842313ec4e48211143d13ee72e8e2f147d09761c683ae84231abc50940cf81ea0eca00dc05f1c721d2400d80cf103e1b0c12e82111212194427d831d134a39e44c1884911421ee419686151d0e39fa3dcc9c10946228227dc01b1c721d2412e8211103e1b0c48486bf13aa1ee44c184fb1d291ee619082f10c460a3c2ff8e870c7224d43f685850dae1cfc15081d90495097671c881f019e006c12e837d0f721aa449483b313420c841b0880e8f23188c2fe8df70c72263c3c8481f819e006c3a4825d1c72244c40f8827143e1a9c50988330036033c3dc881e9067244c4c588331d4a21cc4d58eaf127d20ce19083611d0e24fa413c2ff071a0ec4190836106ba3a4449f481f9c721d24489881f042117a62c0867e819f1d2471c80cf042217a4489881f93921b0450982751d5625a22f9c617057517a671c86c3019e1d2400d82110d7e27543288025002613ec49a8585049a092c33f8e950a4207da299c159058a389c38b42119d5a28b2067c25d01ea006c3a48e39104606bc0dc821106420d8440980cf08ae14cc40f8826842309740d281af01f2006c3a48e39042222b475086bf071a194445b85e90d05084612e81b900361d2471c8211019f033c41c86a91099084612e81b9003603d441187491c72115c3438533042220e435f88408a67244c251890c8423009400985810b0a07dc4978d27025633ca00dc74904ba38e43118e811d1a3ad475f82ff05e218b4344838d10ae216c42f886301ea06e40d285e900360b7414b85f31d1210fc2ff86390fda1b5c39f883310e6364440f83411d45006e3a48e391d6a3afc12e8e8105fe0e3443181a50bd206e407a885710b63aac3168e8d05e2188c1fb83ef004a006c1088eb70d3a135422b88550a6618e43f686d70e7e219c74483af10670a3c19082a3014620ca433c02500263a6415d835903e9218e12e8e390e923a041be8ebe90bf03c4077833090b722b435a88be86630cc472348579c721d24740825d1d1a017c0d7813d06420d6c1af8e891d0e36422f4c62d07ee0fbc2f285e90d36392c26a48558bf217f44fb481f9d0e207a428c39311e5212602f813c8e8f0a3c311805f0c721fb436b873f05460c8409e46dd8dba1d1a417c28f0545205e31686510d2d1ee61ae83b28e9311cc12e437d85fe39da198c05f024e39f212ece3900ba0cc412e837d0e921ee4355869f13ba397c42447b994921adc4f0846500be1ee40db81388f7327ec52484a711851d2671c825d06fa0cc401180130f7224a452486b713c21d2440b482b9d66039a40bc05f0046004c05a89a1036e04f4190835f101f3a1c4aa47b99c720df4198805f0046004c355869f13ba24943dc899d016a06dc09e832106be3a1c4a847b98046004c3a4c465016e1a160db835b07650df612e83311c72008c009837d0db21a1444286a710f21d2405a8e71016d1d26411880f10c6215c1d9832106c22152342c33106fa1b6471c862305e620ac4118749030606fc0d688270bfe204c40b809d01861a14072474986620df436c882f1056208c3dc8a090e9120be02e807d10251b660db86d890570df41988023002620bc0db882a905f0df4198802300261b64415c465016d208e14b835d05ea185c15c47b988ca0cc236cc05f1cb50df612e8e3906fa1aac36c46df8c461a1236cc05d00fe21321bec33106fa097471c862313c221a417984651382239441786fd0356116436f88d9138a24e43c884bd1bed1a1638186db0fea18e21bec25d066238e41be84650be3017c0118013016e02ec1b4813c86fb017c09c837d114221a4723809f08ca27021bec05f02721aac44288c3031e20aa12ece39066217c412e805f0d0a13dc36c837d10ae24241c687b91d7a0ec409e82f5111a282448047b990ae008c009836306ba223448080b514110df671c83310be2097434284f7099212cc26186d90f72))) (q (ReplayFast.packedGroup 6 0x1c4e40187128f531ea440547a78fae20223bcc7e90ef11d363fc874c8d9b1fe436647838ff21f423c0c7f90f4d17863f385e08eff1f942f0477d8fc617821eec78107b91dee3bf83dc8ea31df41ee474f8f060f723a6c77b07b90b163a882c48e971d3c16246f98e9a0b12368c74b0589023637c808c801f1b4400746d58daa003a366c6cd001d25be2068e028e8f0e143a3426d8c5a09b24b4c62d1c55044e02f8112821f017c087411580be045208bc05f022d01ce02e807292c301746f7407b80ba01ea34bc62d0d2d25761768b06863f0a6418f46998c5a1a62088c05f022110b61df842c8d3b18b434e42b9852e0ae24acc62f1bd514c6317853092ab18246f345018782140203cc05d00f101d602e807488a318c42284077883201da4a8c6231bc9253616e80f3055602d24a4c2b70dc51f663d487d892871a2c2d2493f807a07d249cc7c90af51bae3b186ea926b19dc256492f858a1784706874a83f7088c16e41f383f6005c0f9407780ba0144131807682db05b416e492980120422492c6d30e191d4e16287670ea51c263fd8708923f04940948da69237173c6ae49178c1a1a02480c05d091e05cc48049139a2e047c683490d8cda3762433c05f10cd242614c8df0920b272c4f186a913b51e863d087d70edd2406088801d00e923f60928d0e91f3196c34d48f38252049468248ef91f624dc475c275125923a65628abb0d522b02472c4f109590c6e14c831a91c30b2c13448dd873e0a2246cc6770af91ef63f887bc8e771d8c39d47e18fc2178246ac109001208ba3e3c01f03e91c663d5871880b71f1c3fd878880b3016c000805891a3022408447078e0e1fe43b447958fe21e52465c20504d10c6614c83188e431d8c39048c78ae215bc2fa487180ba21c2461c39f032d22ee1d98a60916f0ecc54848b3847215f2456c02b07f522a606d80b691431a5426c4899911606a445148958cae0c62448c3c10be91d7e3fd875e911b0bfc1d6488989c612b2442c2fd075d21f615580ba8f3f1c743fd879f09591c7e3eb871e8e571cac3fc873490f31fec3cf4871810a01e2434c1290959219e048848f0221215e39c878c90a318c431684dc8c7f18fc2fa484589da3552385c7d70e15209e13385bc903f0a7414d802e8f9b1ea43e6857c901b20046f747398f521ce2400c16502d20b723c2c2011bc51dae277842289b71ea43e644d789b60fac26b47558c5a0e4c733469b8c5a1a6a3a3c6450c4a1a842ce868c862f0a6418b47418f0a0f7239fc2b70f110c5e1c883168e070c0412e46e58fd21b9236dc36307651b664c788008d9f1fec3e3445d88ba1372327c38d06020ed2187c29101fe0c3a31dc291061d17ce16682c902f117c640188008a3312240aa810487f30b5c1da43f7836e0eca1f7c1b307650cc60448104863b1bbc15bc7fb0ed508463f8874082f70284417415790061d5200dc6230c75004e00d8553002500961ca82668047032c3c84013804a006c1fc83e700be05ec10889d5056e119c30a846908a628dc43c8a0305e61aac0628a3f0ca23804341867f11d60c840c5801306d20dac4ca85910bfe008c27b8139013613ea011c535104d004e23488790422275470088eb10a226c41bb86150ca21a0c190867f0c5a119c51b82f307f20f9c45b80ff00260cc427b869b02ae0b2404e89950be60d9c1fb40138c2a194433f86830c5a11a41fc83e70046004c21d885701690ade0bd89ef0036009410889d500be0c7415b8139027e060c0d081b106420da44758879132a0bac061860b014213ea15bc31d02f6006c012821113aa0fe41f3802300260fbc0d8813501761a1c14b82f70c2e0adc0f483f783d616421f7c09b13de017c09e85f106d211d44ca8a3705c2182c3a3431d82f6006c012821113aa0fe41fb83e7004e008c00988b7063a0cc405b80bd08ea117414b8617146e10b43558a3f0c5a1944341867f0bea0d9c28c8590863b05ec45b801b004a08444ea805f0db20fbc4d88299063a0d5432b8949063e0e3c139897287df00940bd89ef07de13dc00d821113aa0ddc193847310f20bac0ab80ff11d606ac42041578522060c40684df00be01746c68d8b1ad6100c23e842110821e1c0d586cf11d61dec0ab83dd01ca193c381830f0db61d6a36cc02300261b5e07a80b687df027c23988788423017c01180130db222dc23289ef07de0c744d88211037a06b443c80b711d6027c41180ff132a0cb46c342118d0e0bf41fc83e70046004c1d8833105a202f430b821087df1b6445b802300260d7405e8331037e21020bdc02508ca05ea151c38910d1084617e82a3056e07a42c8417b8036084417e802502f618b4328838d1c5613dc1da42a38c260bf414b835d03d60ada0bdc01b0422009436c817b0d4e11cc4fd85fd1186188c02f8023002602dc442882305e6027c4d08639051e1fb436b873f05460c84196831d137905ee36c83f907de01740bd85410b6611cc13585550046004c05b805f00ba29144f988bb10fa207c422809f1b1e35c40aa8da482f711cc0bd48458b3a166c4b7417b80be017423888ef103e06b40bd42118422009400d884511b238044f086a710cd2116108801b108a219e2aa89d8908b0844012801b0d4e278423286510c5a0fe41fb83e7004e008c4e08459138a10b4065884509661e4417389830c2e) (q (ReplayFast.packedGroup 6 0x1f5a77cc22b0fad3bde02483ce9deb0f143d084a89d2b147c2c742bf85ca3a52075c0cb0f65038e07582bf01c53bce008807a8fef1fdc31c40f981f20152778c40b07993bbe2e984229ddb085c7454eeb8c721ec43f648ad915a04526c3c0111b0d3ba62028ee78b96107a772c03d01763b8e01481f69dc30ecc1824ec1881a3b0276fc4c907321a7276ec62305e6030c37c4ab195522afc1918ab09357010c4d580569daf02c476b4edb806e015276cc787083d14666fe86ed0822146276bc61d057501a6026840d00d138662ff8e188ffb055c3fe4ed58c5e18b42d94ed38086015a768c03d01692c865958b21065e2c8a767c559080a1d32766ce611d9737c43c44ec9890612b2763c47d08061d42762c04d079d3b0e71084b09d8301341e64ebf891e058c26a40a78a5a029c19784ae935f120c4d747a58ec21e9275ec3c50f4212aa2adc55f045d054e02483cc82a300dc1dd84830f121e1c3c582b70ea21bb437283c50ab61574031805500ae10cc21887d102a2054c17781ff0da13aee39f83c48e531ca43be4eb98402087a75bc54303e9165e2fd86348b1f163c1f285969d6b194426189688bb7031417280e50dfa1bfc7168e6b088e176c417481f891e044a104c02f103e082416e46538ca619541fd4eb18022007c0fc4eaf84ca05a403c4ead84aa08b2753c5ff0c713a96326863a9d4706dc1ad83b09d4319143464e9f872e16bc13643a78d4a0dec1d34e9d8b521a7274bc0c31d2b02840724e9387aa1e2c20f4e918ba21f82747c407083e39a40324e8d8ca21a6a444c47d11113a2672e87e09d0b13b42b5c5c7083510b6216856a8f7b1d343e2857c8bbf1ef43ca85290bbe111a115c1d1040608aa740c9830f09380e701851a93f727ec2884e7f87ea1642522c033148903e672f841c81e303e407882dc935726ac3704e73825e058c28d4e71882e05ac03a4e6f849e01e2734c6f70f1d399e3c386ed01e53986277841c9cbf1bac3c74e5d8ef21e2a72dc4830ea127160b589c49a4f349c2234e4f8dda1cd2726c0071c55392e2b485b8863b00dc20680f3063a0f1a433c17310cd38ce30d8e32912b22543a74e49800e015a4a4c0371291391e06d80ba8e4b090c2ac898b1bc9079639281e4943f102c50f4e438dd6015a71fc17500e9252670b850b129138e615b83c69c6f01342068062915300dc1e28055085e22a24f7c9ef07f538ce0f78e3c9c5f08d47094e2b8abe08e411549c193820f12713c43513d227063d089c09c371bb43ff4e1985ce18da706c76f0ee61bec3758e0d014937fe01c80491bfd383600280549c1719741c986989c070e4408a4dff948a37de3718df1856e27a601c89e89bdf1bdc3d24deb881a379e0a280f29bcb142c2ac8e0a9bc7103c3a64dd985f20ae26e9c26304ca0b726dcc17502ef05dc16e49c189ca27026d3c41707f5197e1fd81150cbe0c626d2c6e51c2d21f607b887c9b23106403a4171809e014416e416d82e205b26c7c6110c8238f26c6c80309b926a62418145135204126c3c01f03ed360e46389a09ae30384693c7530f35343e38f86f2985310440a68062960f11242164a498ad2268602f89a0948b037c02a430d84a6073c6ff430b86160c344974a3f882205540334a37816a187405b456d87120eba2b5c56d0ad617d2516c3cf049e289e29285b69447140c1e34a1f8aca1d4250bc21300ad284e01481f4927f104c70d40bf927e0ae205cc0bf002a02e2507c4910be9282627e82010a52181c3dd87b10a21280e0af897e93ff0e3c3d549fb8e0a1eda4f9c6ed139927be24685f493d310d41e2419d9c4a067403d484d8a3a21324f0c3970d31277628887b50ef927661ef83ed0b21275603a804f05b9274633184ae939b104c40649c98ad217542c849c5882e13624e0c47d095526f63ba87689373147c0fa49b18c2a1a0a4d7c0890246041206ac0d301aa00ba4d5c6ed00c526a638586f300c526960e7822a9343105470c499d8cda173c2be4995808608e4129899513331bbc03249958e5a157c1298751001a08aa4c7c55f0ea125264a483c693171d343e240e99c8a03a24c3c22b0e661d02280c1d70a01260e3e887ba92ff04bc28d497389ee13524a6c47d0e8124062be83db0959202e097880a8ecb1d942f0449f8d9e1d4424f857c914300f44a648958fb2168a296c48311a1146e048811081e7010c03140ed81da03cc16e45018a3614b4280480d8086386a405c091016d202626c88038cba0e4c18c47ff84b625ba28cc1550a321fee00280628ff3001c11547f184a625ba3f4c6ed00861f9e12980648fcb017c61447e380ba20323f0c401083d14ce0c285328fbb105445047858c4e1e123ebc6271bc514ae313852a8a53189c29443c587760f121e4c3bb07910f0e1dd83c2878f0eec1e344478c52111a3d9c6291bed18de31186368c73188c31c468f8c4a1a3a348c6250d211a36312868c87970ef41e543d1877a0f421e7c3bd079d0a8614782a0854b0a3c15243cd877a0f323d5c29911291d9e20b89008e371d9c38d47058ece1c1237cc7f10df11d8e3f887b28dab1d8c36a47618ec61d82399c7630e651c3e3b1870e8def1d8c37b47518ff61d42007c7fb001d1c8e3fd8722811b1eac04647998f561e62388c7ab0e211ed63ee87b48fa31ffc3f047b18ffe1ec23abc7ff0ead) (ReplayFast.packedGroup 6 0x46c06f878b0f1e0cc4372872100b209ec0c943db884613cc6b343318f121e2c384872d0dca0cc452283db0ff13ea601b8e25003e01046a887e10e1a1e243c58213056e1b941e38a450a060a1c67f421f856e1cc41dd8255043d05de6e989610fb605da7d3c36503ed3e9618489a69d9f120c767457f8ee2136c2bf4fa38abe22fc49c87c50006388c7154fa18076142c12189389f3f00e421a873e9f3b174c7b9419983320e946b34f9b9aca3ba43c4872d1c5f073c7174f998ba6359a709c503050d1c9e099811486f708e445f8e130a060734143c1f503ee0abc126421f8fb21ce439686cf0abe38ac10f8751000e0dec7cc85a4843f157c11c88bf1c560a1c174800703a2087c1e787271cc63be267eccfd090633ba67ec1731d8e33f246ec24511b9121639c840506f613a42424f85828e3e127ccc4bb07993e5e21489831df126962af823d134934562e88d151d271cc401d850b04861db474989389f2b120c092823e9f270e3c1344f918aca3e427c2c11d1185236612288d89d73105c0b98f85022d38262af8f56917f08e4704433182360cc21bdc5c50ab21f6439c84db047209542be85a50b460a1c14482e906f622fc75c4efd89063bf27bcc2550b491f3e2ac85c50f791d861a2857d0ec21f3a77ec11f09551c961dd872489d70e9427581969c63120c78e8ecf0f0d07ee11081fa9bcb025408b452b89e63552242c5d1047209542428efd050e0ba42958e311d7122562af8ec68fb714bc615473b8d9e1cda394c09102663b422bdc48f1ef1121612a82390ab217141dd840f112a168c24284870fa61f6c367872d0e7637942bd8e1305d20a1c284850503a21ca410f4f9184aa168a7c7c4f10746065a509c015142538fe0278e3e9f1b0f8c1fa85929f17057c089470793d21c1c4d741758992134423c40ef809e05d4226808f01de03626e1c4e109da370a7c4c40b02a53e1e244874c9bc711f42b28de2820f12240a3810681a7034c0688ed09f0b007403a4f83812204cc01e82af0179283e2498a0e9e1713a4785473f878a1cfc2114f8187c63dfe1fa85949efb006401681f09ef70a9c0f94f798122045a1f6c3df07da16524eac80113a93a6617a8e989287103c4a14f39878e1cfc7ac4f37855e07ca0f2c03b03c926a608f89a8924b08dc4924f0388223c0a799c4011cc13a5e1728e969d0b101474248a585ce3ce2084c48302110f5e08c88a4801b00341eb4f2d8bf618e2751c2f51d45023614a808c86f70dec7994ec5881a3b12784c3811e593abe2ff8f089d4f0b9c7534ea587023a92583c4191d5d122e2458b068a5b048c296493992720f1a4f2c35b13c93b5e1ae8f368adf0be476b45018ade1402117c291052615941174f779eea107a05fc0bf03e53dd639f83c69ee70e941444849909216ca7b8c4ed08413dbe7268f1c9edb012476d4f6b88023bda6f2c2431bc9389e0938e2682c304c41888161021d3da60b1848f02620442726c7870dda1e2439682531c9a1f9a786c3bd08fa172c7868a1f0f113d9e4c787889eb3100c7ac4f4f88063d3a7b2c47d095922461df88909ec7050c03a4f6187a6107202dc05b0fc13d7e2e88f5d84361c327adc4050b86107a7acc4e108393d5e1de847d08121d32739c48f1ce527ce4f987869ccf101c7338e6080cb1da43b9876d0dda1bac3c5806500ae09dc20f41e583ca0f1a186c21b046a010c01a830c9eab094c20385d1083e3a3c7a9c789000e1cb47154f5193d203927a7c4e908393d362038e60861b015c37086ed0dc61cb41864e439c861dca7a5c47d1bc527fe0da81408b770d544ff45b58b760fb42da4f399e723a0c70c4f498122043a7a3c44d09a9244e304882e91e723cc4894f45896e03aa6ecc61d016237627a1c2f10c6d3d0623780b49e7f03140724f3d82ae1cf279dc605105d3ce62ff82a09e6f0bd409bc6171c7902b605681369e6b0e5c34e4f338d4a3cc6322868e9e5f0e3c2dc49299c4637f4116822907b624a2796c64d0d1d07ae17b861b03d60aea74cc38b0761286e17d82b893ef10341ee49e58c3a02cc74c48a5914a286c25389e4917f17c439348a5914a128c25289f6914b229425088be9e571db43bd4839907620e4017492589060c2408489251d593ca61af83b29e4f0e8433886c685d30a1c1748288820b057c098810f00f20c44134408b8116030c0824f25854e088c0f84f238dda1f9a790c235050d3c7e3f38ed98dda3b62727c2530fce393c1434f1d89de108278dc3f30b793c662d785d69e2f0bf41da43d987420f62756c5651d591c36024870d0fc1386e70d87868097012c0a480629e2b0e3420b869c8f8f00443e347338e661f6a789c4070086107c386ce5f00ad0f66338834287af0f5c00583d902120c2438686d3045d0426184812502113c4609488c290cf04cc4334f0f80f606ac7124f0d89c23c2e20184209cff0f8c73f4f0985ce0a92783c40513d21cfc7424f0585220dfc3a9452b840213f42954f03829a26aa780c14b01e528b620285c3084122b602f8493062622b2385c405083d156e2ac856313b90f7602686ed0eea28b4032423f8abe08fc18483dd0e9e1c2c36981090012156a77fc483023e041249ac12909ca11f449a4e6f9bfa388c0838229028639ba77ec2390ba2157c210805b80b615ea77dc0370789157627e855d1306)))) (q (q (ReplayFast.packedGroup 6 0x134e7c18d0d0906263a143c05500ae036c1098ee482ef0a7c1578d39048a0e7c33b81290ec103760438d5901ba0f540bb877109b6134a049c43b012505de04380dd1ab20a1c0bb86e30d9e0f54269c239068b26746ae42879aae10246a64177810e330c01b8d59078a10bc1e385030e6234b404284191a3a31c46368e3f112a33ec3fc817681bb021c6ac80dd1aae0a1c3b48e091a990a1e04380dd198600dc6ac83bb078e142428282870dc61b843ba8d4d1aae16646358c6f1ab2054c77b84430e5a157c11c898f1df2121c4c14287810e330c01b8d59078a10bc1e385030e6234b406e8d571a3a389c67d87f900aa015c06d82131dca0a7c1578d3904720e7c33b893502521e941a240dd8832021c6618d1d006e31c46368d59010a01741fe88b30ee21da43b986d30f521dd4375828700aa015c52280e101ba086c67d8d2d0a0235340a98ef7088222dc36588dd0a42240421d85f5091a1a4c23284d29203024c41a88c7918e27ba46ecd1d00ae086c6968a4519f6106471f8c7118da05dc2328d5d09e22b4a365c5990a121e147318d5d0fd6173c27886390d9522de25987911aba173c27886ca9167021c20c80851c7e1664661803718e231b46358c6f1ab20eec39883c7078a27a469685030a121414217843119f6353402481770dc61b843ba8ef70e5a157c11c898f1df212044c142878832001c0208e25049e38aa0bbc03d00ae015410980db1dca0aac0bb801f050d225652287f9809235323b5c9e9086a049c761876e820f0c2408347658092100401b87890f0e1e2c15b87750dca3bec1e38ef71412015a39fc20103290e9e1dd86cf074d024e049848a8da311f44c746cb874a19b43654621828612fa24fca271ded12162af88b287b7091433b85590af90f0e1228677025224021d3c55f04721d4424d857c870b140c1e14331873e0ba612a8237051108be05e802903f107363da8510810f021404382cf05b21884315862d1876314463d8c3118d200dc2e88e91080201244a4870d0f121e343c3878b18b2084c10e82b70e721dd43728efb078e054c7b68a45085e181c28180c501b6312477282af18ba0eb41cf88dd158a2b041c28eec810f021c0e68d15039a021c10f8cbb006e0ba41178d3086071efc3f942e98b32087c65d803718a6315c2e8855f047224e41988d2a843f174474941cd839a087c6918cb9010e0eec2e88c4b189e101477487870f121b3c396878d0e721f6415b8efb006e0f1c30385050ab208e412a8ead0e9a15f414482e90b4a192419484270eca0e9a10fc1cd010e087c181803707b608be2028ee90f121e343c582b70e721f643728efb078e181c282822e87b7093c2e88c8118fa157c11c8fa30662354a181c087043e073404283031d223ba46a94303806e1e243c6878b056e1ce43ec86e51df60f1c30385030a0a0c0c008801f00820f6c52280570802084c143822f1a010c0e01b8789056e0f1c2828efb0c0e1e2c372878d0fb21ce471283ff082e0c0c117c559056e3bec39686cf0ba20eec11c8255045e38ac1168f910ea215f417482890456001c32483770c4e109c76d87d101ba1b42181c3bb112a358210fc1cd03b2021c61c8c3519923ba43c387750f1a1e2420285d1043e12120e6c0870ba202142cc81cd189632e46278303049e157c11c8fa31a360cc62828509006e17441dd8e9108021c343c487870d9e0adc3a887750afa3bec21386471d023bda181c037189e312c20c85990ba20eec7128d1b0022007c74884010e1a1e243c38213042e1b3c15b87751df60f1c77b81530c0e140c2828785084a07d43dd855d04661f442be86470ea1073604280870662093c18185d1039a3a4424f41cd88320eec3c4878b0e5a1b942af8e2b000e29140e68011007a01d467c8cfd08021d42295c2af1dc9073601b8789056e0f1c2818efb0f161b9439686cf0ba20eec2af82391c5615f400381cd07b6100424d8750860716642e88cc1060610047a9841e8663021420c80871c4a21c4008801f0082050c2cc85d106060cc454f85390a9e15142a98a9d15422a6c54187850bf60874274ce6314750cc601b85d10abe08e449c850306620f6c372878b093f14ac21143db948a015c67c8213050d0cc611c855f006e17441dd8e9108021c343c4878f04ea13bc24f8721032d0c0e2e883bb187230d46608401083e157c11c87890f0e1d34367872d0eea22fc2be83cd079e142428286471f2d021e0428d21010e34bc7cd8cc71a5e086c01b80770662174c1258235039e2a040f282250aaa0bf417b83030a1a0b7c54b8a91151e293c31b839f01be20ca198c21b0e1a3542043ccc7006e0eec0ec80871aca10142e58ee90f121e343c382b70fb20f141e386071aca31d463c856504aa3e443a685a509fa109c32589dc83271ebc2884087998e34840428419010e004401e8e2500ea33fc1278f990325021e66380851f32021a0ccc607032b37a43eb8e630f5d021e20c8d211f52093c13280871a7a09341cf8237116d021e03b8419006e31dc04380751aa2007c02787e10e1a0b743c48213054e0adc51181f6810f00dc690819319fe021c0b98f831abe10bc274873e810f0abc0a180371a423444277876b023e1cfc3c4878f085e1c243908eff032a021c72341938286037c0c98d1102e6357c2748f0b0f1e1c840cc419387b6) (q (ReplayFast.packedGroup 6 0x13947b24169861224a20b2c387069a1eaa090c641060904761b081c4820b00f443e408b85e618e2043c5cf1ee501ce2b184870e9901c617a82dc80df0c2475640318012261a00fc3a71ab2007c01883bb1986157c1218d4d1a5a102401e8cfb08fa3cac4f44031810e0e9c6ac801f006200540c180611aae330c1218d2d007a33ec0378d5b068a022c686406f874e021c00f8d591986090c69684f7082e01c40378031002a1e6c686848f1ed2202408b407180de093c0b5815f1aae3434038822d1ab501c6037806d002235340908cc280df004400a807112c201ec0398d5b07d601bc0e84071802201ac6ab814302be3434244806f1c4a0ffc20c8d5b0e4a34b401e870719f501be0358d57198601bc6ad81a31a9901be661811d1a9901ae20b816b00f5007e1d38d59010e330c00f8d5b0ab21714035806f02ca093c1168d0d04b200740288071020a34e446c87c50f0605a212cc3a7010e3564661801f1ab601ac0378165049e08b4686815f077601d41f58a0319f627a46f18768845b103c2e28559077612243a887d302d3250c6ae4165810e0e9c6ac8cc3003e356c035806f006e059403c807307d600740b481d19a1a280c0888cfb02620a9a0b4c40f0b8a15641dd8f870f8a1da41e2842f11b227a469c8cfb026a1b5a0b2c3a71ab2021c6618037003e356c035806f081e35342ac85c51f4234b46388c6d077605a40b2815f03f634342448f8706f61da43bb83c71dee140c29281d100a230aa0e8c8010c8213d2037c5c50ab200dc0c183bb00c2355c0b584f71ce2353400e840b068a3434045848319f61d3407a87c5038623643d6406b874e356400f8d5b0ab2021c6618d4d0092102c035806d00de08b40d181d11a1908b61d3801f1ab6021c6618d5709ee08b4686848f1ce6135467d844113d226f47c4422d874e007c6ad840b010e356466180490ab217147d08d2d006e060c1dd806104b200a4045848319f60dec3a686e30ed2015c1e382131c2501ae1d38d59010e330c6a6801f1ab6102c02485590b8a3e84696806b045a007412c8d0d068a07446ab43459ce63da467d82a7847e34e212cc40b198601242e2855900c2068c01b81830116120c3f18cfa845b0e9c1168d4c847f17142ac89e90f922362116c3a7010e3564661801f1ab601ec20b8d570346343420580490ab2074623e822c8347102c02485c50ab200dc6358c6f077612247c3837b0dc21da43bb87d300ae0f1c7c4821d042e14242828443088a35744a1825904e21d4c3e786650bc101ae2058559006e31c463683bb02d205ac0b2815f00d606ac0d181fb1aae34342448f8706f61da43bb83c51f123bdc21784410a4a11e46158641100104865838c71083231b403b89d505be00dc6358c6f077639c403a8e251aae050c0af824f0812157c11c8d0d09123e1c4c789870e821da43bb800903a6074438783c702a6042c2848443095d007e1d38d591986090c6968d4d003e04846ab422d806e0eec3a8874d0dc61da402a83c513d2036c217880b19f504861d38d590abe08e47ab87c5068904762048049048634b401b8c6b18de0eec244811d049e157c11c898f1f0e1d3c4c386e30eee1da436981d303a2015c02a8153078e08b410e80c508861424185411d98e231b41dd896102d205940d481a303f60474320830505560a9c67d8d39024208fa00fc50108320e9c6388c6d010e05ac27b88951a1a123c26a84d90fba3d1c224845f0d2607ec2fa85210ee2258400f805103ee0ab416e4895810e05ac259850108320e9c6ac8cc3006e31c4636818300c201743cd8961003a00841fe808b19f603d404988c70ff310f415a80ba8fc70eec3a8874d0dc61f143b488d911521eb609a8d388f370e9c6ac855f04721e6c281891b12711e6e04383a718e2098c636826501e212cc6ac818300c2022c67d80ef05ba07ec32082ab060a07cc1d5824c8ee316bc2d88556895727a43d084aa8ec33b2c77444ab890610d409184aa8c7f09542b281cf130d15863a887d28a5b0b740fd863f0aad0e9e043852d0ac20e9c20085d10ec21e2442284228ec310041ea821f0ba21b3c15b8efb085e27a446c8d2b19f234dc07a8135055e02e21d3c52d010e0e9c2b0471b8f0a38d47a846cb8f361c147a843a78ba2107c3c482b7074e3bea2b0cd51006e158410d8f990e19158620081830d96158420e46cb806e1e2415b83c71df6181c3c586e50f0e1dd40248153079e3db402b80c509fa08744fd8f508ac313b46b3455b8ac2156a296ccc70ba2021c1dd852d196a17443658cc5080611f47b38f588d9739cc65b86cb08023302365c4831ece107a296cf9f09da332a27ac5d70aad12be222830a823b1f6c3f14107871209a2052c11d1f0a1c743848106811727a43b78e210df61da46fe84350246022424187070a5a029425584af01160dfc336815b09ea1c6c3d644d380523b421bdc55908161d42121c0370e62142c121821b0ee607943758e4882ef10cc2188e0e81bb00dc06f89e9086a049c7064087810e03746ad817708163532143c38d0d3905de0438d5901ba356c2ac85c51f4234b46618d1d006e05dc3b8877309b61b4c375889519f600f43fc805704260dea0bbc0871ab203746ad85590b8a3e846968cc31a3a00dc1dd83c7078a140c21787f913d233ec0bb82870dc61b3c26988d91a71) (ReplayFast.packedGroup 6 0x208c32fc1190cbe2b2262ccd39025604946c54bbf977e129c5e24ad1866a2da253fc3df07c6136253bcc5915a229fc25a8a7691fb23f469d4ad1896e12e456843ad85f20eb2626c2f907120eb61d68c4d00e131a61338d9104d1082e1c4820b00e12cfe1998b3e98bf1aa45cf4c5d97162e34622c69f171d2da635a8d3e83ab07540fa44c1988a130259ecb3d16d20ccc5c14c5b923e34e262ccadd159612f453c4c558ce2243469e442d8b263e342164c518c5a0e340384c4f871218bc1068070989b178c07a82b8988b04ac0928cee96eb2dac5b886a916e92b1e25384a513cd146e1c3851b1119197e25384a5158d146e0d281af188a0e1c32f851b076d197e1f583f10cbd311e1c38318988b0be41c382b90bca0c62531cac914ce12845314ac994e22b242518ada98870bc43c842459a8e091469a4c3d967e2d0c2508b3c986316bc13449a98ae20fea32fc3e30cbd1b2e3b489e881f3100401b80490e0a03e43c487870f160adc3ba86e5078a054c02b8431018a0bbc36584468aeb2124746400b880e05144d48063001615d2617c1e9026d30b61dd8de28dab0a4c14a86d49857017420c8e1e984f3a8c05d4c138bca17b429140d181a23046264817c8cbf0edc18c80910926197a606c2d5059208924cac47d08222652605c1551355134e20384d31e9905460218407083e05447474bc79c6e39a43824b79943e1e225b3c38b075d2c1e02480f88ffb09944b046798c9219e43fe863a826f0bdc09b4b0383d2363a4fdc521181a27ec6084aef9e9e39a46144aad80d60212504c0351c2914863448a08895f088425741d18a4207423fcc03d0ff11f6e11087da943f0ef450f4aa98122380a49ac60b1269157601c8cae8a1314242ae465f80be197a185c29106152a8632c83fa953b086c727473b88021cec3ff4a9b896e34ea54ccf230f0d275603b8b0713a9134e3c484d30f0d2a5e01a821b00ad2a3e12f8e8e81f3100407c4a859092099a541c3a51a7d293e7d381f493c316bc4f04a3b8c2639ec2914a2793f63034511c9fb144528265138c0d13f62822513c6a70d5e1a846094a238d7630ba4fdc6c10d5627ea504c6a70d3e303a4fdc6b7185927ce17e856c93df1a9c3578bc6937b08f46a349af82aa26bc6fd8e368627124c18944ff89fe27724d2c01f00fd24e66fc82308e77172c37687871e39134e38486ed0e0d01462698173116601447c98078878713bc2e88f1d0f1221e436783c2810f08e4129899d0e76021a210c5cb080a108231fc2350c7d24d617280a10549203631384fd1d011d865778b0b065a2c0a385c70b0ec2301c3578c268ec31ab43628c148e171b0435f86a71815131e01e82af03f1130667a81231a0d108e2e5893f1cd2108a25dc4c709820fea21cca8b150a09e454142d39d123daa14dc3870cc100e662f88e518ee00e461b829b006e24d214dc51f05a60a6c1098c37006e1c3463242d398aa00ec49a429b85360a5c01e81f6807310e43b08c77087200e440682d305a209a41dd83d305360a5c63f8c3718ca1014385851f04aa159438687890f1a1e1c3a882130fb21dd40fb85a51f12004425d806b18e5203601c89348ec3203461e876118852036406893919192036202870b0f121e1c15b86ed101a27a4645498393e63ba221cc039087124e620380431e3d00e601b8039187910e621c8935986e31947ae8c54887316640ec8c37188e319438687e1042e1e243c382b70eea3bec1e38f6b08720652494caaf154e0cbc56d48578f7e1d0a1e9c3d310ae007c62f485790ae094c6224871847231da42bcc4d05a60b441338081058e0ed454c83a5190913ce20c887087a723941e98c4d190a24a463f840504aa13cc42b8f9c92530b4416383b5189a32141d280850baa2afa472c5d319090f4e1e9823718b50f4e119823518aa317c4728119189a0a6c14b83d3188e00f449443d389de00e4766843507a63af2494c51f03f1246e2e884071edd24061cf893691cb0b441638299052e0ed41b648dd880e393474848d99bf2269246acaa5155a0cbc56145758dde1bb43c38879080e13bc08f84831e3a1d442ba84ac918f018c37687871e9922de2008ecc9167123c75c48a996f20cbc5b348a18baa1a62393caaf154e0c8c55d431381220c4c393489589ca378243ececf0f0d1eb617987ac8c4311f4310485583be2aa2404c0490fc2397c52247fb89b2114c26e456b860e045a279c4f30ad50d5e1ab858e8fcb024439342598906047c12c41a39bc61e740d1423d847a34a23f1c93103be25123e7c4171c7d1f262778dc28bcf179c42a47ad818a1e423cdc13914b11e0e1c8831e8bd717ac72c474f826a0abc1b6422f855e08ba394ca6d14c21abc539422f807a08ba392c5670e990d961b280ba8e0f05143fd8efe845f0f1c1e28503085e08ba382c40108391b5e2b381768ccb1834341461f8fca04421eac3d307aa23522e2c70501c916863388888896319c4258457f812617d22b1c38d0b710f76206841507b91416099851a89eb0a5c14d81f089a7105c0b9807480e30a5c03844af80a21f6a1d3c12f074d0ffe31685b4802f00a400b80bc874f0244450437b8a1615fc3984345941e045a182cebb083d0ad609a82af09a50a9e290861703e5096633688e48487189431385a0845b0abc39441d18c7a0ad421e861e8347))) (q (q (ReplayFast.packedGroup 6 0x892369ca6d04fe298231fcee9032a3daa20dc4050b9600ec1dd8e2f0c7e1cbc369876d0f1a0f1424b841a8eaf19ec2fa4747813a03947598e188e830bb42fe818b1d2e39b40bd42fb8bfa10943e840bf85f6184405f8d8e8e5724d473682be8e2b0da473c46d986b63a6233cc6111435043608683168577184417d82ba8c8f0d741d746038186063415f45dd8aca102c3a045798ab2104c3a0456f943e1dda2aec521144e305a28dc1ad00e9016e02d85158ae6134601c8c6c80b721c402d44cb8b0a1a7c4ef44638f761ec428a405b98da016c01c85730bad10a63958284851b213c355884680b716fc2ea855d0b3231b41468c65186630dc1de840100920b4c3f0855f0f121e1c02d86cf0e5a263c3ba8ef909fa121432383cd0f76180421487d088572aac1918ab485f3094c46c87f081af13441cc80d70d3617bc22840cf8706030c732403f819e00fa158c4f109da138c6df41eb899623e207dc5b70d3102b65fd80ff176d02a656c8adb0d3e2b7201fc0ad06b60be401f80fb016211cc158403f815a11cc01f845714c500fe01f80f503d602b40d2818308e602a41ac835b068e0d74190842b14e229bc52f8a5714ca295452c85f90c460bc414880cb06fe18e413887eb14b63994627820114d510ae2158aaf094a2ad2215c42b14f2129453e442b81fe0dfc28d842b08c62b6a28dcacf08c7192407f830f0eb21fbc2318ad915b62a2417885f90c71118e1bf842b150e2b3456782f10d6a006a216c3bf087d0f5e33088908417123c3f242098c0617e45c140af85e218e2054c47505f215bc056835d016215e4054880706b60d6433c82af015e089413886d8815f0b5428d40a98af20a5c056835d06b200fc30d862b0a8615bc05880a9055e118c21680af05f20f5c1c4820b041110b61e083e1085a148a2bcc0ad06ba0d6c2b780b1007e0d6433c82af0af2146c606827d0db1146e2b780f50a3515e62a185788adf00fc056835906b60d742b782f908ea11bc0f586790db217741da838915911776237847503d61b642a1827d0af32dfc5c484a1173115be23a846f0e8d111e32d8e1c840f34240918cf6807f29cc2378a730ade0764058803f015a0d641ad834706ba0c8417c8b2701f611a422b8183034a081a215c0cb096e10aa103ca69040e2b6c55a8a7d159e12dc07f837f019610ae0ac87170e2a1e543ab84470bba0c3a103c4a515a629e45498acb155e2b642fd857901fe0dfc31480cb05221924215863b18a21d640fe87630df2144417884fd1512081c56a4a6994d229645388a6f14ce15e435a8d66964f06e453980b105f203ea043c55f010d2c7e58f8e7d19e12c7e093811f19dd2b2613888069567007c0404a7b8fda18e2539c0cf14e529de11c8dcc94e711cc0568a6386b60ac61ae82b0900f201c5f384a317c5201e25384a517c11d1e056835b06ba06e41584679987a1d1c33c8bd28e8f129c2528bc88db31d1c36c84a509422cca3a3cbc1178a128c59c46d9977e2cd233cc4a31795197e60683b488bb0e241da442b885629e41bf8aae885729e456d8ad9155e2b7407f85f90d3e19e201fc03f18a202b41ae83591f020d6c1a3845d037a06e40d283a9022610ac038862b0c6229dc64d8cb10db2197a22ec2f901f602c4056835d06b23e0401f8c5107da0d6c1da808507160ac422e84f8807f0be416a803f03720ed236cc6d90e8e03fc53386b514e11d1e55a86b5155d1b6653c86b514f9197e5378ab301fe29ea1d6cd19024e33da0eac3e107e6165201fc0ad06b20b541d6803f03aa02b41ad856f05f20d7431a82b088570fb453f8f7f09b10ac632f8a6281f3375c6ea8dcb1b3a3c1c6e8403f85f20b54056835d06b2163c1da81a5030617541ad8635075a0fb400880af00ea00fc15886d908ae10fc2f7842b0d32135453b8d45198a355c6a78d6309da03e236cc58f0baa09ac32f8c3d18f6296a01fc0af007d0eb61d682210add18d60de83b4875b02b41ae82d50a3606f40dc865f0759146e17c83b4875b0d741ad81bd14c50dd6421882504ee2072187c37f061d02b605682f91c510cce1f48f1a819f06e404240ad815a033c41140ad98ea02b456483ad0716314428d8dd905f20ccc7198c7316760dd45b68b2717262df45c88b850972180c36c4375967631cc63a80ad15920eb41c58c510a36376431a837516ea2c7c5ce8c4517150dd66ec8ac918ea02b459d83750c6b17ec3038b8086eb0ecc6ec851b18a20eb41ba838b159231d4056833318e6313417c8e33100e2cec31a81b914be31dc53786d914e518d65bd8b8b171a2e3c30386350fd617c43a38ea11712167c5c3853b17162cd459e8b8e963f2e7c63c8b8d0db22e6a403cb4b163e2d1c5ab8b5516a22d3c30384b90d463cc436c880716a61e547a2846316992cf67a187eb0be20954750433398ea02b45648c4d18a2146c63e8c731bb22cf41998b3f09422dcc1138b428db31aa436c4c7d96760ecc69f81b914e229cc34f8a6e98f709c452b4b3b85f2184406782b886672d1c5aa83331675180e2fe8603173502b60d780ac973b1ad43518b9c98f32e3459584b9173d2cfe5b58b3f171931d663a81af076531de5338a55097229ca36cc6350db23c2263ac51b075a0e2c17c8f4910462b246ec80fb037a06e45314ac9959231ce0de83b295930ecc6ec81b901ea) (ReplayFast.packedGroup 6 0xdfc06182e51c0a180a2edc0a3013e21922c3c4990b0e23d4252888a8b0f006401580b50b0e22d4429889b112e229c313820305ca10b446986190f861f5c4584587803200ac05a80ff0b0e176c25288828bb70274252899e8b0f35ac252825312f5126614888751422239c4c688af143a25ac061862704060dfc172809d1c0e3cea107c88f1136077c458411b99ee346408d8d08819303240c4c1a901090326056836106be0d24190838d118e03240c4854f17de26dc5d78b71180626d414782e5013a3cec39e84990bda196c32c84cf17be08245ff8e9d14f20b2c1078e7700d601fa267c5af050e175c2c38da704d512664f0869917be16a45ff82098c4e17ba0c4c0ad06920e3407480c916260c0473b81bf16160d7c5768361099d03261c680e9015a0d841af83490642231c06489e10d3216a41048183037e12645808aed16160b9c0c444998c460c84179849916b22dbc5918a6b168d126617985db018612622edc2f30bb62fc42528bea84130e3407480c90d32278410445ef8406033a104c4f3010103a60dc8e10819302b41a4838d118e032417382f3160103262f680ad06c20d7c1a48321071a231c06481bf076a0b2c17e8a7901d2082457e8b0110c607640ef8b0d0b06304a104c209093320cc5d14209830a030c2ed8bf10bf21b7c072809f08ca2fa2074cb5915da2dbc5918b2f040217fc14786230c72218c3f581df019e2db45a385831e310326056836106be0d24190838d118e12641da82fd019206245768b23031a03a20c4c5ef15ee062410445ef832218da064c0ad06920d7c5b58bab161606140644499815a0c841a4835f06c20e34463839b03061d1c24c8beb16d62eac2f78b0a8933084c0c1865b02260c8411985bf0e922d645b986b51c320a2c24c87ed0e6e39ac3848f3b11a2344a3a4c637099d1d1e0c180e88c6f12945d88bf10bdf030c2edc5ff0e9103a631980ad06c20d7c1a48321071a231c53180c904122d645b98aed165e17fc35a80c30c6e22943fa821b01d1082610484cf894a2c52064c0ad06be0d241c688c70bb502b61c688c707660ebc38187b907de060c0df81b903520b2c16f8803114219443a380ad0192298c26785db97d62dac585809d01862992267c627099e2d645b98aed165e0a3c2ff86b5040218dc3f580cf18622d1a267c20914be2c02104c0c314d212945f840c997f62dc42528c02815b1d1c45086590cb617942f7838d118e1ee41f78873076606e40d48803075e0b7c16681bf0e06032405682870b5a296c40740ad8ca2190c0c184b30d26189c2eb85730b0602b459b8b2917222d8c579820103be13f430488d30f6e1442056c20911b22edc0568b1904df030c31d4209866a0cb45fa40c98e8e0e343dc88c710e60ebc16588a10cb6196432886430bca0fbc1d981b903520b7c16681bf0e060e6c43b828714e612cc40181130306082426784170bae09bc2c185db0fee286c69f80c915f21ad457d40c99a7203fc31d8db31aea2364064842294370cd41968b0891b334fc2768d388fef2ba45788af515d6077c19788628bb70a4431385db0fee289c1bf80c311b239943f586391d4e17ec5af48d98402080c59648d381863c123fbc627169e2c945ae8203019e1fac75345db8fee14cc4698ba517660cb42ed48d394aa286a3fbc2c30402080c5348bb8841312cc31383fb0056006405a842d0fee08241008927111e29f448147f791062b1c4294209841223d444c8a7d11a5082606185331e0a08243fb48778cb2196c2f285ef0b5a296c349880f87f600ac00c8451016a10b423c4747871a1ee44638873075e0b2c45085ed0cb6196453c865107de0ecc0dc81a910060b7c0df81830e061d1c40785ad14b621dc1fd480f871a231c38187b907de0ecc0c181bf037206a41d782df10e6200c16588a10bda196c32c8a790e8e194414384b30bae161c43b83fb099e105c13788d914da203c5ca8b1b1836176e04e85da91b32e9c46c8bba901f29b469f880f162e1ad458e480f94da203c35a8833172d203e5da8bc317ca203c5c34877916a28c45198877132629f619a883294f316a42984a738b0e175a536c32d065e2e5a535c20314d5297e52f8b1494d70a3c0618ea714ca1fac04e80cf168d29a604e8a659d4e3acc0724a6397462ebc5918af717620cfc41948a1871a22841264a5f8d6a0cfc69f4a5b8b0e093252ac32d1065289e5958b2116d120ce2ff809d10663a9a50dcad1175123665ee8bf316c22c14407c1ff0a651d1e46c8bed161e2ffc5b78bbd17f2030c2ff809d0e8e039435a86ff180239ac328880f054a077c5fe48d990062eb2463c2f506b20eba106c62f041a0b72438c5b3041a16e22ecc127025233d228bc5690baa16ca258c4f1096108c63038f9109fa14443da82308a27144c2ec8516900f08e411a8d2e802f0abc00b82b88fdf307c61086b718091d6e051882e86cb0d9405b410182021d3237dc3610765109e121824703a90ae612384c6848719ec33e889084631cb42b2825504861d442d284270c961df414982910461029e30b82b881130224241843513d21da43b78dfd0df6388405347198406167c3eb463b86fe18ec0ac87190eb51f961d0824105111eee20388c689531dbc3b68e210f163d842544795891e0442032c043080e00dc03247638c920c3a397c2fd040a)) (q (ReplayFast.packedGroup 6 0x248c4958915060229a473b4a5f9512297c4934a8992420bf44eb4a878d6e1af450c4a7d90fe1adc4354a7980420fa4539ce25035201ea536c97b12fa1a7c4bb4a6b872e232a534c1bf1039299648e802107d20e241c6838b11fe24ac199807b14c7167c4074a5f8d66248a52dc2cb1c51295649386a5125503ee10280fa949f18b432888908b7b0fcc1f4873705fa11742de4a278142365a50dc1b306e526d669a82411a5126a642588470d6e20c24b0c255101d196632c896291bf237c49349178a9607c2480c97512ee1acc4bd48d991b228ca46fc90b0d6e248a46cca310d6e274a469c68f148228e435589d691a3006c73c8d8f1187194434748b59242077c4cb46d787e60f841df85910dae1944426465f8cbe28f451c86b713ad22964528a19143a1acc50a48b1918222e435988bc9153212c0da8a1c914b229451e86bf1485229635c86b5147108ee11d88b89143194439fc68f14821aac51c46d792ae252c353894e8d1f1a3c35786c1148d1b5636a86af0d76292a36aca410d4a28f2347c9e30d4e276a32fc65f13be1acc4ed465f8d821aec52144278d8228621b2c8470d66212a11dc23b0d661aec45e81b713b508ee4608a43036e1b044ef401b9a96197c1b2801b07e60f846928c851912359c34785910b26147c1218d331a7e08ec213468f9aaa332c01b865f1ace006c1b2802d003216fc2ea8d69010a357420588211eee154c2a2870d03ba07d4699465f9aaa352c66580370d1e140c1e3876d0cbd1a3e6aa8ccb1a9625246998049006e0d94016801903ea084c02b86e50cbf1e2c7488d5c8c63187421f459788823632213c365003634fc1d9890086cb355400d8d251a96109c00c802b0b2e35743188d031e660d943c580db0dca3db466545978b2e332a318cd25116e35722cbcd55003634946a58037085e0f143b6878b1e6635720b1c3f102c5109e00d8d251a7e0ecc1cf808510610dd64d388a311320cb46178984864b0bf432f42c3894e270a160c2c1126e0cac4c242c1864a0c8c498423193ee1e1a00dcd4b06ea0ee46ae8d5519da100400f8ccb0ae600dc16081d9003616fc2ea841f060a3ddc6b4878904621e3200dcd4b06ea33b400f82c11aaa3574665851f0586085c0ec80370ae610041dc801b144a107c16983050c0e1e243c6819504631f64118401b9a96006c1ba8ced003e0fcc6ae82c10a3e0f842c68c851912109c00c802d0586084c0fb83e9078239e432b86510c2e07d469f802b0b960a046b485b900da09941a288c71f4a344a161cd4b06ea33b400f82c11aaa3574665851f03b2012401b85730802320c64383f307c2015c38686e30dc21b942df85cb0e5a0adc3ba878b0b223bec1e38ef702a608cc30384fd032a3d6416186d704550b066a5837519da332c01b801f1aba35546448c8507e60f846998e1704361b8c38682b70b7e0f1c28182c086eb018403f801a858316442c682430491048628f8426818303c4090401b9aba332c6aa8d4b006e0ee420080490036210c7bb87e10e1a0b4c182854f0f0e1e2c3c7821d0c4e13f430388470eea1b9436a8f4302a63b6c3f587ed018a398c17d879100e61e1200dc1830582006c6998d03043603d440e80c11021006e68181d9030603d440880c1103a087400d42c18ba2172c6a582c103b2026c0248037077e10d44f488350ed21dcc21f87750dd617dc30c8f6b00ae1cfc41e42c19a9634cc0bacdf71c2d03062a685550a82154c41e8847107e210c2cb82f30b961fac3fa8e631c8a1f5c16180e48037204404d83bf00561fe41ba884700361fac3f687f50be239ac7228eaf1e7e0394414883701820b0406182970c6211542288819112212cc0ba86430d1e213a1bac81d005a0064015864108d615242a780b710860dd452782810ada20c244cc8a3134e0cd44ef4877882e017424689a8805f079c0f6802e87f30b341fc48739a1a048c67d481f91520c8c19d8b7282c700ac0888353022d05360988163103d018e204804d029a018c68788c2906700dc79c482b8ffe39a4774415d82ba379232dcd5719f611f427184351de9176632d81290bb11fde23e8ef48f871f0c3fb8bd50d4e2f42407c2531b011fde35686bf17b51f0e5eb8bd90d522f3a3a4ca95150209dc54647478ca2245a39bc2fd1ced1c060c28e968dbf0d7417a856c8cb717640958cf08cb325ec35b89768bb3176468b463b85e620ac3014637899213e203cc38b071201e2301c5fd0c7117be1778f2c89f70b9404e8605067e13ea2d6c0c5057d034e06981fa880f0d9c6174189837e0eca056c0ad010a0eac2f6865b031227842d642f985f217bc6688dab1aee086c02184071c9d17be2f78daf11ba35ca2f7c4010bde334c6bd8049153917be20083bd131e1e243f042f99b5a36dc6da82f91af117b62f68eab019117b6056808503120eac2d6c07f071a18b402d81710b5a3c52071ce4501c5161e07f863a82e305c403d44cf8e02039224cc2e51e7503261c688c7015a0c841a4835f06c203240c480850932278432c84ce893306fc1c680e9073600ac00c80b509320a1c34c85e50c8610b42c388af158e28722c3c4b30306161c25188df10de09be07f826e8b0f214c44c889b1182229c1728603014239b479d44998042044c14885990b5216bc4b084990b0e128c45a88531132226c44b86270406) (ReplayFast.packedGroup 6 0x6741cd801b07e60f8413a85358b1a14ce2a4865e84eb04040ce85d50a9e006c1d283a104ea0e6c1e086591bda278479a88d90c8619742598201080e14cc54386b70722130c42389b711e2281c0da80cb0b0e22f2299ca43109626ec50e81b5035606ec46088f50a66220a203c6bd0d86290a1cbca8714861b0c50e419d8202006c1cb819d052e185c20385351122194413d839b0d1e09cc4a78585147109ce355827312ad14d61d08ca4880f0a5c1cd821307d20d9c121862f05b20b6c316851704f609a4477419d8202084c086819d062f0c5c1218c41043632820cec101042604340ce83a100350e5e00d862b072e0a5c12183a11a690e5e3158101042615cc00d810d1192090c1d0819c862f30fc10d8c9e833b335c10d8dc4821b00b400c851f03ed040600d810d033a0c5c080846b080e0e5c2aa890e880f1834315802d052e090c4488d8f0ca2147c20380bf125616143578920880f2c0c40743978aaa18ac00c802b1206101c48a847510b202ec05083a1072d101e36286b112423a7c49543979b42325c1214101862e0674086857300360fcc1f083c10a6a040474f8ded072e16442ab8e8d080e12cc2ce82ed0d861b0450a8e01098623b450280cb0f2211944f8459d896628a451c8a3113361b1427e86091432143c70084c30f5e23c45038e2d08ca03ac4fa41018a6a0c5c08681010ae6006c1e0868f0b3a17544ac872f0aa6248a39ac06102b51cbe17686ab145e28d42fd84fd1dd6143a2cec3f307c216441398a388a6b0c5c0ce81010036160439f819d0ae60efc31686511192213218bc19d021a040400d83f307c20efc4858317101e24dc29a862d1d3e19442c8851f109a08d464f45358d1e154c4eb43178202242c0ce801b0b0a275c18b85550d1d0c5e080819d1216101c4c28589139e18240868573078218b46f6865113a613f428787b10fda3a9c4ed860d119222420cec1010036067418b85530cbd13d652386a514850676080801b1216249c46f86bb0a9e2482086c101003600841f4810d121623fc0ce892714aa1aec35e8921122a175476f84ca833b0404086890b11fe067413c8920833b006c080810d121613d4315802d0032016c2c285811d6e090c47d80bf033a0cdc48144f591fe242c01083e911be248c36186ab0d82245449589211c021754265c07b12c10ee64ed868f13c6132c4eb42738d6e1aac525858514810436080801b021a09cc4b183b9062e19621dcc01b077225f431683f307d2090c168805b04da25d42db86c10a7e25da1dcc6af0d5625d42a8897684e70434080801b07e60fa41dc84f504e618ac2a882430b72095465442738d1e09cc4eb89e300b6175429d824313a6167c65544f58ae618b448342738d1e13d43558a390b0a09cc4a744f594821614139895688530e6413643b98202006c01083e908520c5c4b0807b026e0e4452186c30d56287476f8a4a8723006c54386b70d4a3b7c52341378036277c4ed869f0d6a278c76f89ca821b040400d810d026d0c5e1f983e10aa2152c2c6419d846a371209bc249136a203c4478937129e04dc3558957100624cc1608d34821b04040ce851f0446088400d83f307e20f8401083e900560e442c68551040a01ec712810d062e187c042439190060a6400d802d003200841f487ab0cae0b641c8889100f639e430681f90b0a16720cec1010036088c110851f0ae60fcc1f08553033a1642142c8bd0d8222e2104c3a1074a36ea0cec02107d22324104807b1c4a0214400819d194a0e841ba420980fe20c442182791049081603f89a882030fcc1f883e1077e082417e84f502020ebc16c82d1071a0e1c330884d0aa61632080c20909ea223c119839b00360fc41dc802b048e0d7c1a48115040a371c6d4872f0852373c2e482550aca102c142895f112e040439a442987e60f841f485d50b6e14d42c6420598c2082427a888f069208cc17e839b00360fcc1f883e1077e08141da82d1071a1984426858d0b7e1754214420587e60f8401083e90752232c2ea858d0a9614d445285b7037e06b41028c6891970ea4447823307360fcc1f088cb14f2258421485bf0b1a152c48044299a9238bc12a8428911f0fcc1f085930a8e075227ac20905fa13d41d78361111e016c6308242911f0fcc1f0854d0b21203e1f983e10aa2152c2c844f580420fa41c4838d07160e1c03d84f50aaa006c2cec07f1086211c353884e89eb17542c2853b09ea251c4ab8a63125913d603f8825044e20b2104c3c1005a0064104888f09ea016c2ea85850b0223ec48c81f51dae240c0f08ca104860ebc16a853114c913d627a892b111e082400d802107d2248435389230c5624441c4838b1c9623fc03d859d101d24462b983af120f090c464c039194d13d64478209003218b41c683af04860d8427a8c9f046a23ea447c20900360b3c16382c906020bd412189230766223c49086a70d7e24ac48a84f71d19223e2c288fb1efa26d2104c01b0782249c53485d5151a248c34f86b5125624541c686990d3a3b7c321865d0966130c464890712220a44065888f05960b7c17f82f50a622164481891d1d4e1fac104826911fd223e1c68e77075e060c0db83210b0e223a546c01b14d2249c1f983e10a6e150c1808595151a29941d74a8d86be223c25284a7122a119c4874a69924e248435986a10d72))))) (q (q (q (ReplayFast.packedGroup 6 0x9c00d83f3078200841f48317076a0b541c4838d071616e403d89610a6225d44be89710b36173c6ef43178766009c016801905fe0bd479283ab100e0c5a1fbc42312a50eae00d839b01da0c0417e8a5f05ea0ecc19083ab084609f41fb89968847253c359894a87ef3a1c13e8a388757254c14dc99f1d0e290a08dc941122a09c44b54107936e23c444e887e81db153c076801b07e2006401583b30536117417f82f507563ca41a48361022a02d408d88c1117a1a7c46280ad020d0eae076829b08ba0bd417f80270a9e0ecc00d80af129e0c5c4a9869f1e32255a18bc01900560c5a14dc0ed00420fa41fb829a862f0d8c44980b507590a6e07680270a9e0ecc00d83f100560a6c794835906920d8408a8081020d0a6e057813781022082076c54f004e351c00d80ed053604dc057831706fb06fc410431787520eac013801b003200ac4a7894111261aa435a895712a63a3432886471ed219fc103861501790a6e076802700360a6c53c80c9071227cc2b682f51efa26f44a789410d520c5c2d78956862f1aa435a895704da254a14dc0ed004e091403f8820840b030c39540ed81da009c12640ed804e351c00d83610bae03b40df866d109503b6015835f07e20d2408a836106b20ea402d801900420ee40ce862d0b5e081c12580b50fb603b20cec8c1117a1ad4457413786be0d8c0db8239129e254c35a8940820f006401588471096205434f811b109e0df405a410189921d5205fc019005602d423480bc815f08e46a34027826e1754013826b004e0c5c0ce80bf026e17540578101003625844ad897b12ee0a3c17185ff0d3e1ad44be896b071a1a6414384c31dbe19744b388cf12be032c1bf8107040a0ed2083c62307820b2c298897104023a2a013c107033a04dc057802706920a6a013c317020e067405f81370baa02bc01384230712238422e4423820e02bc0ce81370baa02fc18b802700420fa41fbc0851c49009e00d802701920ee61dc83f714421a7c50e43f78d521ad452543b99486291c3518a18819300841f481bf0a35009e53c83f1004e00841438e710192286a18bc107033a04dc0578359053715140ea426f894a22f2124c8e7115e26b41378874840b09ac4b0897b12ee209435a81bf12d5041e0ce80bf026e1754057801b0766041c17a83af0ada0e3453c896114d9041e09b85450202084c08681370baa02bc52d83b3033a02fc00d8205020e29e2102c26b12c225b44ad897b12ee077c35a8dc71b92373c6bf804d0845067609b85d500b616fc057819d0202084c00d85850b02092476b8533194237246e782431b8a3a143c6873905d102fe09b85d500b602bc0808213005a18ac1808543040a16141218249017e0ecc2b6853314f237144b082371259081609b862b00b6081431e8890840b04dc057854307e60f842ca83010baa0fc4010829b069219840568e77050e39c41358961104904de1f983e1026e16342a4820485370c041f983f10e060a6c1d7420587e60f8409b858d0a3a147c057801b077e0c5c287820507ee2132102c01b114a0ee41d98e3d037a0812287c57311910fde1f983e905b20b6c76a8cab04d2095448043b987e60f842c9834906be0d6400d88a507e219841c683b5030606f40df81ad06ca28f44cb887b117223b406184fa862f0fcc1f08593015e006c00c83e900560b3c16382ff05ea2244102835f075622b411dc0b5023622c2102c01b114a0fc400c802b07660fdc0d68111016a130411d41378202084c00d813704920c5c10282cf058e090c4da86d6840b02bc76b81010772252c4cb827103b625d464f8ca104090ee600d827d04ee253c49688210d7e11740df8940862f0fcc1f081370a921642102c2430ad904de057801b07e60fa41b083b3026e0c04381856d14f216e44b0897512fa11c4356896a826f02bc1b08a5b0202084c2c4857300360f041f48557026e14c472583890ada231c16f82ff077208145178a250d4e28a2102c3bf03be182428987b70f621b743f682a50136081418b84cb8c2a10fa1dcc99713361a9c4d1431793ea27c435389fc840b028431c887e826f04041098589015e0d841e0801900560e343288ded118e0ebc08682ff136202ec1028277144a265c43d813713e1081600c802b017625b44ad886112ca04de0ef8a26815f06740808213003602bc3008317077218b409b89d70cbe09dc2e482430b12258c3b88ca8826f04040ce831713b60bc4311801b0c020ee42b985850b0617544ef89cf026e1ad42fc88db1396132c2d589e11e6a274c32e84c3040213f44d389c70a1e0a4410244cb80420fa42658962862f153c0578601048e040418b801b07e60f8429a4601833a040449b8213049208d469440af833a040410980af126e26d4124c02d003226e2057c0af049108161bf87b501961d2a0f7cf0f040902be0ce87e303de273c08081d90ae6144c3d887ed0e7e277c30083f307c216342a780af13b516ae1e085ab12b11cfe3f1819d020215cc00d83c10b1216144e789d704ee172439f896303b2144c3d78e630f0a274c6f6853d07711f8e0808213021a092239fc01b1b1e234432f472f81fe36c2299c7e303b607744c842758a8a14ca0cec01b033a09ce1d28d18833b0404140827b033a006c13a86d504e6153c27a459d8b3a292c3588a1c8b3b1af43528a2084eb) (q (ReplayFast.packedGroup 6 0x158c47845239376158c47a44f587820efc48482b31c8104061f8802b022a0404088431789ea1adc3558a4a815f0c5c05785770056008c08c83f1004e109c2914577804e03b400d868706ce0abc1d689bd0d5624da29ac55f131612121d6c2970c2e293c1b382af137a255a057c0af0759132e316865100b62242057c0230232006401580bd0c2a03b4013801b0cfe02fc3288273015e272a1d6c02301da009c1df83ad130a0b9c2ff868706423a9c3f68e6b0eb6132c4e143ad80360efc35584cb0046009c3438cf70a6a0eb4011811907e200ac10381151ed21d522b1c3270e5d152e47680ff136514d64fe80a31345109e30b865706a21a0218bc01b004603b44ed83170232009c1df86870a6a185421f80bf06ce0abc2134535804e006c01180ed13b60c5c08c83f1003200ac29a8a390d1e38ec7008617022202f41034535804e1a1c0118d470a96195c29a83670472253a29ac119003200ac05e85348a9727d40138687004604640168019005619fc2f486171452266c05e80a30a6a0d540fc894f03c2365a29ac11907e200ac291c115040d0c5e1398a190c5a194418b805b1122185425189f4847b08f436286af1441146e0168019122e07e2213c9bd129d101e18b842714290c5e36286c3147109ce1398a210d562862139c6c30d62291a11eca410d622852057c6a913c5008e01180ed004e006c0168019015e0df44ef868706d20dac11e81f103f2184c2a3854b0cfe230c4eb423d81da0df44ef80270d0e0dac49b8369130a28ec11e89ce815f006c0138245015d04de0138244815f008c0768027003600b400c80af04e61a1c1b4836b062e04dc0fc86130a8e228433f4137804e1a1c1b583690642006c01083e9137a253c49886c30d561b044a089571296380471d8e9f119a01ec30a893b0e8221740d88136862f09cc01180270d0e0dac0168369015e006c00c81f114760c5c13d802d003207c4481823d12310c5e4a788fb0d561b044ab894b1d3e23aa139c0af0046006c18b8272875700841f480751c4a16bc76f4317880e22a2057c0af003611c450e86c50a9e28f211ec1e114ed02be0118027003600b400c86870c1a19fc32b836906d602bc1d581f9047a0c5c4de8944862f0da41b5802d003218341d581f9062e26f449843178d5e0da41b5860d07560c8417086091a8e08e44a589330aa223ec29982a10abe1cf42be81570f963a947108ec8847b008c013868706d20dac01680190c1a0eac0fc867f0ca2255c4d1823d145e15dc18b43ab8782148c2a58f7c847b1834013867f0ca2008c343836b12ae00b400c8a411a8e154475b823c815f1834013867f0d0e0dac328801b0d8a1ac44ab8a410aa209ec495402381da009c00d88a3004622f405786bd0d622304462823b8c1a38ea057c027003602bc12288c0815f08ec44d8023117a22bc23a802b0032119c05b8679004e0d9c0578892847722bc01188bd01da228c013801b07e60f8400c83bf07d200ac14f823b10a602d41be88c10d0e183421f867f1c76229c4568657118a02841b686af1b4636241198483095a1e8c2af87cc86fb009c1acc01b048b19b46a3423b804611d445e402381da228c013801b05da1adc36186ab118222bc46286871c76380419086150c2e222c453889b0e82214c11d84f90966130c01188aa847722bc0dd881481db03b411d8245036e0d64013801b0d0e315446040ed86b208ec12281ad036e00ac1f8811101da0e3400c81bd075e0bd405a820681db0d640138687047609140db802b07e206b40888019037a0d6407680270036315451e88c11496130435380b708ce290a12eca3914821a7c51e424584ba09141ac80ed004e006c3438c55147a28743568a4a84bb03b41ac802700361a1c452424584760d640138747048a06cc00d8c5510950916076801b004e09141d5850f06b225e400d8027048a0eac1be8019005602d417f851a848b03b41228842849b1aa451c424586b208ec1be83f1035225fc00c802b037202d417a8a371cea097414b8359004e0fcc1f882450c5622443438660848b0d6407680270036093412287c28a370d64076851a86fb0d64013868706b203b4013801b114a0c0433c837d0756146e28783ae86fb22e451e8997067e34d21acc23b01da009c00d83f10056146c1be835906be0d241b081150a2614d2216c60f085914d629a81bd0a6a081c458889b10a6119c2e788a70142368a29ac20711821ae4457437d8476009c1be81b3015e20821bec53504760064015885b004e0fc4015837d069a04542b1437d8476146c013801b015e254c35c837d128114d611d851b01da009c1f8802b068e0d6c08a85350ac702bc10388928a6b0d6c1ae801b003200ac157880707ee254c35c80f51282147623380b68a3708ec076802707e200ac28e894b0ac614d41a38115137a0abc28d45638366210a29ac563003200ac05a85348ac706e4421453587e200ac28d81110352210a28ec23b01da0fc4015835906be0d241b081150a26146e10388b88a27006c00c802b016a02f40de846f1149143e1f983e908470e242b143ab875617342e08ddc8757376c2e38dde862f07846e6423b81da006c1f8801900560ecc18b8f2906b20d241b0811507560ed418082ff04750eae1f9802107d20e241c6838b0b7201ec4b0897512fa1a844bd431781da) (ReplayFast.packedGroup 6 0x6c34f89b707f2266c19783810c0a0a3c3228625077e253c0d88977071216ac22e8a3105960b7c17e82ff034e09a4491887f0e7a166410085f10d22399425980c508a2281a0d8c01b0d3e253c11389b6834f0b7c17e82a103b6248a01fc0b1015e006c072869f13b61a241dc868505ea06c40fe801b0d3e26dc45e83b507f20e2c01f88f110fe030c0c281a683fb0bd41c38347076106c600d869f07e200ac0c181ad037a06dc478811110fe22f406181a7136e0e1c1a383b6834f191419a8587097a281c253845313e9039600d80b10d120ee405783f1003200ac4ef8a43034e06c44fc847311060bcc0fe8183035a06dc47a8111118202dc061809f0982039419083470dfa26ec0ab864d061d07f600d80b10d1202bc4ef81a705ea0ee41f883e909f2116443684dc83631a2400d80b101a2097402d80af13be069c30e81cd07720bd40d883b4839b0fcc1f882d9070e0f5a0d8c1bf1095069e0588a43015e277c00d868901a209741dc899f05ce17fc0d382fd0a7628cc2a38a2b1e5a1fac3f68e631cd61c644bd838913e6117431a8321036e220c417809d1181069e058899f015e277c00d8689034e249c51581df148617fc17383b91e5a1fb473582a110960c840c441a78162006c34480d10a8a0972090c1bf0769034635386a1148502c600d854f08e202c435086a3142902c651e86ad143902be00d839b015e1a242138471062d02be0578a4b003602c41cd8a4305da048451585fb01a213a40c740d1815e292c00d80b1072e0e6c52182ed024228ac22c8a0b0bf6188c76f8e0b11ea26ec1bc829101963a2c00d865f01a2154c46f418f8cbe16642d785a90cb223640c3c2030fad034632f820103fe23642d586588163006c2a7847106e102be00d80af016203442b1412180360e6c13a40d1815e11c4058c01b0d6e0e6c01083e9117a197c18b80b101a226dc32e89e100f60c5c1c9865d0d6e200c18f81310102211a068c01b07361adc0688a7d00360e5c0d88085108d0346148839b00361adc1cb8317024202c447883790cbe0bac06180d10df2056e0ad85a90b5e2364101865882b707f400d83c10a62236410182010cb229ac46f41218036197c1e086270c52236450385a90a62130c16a869c81a3006c35b80b111e2030c0c58379062e0e6c32f871701a216bc79a826b09661cd2068c397073600841f4865900f6094c42381b519b902c600d8317072e13240d084f8815f006c35b839b003200ac08c833d015e026c103865f072e0c5c08080b1016a21fc05b84f505d6063c4db829106ee034447883990722114c2648e9d0b5e281c46c8951039903460618763099e1d62058c1190036081c1cb831702020e6c32f809b067a1adc06888f1030e04841bc80b108ae266c0d38a07051e0b8479d89b70c52032c39e865d0eaa399438989e10966056c12b8658840f11dc08c8019005611ac05b41cd8cb203141018e52834f026c19e8119003200ac4cd80b505c23cec39e81570ec623c4068c399034e0342096c3991be902be057812d00360e5c35b80ed08a6266c2348a0710fe063c06284fa825b006c35b8121894e27d2057c0af024210b419e801b0d76128c29b85510a8619b433584a7131227b448789eb05c23cec27e81df039a1d0a090c6790c560a5c15d801b0cda048467f40af815e04b42168471158d04b608c801b0d6e0e6c1cb8317020203b44fa809f14fa0e5c58f81bb108d03b61df8630815f006c35e80af085a009c23a898d0146279a057c6b707360e5c4cd809d014629f423489f4804f176c4c4809d10dd008e00d802704760dbc6a380230cda292a011c0af003608ec1b782450daa150c011835904e61a944cf8a2b05c20ce40768883031e027448987450e22081c07e812c81db02bc00d823b06de03b423a8426848b0dbc0768027003609144ef44278b3a278c4ef86a313950eb611e89e30d5a275a1b7c0af0c1a0d640118119004e0fcc1f083e90d0e19fc456820686b309cc057802302320064015837c84e702bc011811901da009c00d83f1005609cc21381150d0e0d9c10383ad055e26f41ac89370d6225021acc019005611d428e4273803608ec13980af0a9e1b52139c0af0c560a5c30888910476008c08c80ed004e006c1f983e107d2278c4ef86a3139609cc6a388ad0cde243211dc0af0046046407683f107820efc015823b06b2277c1b786111c82045413984a513950df67a080bc86df03b411d835913be02bc0118119004e006c1e083bf18aa0dbc720860f058508ee057802704750d66013835906f9128e25389f086fb008c08c80190aee00ac057837d08de02f44fc84a3143a0404103437d86fa008c08c8577003200ac05a80ed1106267c0c7809d067236846c9836f0eaa3da41034577815e008c08c801b07e20f041df802b0c22390408a82730ac7153c1b84523894628721b8c371147a1b1450e43718d761af450a4273815e008c08c8019005611d423380b7040d07be30b8a4e826f09cc48240af81da07bc00d80af026e277a125c46910d507be0118119003602bc1cb8317020237cc12580af00460464076836f03dd092e0118119003602bc1cb8317020203b4013820709ea07bc1b882af04950826253883483df008c08c801b015e0e5c18b810101da197c01083e90a463b7c2d781ef0411148e29186b7136e))) (q (q (ReplayFast.packedGroup 6 0xfc400c802b1e52231c73b83b3033a0bfc1a480b5022a2c7a04ec473016602c401f802d003200ac05680d7110e0ecc0968957019e0e1c0fe834b076a268c46280b505fa02740c2892b03e205fa067c03f016202cc05680d7110e04b40a1802307e200ac4df8117113a23140ab838908ba033c165801f04cd055e4ab822712f904b61d981431e520d240b188c5113a26fa06bc0ad028602cc05883b301ae3ca4042834902c62044416889d1029035e05880b302ae030c09683b302b6035c4db894f044e25da06bc0b30162055c0968e7705ea1cdc16f85f9016602c41d9832102ae14e42a2863903aa035c3f587ed0bae398c735859902fa24740c388fe82fb14cc3c282a1132502b60ab80b3016202b40c78101076604b4794834b0c6e05f20c7c157018602cc058803f148e23dc1c583b3076a0c8417e82f51256268c2a2886303be28ba0bcc17309f102b605980b1007e008c00c802b015a23dc1c583f9076a05e400f80cf05ea231405a8b1e819f02cc05883b5059e0ecc0ab805b07e60fc41f083bf1e520d2c330884d0b2902b60ab80b3016202b41c680cf07f204b47948c1102fb2334467822711ad02b60598157019e02c473b83b305ea0dcc05683ab0be620620abc157018628e400d80b1010a0d920adc38d0cba0c7c1a5810082af006c35980b3007e030c0ab838d016202bc1d983b506420bfc17a8a8910f6265c7438ea707ee1fb41af8e6b1162027424c4157948e1acc520412d9cee0b2c1c68c30818711c406140e58a66246448181e111f5035e4b6891904e22512061c0b3016200fc3278a2108d612844fe40b3815e02cc0ab84710167006c05780b113b61ad44e584f9015e006c4ed86b5139602cc4c282e70c0a0a3c01f89e30966130c26489c711b6032c06b89a7065e030c435812d0f660392096c0af13b60b9c3c98e6b02f6039623289c281af032c05789db0c46006c32f803f13c60f041df865d1c82382c4f085990b52196446c838304061d2c16287bf0f321f5c3d989cf0c32270a061c0af007e278c00d89db0d6a272c26189c70992236c06584b30166261417384690f22270a059c03f015e278c00d83c1077e030c4ed85f90d6a272c05980e51c8204b426480d6825b02bc05880c313b6006c35a84f91395039605780c313b617e400d86b5139602cc451861d058502ce05789db003600fc4f180b3138611644e380e50bca186c09689cf11b6032c239886b05e6180c3c887eb0966398c0c7869681cb276c22c89c70c46197c14b862d07820efc4488e410c86269c14882750aa614e44e788df11b213f417882fb14f502ce1df80b30c61030e057801b0a9e275c35c8471139502c605780b1018603940abc9cb00361ae42a789d681cb02bc06180e5018602bc05884671386129c45140c38162030c0db8467037e082440a40c3816200fc1f883bf07d2030c16b82d1071a0e2c1c381cd075228844df88f709b2184422889a3141a0cbc54d40c381620c041d780190056030c0ab835f118e0df41af80b1085a056c25284a1114d056e015803f005a00640108a21015a20e20abc0b10a8607540ab835b026a146c4038941085a128449d41578162150c0ea802d003215440fa88071282129444940c381620c041d781570036056c1f983e10b26201c28d82af06b6030a0adc9410d72252a0abc0b106020ebc1af88c70a26030e216801b01862b1c45c40c38d722b1c45740b1803602c435a803f015e030c4f189cb02ae13dc3aa4157803602c435a80af0186272c0ab81ab1061055e05780c3003602c435a89cb01ae03960da883081af02bc46d89a70c92006c35a89cb114622641878759094e270c125837f052200fc05789e30036197c0ad8edc8187006c05886b5030600fc1f8802d0032008401580d10232030c1dc88a510720e3405681a901d22504473811110ea0d0406789ad052219241bf876304921d642598edd050e3a742d78a11040625aa061c01b0d6a034408c818307e200ac0d681bf037a044440c884f1022030c067882c8187030c1c6801b0d66210c1488649066a0dfc18785870eb212cc76e82871d3a16bc41f82031049034606881b7037e2052068c02d0032008401588af036620e2058c03f015e276c523838d01620bd41d7884706b622f40df84a5143102c64cd80af13b602c419f80d6816302bc4ed899b02fa02c4068887f0932027406bc8bd0366211a068ca19015e276c0d7826e819f0e3444040b1815e276c01f8a47071a0fc4015873d02ae02c443f81a5035e23c408888bd0ec622044db40b1807e291c05880c3018a23c406b8a06816302bc4ed899b0306211c0d984fb117900fe057801b0d1202c41dc80d104ba039434f89db007e033c0bec1bf108d033e00d869f019e0e1c4cd802d003200ac1d983b506920d2c17e82ff129e22f449181f110fe02d475440cf80361a7c4cd86450c4a0fc401083e9005626dc1c083b3034e0d7c45e8115019e248c17e853b0b7a11741da8a3112ee0e2c2cf88f100f603fc1298d7c819f0fe41978605051e0b8c0d8897703fe033c1da838b11e20c3c07f87591a0a084437c81850eb6032c43f89f508ae281a067c28f05920bfc43f809d1e761cf4067817d1cc906c6171832f051e0e242d5845d14620bfc100887f013a3cec39e81571cca0c3c0bec0c511e2281c262817c834f) (ReplayFast.packedGroup 6 0x3ee074889b064e2602074c3390646227a056c0ad01a3007c03f808a815b0fcc1f080ad0a8215342a985550b22043428a80d108e603a2068c62d0036194444885f707e60fa412181cd003200ac05d81d501a20b2416f82fd0d323a340ed85b70992040427b85bb01f6061c08386390fea39142e989f110f6265c38088ec830f22e445e86c1114503ee69c891f050a0dd2068c62d01f6088401580190176022c1f8808500fe061c30f80d081f70fcc1f48225181a03ea0c3c18307e200ac0ec82210c3e2004260888b10a6081444d40ad815a04362b984d1030d02b61f883e9015a11dc230847301d2175440b842909a903a6045801b03b60e3407440ad8ae618b432881cd003200ac05d810d041202b42c48039193208d449d893101422172104c10d0c5a19440e680e50b0a082400d85d3116a2892104c10d0c5a19440e680e50b0a00ac00c80bb01160fc40ea820f004e3264448824318b2183400d81110202076c0d483b283ab1614045836b13fe05040d981af03a90436015862d0ca2073400c80bb021a15cc344866301160824121801b042234e46cd843502560e8445383ef138508461088d951b3239541d08401083a174c3c687a90d8d089e0158019017633cc108c43513d213b425442098072328a103c15b06d23df20ffc8c5117a1aac4514157810a022a064c157148e032452041fd91a6006a0cec1fd1442067447b41fd83fa239c25a88e283fb12e425e8a0083f30b6409041ef8116048405741d583b6006a0e6c3c1077e07e20d3c09d011606fc1c68f29069203a41fc88c1020226ec441889d182223d20c5c8a5003502b63098a4e814706fc559408b834e11c405188350116016c0568615149e0734146801a814707340d3847108b211cc05182eb05da21fa051c0ad0146062c309883c83170734045801b03161aac2a28a288317022c02d80ad149e151451740a38c0e073404580ad0316075405180a110a621fc0ad863910ba1fb4735895483ab062c04d8503011602b4016801903aa266c43f8617013e22f40ad8369014e0af417b81f483ab073400d86ab03de006c0e686ab03a907be045805b015a21940f7888683ab02b404f884f102a20a432887148317022c02d80ad0316211c0fe81d5149d07f600d81cd0d56213a0c5c8470c0e0734045801b015a18e43f687f51cd639144aa891306420e8c19c818b1156056c49e418b811602b42d68e9b10b9022e00d81a7011602b400c802b03fe20c4421882903fa1b0470088471032119c3068475106a293c40880bb05a202840c58e8d09ee32420ffc0ad052e185c52781fd8036022c41888430d5e213a0fcc29703e3185c2fa41e1866e24ca0d7c6510cc9069e00d808b035e20c40d3883a83b7101c4e589db0d7e275a0d7c0ad0c1a06bc41d418f831e08f44e541d58c2e20a20e6c08b106106be0458831015a1b1435888430996213a0d3c6c3108d034600c802b114e02dc260408b839a06bc17a83af015a06bc17a8185109e208c0e6808b106a034440a83f1077e0fa416b838b15521fec40c8451034e20da0d7c1af015a022c41a861501a206c20e6c1af015a022c41a861501a20d740d8c019077e00ac42d843e835f02b41d9834d06c220b4410819f035e0ed41c48227104906be1b0835d059e0bf41218f7d100d067e16382d10769055e0ab86ad0d4e28620abc24d1429034606886db015903460ab80d0830f185452740d1815a0d8c08c808b106a0344421801b0d5a26c4328884e82af067c0db80ad06c6046404583f107d220d406888191362279432b865110523a6c416884f09b2208425c832b1a75035e71687b281931a9c35f8a208117032405683c1005a00641df80210056006c045862d0ca20e3406b8187107206bc42181570d7e17d43068846835f166405686510c5a0f041df805b0b5217d441f86130c1a185c41e884710521e141818ea6830f02b4045838d1d1a12cc0648e011d6a206441b80cb08e2310c4234157815a0b1c13e83af06c22082045c01b109e061c41d808b10861a9c2388846811715140c3883b107a022c41281570e3214e441f4157811620942388847019202b473187eb04e2055c410881106c231ca045c471108e03242fe8213015a0e2436f8e57105206bc40889351d06022a0c3c01b0d521ab4423854f10850326056881d0192035c42785531086006c3538555108d032640e80ad0362016c29d85510b7a006c42380c9030e293a064c84f06661aa415180c9107506c640e83f307d206c42a085b28363143c17e80ad07e600841f48e8d076a39c415185410b6d061e05686170c26178c29d805b005a006406b87b91d3e1664190836306c2090c0fc8807128e24c44968893128a0b9c101818710ae1f5a0d7c81d1052077c41e41a7897a23f20d2c2f305d6276a057c0af013a277a01fc09d007e292a0cec4b71419063e26f83ac80df08dc03741878c161d6a0c2c38d0c8d05ee172817a82ff0ef42ee417d8c5a111a0b1c2f31e7d02ce35780b282b70dac74d415785e6180a096c19f0db1046e13184ae81af0e34136409d8cc60272067c5c31c61030e2ac8508816716fc5114073881e01ca058c1291f1d02b6425809d815a02cc058801b0186027445283b90e6e39dc165838d1862033c491894f04e225da067c6b5023502b6059801b018602741dc838d0162)) (q (ReplayFast.packedGroup 6 0x35e11c800d1f2903462ba8516819318bc1ff40bf896e054a05ec38d1d1902ee27e84631df102d61d082e8815f3ddc0cc8304813f346c04f8401077a34842e88e9105a61e243c687870f16189c367872d0e721dd43728153189602d4001803319e202ec11c855f015e121445f8e2b0456263c14580590ce6199c27e825108fe0bac062892e81771bb42e883bd0ab21ffc1ed8ecf1e96337468b8d0510ce347a05ace910f12312c20087870e5a17441698085077a1c3405786ed077a1ffc7678cdd1a0a08e46f18ead1a3e0c1c45940af931e11fc367898f090a22fc2408673101902b638d8f76813f346c04f80ad043602bc386409f9a3615cc04f80af8ba6349204fc0ad013e3462056c0371a31028e10b863e814300dc04fc4010fc21c347bb830505a61e1c3c58607086a13f43ba86e50a22054c7b687b7018a0bbc2e2409d88021f847bb830505a61e1c3c5860709fa08043ba86e50a2206547c48f6d0f5e031406b408b8a3e0ae202dc48f1aae353420483bd1aba11ec02d8d590cda173c29a405b9a9a123c6ab8d5d092231b46388493109a11ec1fa83e300b616342df85d50116356a02dcd5d092231b46388493109a123c6ab847b07ea0f8c02d89c90b22356c2df808b88120ef4041c56504aa15844a1405b9aba12446368c710926213424783f507c6057c041813106aa3d2402d40839aba124c1f5815f1cf226c4041812f01223d2405e85bb1de5020e2488c6d18e2124c426848f07ea0f8c02dcd43198633ec019865b13d2198c33887730b2a34e437582471c2e34b201fc293052a1b32016cf4912fe124c623402b87120b2c17a82fd1b0e31a2011c01911f22a8434d401b8366016a00cc0230032006c057402188021c1472e83ce8037027400d8019004211ac52140218032008450e801b0056154c23689271106151451585ef0fd61fcc3f687f51cc61ed47358e450a7228cc27e8785005a279407688c108aa026c0c88163141500b600c8927145617ec178899f03be0a94431823f0a2100ae319809f0043119400dc39b0032022c010838d005600fc04181bf005a04841d9801b013a254c17a82fd14be0c8414d409f8032062a041c03f003200ac0c5405b86be050201fc019004202744fc8301071a022c32781ef036600fa015c02101160fc42f6809d00320fcc1f085530a8a16542eb85af005500fe29188c0805b069c1d9402b924e25ec1388952804300fc00cc0ad0042006402d801a803300641b183ef0115006600c8156804f136c2424019804202b4045801b003206e423b81368033006c01080ad07e60fc4016801907d200ac04184d90222071401380c90aaa14f42a4846b08be16cc05b819d104607dc07c820f01ca0d842604027804202b40138083038a006c331808b005a00642a98545134a01fc2c28a7903ea1b7c0d880e5044e34b2041c01b011606a402dc18f0a9e04da013c021015a006c04583f107d2183409b81a909b2022c01080ad0036183409b8615077e11e422882cd05ae0ebc33e89a480430084238802706ce119423980ad01160064015801b00b6029c05b81b502b61bec469405b803600842388027015a0fcc1f482cb05920bd446985850a72007c41385d6804f02b401080270106016c01584730032119405b882303f9016e01584730032119405b88230c2e022c1f8802d08e2151400d81ff020e154c02d81f5057a0d4408a8b1f0356028405186ab10fe26dc4a7809f1451028e4df888712ae28bc04fc0ff013e07746c24083804200ac01384730032119405b8823015a00b44f1886b1386006c23881a511a611644e380c5010615142a981f48107208c4ed88a30c2e022c1f8802b057a0d4408a8791097a2c7c0d588da804f02b400d808b036a11c401083f107d2116427c84dd025a234c2a9808300da009a02dc92b0146248a013c8ef004e016c49580a38d56242a02dc27b04e2258a013c9db04f6248a010c47309be02b4331808b07e200641f4802b004206d4238846508b202ec051801b09f2137405a836311a6016c2a98545040e03940138243156502d6045813b02e6020a051c36b13fd009e64a876b1939008623980ad01460084013865708ca229c44d88a310a6182c074817b1cd61fb423888bd03fe3862013c02b003202d423280270042195c3218179014602b404584710036041c05f80a103562c7a05fc0bf13b626144d3886b0bfa0cb41878f3d02f502fe07d895d017e1aac4d18741110d02fe4cd89b70c1620bc79e830e814323c446d86ab11ed00860bc808b003200ac01080bf00b611cc05a84650142009c64c8c8f07a623940d5854a814300ac00c80b500b6229c44d88b910a623940508c98817f00840bc80a309be02b4331802d0032043400d81ff11a61a3c2398465017e11642a985390a8a009c083895103ee03441198585003e127417c810106f6333c1868d6e820304046668d6d1b3e324c0a840d186da0342083c9fd13ea1aac4e140d1805a00640fb810701ca3652010c01b015a0a6408680a303fe05e404583f107d21e0c010838f06360344121867d10a213e40dd81b1017e009c6244021811600841f4807b00fd05e61f8802b011604440d5817901010436315860d1121028e04581bf033e028c0868243059e07e2086c1890115028e051808a820f0b044d381e1130104066cd84ab1b59) (ReplayFast.packedGroup 6 0x14a452980e30f81032e038814b02c6087c057803b08021f841828435196a03d42188cc7199217542b48c3518721e1c3ba878d0f521ce43c48723085e05cc28685070a060ef46598419199613b40b88cbd026a02e414f81cf03c6086410a80cb069e0d9c2c683e3140632dc72d8567101a1f441e783cb0dfe0334073830b1621032e5e78a9515fe11c422c81ab17ae2f345d080cb0c7505c63f2824f1e4e1a2472541638836052a0acc3a91ba605c20aac5d31ee1052e6948cbf043600d40b1870c8293050c4bf41078ba634ca07fc6cf0909039634a85b881471bb43ba80a2818f03947ac40a39c6e25bc7628ec10706080c06581590bbe1c5a032c03700ca1fc477d83c70de21bb430386e50ef21e1c0518ed2807f00dc0248401077a385c10d81cf046a1b8c37086e5001e079415b8775007e1e2c2838efb02a61c147ac8629018e125c3928176818b03ac34140bb8b3202ea056c401083e1e1c3ba815305a61e2c3728789056e00dc7b6870d018a087405640eb882a062a05dc19f01763a42057c03705a61c3410d80ae819f091c79b402f82f22aea005c071019e00bc04f81d9009a13bc20080ff001603ac65f8cb7116e3ccc5e38aef196a1e1c0a18cc50af61dd420a848f079a14142cb40eb809a13bc2008f331cce2bbc3c487870f16050c0a4814b056e1bb43ba86e512de054c7b58a450406110431480eb1a12351467b848f082a13740ed857a81ff013407f8cc709a62bbc2b485d5196e33140d8810681ff013427785991e66061c57787871a8e05542b485d507b900be04f84011cc200bc3c486cf01fe157c11c81dd933a332a07fc071019e16640ec80ba805f01c40ec809f005e32cc67480ff19c100be0cc8071019e021408d84190f0e1e043c482b7013e13bc0ec8401077a0f4c2b4851f0baa3b540ee8cbf186a30e445b8cb503be088c0178cc508fa3b1c2b380770002008429285170b6e1a246e984bf009e3d8a0efc4190baa13bc0428ccb074a174c55f8ad700f20ecc72b84650a5507760678071010a027c20c87870eea3dac29285170d1217542b4884903b216640c3878b0dca01245228cf71daa147c08d87810f1a1ea4277840107a6077411181fb005e013c0aa862100e907762ab8d4b0c660e942e986c883b7141440141d5849e13ca0d8c3e507be08c479940bb8ba20ef42008789131e157c36788bf090a08e4339849b0f0e1dd43c482b70e5a3dac77d80ba831712342b88100830f1d9479940cf813e033c0d8818b03aa13bc0c341d5809a13bc6408d491e662f1c0108aef0f121e1c0a4814b056e1bb43ba896f1d82080c0758cc8831733ac67084ef145a1e24001c72d0d9e170c20083bd0316263c242800309360c120d8c0cf013e06c46b2873b19d106c603880cf013e06c4026840115323cca0d8c1d919c203fc65940cf813e033c0d8857309de10041de81cd003e351423e8f67145906c604f80cf03623324662847d09de2de421041b180e2033c04f84ef03b20ef479987870362378c0aac1551a8906c66b280ff1a9102be01b84010e1a080405740cf813e06c42b98401077a07342e1801f019e34241e18d3510ce33dc4048cbe839b007c6a441b1813e01c40d88cbf013e22dc7998789199206ec3c68739037106ee65a8401077a32f443381a7196d06c627784b303b210041de80491e661e243c6878b0e721b9452281551a9233dc0dc81b11a6906e62e583308363219c68481a78aca396a0aac7050f161b943c387750f120adc01b81a51df60f1c2198154834b00dc04e870c833f00d47af4173880200ec7bb413b82e62a5a038c09f0276246c03841879c3628b2038c13b00e2027c0268401100e1f9c12986f50e723e746b3413b813e067c09d8cdf030e338209dc09f00e2007c09d419f80e206766748199803e351a0c3c50b030d06466f78efc831f19dc434418b84aa38aa0c4c5670ea103ae1de8037160e3bec01f8d7101d5061e799803b1ee905ee09484b082f30e7c54141739cbe3bba0b1c5d31a95056e20a8ed51c3a04020abc5d3199501c6038809f02773ccc3c586e51a52282465f40e98ba633b203bc3c7078a181c21884fe805f0f4c077802e80e304ec04f815700763ccc3c482b7078a0f1c3c586e50baa02142cc8e1701d230ec659841900ee332c2e983a5157e01e419283f900e221545454157997603fe01b8f330f120adc1e283c70c0e1e2c37287870eea15cc0aa80fe82a3174c6b440e99e661e1c3ba86ed009a2bbc3dd896f1d8a03a4760413b827600dc01d8cba827715cc04f8f330f121e1c3c582b70eea1b941e383c5086604ec0ab81510b9633220abc1550b9633520aac0491ed6015c10085cb032904ee04f813b02a23ccc3c4872d1c5e33220a8c09f1e6636943c5413b9e661e243c38cbb01ff0adc1e2843108660f1c2b98401077a012438682d3042e027431380af08fa00fc2ad8750805f374c07f4019803200ba09bc01910ed035600c80d482630064615412d80322922090c0190975043600c8652821700646c1410780322682080c01907f503fe1e98db909e503ee1238e94813f027c65c40f98b962a3a004c253001103b643e8f5a80130c242448155147e1bbc384872d0012042a074c0eb04ae1e5c3eb40e58a321e1a018c4011db21fc2006c56504aa08dc4928483001a00c2004c0090451)))) (q (q (ReplayFast.packedGroup 6 0x1d7404640179bfa388c3ba806502d1003e000800b1aae003c68e80330baa147c00b8d0d007e34e41238f83026608b407d80cf1cfe3574554846908de088c1d283b51d1a0214474403f9a3a139423e812900c633946a1811b083202446368c711986021401b8ebd085e04140b684f300ea013c6e940178002003c68e8d5709ca11f400585d5028e047c00b8d3901f63574331879f0111005e000800f1a3a01dc6ab400f801614042ea8001198600cc01e8c6d18e215a407a8d43006e003c048880b0ff210bc21d85f5078a005c3b480bb19c9003e0008d570066002c07a80e31a7234340928309046e35742d087a507b1002e0008d2d1986086c01a804918da31c42ea8033077a15a46a18e170dc61ba437086e70ebe0adc39c871f078a10bc01f8d57082a27dc672800b10ce3434241809b1a3a021408f81cf046a39bc007810301b9026e077841501ea04d40b584f7017207141548158801734e4120808d1a3a039c005408d9a7239cc6868d5d024a02d201fc0011a8634b466180351c2e1b8c15b83c5086210bc373871f0dc21e043ba86e90e7221e4024821b007e141c2868c6b18de026c1de840908fa054c77b84450a4a03a469c80a31a3a3c0c2728ce5083216cc34481cf017e12fc007877f028e0232051c0011986350c6968e170dc21dd42048ef70a4a054c2208c6d18e203d409a80b9055201c467280bb014501c620c85b704c601c46e940e98eea102477b85250002086c01a824101d2347478184e500163392074c0011aba0e842d08283024a093c68685b70176106467240dd81123572051c40d000234b46618d0d006a086c6054021848e008401484c6814317542b484191daa03bc16e864101ee147c0fd82ab019e3b82039c48f0f2a045c0a0835306ad015e075815a8067015c2ea8569000233ec0198d0d135e355c20a80a11a8500ce0008cc319f603f46a18033081a17542b48599000210d40ba8dff1a5a27a4050851f0ed20f7c2c680a300e6198c3fb4089874a13c40cb405780ae02240008d2d198605d46a14089800233ea02dc4eb097e065c1ce868c80af17540008ce519f6330c02b8d0d10e6350c2418033086a02244f48d390ede03ec71089d080af000467d8d430066012408d8419000231b4638851f0baa15a406e89e91a3a1da43b9805b0eea1bac02b821301d2355c20483cf0a4a155c28b88490c821d540ae82dc81d3057c08d84190a0213dc0028ebf0fba3d1c220844907a2149429640e789e2357205dc6ed13ee38dc1f58148816b0c241ec40af8d2a02b632881eb099a02b40d789b108f102b61b5811c8047048401140a59036394442040a193ee1b2a047ca850b6d01de27280a480cb0f54127849e807f00dc72183c68063091c4e44021855e04d4768400b83063c441cf814303aa0a0a000c0010306002a001c48703110006000800311ba00fc0ec8065080202d43f840038002055c01840018042000405d80028043000400185990042338407480ae804300040ce80210ba6023a010c003007e175428f841900720124280809f03b210041de80211eb210746a584df006e01dc3718777014101de6418c8700ed0086001859908021e1c3ba8ef70c4e352c641802081433bdc0a980570a4a110410985170aae358c31e816b02fa1352047c003083200fc08d8039013e07643f080a105a61e346a38c610a4a1ce42b485d50b6e212412780f1011e33dc0568d3501c70ad404540ad846e0a241d08d4a811f351c2ea803f0a3e0b4c292859903b200cc3868213042e155c6a5847108d613b460c8c1d086e0652000c0011965001627b8693138900060018419011e32fc0ab803f000617542b4809f0802107c3c4878d0f0e1c2415b87390eea27a465a80f5000200141e78cbd0a4a08dc2db824f05120e84665408f803e32fa010c037009200fc0ec8401077a1e243c582b7017e01dc3728efb078e008402b84330862203200bc4931405001615781351da202e4014842f070a0ae2000c03d000200147bb83050a0610bc4058cb7021232f409a80168007000c0478d65039a23746754003811e027c05680e31eb61e1c37687890ffe000c67040e399d2013407c8ce8815b06642e8801f077a3d6c3c487870d9e1cb407683db1a1234d411c8ead1bc60c1c0a68d44811f023c0568ceb08021fc4376878702aa35a2047c09f015a023a066cdf10ddd02d6376878702aa352a047c82b08020ef46708ee70f121e1c2b282b71bc6396c4f4808f19cd029e0538015802a3b8a056c0cd016a35240a880ac80ef00dc15b80bf1df601dc24b8750819b027c05a8f0d007e15cc0ec80cd0b960692066c4011a8a105c0b584f71dd21e243c3877502a6110426a847b143d032e2b28f78816b032c6648cc51dd21e3439c8789056e172c6658cbf13d202d40dd40cb9e1a332205fc481031102761cc87fc811f33647398cda80e71bb43ba80bf1c6d01c6400808f009e036201fc14b007e01c42b98cbb00e6041c0574073997600dc024857318a6315c20083bd0b963b9c169870d060a3ddc3c38527013a181c3ba8511079a1ed422180730ef901c601f814b003e337c7aa8d2e807f052c03885d3007e332a038c163029600ec10f80710306100405787e102e60c143c385070dda1dd46648cc70baa10d465a80f5019a08d406540cd80c225bc762807f04ae) (q (ReplayFast.packedGroup 6 0x10fa02fc41913a900b6097802c80b7105c0a940318a3e00c2002c48d0009016617a818480a7189c061403f8026000c2ea851f004a00d418087030ada14f42da40358ad2091c33d89d912d2047a012c0130006147c2ea800b0ad203ec74a858d07be0f8c08f84231006231c44283b3002a008c03f8d371aaa04844944023836e0454004401985b600d2004c13b1a6e353c0048ce2802700640018415002617542b482210a82023a009c019082a01cc001807f001617540ec8569004a1a5434980531006355406d80130d0639e4153858b004600fc07440538d2617542b484151daa000c2808573001600e40d7880300a618f42bf40538cf2016c69b402580fe002c2ea802500ee3552012c019082a1754725856910e201cc001807f0a3e018c01280530b1a183405280c480a710541f18a7f08b6041a01fc11102062ac201ac2d904ce032200cc03f0016000c0398d37003201fc2ea81d91aaa01dc3aa8651006a26c473c8ab10206044427c818308e60e84071403f8016006403f85d501b6355200cc5550006002c03f80730132140428f85d50ae600e431e8641007e01fc0d786831aaa195432b8013003213e407e80ee803334dc6aa862b00fe016401e80f500be019403f847103ce026c0e480ab01aa02cc00c82d500a5017e5588ee508ce017a02cc679002a2ac402c8115022e068402fc7270d8a1ab45624059898204fc394403f8c82000c005807f00e6026428f85d50ae600e42b4858d07be00fc69b805909f203f402f40598ad21754320851f0b1a0f7c01f805b0cf20f9c31e862b0a0203d402c80c700cb04bc04440598ad216341ef82d705aa016402981c101560192063c641007e016c33c80f503ce07b40598471039102ce06a8180807f039c05982d7007d0266001851f0baa002c74a89d9035e145c29f813b15222a541408a8080e7175400182470a02147c2b9800b0072276408485691daa39fc03f80990892024c08380c701a608840fd809701ee01cc09c8b1f01b901ce0b7807281ef13dc07881670391034e2b485d50a3e091c4ec8e7f0892041c2ab852f04ce03da063c5690baa000c28f824713b2031c110853f011d031e2ea80030a3e091c4ec85010ae6002c01c81090132284c235848a8133175400182470a02147c2b9800b0072276408480fb00fe034c6aa80770eaa3a3404c84f901fa044204cc74f018e02640b040c780fe031c09180dc818f046406340d38baa000c07d851f048e2764068853f01a503462ea856901a1034e2ea80030a3e091c4ec8e7f0ad203ec0f98a13019e0da41a8811501a6052c27c80fd0239034e01a80d28297070423a81c6824b34dc0928d0a81570054055867880d701ac2d8814a807300e4656415382d625ca0a8c4ed1a99053e04b80d8829b027c6de414b89ee2712051c4c10145051e22580d8818f353c6a68ce3018e342a004c0091a1504ae0a38015025505266078b77066a2fda0a3c0151da1048e67c81231a1504ee11b8d368257043c26041219a9e139c6a6411f8846018a08ecb1f14cd044655d8ad90d822b5a07ec2b101f904262b48ed50b1e19f43ab410780b21a5426e40db81b6041c35d86c115c9041e56086b31585041617e801681d303a456b8adf0d862afa074c0e902071b1435f8ac081fb1f2444a8dc081f3057c08840f788721d24138827d153d03be55d8ad70d5e2b72076c6bf0d5a2b9a074cad910c62a9a003c00715b5039e401806281bb1b4c52c407780ee037436086af15cd038e55b8a7514a208145524047808e34e206ecadf0d562b8a06dcae115be1adc55f405f955e2aec1948ada8057017c015403f807e197418a88710bd5034e43880250b7102fe5a089ef168902ee0af8f8b021e124432a829d03e2005205ac0b504f209dc59840b5965a0a045a440b390063cbc1db40b18fde02c461286c1181102c635d86b90d66301a051c81f16b22d941948b5a8137070c5b381ca811b31745ce8c5f1735022e21e80b881130244507811480ef2afc56086a7158901962c6858f07ce0062031c87104ce16e202dc8d508560ca419d8aa280b30e641ca85b8808f04ac67d40458e16308c60f86ab18090106290855d13f602cc3598c14807f200c7978318806b0e6474640038006002c6a640338ce202c41d181430ad60d0a001c003001634aa003cad70d662b62001c0330016000c6a788450016330410d84191aaa174c09d8eef00821e3439c803f155a3892001c00b1982086c01a8c6718c6166420184e108fa35041dd8833083a143428387890f0e1e2c3c78723056e1e0437287211df627a454b8059085e10c467c8007008a011c06d823503c6000c14f82e50efe17843e880b91c8a1d4c4028119057e053c02d403f849e3c82019c00b19c6330410d80351e26174c6aa402b827e130440940298056072200bc2471ef5003e2c5810d1cf1002e005800118e231b40078017091e00cc28f8029041604cc1578505019e0c4406940298002005c00780331ce6347469c839f096602146ae83b309e22aec238846508b211cc5608ab715721eb45284017801e00046368c71001600cc00b85d50a02022c07d80290cf619f42fa843b0915005e00080171a3a34e462d839f027a021445d40178066002c28f8017004303d401040178002003c68680330baa10542b48d39024a0c2411b8cc3002e) (ReplayFast.packedGroup 6 0xfc00a8065005a39cc0148023009a033449f406580620054021801b007e104c1dd825f0aca396c4cc401984be00640bf406386a622cc09c4057882e0142029c55f0f79007601a80070cee04a404880050d0e13c41d18adb14e22b0c00e888d184d006e029806500c639cc0018015006a003c022802d0062008c20689490042140402b8093000603d409a801b055e17d41fe885f01d5018e001802b006a265401840538006014c68c80631a8d014e0018031006e019c1dd8035005e0104011840d00d600b40a28deb063a26ac37786f1042e0adc3bc83c51dee3b04212848300a61d42035c065006a008c4a48021008a003c04983fd021610f47c1868703a1019e001806680d30eec4a640678062010c0158035005e30a420886ef07761b440154065800600540148065004610344f487e90ed101966638cc10abe08e43f886ef0d9e0772031c0871a95009e01387a280bf04f44798a6080bb388412c405b82860514282802c80b31e841e44033825200ca02bc0d7000d011e209856504be073c49c806680030004023404f800221ca022c00118d901060008c6a807f00046ad4039800231ba01ac0011ab100c60008cc2805f000468e402d80023432015c0011aad00a60008cfa804700046a64021800234b200ac0011a85003e0008c7080173394000c00b001e00547aa80011aa100560078001003e338a007c0011982000401b80030776354c20285cb1dd2260c18287890f1a1e1c67184350e7233e4007809f002a34dc0118867034e342a00ac003000206e46a9400f8002000c6a98405006e172c182843519f23ba43c4872d002a140c3c380291a6e00840074029804633e43968e7300de342a012c0250ab61d442d285a30c9613f44ee40258c4a189c2d34023985a353a00ec387071615ea004c68b0011006e159808a80331bdc03440178826379a00ac0371eed004623e8010802711f41dd80118b92103c041400f9c5e34aa005c0011a81002612a85651c5e1ccc2d24005800a3552003cd39000234da002c0011ab9000e0018573001600e40038013000a05340bc83b30ad2175400480190236028404281410bb22982002c0050ad215cc00580390012001c02e85d50006140400a858b00ae183420c8ed5002604dc4d8812d0262003c00c87ab02d6060c08d851f03b213dc07880ad08f2145c725844d0a820b7477280c10052006c2608d37002205446aa40118ec22dec592820516b9001600380090ad2175400c8003083215cc00580391daa147c2c683e302d6046c20c850109ee00140088f470bea14b416e81fb055a361c0354015800e00240018573001600e400985690baa006420c8ed50a3e3a5473f816b083213dc0028f471cf207ec0f940138ad217540038009003215cc005803908323b54001811b0026005c00a4019883209940724017810a1f3a00ac51f05ba07ec00b4013800600c41f1851f0a0215cc00580390baa091c003841902120024008c44900b500262ea8569000e106400884230006140402e8ed50a3e004c1d983af059a0bf417a82ff0602361c0f98a730ee200240b285e70b161144098810d092a26c405d81b708f1002600985d50ad2001c20c80110846000c00583b3075e0bd428f82fd1b0e07cc00a858d07c600641db830105fe361c6aa801d00ea06b4004401d836606fc0d4812b011900660af8a0301f2006c03a40138ae6002c01c80030a3e004400385d50ad2106421185011daa046c12380fb020a04241ae83b505ba2004758809701e2051a008c011000e106406880030016147c00980190bce355400e86511d1a39e404e85411b0d007600580070ae600e42ea856908323b54090801100060174280851f1c9601dc0228265010a01b40da87ab003a162c098810d092a02ec087809503f5007600180070022175420c8e4b04ca1eac03b800b010a048402281b500da04ec28f8e7f017e044c09240198022001c20c80d10006147c12380191d1a02742a087c68033000c28f85010ae6002c01c85d5048e001c20c8109002203442b48ed50236392c132801901fa021427c8ad7157609fc54940198a3e03c400c822303f62004027844b029d00660788247002e284c3e3820d1002051a009c011000e106429e80d08023000c00385d501f6004c40185690a3e16341f18e950ae6002c01c8d550032036c0428121016206ac0da846508e6044c00881e90172028c69b401188321dc403d801d002202dc69b84c1016a0e840a4401988323b54320801900be03f40a684f9005d0066042855508323b5408d8641100218f4401850108e214f422f8477038a01c40558345027d004e2ea800b002601046aa4013800e106429e8516801300240768adf0d522b8a004cadd15b21a9c56b40078baa15a400484150026108c001800b0ae600e428f811f0d26006438183b3075e0bf417a82ff03e6001c4d8858b1dca105403f802b09ee02bc0804007876601fc6aa84f702a2001a00cc5d50ad2105476a84230a02147c018824701f6041408483e300b20ed40f98eb103f6113c04b816709aa06f406c40098026009405e85d500120a8c2a085b48013000c2ea803f0a3e002c0098025006a0ecc0b280190ae600e42b4811f07d6276401182c90716002401680a7022d008e2f38a5b0766059446380f1075e0054166802308a211e430a8009074e))) (q (q (ReplayFast.packedGroup 5 0x7c00c40218cda00d2004c005005600fc0048020806f012c1da402980963c5a00ec1830089006e00e8014803301340a04001801a000200bc00d009d0046014800d8046005400e800d0062385c371872d0006005a006c015003a0084001857300a200bc0188037077a021401c8041007e102c28f856504aa003408c80110266001c11b800b005611f47ab80191382261c3b486690cea074c1e3801b0325004600e8003007e01440188565081600dc02483bd005a04f472d80cf0dc6285a006c01d000600fc02880310aca102c0428037077a0044023802d090600343bd80070eda091c117400b804a002a028c015003e00461de801d000600ac01f8011000900ee00f802a801700ec005404d80c6002a025c0790015011e3b3800a808b0ecc0bc805e8087015c005403d94ce2aec1b18ada8077000c028401f8016007c01d868902d6005401f80050046172420583bb0aca032c3e982b7143e396c4f4847b005a25fc014403b803e00fc0b584f7138a135c220847b0062008c024856f1de1007e001801f002900ce33685cf077a10240294025882e002a00ec01f001500262078008801f049c014400b801e002a00dc43108661f7a004c5c9001100661dd81a2801f003c0158019082600542b280690dee00ea00cc01b007d003e00a800f009a00bc00c86e30062010c52240199be2003a00bce2f007d003e014801b007e0134017800f0032009400e802d002e00c2012c04d002a006c01f802f0dde0eec209801d034e00b200ec48f1f06082c02d8021060e011a00cc02900320134017800509e2007400a83bb003600fc209804100c2001c09483a30ce200f437786f50de621e43af87d90e3e05ec2568433086211ec241802d012202041d9803304b6172455e8241004900f600d803b007d003e026802f000a006c01f842f001e001c0bd879d0dda00ee4e68030801f10f42178019009a00bc00284f1003a00d4049801b007e00c4007802d0322005a007c00f008a123c189820b00b617d418380470042075c15c4019800a008c281804d003a00d400a8093001e006c01f8045008200e401784b30a3e2134010803b00320c4c003803d086200c471c804a807b01640bd4019809a006c01f802f005a120c0a28018803b00540118031006e0134030807d00ca120c016847f0ae6006c01f8041007200bc259804b056e0f14398842f00423e0c01e801c809700dc02184130dc61bbc3bb8055009625bc7808ec101c2098469340658776006c01f855908261d343ce85790e1e1bdc375804d005e0194016848f006203cc02d80070046063c0c68f6c80cb006c01f8413009a1c1c017404d8036) (ReplayFast.packedGroup 3 0x2984190803700520bd41808a5714ba3a1c5374009800e000c000800d0012010c00b879a801313e407e8a92800f00d40088007005e19b42e7812709e200c41d280df033603fc38e40078cda173c01d855f090a1f147ab80228003000401a85cf0042001c00c8027090a007c02387cb005e01740164007800200641198017008e00d4015847d0066008a000c003000e000400b824700160022003c019006200440038025003e00bc27883a501be299c5308a4d0096395a00cc00d003200e4003c003005600fc00484e30b92103c34582470196001c3ea87a71e4d00e6010800d00320464013c0350056173c01388888033)) (q (ReplayFast.packedGroup 1 0x52000c007000600340008009005e13c41d2800f001613e45338abb02821b6c143803d01522b7418086a1006e2b5c2a183ec801700940218139003a) (ReplayFast.packedGroup 0 0x2801b0002007c0014001810a000400f80070007000c015803f0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25631 : (runProg 6 (evenMask 217) (s25631,get4 s25631 0) p25631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3959 := (m.poolC true [55] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h24 h38 h46 h52 h70 h85 h100 h108 h116 h128
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s25631 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z945 27),Z4624,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1959 37),Z5700,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),Z4114,(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨(R u24 Z1219 24),(R Z4784 u8 8),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R (R Z6095 u6 6) u70 70),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,(R Z3206 u128 128)⟩,⟨⟨Z628,Z4262,Z628,Z628⟩,⟨(R u91 Z1427 91),Z4979,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2537,(R (R Z6915 u6 6) u70 70),Z2537,Z2537⟩,Z3434⟩,⟨⟨Z776,Z4424,Z776,Z776⟩,⟨(R u27 Z1566 27),Z5162,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2790,(R Z7135 u98 98),Z2790,Z2790⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3992 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1019 116),Z4672,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5848,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z2999⟩,⟨⟨Z475,Z4146,Z475,Z475⟩,⟨Z1329,(R Z4823 u8 8),Z1329,Z1329⟩,⟨(R u46 Z2341 46),(R Z6364 u98 98),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3266⟩,⟨⟨Z677,Z4300,Z677,Z677⟩,⟨Z1500,Z5060,Z1500,Z1500⟩,⟨(R u116 Z2582 116),(R (R Z6943 u6 6) u70 70),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3475⟩,⟨⟨Z807,Z4466,Z807,Z807⟩,⟨(R u24 Z1621 24),Z5218,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2827,(R Z7238 u98 98),Z2827,Z2827⟩,Z3746⟩⟩,⟨⟨⟨Z88,(R Z4034 u8 8),Z88,Z88⟩,⟨(R u24 Z1106 24),Z4720,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2170,(R (R Z5992 u68 68) u98 98),Z2170,Z2170⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨Z512,Z4184,Z512,Z512⟩,⟨(R u27 Z1372 27),(R Z4856 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2411,(R (R (R (R Z6722 u6 6) u68 68) u70 70) u99 99),Z2411,Z2411⟩,Z3282⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z4344,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1520,Z5098,Z1520,Z1520⟩,⟨(R u116 (R u100 Z2683 100) 116),(R (R (R (R Z6992 u6 6) u70 70) u98 98) u99 99),(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,Z3566⟩,⟨⟨Z824,Z4518,Z824,Z824⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5388,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2861,(R (R Z7467 u104 104) u128 128),Z2861,Z2861⟩,Z3791⟩⟩,⟨⟨⟨Z300,Z4068,Z300,Z300⟩,⟨Z1167,(R Z4757 u8 8),Z1167,Z1167⟩,⟨(R u108 (R u100 Z2258 100) 108),(R (R (R Z6064 u6 6) u70 70) u98 98),(R u108 (R u100 Z2258 100) 108),(R u108 (R u100 Z2258 100) 108)⟩,Z3155⟩,⟨⟨Z582,Z4222,Z582,Z582⟩,⟨(R u27 Z1395 27),(R Z4899 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 Z2437 46),(R (R (R Z6891 u6 6) u70 70) u98 98),(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3351⟩,⟨⟨Z753,Z4378,Z753,Z753⟩,⟨Z1541,Z5122,Z1541,Z1541⟩,⟨(R u37 Z2712 37),(R (R Z7029 u6 6) u70 70),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3604⟩,⟨⟨Z901,Z4550,Z901,Z901⟩,⟨(R u101 Z1890 101),Z5552,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2929 57),(R (R Z7811 u104 104) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3890,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z973 91),Z4642,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1969 37),Z5736,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u1 Z411 1),Z4122,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u24 (R Z1225 u8 8) 24),(R Z4792 u8 8),(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R u37 Z2291 37),(R (R (R Z6100 u6 6) u70 70) u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3211⟩,⟨⟨(R Z643 u5 5),Z4270,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u21 Z1455 21),Z4989,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2558,(R (R (R Z6922 u6 6) u70 70) u98 98),Z2558,Z2558⟩,Z3443⟩,⟨⟨Z781,Z4436,Z781,Z781⟩,⟨(R u91 Z1584 91),Z5174,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2797,(R Z7178 u98 98),Z2797,Z2797⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4000 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4684,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u57 Z2076 57),Z5869,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z488,Z4158,Z488,Z488⟩,⟨Z1345,(R Z4834 u8 8),Z1345,Z1345⟩,⟨(R u46 (R Z2350 u38 38) 46),(R Z6562 u98 98),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3270⟩,⟨⟨(R u46 Z687 46),Z4310,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1504,Z5070,Z1504,Z1504⟩,⟨(R Z2616 u52 52),(R (R (R Z6949 u6 6) u70 70) u98 98),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3512⟩,⟨⟨Z811,Z4482,Z811,Z811⟩,⟨Z1635,Z5245,Z1635,Z1635⟩,⟨Z2837,(R Z7310 u98 98),Z2837,Z2837⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4042 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z4730,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨(R u108 Z2197 108),(R (R Z6036 u6 6) u70 70),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u27 Z529 27),Z4192,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u91 Z1379 91),(R Z4874 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2418,(R (R (R Z6729 u6 6) u68 68) u70 70),Z2418,Z2418⟩,Z3289⟩,⟨⟨Z729,Z4354,Z729,Z729⟩,⟨Z1528,Z5104,Z1528,Z1528⟩,⟨(R u116 (R u100 Z2687 100) 116),(R (R (R Z6999 u6 6) u70 70) u98 98),(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,Z3572⟩,⟨⟨Z828,Z4526,Z828,Z828⟩,⟨(R Z1737 u38 38),Z5474,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u24 Z2868 24),(R (R Z7523 u98 98) u104 104),(R u24 Z2868 24),(R u24 Z2868 24)⟩,Z3813⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4078,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z4762 u8 8),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u108 Z2262 108),(R (R (R Z6068 u6 6) u70 70) u99 99),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u46 Z3168 46)⟩,⟨⟨(R Z590 u44 44),Z4230,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1399 27),Z4905,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2444,(R (R Z6898 u6 6) u70 70),Z2444,Z2444⟩,Z3357⟩,⟨⟨Z758,Z4394,Z758,Z758⟩,⟨Z1545,Z5129,Z1545,Z1545⟩,⟨(R u101 Z2729 101),(R (R (R Z7036 u6 6) u70 70) u128 128),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3632⟩,⟨⟨Z920,Z4598,Z920,Z920⟩,⟨(R u101 Z1894 101),Z5589,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2934 121),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3976 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,Z4656,Z985,Z985⟩,⟨(R u37 Z1973 37),Z5749,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u65 Z437 65),Z4130,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4802 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2320 101),Z6174,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3237⟩,⟨⟨Z666,Z4284,Z666,Z666⟩,⟨Z1476,Z4998,Z1476,Z1476⟩,⟨(R Z2563 u52 52),(R (R Z6929 u6 6) u70 70),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3456⟩,⟨⟨Z790,Z4448,Z790,Z790⟩,⟨(R u91 Z1591 91),Z5180,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2802,Z7188,Z2802,Z2802⟩,Z3716⟩⟩,⟨⟨⟨Z35,(R Z4008 u8 8),Z35,Z35⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4700,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u46 Z2122 46),(R (R Z5878 u6 6) u70 70),(R u46 Z2122 46),(R u46 Z2122 46)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z501,Z4168,Z501,Z501⟩,⟨Z1351,(R Z4845 u8 8),Z1351,Z1351⟩,⟨(R u46 (R Z2355 u38 38) 46),(R Z6688 u128 128),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3274⟩,⟨⟨Z700,Z4320,Z700,Z700⟩,⟨Z1508,Z5077,Z1508,Z1508⟩,⟨(R Z2646 u99 99),(R (R Z6957 u6 6) u70 70),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3524⟩,⟨⟨Z816,Z4498,Z816,Z816⟩,⟨(R Z1655 u128 128),Z5256,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2850,(R Z7343 u98 98),Z2850,Z2850⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4050,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u21 Z1150 21) 24),(R Z4740 u8 8),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R Z2222 u99 99),(R (R Z6044 u6 6) u70 70),(R Z2222 u99 99),(R Z2222 u99 99)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z544 91),Z4202,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1383 91),(R Z4882 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2427,(R (R Z6770 u68 68) u99 99),Z2427,Z2427⟩,Z3319⟩,⟨⟨Z735,Z4362,Z735,Z735⟩,⟨Z1533,Z5109,Z1533,Z1533⟩,⟨(R u116 Z2691 116),(R (R (R Z7006 u6 6) u70 70) u99 99),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3578⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4534,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1789 u36 36),Z5491,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u24 Z2875 24),(R Z7541 u104 104),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3818⟩⟩,⟨⟨⟨Z345,Z4090,Z345,Z345⟩,⟨(R u24 Z1202 24),(R Z4766 u8 8),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u108 (R u100 Z2266 100) 108),(R (R (R Z6072 u6 6) u70 70) u104 104),(R u108 (R u100 Z2266 100) 108),(R u108 (R u100 Z2266 100) 108)⟩,(R u46 Z3174 46)⟩,⟨⟨(R u108 Z598 108),Z4244,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1403 27),Z4915,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 Z2451 46),(R (R Z6902 u6 6) u70 70),(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3385⟩,⟨⟨Z764,Z4404,Z764,Z764⟩,⟨Z1550,Z5135,Z1550,Z1550⟩,⟨(R u101 Z2740 101),Z7051,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3639⟩,⟨⟨Z930,Z4608,Z930,Z930⟩,⟨(R u101 Z1898 101),Z5596,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2941 121),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3984 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1000 24),Z4664,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u101 Z2000 101),Z5798,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z450 65),Z4138,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4815 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u46 Z2332 46),(R Z6202 u104 104),(R u46 Z2332 46),(R u46 Z2332 46)⟩,(R Z3259 u128 128)⟩,⟨⟨Z671,Z4292,Z671,Z671⟩,⟨(R Z1495 u85 85),Z5039,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u116 Z2568 116),(R (R (R Z6936 u6 6) u70 70) u98 98),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3465⟩,⟨⟨(R Z802 u8 8),Z4458,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1598 91),Z5188,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2806,(R Z7206 u99 99),Z2806,Z2806⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4022 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 (R u21 Z1099 21) 24),Z4712,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨Z2137,(R (R (R Z5955 u6 6) u68 68) u70 70),Z2137,Z2137⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z508,Z4176,Z508,Z508⟩,⟨Z1356,(R Z4851 u8 8),Z1356,Z1356⟩,⟨Z2392,(R (R (R Z6716 u6 6) u68 68) u70 70),Z2392,Z2392⟩,Z3278⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z4334,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1512,Z5086,Z1512,Z1512⟩,⟨(R u116 (R u100 Z2679 100) 116),(R (R (R Z6984 u6 6) u70 70) u104 104),(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,Z3550⟩,⟨⟨Z820,Z4506,Z820,Z820⟩,⟨Z1659,Z5327,Z1659,Z1659⟩,⟨Z2856,Z7408,Z2856,Z2856⟩,Z3784⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4060,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u24 Z1157 24),(R Z4753 u8 8),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u108 (R u100 Z2254 100) 108),(R (R Z6048 u6 6) u70 70),(R u108 (R u100 Z2254 100) 108),(R u108 (R u100 Z2254 100) 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z560,Z4210,Z560,Z560⟩,⟨(R u91 Z1389 91),(R Z4886 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2432,(R (R Z6884 u6 6) u70 70),Z2432,Z2432⟩,Z3333⟩,⟨⟨Z747,Z4370,Z747,Z747⟩,⟨Z1537,Z5115,Z1537,Z1537⟩,⟨(R u37 Z2703 37),(R (R (R Z7013 u6 6) u70 70) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3593⟩,⟨⟨Z883,Z4542,Z883,Z883⟩,⟨(R u37 Z1883 37),Z5505,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u57 Z2916 57),(R (R Z7696 u98 98) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3824⟩⟩,⟨⟨⟨Z350,Z4106,Z350,Z350⟩,⟨(R u24 Z1210 24),(R Z4777 u8 8),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u108 Z2272 108),(R (R Z6091 u6 6) u70 70),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3180⟩,⟨⟨(R u108 Z610 108),Z4254,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1423 91),Z4930,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R (R Z2485 u104 104) u110 110) u128 128),(R (R (R Z6908 u6 6) u70 70) u99 99),(R (R (R Z2485 u104 104) u110 110) u128 128),(R (R (R Z2485 u104 104) u110 110) u128 128)⟩,Z3408⟩,⟨⟨Z771,Z4414,Z771,Z771⟩,⟨(R u27 Z1559 27),Z5146,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2771,(R Z7060 u104 104),Z2771,Z2771⟩,Z3645⟩,⟨⟨Z934,Z4616,Z934,Z934⟩,⟨(R u101 Z1903 101),Z5688,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z2947 57),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z954 27),Z4634,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1960 37),Z5705,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z4116,(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z4785 u8 8),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u46 (R u37 Z2285 37) 46),(R (R (R Z6097 u6 6) u70 70) u128 128),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z630,Z4264,Z630,Z630⟩,⟨(R u91 Z1428 91),Z4984,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2541,(R (R (R Z6916 u6 6) u70 70) u128 128),Z2541,Z2541⟩,Z3437⟩,⟨⟨Z777,Z4426,Z777,Z777⟩,⟨(R u27 Z1570 27),Z5163,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2792,Z7173,Z2792,Z2792⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3994 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 Z1030 116),Z4678,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z5849,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z478,Z4148,Z478,Z478⟩,⟨Z1330,(R Z4826 u8 8),Z1330,Z1330⟩,⟨(R u46 Z2342 46),(R Z6370 u104 104),(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3267⟩,⟨⟨(R u46 Z678 46),Z4304,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1501,Z5061,Z1501,Z1501⟩,⟨(R Z2592 u98 98),(R (R Z6944 u6 6) u70 70),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3489⟩,⟨⟨Z808,Z4468,Z808,Z808⟩,⟨Z1622,Z5235,Z1622,Z1622⟩,⟨Z2829,(R Z7254 u98 98),Z2829,Z2829⟩,Z3747⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4036 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1108 24),Z4724,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2181,(R Z6022 u68 68),Z2181,Z2181⟩,Z3105⟩,⟨⟨(R u27 Z518 27),Z4186,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1374 27),(R Z4857 u8 8),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2414,(R (R (R (R Z6723 u6 6) u68 68) u70 70) u104 104),Z2414,Z2414⟩,Z3283⟩,⟨⟨Z724,Z4346,Z724,Z724⟩,⟨Z1524,Z5100,Z1524,Z1524⟩,⟨(R u116 Z2684 116),(R (R (R (R Z6993 u6 6) u70 70) u98 98) u104 104),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3568⟩,⟨⟨Z825,Z4520,Z825,Z825⟩,⟨(R (R Z1733 u36 36) u38 38),Z5398,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2862,(R Z7482 u128 128),Z2862,Z2862⟩,Z3792⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z4070,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1193,(R Z4759 u8 8),Z1193,Z1193⟩,⟨(R u108 Z2259 108),(R (R (R Z6065 u6 6) u70 70) u99 99),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3158⟩,⟨⟨(R Z587 u44 44),Z4224,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u27 Z1396 27),(R Z4900 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u46 Z2438 46),(R (R (R Z6892 u6 6) u70 70) u99 99),(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3352⟩,⟨⟨Z754,Z4380,Z754,Z754⟩,⟨Z1542,Z5124,Z1542,Z1542⟩,⟨(R u37 Z2714 37),(R (R (R Z7030 u6 6) u70 70) u128 128),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3613⟩,⟨⟨Z904,Z4552,Z904,Z904⟩,⟨(R u101 Z1891 101),Z5557,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2930 121),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3891,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z979 91),Z4644,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1970 37),Z5737,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u1 Z417 1),Z4124,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u24 (R Z1227 u8 8) 24),(R Z4795 u8 8),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u101 Z2313 101),Z6102,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3219⟩,⟨⟨(R Z644 u5 5),Z4272,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u21 Z1461 21),Z4995,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2560,(R (R (R Z6923 u6 6) u70 70) u99 99),Z2560,Z2560⟩,Z3446⟩,⟨⟨Z783,Z4442,Z783,Z783⟩,⟨(R u91 Z1585 91),Z5175,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2799,(R Z7180 u104 104),Z2799,Z2799⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4002 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4688,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u121 Z2096 121),Z5870,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z491,Z4160,Z491,Z491⟩,⟨Z1347,(R Z4836 u8 8),Z1347,Z1347⟩,⟨(R u46 (R Z2351 u38 38) 46),(R Z6564 u98 98),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3271⟩,⟨⟨(R u46 Z690 46),Z4312,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1505,Z5071,Z1505,Z1505⟩,⟨(R Z2618 u52 52),(R (R (R Z6950 u6 6) u70 70) u99 99),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3517⟩,⟨⟨Z812,Z4486,Z812,Z812⟩,⟨Z1644,Z5251,Z1644,Z1644⟩,⟨Z2839,(R Z7311 u99 99),Z2839,Z2839⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4044 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z4732,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u108 Z2200 108),(R (R Z6041 u6 6) u70 70),(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u27 Z531 27),Z4194,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1380 91),(R Z4876 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2420,(R (R (R (R Z6730 u6 6) u68 68) u70 70) u128 128),Z2420,Z2420⟩,Z3290⟩,⟨⟨Z732,Z4356,Z732,Z732⟩,⟨Z1529,Z5106,Z1529,Z1529⟩,⟨(R u116 Z2688 116),(R (R (R (R Z7000 u6 6) u70 70) u98 98) u128 128),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3574⟩,⟨⟨Z829,Z4528,Z829,Z829⟩,⟨(R Z1786 u36 36),Z5479,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u24 Z2869 24),(R Z7526 u98 98),(R u24 Z2869 24),(R u24 Z2869 24)⟩,Z3814⟩⟩,⟨⟨⟨Z331,Z4080,Z331,Z331⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z4763 u8 8),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u108 (R u100 Z2263 100) 108),(R (R (R Z6069 u6 6) u70 70) u104 104),(R u108 (R u100 Z2263 100) 108),(R u108 (R u100 Z2263 100) 108)⟩,(R u46 Z3170 46)⟩,⟨⟨(R Z591 u44 44),Z4238,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u27 Z1400 27),Z4908,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2445,(R (R Z6899 u6 6) u70 70),Z2445,Z2445⟩,Z3359⟩,⟨⟨Z759,Z4396,Z759,Z759⟩,⟨Z1546,Z5131,Z1546,Z1546⟩,⟨(R u101 Z2732 101),Z7037,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3633⟩,⟨⟨Z924,Z4600,Z924,Z924⟩,⟨(R u101 Z1895 101),Z5591,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2935 121),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3978 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z989,Z4658,Z989,Z989⟩,⟨(R u37 Z1974 37),Z5750,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z441 65),Z4132,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4806 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2322 101),Z6177,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3251⟩,⟨⟨Z668,Z4286,Z668,Z668⟩,⟨Z1483,Z4999,Z1483,Z1483⟩,⟨(R Z2564 u52 52),(R (R (R Z6931 u6 6) u70 70) u128 128),(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3460⟩,⟨⟨(R Z798 u8 8),Z4452,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1592 91),Z5182,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2803,(R Z7192 u98 98),Z2803,Z2803⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4014 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,Z4704,Z1095,Z1095⟩,⟨(R u46 Z2134 46),(R (R Z5879 u6 6) u70 70),(R u46 Z2134 46),(R u46 Z2134 46)⟩,Z3052⟩,⟨⟨Z504,Z4170,Z504,Z504⟩,⟨Z1352,(R Z4846 u8 8),Z1352,Z1352⟩,⟨Z2382,(R (R (R Z6713 u6 6) u68 68) u70 70),Z2382,Z2382⟩,Z3275⟩,⟨⟨Z703,Z4324,Z703,Z703⟩,⟨Z1509,Z5079,Z1509,Z1509⟩,⟨(R u116 Z2674 116),(R (R (R Z6958 u6 6) u70 70) u128 128),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3525⟩,⟨⟨Z817,Z4500,Z817,Z817⟩,⟨(R (R Z1656 u88 88) u128 128),Z5285,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2853,Z7351,Z2853,Z2853⟩,Z3778⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z4052,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R Z4747 u8 8),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u108 Z2250 108),(R (R Z6045 u6 6) u70 70),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z550 91),Z4204,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1384 91),(R Z4883 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2429,(R Z6776 u68 68),Z2429,Z2429⟩,Z3326⟩,⟨⟨Z738,Z4364,Z738,Z738⟩,⟨Z1534,Z5112,Z1534,Z1534⟩,⟨(R u116 (R u100 Z2692 100) 116),(R (R (R Z7007 u6 6) u70 70) u99 99),(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩,Z3579⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4536,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 Z1879 37),Z5492,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u24 Z2879 24),(R Z7543 u104 104),(R u24 Z2879 24),(R u24 Z2879 24)⟩,Z3820⟩⟩,⟨⟨⟨Z347,Z4094,Z347,Z347⟩,⟨(R u24 Z1203 24),(R Z4767 u8 8),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u108 (R u100 Z2267 100) 108),(R (R Z6082 u6 6) u70 70),(R u108 (R u100 Z2267 100) 108),(R u108 (R u100 Z2267 100) 108)⟩,(R u46 Z3175 46)⟩,⟨⟨Z603,Z4246,Z603,Z603⟩,⟨(R u27 Z1404 27),Z4918,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2455,(R (R Z6903 u6 6) u70 70),Z2455,Z2455⟩,Z3386⟩,⟨⟨Z765,Z4406,Z765,Z765⟩,⟨Z1551,Z5136,Z1551,Z1551⟩,⟨Z2753,Z7054,Z2753,Z2753⟩,Z3641⟩,⟨⟨Z931,Z4610,Z931,Z931⟩,⟨(R u101 Z1899 101),Z5644,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2944 121),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3986 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1001 24),Z4666,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z2032 u36 36) u38 38),Z5829,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u121 Z2981 121)⟩,⟨⟨Z459,Z4140,Z459,Z459⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4820 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u46 Z2335 46),Z6276,(R u46 Z2335 46),(R u46 Z2335 46)⟩,(R Z3260 u128 128)⟩,⟨⟨Z672,Z4294,Z672,Z672⟩,⟨Z1496,Z5048,Z1496,Z1496⟩,⟨(R u116 Z2571 116),(R (R (R Z6937 u6 6) u70 70) u99 99),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3467⟩,⟨⟨(R Z803 u8 8),Z4460,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1606,Z5190,Z1606,Z1606⟩,⟨Z2811,(R Z7207 u104 104),Z2811,Z2811⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4024 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1100 21),Z4714,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u108 Z2147 108),(R (R (R Z5956 u6 6) u68 68) u70 70),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z509,Z4178,Z509,Z509⟩,⟨Z1357,(R Z4852 u8 8),Z1357,Z1357⟩,⟨Z2394,(R (R (R Z6717 u6 6) u68 68) u70 70),Z2394,Z2394⟩,Z3279⟩,⟨⟨(R Z720 u110 110),Z4336,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1513,Z5088,Z1513,Z1513⟩,⟨(R u116 Z2680 116),(R (R Z6987 u6 6) u70 70),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3551⟩,⟨⟨Z821,Z4508,Z821,Z821⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5347,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2857,(R Z7434 u98 98),Z2857,Z2857⟩,Z3786⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4062,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u24 Z1158 24),(R Z4754 u8 8),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u108 Z2255 108),(R (R Z6058 u6 6) u70 70),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z565,Z4212,Z565,Z565⟩,⟨(R u91 Z1391 91),(R Z4887 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2433,(R (R Z6885 u6 6) u70 70),Z2433,Z2433⟩,Z3337⟩,⟨⟨Z749,Z4372,Z749,Z749⟩,⟨Z1538,Z5116,Z1538,Z1538⟩,⟨(R u37 Z2706 37),(R (R (R Z7014 u6 6) u70 70) u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3595⟩,⟨⟨Z894,Z4544,Z894,Z894⟩,⟨(R u37 Z1885 37),Z5507,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2917 57),(R (R Z7745 u98 98) u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3825⟩⟩,⟨⟨⟨Z352,Z4108,Z352,Z352⟩,⟨(R u24 Z1212 24),(R Z4781 u8 8),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2276,(R (R Z6092 u6 6) u70 70),Z2276,Z2276⟩,Z3193⟩,⟨⟨(R Z612 u68 68),Z4256,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1424 91),Z4935,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2488,(R (R (R Z6909 u6 6) u70 70) u104 104),Z2488,Z2488⟩,Z3417⟩,⟨⟨Z772,Z4416,Z772,Z772⟩,⟨(R u27 Z1560 27),Z5158,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2776 u38 38),Z7065,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3661⟩,⟨⟨Z935,Z4618,Z935,Z935⟩,⟨(R u101 Z1904 101),Z5690,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u57 Z2948 57),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z967 91),Z4636,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1961 37),Z5734,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R (R (R Z405 u68 68) u70 70) u88 88) u104 104),Z4118,(R (R (R (R Z405 u68 68) u70 70) u88 88) u104 104),(R (R (R (R Z405 u68 68) u70 70) u88 88) u104 104)⟩,⟨(R u24 Z1223 24),(R Z4788 u8 8),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u37 Z2287 37),(R (R (R Z6098 u6 6) u70 70) u128 128),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R Z640 u5 5),Z4266,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1446,Z4986,Z1446,Z1446⟩,⟨Z2547,(R (R Z6917 u6 6) u70 70),Z2547,Z2547⟩,Z3439⟩,⟨⟨Z778,Z4428,Z778,Z778⟩,⟨(R u27 Z1571 27),Z5172,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2794,Z7174,Z2794,Z2794⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3996 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1036 u68 68) u88 88),Z4680,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u57 Z2067 57),Z5850,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z481,Z4154,Z481,Z481⟩,⟨Z1331,(R Z4827 u8 8),Z1331,Z1331⟩,⟨(R u46 Z2345 46),(R Z6496 u98 98),(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3268⟩,⟨⟨(R u46 Z681 46),Z4306,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1502,Z5066,Z1502,Z1502⟩,⟨Z2594,(R (R (R Z6945 u6 6) u70 70) u128 128),Z2594,Z2594⟩,Z3495⟩,⟨⟨Z809,Z4470,Z809,Z809⟩,⟨(R u24 Z1626 24),Z5240,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2830,Z7285,Z2830,Z2830⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4038 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1110 24),Z4726,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2188,(R (R Z6030 u6 6) u70 70),Z2188,Z2188⟩,(R u57 Z3106 57)⟩,⟨⟨(R u27 Z522 27),Z4188,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1377 27),(R Z4858 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2415,(R (R (R Z6726 u6 6) u68 68) u70 70),Z2415,Z2415⟩,Z3284⟩,⟨⟨Z726,Z4348,Z726,Z726⟩,⟨Z1526,Z5101,Z1526,Z1526⟩,⟨(R u116 (R u100 Z2685 100) 116),(R (R (R Z6996 u6 6) u70 70) u98 98),(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,Z3569⟩,⟨⟨Z826,Z4522,Z826,Z826⟩,⟨(R (R Z1734 u36 36) u38 38),Z5401,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u24 Z2863 24),(R Z7512 u98 98),(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z4072,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1194,(R Z4760 u8 8),Z1194,Z1194⟩,⟨(R u108 (R u100 Z2260 100) 108),(R (R (R Z6066 u6 6) u70 70) u99 99),(R u108 (R u100 Z2260 100) 108),(R u108 (R u100 Z2260 100) 108)⟩,Z3160⟩,⟨⟨(R Z588 u44 44),Z4226,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1397 27),(R Z4901 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u46 Z2439 46),(R (R (R Z6893 u6 6) u70 70) u104 104),(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3353⟩,⟨⟨Z755,Z4388,Z755,Z755⟩,⟨Z1543,Z5125,Z1543,Z1543⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7034 u6 6) u70 70),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3619⟩,⟨⟨Z906,Z4594,Z906,Z906⟩,⟨(R u101 Z1892 101),Z5567,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2931 121),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3959,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z980 91),Z4648,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1971 37),Z5747,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2973 121)⟩,⟨⟨Z429,Z4126,Z429,Z429⟩,⟨Z1254,(R Z4799 u8 8),Z1254,Z1254⟩,⟨(R u101 Z2316 101),Z6162,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3233⟩,⟨⟨Z647,Z4278,Z647,Z647⟩,⟨(R u21 Z1467 21),Z4996,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2561,(R (R (R Z6924 u6 6) u70 70) u104 104),Z2561,Z2561⟩,Z3447⟩,⟨⟨Z784,Z4444,Z784,Z784⟩,⟨(R u91 Z1586 91),Z5176,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2800,Z7183,Z2800,Z2800⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4004 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4690,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2112,Z5871,Z2112,Z2112⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z497,Z4162,Z497,Z497⟩,⟨Z1348,(R Z4838 u8 8),Z1348,Z1348⟩,⟨(R u46 (R Z2353 u38 38) 46),(R (R Z6570 u99 99) u104 104),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3272⟩,⟨⟨(R Z692 u6 6),Z4316,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1506,Z5074,Z1506,Z1506⟩,⟨(R u116 Z2621 116),(R (R (R Z6951 u6 6) u70 70) u104 104),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3519⟩,⟨⟨Z813,Z4488,Z813,Z813⟩,⟨(R Z1653 u88 88),Z5253,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2840,(R Z7312 u104 104),Z2840,Z2840⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4046 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),(R Z4733 u8 8),(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u108 Z2203 108),(R (R Z6042 u6 6) u70 70),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u27 Z532 27),Z4196,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u91 Z1381 91),(R Z4880 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2424,(R Z6750 u68 68),Z2424,Z2424⟩,Z3317⟩,⟨⟨Z733,Z4358,Z733,Z733⟩,⟨Z1530,Z5107,Z1530,Z1530⟩,⟨(R u116 (R u100 Z2689 100) 116),(R (R (R (R Z7001 u6 6) u70 70) u99 99) u104 104),(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,Z3575⟩,⟨⟨Z830,Z4530,Z830,Z830⟩,⟨(R Z1787 u36 36),Z5484,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2873,(R Z7528 u98 98),Z2873,Z2873⟩,Z3816⟩⟩,⟨⟨⟨Z334,Z4086,Z334,Z334⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z4764 u8 8),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u108 (R u100 Z2264 100) 108),(R (R (R Z6070 u6 6) u70 70) u104 104),(R u108 (R u100 Z2264 100) 108),(R u108 (R u100 Z2264 100) 108)⟩,(R u46 Z3172 46)⟩,⟨⟨Z592,Z4240,Z592,Z592⟩,⟨(R u27 Z1401 27),Z4909,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u46 Z2449 46),(R (R (R Z6900 u6 6) u70 70) u128 128),(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3382⟩,⟨⟨Z761,Z4400,Z761,Z761⟩,⟨Z1547,Z5132,Z1547,Z1547⟩,⟨(R u101 Z2734 101),Z7039,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3635⟩,⟨⟨Z926,Z4604,Z926,Z926⟩,⟨(R u101 Z1896 101),Z5593,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2939 121),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3980 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z990 24),Z4660,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u101 Z1998 101),Z5751,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u65 Z443 65),Z4134,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4809 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2325 u110 110),Z6180,(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3257⟩,⟨⟨Z669,Z4288,Z669,Z669⟩,⟨Z1489,Z5000,Z1489,Z1489⟩,⟨(R Z2565 u52 52),(R (R Z6932 u6 6) u70 70),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3462⟩,⟨⟨(R Z799 u8 8),Z4454,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1596 91),Z5184,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2804,Z7204,Z2804,Z2804⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4016 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 (R u21 Z1096 21) 24),Z4708,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u46 Z2135 46),(R (R (R Z5953 u6 6) u68 68) u70 70),(R u46 Z2135 46),(R u46 Z2135 46)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨Z506,Z4172,Z506,Z506⟩,⟨Z1353,(R Z4847 u8 8),Z1353,Z1353⟩,⟨Z2388,(R (R (R Z6714 u6 6) u68 68) u70 70),Z2388,Z2388⟩,Z3276⟩,⟨⟨Z709,Z4326,Z709,Z709⟩,⟨Z1510,Z5081,Z1510,Z1510⟩,⟨(R u116 Z2677 116),(R (R (R Z6982 u6 6) u70 70) u98 98),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3545⟩,⟨⟨Z818,Z4502,Z818,Z818⟩,⟨(R (R Z1657 u88 88) u128 128),Z5293,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z2854,(R (R Z7362 u99 99) u104 104),Z2854,Z2854⟩,Z3780⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4054,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R Z4751 u8 8),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u108 (R u100 Z2251 100) 108),(R (R Z6046 u6 6) u70 70),(R u108 (R u100 Z2251 100) 108),(R u108 (R u100 Z2251 100) 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z555 91),Z4206,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1387 91),(R Z4884 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2430,(R Z6804 u68 68),Z2430,Z2430⟩,Z3327⟩,⟨⟨Z739,Z4366,Z739,Z739⟩,⟨Z1535,Z5113,Z1535,Z1535⟩,⟨(R u116 (R u100 Z2693 100) 116),(R (R (R (R Z7008 u6 6) u70 70) u99 99) u128 128),(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,Z3589⟩,⟨⟨(R u65 Z859 65),Z4538,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1880 37),Z5493,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u116 Z2886 116),Z7559,(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3822⟩⟩,⟨⟨⟨Z348,Z4096,Z348,Z348⟩,⟨(R u24 Z1206 24),(R Z4773 u8 8),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u108 Z2268 108),(R (R Z6089 u6 6) u70 70),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u46 Z3177 46)⟩,⟨⟨(R u108 Z604 108),Z4248,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1421 91),Z4919,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2460 u44 44),(R (R Z6906 u6 6) u70 70),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3388⟩,⟨⟨Z768,Z4408,Z768,Z768⟩,⟨Z1553,Z5137,Z1553,Z1553⟩,⟨Z2755,Z7057,Z2755,Z2755⟩,Z3642⟩,⟨⟨Z932,Z4612,Z932,Z932⟩,⟨(R u101 Z1901 101),Z5650,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2945 121),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3988 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1006 24),Z4668,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5839,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2982 121)⟩,⟨⟨Z471,Z4142,Z471,Z471⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4821 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 Z2336 46),Z6296,(R u46 Z2336 46),(R u46 Z2336 46)⟩,(R Z3262 u128 128)⟩,⟨⟨Z674,Z4296,Z674,Z674⟩,⟨(R Z1498 u85 85),Z5049,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u116 Z2578 116),(R (R (R Z6938 u6 6) u70 70) u104 104),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3470⟩,⟨⟨Z805,Z4462,Z805,Z805⟩,⟨(R u24 Z1614 24),Z5191,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2815,Z7210,Z2815,Z2815⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4028 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1102 21),Z4716,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u108 Z2159 108),(R Z5962 u68 68),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨Z510,Z4180,Z510,Z510⟩,⟨Z1358,(R Z4853 u8 8),Z1358,Z1358⟩,⟨Z2401,(R (R (R Z6720 u6 6) u68 68) u70 70),Z2401,Z2401⟩,Z3280⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z4340,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1516,Z5093,Z1516,Z1516⟩,⟨(R u116 (R u100 Z2681 100) 116),(R (R Z6989 u6 6) u70 70),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,Z3563⟩,⟨⟨Z822,Z4510,Z822,Z822⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5358,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2858,(R (R Z7453 u99 99) u104 104),Z2858,Z2858⟩,Z3787⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4064,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1160 21),(R Z4755 u8 8),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u108 Z2256 108),(R (R Z6060 u6 6) u70 70),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z570,Z4218,Z570,Z570⟩,⟨(R u91 Z1393 91),(R Z4888 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2434,(R (R Z6886 u6 6) u70 70),Z2434,Z2434⟩,Z3339⟩,⟨⟨Z751,Z4374,Z751,Z751⟩,⟨Z1539,Z5120,Z1539,Z1539⟩,⟨(R u37 Z2708 37),(R (R (R (R Z7015 u6 6) u70 70) u104 104) u128 128),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3598⟩,⟨⟨Z896,Z4546,Z896,Z896⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5516,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u57 Z2924 57),(R (R Z7746 u98 98) u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3830⟩⟩,⟨⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),Z4110,(R (R (R Z401 u68 68) u70 70) u104 104),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨(R u24 Z1214 24),(R Z4782 u8 8),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z6093 u6 6) u70 70),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,Z3202⟩,⟨⟨Z618,Z4258,Z618,Z618⟩,⟨(R u91 Z1425 91),Z4940,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u57 Z2490 57),(R (R Z6912 u6 6) u70 70),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3432⟩,⟨⟨Z773,Z4420,Z773,Z773⟩,⟨(R u27 Z1564 27),Z5159,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2777 u38 38),Z7066,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3663⟩,⟨⟨Z936,Z4620,Z936,Z936⟩,⟨(R (R (R (R Z1957 u70 70) u98 98) u104 104) u110 110),Z5693,(R (R (R (R Z1957 u70 70) u98 98) u104 104) u110 110),(R (R (R (R Z1957 u70 70) u98 98) u104 104) u110 110)⟩,(R u57 Z2949 57),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3883,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z971 91),Z4640,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1962 37),Z5735,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2954 57)⟩,⟨⟨Z406,Z4120,Z406,Z406⟩,⟨(R u24 (R Z1224 u8 8) 24),(R Z4791 u8 8),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u37 Z2290 37),(R (R (R Z6099 u6 6) u70 70) u128 128),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R Z642 u5 5),Z4268,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1447,Z4988,Z1447,Z1447⟩,⟨Z2551,(R (R Z6921 u6 6) u70 70),Z2551,Z2551⟩,Z3441⟩,⟨⟨Z780,Z4434,Z780,Z780⟩,⟨(R u91 Z1580 91),Z5173,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2795,Z7177,Z2795,Z2795⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3998 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1044 21),Z4682,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u57 Z2070 57),Z5851,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z484,Z4156,Z484,Z484⟩,⟨Z1344,(R Z4831 u8 8),Z1344,Z1344⟩,⟨(R u46 Z2348 46),(R (R Z6538 u98 98) u104 104),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3269⟩,⟨⟨(R u46 Z684 46),Z4308,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨Z1503,Z5067,Z1503,Z1503⟩,⟨Z2606,(R (R Z6948 u6 6) u70 70),Z2606,Z2606⟩,Z3508⟩,⟨⟨Z810,Z4472,Z810,Z810⟩,⟨Z1629,Z5242,Z1629,Z1629⟩,⟨Z2831,(R Z7299 u104 104),Z2831,Z2831⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4040 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1139,Z4728,Z1139,Z1139⟩,⟨(R Z2193 u44 44),(R (R Z6034 u6 6) u70 70),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u27 Z528 27),Z4190,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1378 91),(R Z4869 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2416,(R (R (R Z6728 u6 6) u68 68) u70 70),Z2416,Z2416⟩,Z3288⟩,⟨⟨Z728,Z4352,Z728,Z728⟩,⟨Z1527,Z5103,Z1527,Z1527⟩,⟨(R u116 Z2686 116),(R (R (R Z6998 u6 6) u70 70) u98 98),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3570⟩,⟨⟨Z827,Z4524,Z827,Z827⟩,⟨(R (R Z1735 u36 36) u38 38),Z5461,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2867,(R (R Z7522 u98 98) u99 99),Z2867,Z2867⟩,Z3811⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z4074,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z4761 u8 8),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u108 Z2261 108),(R (R (R Z6067 u6 6) u70 70) u99 99),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u46 Z3166 46)⟩,⟨⟨(R Z589 u44 44),Z4228,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1398 27),(R Z4902 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2443,(R (R Z6896 u6 6) u70 70),Z2443,Z2443⟩,Z3355⟩,⟨⟨Z757,Z4392,Z757,Z757⟩,⟨Z1544,Z5127,Z1544,Z1544⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R (R Z7035 u6 6) u70 70) u128 128),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3620⟩,⟨⟨Z914,Z4596,Z914,Z914⟩,⟨(R u101 Z1893 101),Z5570,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2933 121),Z3841⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3974 u8 8),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z982 91),Z4650,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1972 37),Z5748,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u65 Z434 65),Z4128,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4800 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2317 101),Z6170,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3234⟩,⟨⟨Z665,Z4280,Z665,Z665⟩,⟨Z1470,Z4997,Z1470,Z1470⟩,⟨(R Z2562 u52 52),(R (R Z6927 u6 6) u70 70),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3449⟩,⟨⟨Z789,Z4446,Z789,Z789⟩,⟨(R u91 Z1590 91),Z5177,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2801,Z7186,Z2801,Z2801⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4006 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4692,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2117,Z5872,Z2117,Z2117⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z499,Z4164,Z499,Z499⟩,⟨Z1350,(R Z4842 u8 8),Z1350,Z1350⟩,⟨(R u46 (R Z2354 u38 38) 46),(R Z6618 u104 104),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3273⟩,⟨⟨Z698,Z4318,Z698,Z698⟩,⟨Z1507,Z5076,Z1507,Z1507⟩,⟨(R u116 Z2627 116),(R (R Z6956 u6 6) u70 70),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3521⟩,⟨⟨Z815,Z4494,Z815,Z815⟩,⟨(R (R Z1654 u88 88) u128 128),Z5255,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2841,Z7317,Z2841,Z2841⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4048 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,(R Z4736 u8 8),Z1148,Z1148⟩,⟨Z2209,(R (R Z6043 u6 6) u70 70),Z2209,Z2209⟩,(R u57 Z3123 57)⟩,⟨⟨(R u91 Z541 91),Z4200,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1382 91),(R Z4881 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2425,(R Z6761 u68 68),Z2425,Z2425⟩,Z3318⟩,⟨⟨Z734,Z4360,Z734,Z734⟩,⟨Z1531,Z5108,Z1531,Z1531⟩,⟨(R u116 (R u100 Z2690 100) 116),(R (R (R Z7004 u6 6) u70 70) u99 99),(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,Z3577⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4532,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1788 u36 36),Z5490,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u24 Z2874 24),(R Z7529 u98 98),(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3817⟩⟩,⟨⟨⟨Z336,Z4088,Z336,Z336⟩,⟨(R Z1199 u88 88),(R Z4765 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2265 108),(R (R (R Z6071 u6 6) u70 70) u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3173⟩,⟨⟨(R u108 Z595 108),Z4242,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1402 27),Z4914,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u46 Z2450 46),(R (R Z6901 u6 6) u70 70),(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3384⟩,⟨⟨Z763,Z4402,Z763,Z763⟩,⟨Z1549,Z5133,Z1549,Z1549⟩,⟨(R u101 Z2738 101),Z7050,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3637⟩,⟨⟨Z927,Z4606,Z927,Z927⟩,⟨(R u101 Z1897 101),Z5595,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2940 121),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3982 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z995 24),Z4662,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1999 101),Z5752,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z447 65),Z4136,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4810 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u46 Z2330 46),(R Z6194 u98 98),(R u46 Z2330 46),(R u46 Z2330 46)⟩,(R Z3258 u128 128)⟩,⟨⟨Z670,Z4290,Z670,Z670⟩,⟨(R Z1494 u85 85),Z5037,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2567 u52 52),(R (R Z6935 u6 6) u70 70),(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3463⟩,⟨⟨(R Z801 u8 8),Z4456,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1597 91),Z5185,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2805,(R Z7205 u98 98),Z2805,Z2805⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4020 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 (R u21 Z1097 21) 24),Z4710,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R u46 Z2136 46),(R (R (R Z5954 u6 6) u68 68) u70 70),(R u46 Z2136 46),(R u46 Z2136 46)⟩,(R Z3074 u52 52)⟩,⟨⟨Z507,Z4174,Z507,Z507⟩,⟨Z1355,(R Z4850 u8 8),Z1355,Z1355⟩,⟨Z2389,(R (R (R Z6715 u6 6) u68 68) u70 70),Z2389,Z2389⟩,Z3277⟩,⟨⟨(R Z718 u70 70),Z4328,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1511,Z5085,Z1511,Z1511⟩,⟨(R u116 Z2678 116),(R (R (R Z6983 u6 6) u70 70) u99 99),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3546⟩,⟨⟨Z819,Z4504,Z819,Z819⟩,⟨(R (R Z1658 u88 88) u128 128),Z5295,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨Z2855,(R Z7374 u104 104),Z2855,Z2855⟩,Z3783⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4058,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u24 Z1154 24),(R Z4752 u8 8),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u108 Z2253 108),(R (R Z6047 u6 6) u70 70),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z557 91),Z4208,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1388 91),(R Z4885 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2431,(R (R Z6829 u68 68) u98 98),Z2431,Z2431⟩,Z3331⟩,⟨⟨Z742,Z4368,Z742,Z742⟩,⟨Z1536,Z5114,Z1536,Z1536⟩,⟨(R u116 Z2695 116),(R (R (R Z7011 u6 6) u70 70) u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3591⟩,⟨⟨(R u65 Z866 65),Z4540,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1882 37),Z5503,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),(R Z7560 u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩,Z3823⟩⟩,⟨⟨⟨Z349,Z4104,Z349,Z349⟩,⟨(R u24 Z1208 24),(R Z4776 u8 8),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u108 (R u100 Z2269 100) 108),(R (R Z6090 u6 6) u70 70),(R u108 (R u100 Z2269 100) 108),(R u108 (R u100 Z2269 100) 108)⟩,(R u46 Z3178 46)⟩,⟨⟨(R u108 Z607 108),Z4252,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1422 91),Z4925,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2468 108),(R (R (R Z6907 u6 6) u70 70) u98 98),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3390⟩,⟨⟨Z770,Z4412,Z770,Z770⟩,⟨(R u27 Z1554 27),Z5144,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2766,(R Z7059 u99 99),Z2766,Z2766⟩,Z3644⟩,⟨⟨Z933,Z4614,Z933,Z933⟩,⟨(R u101 Z1902 101),Z5659,(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2946,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3990 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1013 u52 52),Z4670,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z5847,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,Z2998⟩,⟨⟨Z472,Z4144,Z472,Z472⟩,⟨Z1307,(R Z4822 u8 8),Z1307,Z1307⟩,⟨(R u46 Z2339 46),(R Z6362 u98 98),(R u46 Z2339 46),(R u46 Z2339 46)⟩,Z3265⟩,⟨⟨(R u46 Z675 46),Z4298,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R Z1499 u85 85),Z5059,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u116 Z2580 116),(R (R Z6941 u6 6) u70 70),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3472⟩,⟨⟨Z806,Z4464,Z806,Z806⟩,⟨(R u24 Z1620 24),Z5192,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2824,Z7212,Z2824,Z2824⟩,Z3743⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u98 98),(R Z4032 u8 8),(R (R (R Z87 u68 68) u70 70) u98 98),(R (R (R Z87 u68 68) u70 70) u98 98)⟩,⟨(R u21 Z1104 21),Z4718,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z2168 u98 98) u110 110),(R (R Z5990 u68 68) u98 98),(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,(R u116 Z3093 116)⟩,⟨⟨Z511,Z4182,Z511,Z511⟩,⟨(R u27 Z1365 27),(R Z4855 u8 8),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2406,(R (R (R (R Z6721 u6 6) u68 68) u70 70) u98 98),Z2406,Z2406⟩,Z3281⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z4342,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1519,Z5095,Z1519,Z1519⟩,⟨(R u116 Z2682 116),(R (R (R Z6991 u6 6) u70 70) u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3564⟩,⟨⟨Z823,Z4512,Z823,Z823⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5383,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2859,(R Z7463 u104 104),Z2859,Z2859⟩,Z3789⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4066,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1164 21),(R Z4756 u8 8),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 (R u100 Z2257 100) 108),(R (R (R Z6062 u6 6) u70 70) u98 98),(R u108 (R u100 Z2257 100) 108),(R u108 (R u100 Z2257 100) 108)⟩,(R u121 Z3149 121)⟩,⟨⟨Z576,Z4220,Z576,Z576⟩,⟨Z1394,(R Z4898 u8 8),Z1394,Z1394⟩,⟨Z2435,(R (R Z6887 u6 6) u70 70),Z2435,Z2435⟩,Z3341⟩,⟨⟨Z752,Z4376,Z752,Z752⟩,⟨Z1540,Z5121,Z1540,Z1540⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7028 u6 6) u70 70),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3599⟩,⟨⟨Z898,Z4548,Z898,Z898⟩,⟨(R u101 Z1889 101),Z5529,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2926 57),(R Z7766 u98 98),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3833⟩⟩,⟨⟨⟨(R (R (R (R Z402 u68 68) u70 70) u88 88) u104 104),Z4112,(R (R (R (R Z402 u68 68) u70 70) u88 88) u104 104),(R (R (R (R Z402 u68 68) u70 70) u88 88) u104 104)⟩,⟨(R u24 Z1216 24),(R Z4783 u8 8),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u46 (R u37 Z2281 37) 46),(R (R Z6094 u6 6) u70 70),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z621,Z4260,Z621,Z621⟩,⟨(R u91 Z1426 91),Z4962,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2493 57),(R (R Z6914 u6 6) u70 70),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3433⟩,⟨⟨Z774,Z4422,Z774,Z774⟩,⟨(R u27 Z1565 27),Z5161,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2779 u38 38),(R Z7085 u98 98),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3665⟩,⟨⟨(R u27 Z941 27),Z4622,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1958,Z5699,Z1958,Z1958⟩,(R u57 Z2950 57),Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25631 ok25631)
