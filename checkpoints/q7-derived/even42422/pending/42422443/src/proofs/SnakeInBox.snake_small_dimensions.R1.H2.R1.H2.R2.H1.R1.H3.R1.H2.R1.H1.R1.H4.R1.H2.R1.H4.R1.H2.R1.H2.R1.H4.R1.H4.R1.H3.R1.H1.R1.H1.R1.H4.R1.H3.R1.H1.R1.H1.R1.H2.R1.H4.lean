import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s24801 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954870333855924252) (lf 57349) (lf 57349)) (node (lf 130303739076749) (lf 1080987067414741036) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967038151) (lf 8781388846397831544844) (lf 14967038151) (lf 14967038151)) (lf 16980549813)) (node (node (lf 918828892453707908) (lf 954870335869190202) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1515687) (lf 1112510063367127048) (lf 1515687) (lf 1515687)) (node (lf 9298167940976811344028) (lf 122058944790596) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70927023841377)) (node (node (lf 14832345229) (lf 702645114417414168) (lf 14832345229) (lf 14832345229)) (node (lf 1564735) (lf 1112497971423395888) (lf 1564735) (lf 1564735)) (node (lf 130307497435301) (lf 999889283538616356) (lf 130307497435301) (lf 130307497435301)) (lf 3391803)) (node (node (lf 6641602578041397330052) (lf 9372080980121890029592) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646789) (lf 7305649318299359805448) (lf 1646789) (lf 1646789)) (node (lf 139104396091597) (lf 999920069864292432) (lf 139104396091597) (lf 139104396091597)) (lf 3260783))) (node (node (node (lf 1597603) (lf 131954482855966) (lf 1597603) (lf 1597603)) (node (lf 1958063) (lf 9298167925027583557696) (lf 1958063) (lf 1958063)) (node (lf 16711950549) (lf 8191246158425383026700) (lf 16711950549) (lf 16711950549)) (lf 2039993)) (node (node (lf 11879456905) (lf 1144021520621748288) (lf 11879456905) (lf 11879456905)) (node (lf 8120639541) (lf 990890333708189708) (lf 8120639541) (lf 8120639541)) (node (lf 12913288357382577635358) (lf 129757136912476) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3416479)) (node (node (lf 12953313437) (lf 963864887921655852) (lf 12953313437) (lf 12953313437)) (node (lf 70922862534705) (lf 1062958375723958342) (lf 70922862534705) (lf 70922862534705)) (node (lf 16711999717) (lf 8117450194722365145136) (lf 16711999717) (lf 16711999717)) (lf 3227975)) (node (node (lf 8486285992611741450374) (lf 7379562406379015110684) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925339) (lf 8191237149027105013768) (lf 1925339) (lf 1925339)) (lf 132507192058031) (lf 3539321))) (node (node (node (lf 4764803079) (lf 1135014319756378152) (lf 4764803079) (lf 4764803079)) (node (lf 132503030833297) (lf 9372081006510169096264) (lf 132503030833297) (lf 132503030833297)) (node (lf 6376104027) (lf 8781713105571002810380) (lf 6376104027) (lf 6376104027)) (lf 17114816699)) (node (node (lf 153933305790472) (lf 1117009268907638868) (lf 153933305790472) (lf 153933305790472)) (node (lf 11585104751532957909018) (lf 16577151002) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585337444088922192) (lf 8191147086930162090010) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3375385)) (node (node (lf 15101075601) (lf 1135017066924834888) (lf 15101075601) (lf 15101075601)) (node (lf 1613893) (lf 5682227753418909384712) (lf 1613893) (lf 1613893)) (node (lf 1117024664420122792) (lf 8781650074967428808752) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3359063)) (node (node (lf 11342749833) (lf 1117024659453181980) (lf 11342749833) (lf 11342749833)) (node (lf 184724396580936) (lf 8707854069482969071624) (lf 184724396580936) (lf 184724396580936)) (lf 958563) (lf 107214061830190))) (node (node (node (lf 7379454313395251101828) (lf 1026927929101942830) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1532083) (lf 12013600776) (lf 1532083) (lf 1532083)) (node (lf 16846119067) (lf 11006509092) (lf 16846119067) (lf 16846119067)) (lf 16980484317)) (node (node (lf 981871590655615122) (lf 1035953271707844708) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953493677) (lf 1112485875990003748) (lf 12953493677) (lf 12953493677)) (node (lf 13134604257418382426148) (lf 8191147092427720228900) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3506473)) (node (node (lf 55528357437477) (lf 8264843990133075312664) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023060679) (lf 9127460872) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846282987) (lf 8707863109667572662340) (lf 16846282987) (lf 16846282987)) (lf 3391845)) (node (node (lf 59926403915789) (lf 9371810772940340330536) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832804051) (lf 129751768203276) (lf 14832804051) (lf 14832804051)) (lf 8389599349) (lf 878296495538143256)))) (node (node (node (node (lf 286739) (lf 131951864864796) (lf 286739) (lf 286739)) (node (lf 61027123601455) (lf 9372080991117006307372) (lf 61027123601455) (lf 61027123601455)) (node (lf 9076798001593970114710) (lf 792710505600253964) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 991351)) (node (node (lf 95668115996806) (lf 1116999922454822970) (lf 95668115996806) (lf 95668115996806)) (node (lf 1466535) (lf 16577036300) (lf 1466535) (lf 1466535)) (node (lf 1826911) (lf 13288210502) (lf 1826911) (lf 1826911)) (lf 70927023611969)) (node (node (lf 10671579287) (lf 864776900026302492) (lf 10671579287) (lf 10671579287)) (node (lf 8523358271) (lf 1112518862144634928) (lf 8523358271) (lf 8523358271)) (node (lf 61029808365639) (lf 8191345250811324891172) (lf 61029808365639) (lf 61029808365639)) (lf 3408193)) (node (node (lf 8412526040113556504708) (lf 1080956280014962716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 876611) (lf 8707601867903835865096) (lf 876611) (lf 876611)) (node (lf 9298240007368016167084) (lf 1071978764487606352) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3359091))) (node (node (node (lf 2483101701) (lf 878296496611885096) (lf 2483101701) (lf 2483101701)) (node (lf 26941189365801) (lf 1144046259633373248) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711852185) (lf 990868890010124300) (lf 16711852185) (lf 16711852185)) (lf 8389615675)) (node (node (lf 945853788618670227) (lf 1026930679290298440) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 3825541145) (lf 1062926485121556492) (lf 3825541145) (lf 3825541145)) (node (lf 9371954918371161194702) (lf 130856782774366) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3178761)) (node (node (lf 12953313425) (lf 900815592649981998) (lf 12953313425) (lf 12953313425)) (node (lf 12953575601) (lf 135802974634054) (lf 12953575601) (lf 12953575601)) (node (lf 16175128745) (lf 8117459201921619902512) (lf 16175128745) (lf 16175128745)) (lf 3260747)) (node (node (lf 31338833158153) (lf 9150449837458353291292) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758931085) (lf 891787498379329544) (lf 13758931085) (lf 13758931085)) (lf 9372026984762366017742) (lf 3416479))) (node (node (node (lf 1368199) (lf 900827139401121836) (lf 1368199) (lf 1368199)) (node (lf 7084346957107568115856) (lf 1135039062526099552) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8255168603) (lf 96767358402586) (lf 8255168603) (lf 8255168603)) (lf 70926889607277)) (node (node (lf 153935386189832) (lf 1026938375871692886) (lf 153935386189832) (lf 153935386189832)) (node (lf 2056379) (lf 16577331248) (lf 2056379) (lf 2056379)) (node (lf 1843421) (lf 8117450182627737239578) (lf 1843421) (lf 1843421)) (lf 3162395)) (node (node (lf 1008911880251736208) (lf 1117015862554853472) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 11953940565910645915652) (lf 7305541231908302716936) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117024664285675688) (lf 8191246189211708604484) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3539287)) (node (node (lf 6789194545579406164104) (lf 9372062967922403770396) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6107603027) (lf 999873892657643528) (lf 6107603027) (lf 6107603027)) (lf 2007267) (lf 109960827043851))) (node (node (node (lf 106507) (lf 900827139937992756) (lf 106507) (lf 106507)) (node (lf 11363716797751741530148) (lf 738665113665699848) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 51133398294557) (lf 130852890460196) (lf 51133398294557) (lf 51133398294557)) (lf 70927023595583)) (node (node (lf 1286173) (lf 1144039662764933220) (lf 1286173) (lf 1286173)) (node (lf 16980123821) (lf 1112497970618089508) (lf 16980123821) (lf 16980123821)) (node (lf 15369789605) (lf 8117450188125295378468) (lf 15369789605) (lf 15369789605)) (lf 3375413)) (node (node (lf 88255274414894044227608610) (lf 9150395792063801491480) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8486466154191170060422) (lf 130851011411976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 990900775847329862) (lf 1941613) (lf 1941613)) (lf 3408231)) (node (node (lf 15906250925) (lf 9371954888128416448552) (lf 15906250925) (lf 15906250925)) (node (lf 16443482325) (lf 7231817308207136849932) (lf 16443482325) (lf 16443482325)) (lf 8389566565) (lf 1008913529116033048)))) (node (node (node (node (lf 1204357) (lf 1144021518205829148) (lf 1204357) (lf 1204357)) (node (lf 16040468655) (lf 9298276001523035996206) (lf 16040468655) (lf 16040468655)) (node (lf 14430150809) (lf 882782498147827724) (lf 14430150809) (lf 14430150809)) (lf 2040055)) (node (node (lf 113261375897734) (lf 954870336271843392) (lf 113261375897734) (lf 113261375897734)) (node (lf 1368215) (lf 806234502648332300) (lf 1368215) (lf 1368215)) (node (lf 69825498701855) (lf 130855172161606) (lf 69825498701855) (lf 69825498701855)) (lf 70926620958785)) (node (node (lf 1302679) (lf 1116978479159509020) (lf 1302679) (lf 1302679)) (node (lf 17114341567) (lf 1112510067393658948) (lf 17114341567) (lf 17114341567)) (node (lf 16040911075) (lf 8707863092075386617892) (lf 16040911075) (lf 16040911075)) (lf 3178821)) (node (node (lf 6912548903) (lf 1080958479038251036) (lf 6912548903) (lf 6912548903)) (node (lf 1679555) (lf 7305703361494888349704) (lf 1679555) (lf 1679555)) (node (lf 9298240007367613317292) (lf 8707863122861712195676) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3539315))) (node (node (node (lf 4630814725) (lf 900827139132686376) (lf 4630814725) (lf 4630814725)) (node (lf 11215908654132681343016) (lf 8412724213885960978504) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16711753881) (lf 76974404534284) (lf 16711753881) (lf 16711753881)) (lf 8255266875)) (node (node (lf 10671562903) (lf 1117002671837872200) (lf 10671562903) (lf 10671562903)) (node (lf 16711622837) (lf 1071933684510515212) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918370892693662) (lf 7231862351899992031258) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3178765)) (node (node (lf 12953297049) (lf 900825488254632000) (lf 12953297049) (lf 12953297049)) (node (lf 12953526449) (lf 130853897093200) (lf 12953526449) (lf 12953526449)) (node (lf 16175112361) (lf 990888681219424304) (lf 16175112361) (lf 16175112361)) (lf 3211601)) (node (node (lf 10920724719606218145800) (lf 1080973872201269276) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1062970472097415308) (lf 8781541966586139164680) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 9372026984762097385646) (lf 3383707))) (node (node (node (lf 1122313) (lf 131954482970668) (lf 1122313) (lf 1122313)) (node (lf 8855301943827497287824) (lf 9372081019704308629600) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14967087323) (lf 120956614574106) (lf 14967087323) (lf 14967087323)) (lf 14020102025499227619420)) (node (node (lf 1253513) (lf 1144031966183538774) (lf 1253513) (lf 1253513)) (node (lf 12953542829) (lf 1466448) (lf 12953542829) (lf 12953542829)) (node (lf 15772475619) (lf 999883785980477466) (lf 15772475619) (lf 15772475619)) (lf 3490079)) (node (node (lf 11208532131) (lf 131956831551590) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 8707493781512778776584) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449960547) (lf 990899676335702084) (lf 7449960547) (lf 7449960547)) (lf 3342685)) (node (node (lf 128654538801314) (lf 1080987066475216926) (lf 128654538801314) (lf 128654538801314)) (node (lf 14295916691) (lf 84671790792716) (lf 14295916691) (lf 14295916691)) (lf 2023635) (lf 125357412974692))) (node (node (node (lf 1206988890263601156) (lf 1026927929504596020) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12416622757) (lf 882780298319126536) (lf 12416622757) (lf 12416622757)) (node (lf 68725718556701) (lf 120958090969136) (lf 68725718556701) (lf 68725718556701)) (lf 140204578693311)) (node (node (lf 10537361549) (lf 1144040762276560998) (lf 10537361549) (lf 10537361549)) (node (lf 16980025501) (lf 1112510065246175268) (lf 16980025501) (lf 16980025501)) (node (lf 16443613413) (lf 882795695508586532) (lf 16443613413) (lf 16443613413)) (lf 3506485)) (node (node (lf 99517145063587) (lf 9371810764144247308312) (lf 99517145063587) (lf 99517145063587)) (node (lf 40136939708425) (lf 7231817306008113594376) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639378441399517284) (lf 108860241739846) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3359083)) (node (node (lf 1417357) (lf 9298275998224501112872) (lf 1417357) (lf 1417357)) (node (lf 1761367) (lf 8707556834106585333772) (lf 1761367) (lf 1761367)) (lf 7852564533) (lf 1135014318682636312)))) (node (node (node (node (lf 1335431) (lf 954870333990141982) (lf 1335431) (lf 1335431)) (node (lf 1433767) (lf 9298059838636526469184) (lf 1433767) (lf 1433767)) (node (lf 16711868617) (lf 8781532961585907662860) (lf 16711868617) (lf 16711868617)) (lf 2039929)) (node (node (lf 1187977) (lf 1035935129564659776) (lf 1187977) (lf 1187977)) (node (lf 1515577) (lf 882803942651101196) (lf 1515577) (lf 1515577)) (node (lf 12913288357932669026390) (lf 15838576720) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3162371)) (node (node (lf 14966579355) (lf 864783497096069160) (lf 14966579355) (lf 14966579355)) (node (lf 17114325167) (lf 108859637760070) (lf 17114325167) (lf 17114325167)) (node (lf 15503777959) (lf 1062939680603734052) (lf 15503777959) (lf 15503777959)) (lf 3293509)) (node (node (lf 15503532199) (lf 9371729701549977747484) (lf 15503532199) (lf 15503532199)) (node (lf 1794255) (lf 8707655911099364409352) (lf 1794255) (lf 1794255)) (node (lf 1648378493627318318) (lf 8781713150650979549278) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3424633))) (node (node (node (lf 11074117765) (lf 1026927928699289640) (lf 11074117765) (lf 11074117765)) (node (lf 97318524526737) (lf 1135039060915486792) (lf 97318524526737) (lf 97318524526737)) (node (lf 1117010369560772760) (lf 990868892426141708) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 16980599003)) (node (node (lf 14429708439) (lf 1008922877850550356) (lf 14429708439) (lf 14429708439)) (node (lf 16711622825) (lf 98415686975500) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329693) (lf 8191093043734633545754) (lf 70925010329693) (lf 70925010329693)) (lf 3293453)) (node (node (lf 15101075613) (lf 1144019868133081152) (lf 15101075613) (lf 15101075613)) (node (lf 1614019) (lf 120958292590684) (lf 1614019) (lf 1614019)) (node (lf 16712081577) (lf 8191345257408394657840) (lf 16712081577) (lf 16712081577)) (lf 3342673)) (node (node (lf 11342766217) (lf 1080987066340999196) (lf 11342766217) (lf 11342766217)) (node (lf 16040845519) (lf 1062924286098538504) (lf 16040845519) (lf 16040845519)) (lf 16175194289) (lf 107212585435160))) (node (node (node (lf 9740205152082650513412) (lf 878307492130979886) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 483379) (lf 9372081032898448162936) (lf 483379) (lf 483379)) (node (lf 14967070931) (lf 10335813658) (lf 14967070931) (lf 14967070931)) (lf 16980599005)) (node (node (lf 50031738740763) (lf 131956429316192) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980074677) (lf 15839158380) (lf 16980074677) (lf 16980074677)) (node (lf 64328745918533) (lf 7231916400593078714404) (lf 64328745918533) (lf 64328745918533)) (lf 3309861)) (node (node (lf 1859747) (lf 1135043455203901560) (lf 1859747) (lf 1859747)) (node (lf 56629748359175) (lf 90169080578056) (lf 56629748359175) (lf 56629748359175)) (node (lf 15906726115) (lf 107760730112068) (lf 15906726115) (lf 15906726115)) (lf 3318163)) (node (node (lf 1417261) (lf 1080966176425066536) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 108861046964236) (lf 1744981) (lf 1744981)) (lf 1859795) (lf 136352529252472))) (node (node (node (lf 774704907479523460) (lf 1135014320561684532) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 466967) (lf 891811141637423112) (lf 466967) (lf 466967)) (node (lf 12839492372788973043740) (lf 11812208688) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1148555360443547838)) (node (node (lf 14832345243) (lf 139654084452478) (lf 14832345243) (lf 14832345243)) (node (lf 1135012671697354908) (lf 90168544387108) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 16443547813) (lf 8707755005684329529380) (lf 16443547813) (lf 16443547813)) (lf 3424567)) (node (node (lf 99517145063557) (lf 1135039057694261272) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490512069) (lf 8191047997842755108872) (lf 13490512069) (lf 13490512069)) (node (lf 1639378441399468076) (lf 990900778263347270) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3309933)) (node (node (lf 15906250925) (lf 1080969475228434476) (lf 15906250925) (lf 15906250925)) (node (lf 12618104422856248573974) (lf 7231862344203410636812) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16712114389) (lf 878296495806578716))))) (node (node (node (node (node (lf 286725) (lf 963877533110681628) (lf 286725) (lf 286725)) (node (lf 15906218125) (lf 9371954890327439704108) (lf 15906218125) (lf 15906218125)) (node (lf 14967038103) (lf 738667313292935180) (lf 14967038103) (lf 14967038103)) (lf 16443547861)) (node (node (lf 11745239175) (lf 1008913531397734458) (lf 11745239175) (lf 11745239175)) (node (lf 1515671) (lf 1071955126732570632) (lf 1515671) (lf 1515671)) (node (lf 9298167940976811278492) (lf 129755526299716) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70927023841345)) (node (node (lf 1302559) (lf 864774701003046936) (lf 1302559) (lf 1302559)) (node (lf 4362592315) (lf 990888681219186736) (lf 4362592315) (lf 4362592315)) (node (lf 134705543946405) (lf 1062939679261327396) (lf 134705543946405) (lf 134705543946405)) (lf 3440955)) (node (node (lf 8412526040113757855906) (lf 7084261378811794538524) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490495625) (lf 738665111048454152) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091565) (lf 1062970465587003472) (lf 139104396091565) (lf 139104396091565)) (lf 3285391))) (node (node (node (lf 873787397950718084) (lf 1116999920575774750) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 16040452263) (lf 9371954901322555981888) (lf 16040452263) (lf 16040452263)) (node (lf 15101239449) (lf 8707754992490189996044) (lf 15101239449) (lf 15101239449)) (lf 2056315)) (node (node (lf 10109185075051814371347) (lf 954873085252239432) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 4362543145) (lf 1112510063635562508) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862871) (lf 130856648556636) (lf 140202833862871) (lf 140202833862871)) (lf 3514795)) (node (node (lf 15100797085) (lf 1008900884195442732) (lf 15100797085) (lf 15100797085)) (node (lf 1441187619047669808) (lf 1112518863621029958) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15504023721) (lf 8191237171017337569328) (lf 15504023721) (lf 15504023721)) (lf 3162443)) (node (node (lf 1384489) (lf 7896071240443822080028) (lf 1384489) (lf 1384489)) (node (lf 1053962173398220994) (lf 8707745983091911983112) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 140203907735759) (lf 3187075))) (node (node (node (lf 1122439) (lf 1144021519011135528) (lf 1122439) (lf 1122439)) (node (lf 106114751733905) (lf 1080987070233313366) (lf 106114751733905) (lf 106114751733905)) (node (lf 6241869907) (lf 1062926486464200716) (lf 6241869907) (lf 6241869907)) (lf 16846250171)) (node (node (lf 153935386189846) (lf 1135023667417153620) (lf 153935386189846) (lf 153935386189846)) (node (lf 1564859) (lf 11006271524) (lf 1564859) (lf 1564859)) (node (lf 15101321437) (lf 8781442897289941483546) (lf 15101321437) (lf 15101321437)) (lf 3408153)) (node (node (lf 864778000343957648) (lf 1144024266179592264) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 55531042054213) (lf 6051162634893771505672) (lf 55531042054213) (lf 55531042054213)) (node (lf 1080990369708572840) (lf 8781713125362212110384) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3408215)) (node (node (lf 12416589993) (lf 1135039057962696732) (lf 12416589993) (lf 12416589993)) (node (lf 22549241928) (lf 8781641045777941495816) (lf 22549241928) (lf 22549241928)) (lf 111830139851395718072385586) (lf 107214464483380))) (node (node (node (lf 7379454317793297612932) (lf 1116999921649516590) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1466531) (lf 16577003528) (lf 1466531) (lf 1466531)) (node (lf 1810525) (lf 120957285662756) (lf 1810525) (lf 1810525)) (lf 1139548161054703836)) (node (node (lf 981886983952629915) (lf 131956697751652) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953493661) (lf 882803944261713956) (lf 12953493661) (lf 12953493661)) (node (lf 13134604253569890156580) (lf 792723702961012772) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3522857)) (node (node (lf 55528894308389) (lf 1080949682676662296) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489772093634) (lf 120955406614536) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1958123) (lf 8781650085962545086532) (lf 1958123) (lf 1958123)) (lf 3457381)) (node (node (lf 11879686309) (lf 1080987067146305576) (lf 11879686309) (lf 11879686309)) (node (lf 14295916741) (lf 130851279847436) (lf 14295916741) (lf 14295916741)) (lf 8121131109) (lf 878307490654584856)))) (node (node (node (node (lf 548899) (lf 131954482839580) (lf 548899) (lf 548899)) (node (lf 11879702695) (lf 9297969756748374245422) (lf 11879702695) (lf 11879702695)) (node (lf 15101255893) (lf 8117360102938608271372) (lf 15101255893) (lf 15101255893)) (lf 1040503)) (node (node (lf 113260302041222) (lf 1135014320964337722) (lf 113260302041222) (lf 113260302041222)) (node (lf 1466519) (lf 806229005090111500) (lf 1466519) (lf 1466519)) (node (lf 69825498701915) (lf 120959567364166) (lf 69825498701915) (lf 69825498701915)) (lf 70926889590881)) (node (node (lf 1302683) (lf 900805697045331996) (lf 1302683) (lf 1302683)) (node (lf 4228341791) (lf 1112497972765573188) (lf 4228341791) (lf 4228341791)) (node (lf 61029808136231) (lf 8707854084876131860516) (lf 61029808136231) (lf 61029808136231)) (lf 3440961)) (node (node (lf 8412526040113757855876) (lf 9150341751067296202780) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 876635) (lf 8781388844198808289288) (lf 876635) (lf 876635)) (node (lf 8855504637150434525356) (lf 1071986461069115472) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3391859))) (node (node (node (lf 4630585349) (lf 878300894658461736) (lf 4630585349) (lf 4630585349)) (node (lf 35737416622125) (lf 9298276011418640646208) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711950537) (lf 999876089399083020) (lf 16711950537) (lf 16711950537)) (lf 8523833451)) (node (node (lf 2080579607) (lf 1035937878545055816) (lf 2080579607) (lf 2080579607)) (node (lf 8120639529) (lf 1062947927746248716) (lf 8120639529) (lf 8120639529)) (node (lf 8265145767599913156766) (lf 14899216478) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211529)) (node (node (lf 15100797073) (lf 131953073455150) (lf 15100797073) (lf 15100797073)) (node (lf 12953526449) (lf 120958292295760) (lf 12953526449) (lf 12953526449)) (node (lf 16711999657) (lf 8191246178216592326704) (lf 16711999657) (lf 16711999657)) (lf 3293515)) (node (node (lf 31339370061833) (lf 9298023790048298139676) (lf 31339370061833) (lf 31339370061833)) (node (lf 15906611405) (lf 8117459179931387346952) (lf 15906611405) (lf 15906611405)) (lf 9372026984762366017710) (lf 3473789))) (node (node (node (lf 1630343) (lf 954870334929666092) (lf 1630343) (lf 1630343)) (node (lf 8855301943827497320616) (lf 1144046261780856928) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6376087579) (lf 107762474844186) (lf 6376087579) (lf 6376087579)) (lf 70926889607261)) (node (node (lf 10268893321) (lf 131955758227542) (lf 10268893321) (lf 10268893321)) (node (lf 16845856923) (lf 13154803780) (lf 16845856923) (lf 16845856923)) (node (lf 6913040483) (lf 891797393983979546) (lf 6913040483) (lf 6913040483)) (lf 3391773)) (node (node (lf 1008911880251703440) (lf 1135030261064368224) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 125908377247941) (lf 630578719991365640) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925227) (lf 8707755023276515573828) (lf 1925227) (lf 1925227)) (lf 3195229)) (node (node (lf 12550791341) (lf 9372080982320913285148) (lf 12550791341) (lf 12550791341)) (node (lf 5839151123) (lf 8781713103371979554824) (lf 5839151123) (lf 5839151123)) (lf 2007251) (lf 109964250185800))) (node (node (node (lf 221195) (lf 954870335466537012) (lf 221195) (lf 221195)) (node (lf 1387172460663054386) (lf 1112479277041090568) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 68725718605853) (lf 107763951239216) (lf 68725718605853) (lf 68725718605853)) (lf 115457138711704186634616894)) (node (node (lf 51129237069837) (lf 131956831969382) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980123805) (lf 98417297195044) (lf 16980123805) (lf 16980123805)) (node (lf 130307497681093) (lf 8191237164420267802660) (lf 130307497681093) (lf 130307497681093)) (lf 3391797)) (node (node (lf 88255274378863047984037892) (lf 7379535382582227583000) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 9127854088) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68726792478821) (lf 999907975236288582) (lf 68726792478821) (lf 68726792478821)) (lf 3457383)) (node (node (lf 1417381) (lf 9371972902526925963304) (lf 1417381) (lf 1417381)) (node (lf 16443416773) (lf 7305604284502109274124) (lf 16443416773) (lf 16443416773)) (lf 8389566549) (lf 1026927927625547800)))) (node (node (node (node (lf 1335429) (lf 878294296917508126) (lf 1335429) (lf 1335429)) (node (lf 11879702695) (lf 9298023803242437673012) (lf 11879702695) (lf 11879702695)) (node (lf 15101255881) (lf 8117450174931155845132) (lf 15101255881) (lf 15101255881)) (lf 2089207)) (node (node (lf 9731940489) (lf 963877535526600768) (lf 9731940489) (lf 9731940489)) (node (lf 2023591) (lf 738667312688955404) (lf 2023591) (lf 2023591)) (node (lf 52232909938719) (lf 13288603718) (lf 52232909938719) (lf 52232909938719)) (lf 14167680482238421467232)) (node (node (lf 1564831) (lf 1134992877669023772) (lf 1564831) (lf 1564831)) (node (lf 12819325103) (lf 999906881429028932) (lf 12819325103) (lf 12819325103)) (node (lf 15504007367) (lf 8781650068370359042084) (lf 15504007367) (lf 15504007367)) (lf 3195205)) (node (node (lf 6912598055) (lf 1080959578549895196) (lf 6912598055) (lf 6912598055)) (node (lf 1794253) (lf 792708306576998408) (lf 1794253) (lf 1794253)) (node (lf 1957999) (lf 8781650099156684619868) (lf 1957999) (lf 1957999)) (lf 3252619))) (node (node (node (lf 9463472261) (lf 954870334661230632) (lf 9463472261) (lf 9463472261)) (node (lf 1369121227842879528) (lf 1080987069293789256) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1117015867253227720) (lf 8191345237617185357836) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 114248139091603012690067514)) (node (node (lf 10671546515) (lf 1135017070347386952) (lf 10671546515) (lf 10671546515)) (node (lf 12953526441) (lf 1071955127001006092) (lf 12953526441) (lf 12953526441)) (node (lf 9371950412022486253726) (lf 7305649328194964455450) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3195149)) (node (node (lf 15100780697) (lf 131954281414720) (lf 15100780697) (lf 15100780697)) (node (lf 1597507) (lf 135805658841168) (lf 1597507) (lf 1597507)) (node (lf 16711983305) (lf 999895880608383024) (lf 16711983305) (lf 16711983305)) (lf 3244369)) (node (node (lf 97318121824421) (lf 9298059818845317169180) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972615) (lf 891787501600555016) (lf 14966972615) (lf 14966972615)) (lf 9372022478413690945710) (lf 3309953))) (node (node (node (lf 40134926082057) (lf 1116999921515298860) (lf 40134926082057) (lf 40134926082057)) (node (lf 8855301943827363070096) (lf 1135043461646352504) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14832853203) (lf 122056126218266) (lf 14832853203) (lf 14832853203)) (lf 14020088513050675347548)) (node (node (lf 1515673) (lf 1026943873429831776) (lf 1515673) (lf 1515673)) (node (lf 12953542813) (lf 2023504) (lf 12953542813) (lf 12953542813)) (node (lf 8634112179769926238370) (lf 1062934181703188506) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359011)) (node (node (lf 1351843) (lf 136355549151352) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 8781280757807751200776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8255299691) (lf 999906875724660804) (lf 8255299691) (lf 8255299691)) (lf 3162463)) (node (node (lf 128655344124076) (lf 9371720700947792756776) (lf 128655344124076) (lf 128655344124076)) (node (lf 14698602707) (lf 90169349013516) (lf 14698602707) (lf 14698602707)) (lf 2056419) (lf 126456924602470))) (node (node (node (lf 1206988891270258698) (lf 1035935128759353396) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 134702591025317) (lf 882803942382665736) (lf 134702591025317) (lf 134702591025317)) (node (lf 12839492374438441861204) (lf 122057602613296) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 140203773386943)) (node (node (lf 1286299) (lf 136355549569144) (lf 1286299) (lf 1286299)) (node (lf 16979959965) (lf 1112511164757819428) (lf 16979959965) (lf 16979959965)) (node (lf 15906676933) (lf 891802891542118436) (lf 15906676933) (lf 15906676933)) (lf 3522869)) (node (node (lf 125905424130211) (lf 9298059816646293913624) (lf 125905424130211) (lf 125905424130211)) (node (lf 44535120453641) (lf 7305604282303086018568) (lf 44535120453641) (lf 44535120453641)) (node (lf 1639370194860933164) (lf 8191345269503022563398) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3178861)) (node (node (lf 1941677) (lf 9372062974519473537064) (lf 1941677) (lf 1941677)) (node (lf 52232641372183) (lf 8781343810401557757964) (lf 52232641372183) (lf 52232641372183)) (lf 7852433461) (lf 1144021517937393688)))) (node (node (node (node (lf 1597575) (lf 963877533244899358) (lf 1597575) (lf 1597575)) (node (lf 16040452263) (lf 9371846814931498893376) (lf 16040452263) (lf 16040452263)) (node (lf 14430052505) (lf 882782501369053196) (lf 14430052505) (lf 14430052505)) (lf 13872528070710259515448)) (node (node (lf 1450129) (lf 131954483134528) (lf 1450129) (lf 1450129)) (node (lf 4362543157) (lf 1112496869495832588) (lf 4362543157) (lf 4362543157)) (node (lf 12913153249393756520478) (lf 15972810832) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3195139)) (node (node (lf 14966579351) (lf 131952670801960) (lf 14966579351) (lf 14966579351)) (node (lf 17114325151) (lf 135802974240838) (lf 17114325151) (lf 17114325151)) (node (lf 131407143297191) (lf 1071946879858491428) (lf 131407143297191) (lf 131407143297191)) (lf 3342661)) (node (node (lf 11745419427) (lf 1080962877084827676) (lf 11745419427) (lf 11745419427)) (node (lf 1925327) (lf 8781442887394336833544) (lf 1925327) (lf 1925327)) (lf 1648386740300103726) (lf 3449251))) (node (node (node (lf 13221601413) (lf 1035935127954047016) (lf 13221601413) (lf 13221601413)) (node (lf 132503030849681) (lf 1144046260170244168) (lf 132503030849681) (lf 132503030849681)) (node (lf 1117015867253129368) (lf 8707863078881247084556) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 16980598971)) (node (node (lf 14429642887) (lf 1026937276360065108) (lf 14429642887) (lf 14429642887)) (node (lf 9150449853405299277976) (lf 135799082319884) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010329681) (lf 7231916395095520575514) (lf 70925010329681) (lf 70925010329681)) (lf 3326221)) (node (node (lf 12953264273) (lf 1008916277358231624) (lf 12953264273) (lf 12953264273)) (node (lf 1630403) (lf 122054381592670) (lf 1630403) (lf 1630403)) (node (lf 16174882985) (lf 8707854091473201627184) (lf 16174882985) (lf 16174882985)) (lf 3391829)) (node (node (lf 101716705222821) (lf 9150593952646429409308) (lf 101716705222821) (lf 101716705222821)) (node (lf 1827023) (lf 1071931485487497224) (lf 1827023) (lf 1827023)) (lf 16175177905) (lf 107212853870620))) (node (node (node (lf 92919001391241) (lf 900827139535339566) (lf 92919001391241) (lf 92919001391241)) (node (lf 417827) (lf 135801497608240) (lf 417827) (lf 417827)) (node (lf 16846151899) (lf 96768029491236) (lf 16846151899) (lf 16846151899)) (lf 139104664527069)) (node (node (lf 85232590957988797898440714) (lf 1117015865977405536) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12550774941) (lf 16577822828) (lf 12550774941) (lf 12550774941)) (node (lf 64328745918501) (lf 7305703376888051138596) (lf 64328745918501) (lf 64328745918501)) (lf 3326245)) (node (node (lf 1351717) (lf 1144050654458658936) (lf 1351717) (lf 1351717)) (node (lf 12027664485213765386246) (lf 96766150443016) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16846266603) (lf 8191345268403510935620) (lf 16846266603) (lf 16846266603)) (lf 3375457)) (node (node (lf 26941055082509) (lf 8265006128515753967656) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995625029) (lf 9395896332) (lf 51132995625029) (lf 51132995625029)) (lf 1859763) (lf 138551552508028))) (node (node (node (lf 918820095555379332) (lf 1144021519816441908) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 93696104730989123072213014) (lf 1112497968739041288) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218709) (lf 108864805060676) (lf 139103322218709) (lf 139103322218709)) (lf 1148553160883421374)) (node (node (lf 1286285) (lf 1135043458626453624) (lf 1286285) (lf 1286285)) (node (lf 1135012671697289372) (lf 135800692932644) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 15369543845) (lf 8781541981979301953572) (lf 15369543845) (lf 15369543845)) (lf 3506487)) (node (node (lf 125905424130181) (lf 1144046256949018648) (lf 125905424130181) (lf 125905424130181)) (node (lf 1646791) (lf 8781343808202534502408) (lf 1646791) (lf 1646791)) (node (lf 139104396091627) (lf 8707863110767084290118) (lf 139104396091627) (lf 139104396091627)) (lf 3342701)) (node (node (lf 130304007577741) (lf 9150449846254446313516) (lf 130304007577741) (lf 130304007577741)) (node (lf 14967038163) (lf 7305649320498383061004) (lf 14967038163) (lf 14967038163)) (lf 16712114357) (lf 878300893853155356))))) (node (node (node (node (node (lf 548869) (lf 1008913529384468508) (lf 548869) (lf 548869)) (node (lf 1433647) (lf 9298276000423524368428) (lf 1433647) (lf 1433647)) (node (lf 14430036119) (lf 7231916387398939181068) (lf 14430036119) (lf 14430036119)) (lf 16443547829)) (node (node (lf 11745353873) (lf 1026927929907249210) (lf 11745353873) (lf 11745353873)) (node (lf 2023609) (lf 1112519958971924488) (lf 2023609) (lf 2023609)) (node (lf 9298154428528259072156) (lf 130855037943876) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70927023808609)) (node (node (lf 10551960982613777399830) (lf 756690508969213980) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592303) (lf 1112510066051481648) (lf 4362592303) (lf 4362592303)) (node (lf 9003074083391570215076) (lf 1071946878650286116) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506491)) (node (node (lf 8412490009117514285188) (lf 7084306414808068325404) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490495625) (lf 8117306057544056471560) (lf 13490495625) (lf 13490495625)) (node (lf 139104127590573) (lf 1071977664975962192) (lf 139104127590573) (lf 139104127590573)) (lf 3309935))) (node (node (node (lf 1089541) (lf 1135014319085289502) (lf 1089541) (lf 1089541)) (node (lf 16040583343) (lf 1117024661869101120) (lf 16040583343) (lf 16040583343)) (node (lf 16711852233) (lf 8781541968785162420236) (lf 16711852233) (lf 16711852233)) (lf 8523849851)) (node (node (lf 10403111059) (lf 963880284506996808) (lf 10403111059) (lf 10403111059)) (node (lf 4362543129) (lf 999897532962947084) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862815) (lf 14764998748) (lf 140202833862815) (lf 140202833862815)) (lf 3547567)) (node (node (lf 10671562897) (lf 131952939237420) (lf 10671562897) (lf 10671562897)) (node (lf 1441222253865320504) (lf 1071965574978715718) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16712081639) (lf 8707746005082144538672) (lf 16712081639) (lf 16712081639)) (lf 3195211)) (node (node (lf 26940786663433) (lf 8265006121918684200988) (lf 26940786663433) (lf 26940786663433)) (node (lf 14832738501) (lf 8781532959386884407304) (lf 14832738501) (lf 14832738501)) (lf 140203907735727) (lf 3195259))) (node (node (node (lf 13355786375) (lf 878300894926897196) (lf 13355786375) (lf 13355786375)) (node (lf 132503030800529) (lf 1144046261109768278) (lf 132503030800529) (lf 132503030800529)) (node (lf 8255152219) (lf 1071933685718958092) (lf 8255152219) (lf 8255152219)) (lf 9372081034554964132026)) (node (node (lf 1261038683667218440) (lf 1144030866671910996) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12819325083) (lf 11006828580) (lf 12819325083) (lf 12819325083)) (node (lf 15101321437) (lf 7305793443383040573466) (lf 15101321437) (lf 15101321437)) (lf 3490073)) (node (node (lf 1008893188419813520) (lf 131955757809750) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 11953868501719538221060) (lf 6493884492663606050824) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1117019166727536808) (lf 891820483728162884) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3473751)) (node (node (lf 11879653513) (lf 1144046257217454108) (lf 11879653513) (lf 11879653513)) (node (lf 22549364817) (lf 990866693402886152) (lf 22549364817) (lf 22549364817)) (lf 2023669) (lf 107214867136570))) (node (node (node (lf 7379454317793767399558) (lf 1135014320159031342) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1466515) (lf 806229004821676040) (lf 1466515) (lf 1466515)) (node (lf 68725987057755) (lf 122056797306916) (lf 68725987057755) (lf 68725987057755)) (lf 2089087)) (node (node (lf 981886983818403986) (lf 1117018065000661092) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16980123829) (lf 1112496871106445348) (lf 16980123829) (lf 16980123829)) (node (lf 15906676963) (lf 7305793448880598712356) (lf 15906676963) (lf 15906676963)) (lf 3211569)) (node (node (lf 55528894341157) (lf 9297861658262689251352) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 122054918258696) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925347) (lf 999906878006476868) (lf 1925347) (lf 1925347)) (lf 3539301)) (node (node (lf 1450157) (lf 9150593959243499175976) (lf 1450157) (lf 1450157)) (node (lf 121510330785989) (lf 9396289548) (lf 121510330785989) (lf 121510330785989)) (lf 8121131093) (lf 900827138058944536)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116999920441557020) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819243183) (lf 1080987067548958766) (lf 12819243183) (lf 12819243183)) (node (lf 14430150857) (lf 8191147079233580695564) (lf 14430150857) (lf 14430150857)) (lf 974951)) (node (node (lf 113261375783046) (lf 1144021520219095098) (lf 113261375783046) (lf 113261375783046)) (node (lf 1564839) (lf 1112473779751305228) (lf 1564839) (lf 1564839)) (node (lf 69825498701911) (lf 122059079008326) (lf 69825498701911) (lf 69825498701911)) (lf 70926889590849)) (node (node (lf 12819095707) (lf 1008892088102420508) (lf 12819095707) (lf 12819095707)) (node (lf 8523341883) (lf 135802840023108) (lf 8523341883) (lf 8523341883)) (node (lf 13208400242012121219110) (lf 8781641061171104284708) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3522881)) (node (node (lf 1368103) (lf 9297915703657241051164) (lf 1368103) (lf 1368103)) (node (lf 1486246157188874250) (lf 738665114269679624) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 9298240007368015970476) (lf 129750962896976) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3473779))) (node (node (node (lf 2483134469) (lf 878304193193394216) (lf 2483134469) (lf 2483134469)) (node (lf 35737416622121) (lf 9372062987713613070400) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101141145) (lf 1062926485121794060) (lf 15101141145) (lf 15101141145)) (lf 8523833435)) (node (node (lf 5838675991) (lf 131954817695755) (lf 5838675991) (lf 5838675991)) (node (lf 8120639513) (lf 1062926485860220940) (lf 8120639513) (lf 8120639513)) (node (lf 9371954918371161194654) (lf 15838740588) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3227913)) (node (node (lf 15101075615) (lf 900818891184865332) (lf 15101075615) (lf 15101075615)) (node (lf 1581241) (lf 122057803939920) (lf 1581241) (lf 1581241)) (node (lf 16712081637) (lf 8707755012281399296048) (lf 16712081637) (lf 16712081637)) (lf 3342667)) (node (node (lf 10920724719606218145828) (lf 9371810766343270563868) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14832738445) (lf 8191246156226359771144) (lf 14832738445) (lf 14832738445)) (lf 8855513644349823500462) (lf 3539325))) (node (node (node (lf 13355901063) (lf 1008913530458210348) (lf 13355901063) (lf 13355901063)) (node (lf 8855234388183685070992) (lf 9298276029010826690656) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6107586587) (lf 108861986488346) (lf 6107586587) (lf 6107586587)) (lf 70926889558109)) (node (node (lf 1253527) (lf 1117010368419266646) (lf 1253527) (lf 1253527)) (node (lf 16845856923) (lf 16577495108) (lf 16845856923) (lf 16845856923)) (node (lf 7181475939) (lf 8707755000186771390490) (lf 7181475939) (lf 7181475939)) (lf 3490077)) (node (node (lf 1008911880117485712) (lf 1144037460319125600) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 8412670172896167502018) (lf 8117197971152999383048) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449976939) (lf 8781541999571487998020) (lf 7449976939) (lf 7449976939)) (lf 3277149)) (node (node (lf 15772016813) (lf 1080956280149180446) (lf 15772016813) (lf 15772016813)) (node (lf 14430150867) (lf 1062924287440945160) (lf 14430150867) (lf 14430150867)) (lf 2007219) (lf 116561319952468))) (node (node (node (lf 1155085) (lf 963877534721294388) (lf 1155085) (lf 1155085)) (node (lf 11363716797751741530148) (lf 806241099449761800) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53332555767837) (lf 108863462883376) (lf 53332555767837) (lf 53332555767837)) (lf 140204578824415)) (node (node (lf 156132597514252) (lf 1117019164512288870) (lf 156132597514252) (lf 156132597514252)) (node (lf 12148121757) (lf 135800692539428) (lf 12148121757) (lf 12148121757)) (node (lf 130307497681061) (lf 8707745998485074772004) (lf 130307497681061) (lf 130307497681061)) (lf 3424565)) (node (node (lf 88255274414894044026257412) (lf 8265006119719660945432) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646665) (lf 6051225685288554807304) (lf 1646665) (lf 1646665)) (node (lf 59930565189677) (lf 1062958370958999622) (lf 59930565189677) (lf 59930565189677)) (lf 3506535)) (node (node (lf 11611185293) (lf 1135039058768003112) (lf 11611185293) (lf 11611185293)) (node (lf 134705007206597) (lf 8117261023746805940236) (lf 134705007206597) (lf 134705007206597)) (lf 8389566517) (lf 131954482806808)))) (node (node (node (node (lf 1597573) (lf 878300893987373086) (lf 1597573) (lf 1597573)) (node (lf 12819243183) (lf 1080987068354265146) (lf 12819243183) (lf 12819243183)) (node (lf 16711950551) (lf 8191237151226128269324) (lf 16711950551) (lf 16711950551)) (lf 2023655)) (node (node (lf 1187981) (lf 1008913531800387648) (lf 1187981) (lf 1187981)) (node (lf 2023575) (lf 806241099718197260) (lf 2023575) (lf 2023575)) (node (lf 69825364451359) (lf 14764703824) (lf 69825364451359) (lf 69825364451359)) (lf 14167680482238421270592)) (node (node (lf 1826975) (lf 1144000076923781148) (lf 1826975) (lf 1826975)) (node (lf 17114325179) (lf 1112511166905303108) (lf 17114325179) (lf 17114325179)) (node (lf 16040911047) (lf 999889285820432420) (lf 16040911047) (lf 16040911047)) (lf 3227973)) (node (node (lf 11342766243) (lf 9150368772665060474908) (lf 11342766243) (lf 11342766243)) (node (lf 1925325) (lf 8117360100739585015816) (lf 1925325) (lf 1925325)) (node (lf 61030076833839) (lf 8781713149551467921500) (lf 61030076833839) (lf 61030076833839)) (lf 3375481))) (node (node (node (lf 11074084997) (lf 963877533915988008) (lf 11074084997) (lf 11074084997)) (node (lf 1369129474381430828) (lf 9298167929425630068808) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1008923978503880856) (lf 8707854071681992327180) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 17114833147)) (node (node (lf 14429642899) (lf 1144024269602144328) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 1071933685114978316) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 738675006653104154) (lf 1843297) (lf 1843297)) (lf 3244301)) (node (node (lf 12953297041) (lf 1116998270368809024) (lf 12953297041) (lf 12953297041)) (node (lf 565315) (lf 12013535312) (lf 565315) (lf 565315)) (node (lf 16711983273) (lf 1062946276331094064) (lf 16711983273) (lf 16711983273)) (lf 3260753)) (node (node (lf 11342766245) (lf 1080980469271134236) (lf 11342766245) (lf 11342766245)) (node (lf 16040714439) (lf 990866690986868744) (lf 16040714439) (lf 16040714439)) (lf 16175194349) (lf 13087408139))) (node (node (node (lf 9740061028098481635332) (lf 1135014320024813612) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466419) (lf 1144050660901109880) (lf 1466419) (lf 1466419)) (node (lf 16846135515) (lf 129752707727386) (lf 16846135515) (lf 16846135515)) (lf 139105067180253)) (node (node (lf 32437673631771) (lf 1035951072684589152) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980123835) (lf 14764703795) (lf 16980123835) (lf 16980123835)) (node (lf 1876069) (lf 1071941381092147226) (lf 1876069) (lf 1876069)) (lf 3457315)) (node (node (lf 15235063971) (lf 138554572406908) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 630578723212591112) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13355992209000642732130) (lf 1062957271447371844) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3211615)) (node (node (lf 128655344107682) (lf 9297969753449839362088) (lf 128655344107682) (lf 128655344107682)) (node (lf 14430134419) (lf 96766418878476) (lf 14430134419) (lf 14430134419)) (lf 2056403) (lf 16107307019))) (node (node (node (lf 9887652997285959254020) (lf 131954483036212) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1098979476296319140) (lf 1112496869227397128) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12839366271999406669852) (lf 129754184122416) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1148555360443678942)) (node (node (lf 14832345243) (lf 138554572824700) (lf 14832345243) (lf 14832345243)) (node (lf 864793395117523100) (lf 1062947929356861476) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 15906676901) (lf 8117459195324550135844) (lf 15906676901) (lf 15906676901)) (lf 3359031)) (node (node (lf 125906229436579) (lf 9298167903037351002136) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120437257) (lf 693629114774667272) (lf 44535120437257) (lf 44535120437257)) (node (lf 1639378441399517228) (lf 8707854103567829532742) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3195245)) (node (node (lf 15906218125) (lf 9372080988917983051816) (lf 15906218125) (lf 15906218125)) (node (lf 12618104422856248672278) (lf 693631317019148300) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980582645) (lf 878288799225069596)))) (node (node (node (node (lf 1335443) (lf 1008913529518686238) (lf 1335443) (lf 1335443)) (node (lf 1564847) (lf 1080987068756918336) (lf 1564847) (lf 1564847)) (node (lf 16711868569) (lf 891789697402585100) (lf 16711868569) (lf 16711868569)) (lf 1693419988264583224)) (node (node (lf 9731940489) (lf 1116999922857476160) (lf 9731940489) (lf 9731940489)) (node (lf 3825639465) (lf 891811141905858572) (lf 3825639465) (lf 3825639465)) (node (lf 12913288357932669026334) (lf 1048656) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3252619)) (node (node (lf 14966841503) (lf 1144006673993547816) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 990900781685899334) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 7305793455477668479024) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162439)) (node (node (lf 11745419399) (lf 7084387479601361141788) (lf 11745419399) (lf 11745419399)) (node (lf 1794243) (lf 7305793433487435923464) (lf 1794243) (lf 1794243)) (lf 1648386740300070958) (lf 3473785))) (node (node (node (lf 13221798021) (lf 131954482937896) (lf 13221798021) (lf 13221798021)) (node (lf 106114751766673) (lf 9298276015816687157320) (lf 106114751766673) (lf 106114751766673)) (node (lf 1117015867118911640) (lf 8781650055176219508748) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 17114816747)) (node (node (lf 7895918115861830975622) (lf 1035944475614822484) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1531963) (lf 10335182874) (lf 1531963) (lf 1531963)) (node (lf 70925010313297) (lf 7305703371390492999706) (lf 70925010313297) (lf 70925010313297)) (lf 3391763)) (node (node (lf 15100747921) (lf 131954818285640) (lf 15100747921) (lf 15100747921)) (node (lf 1728707) (lf 130853897240686) (lf 1728707) (lf 1728707)) (node (lf 16711753897) (lf 8781641067768174051376) (lf 16711753897) (lf 16711753897)) (lf 3490133)) (node (node (lf 11879653541) (lf 9298167905236374257692) (lf 11879653541) (lf 11879653541)) (node (lf 1958095) (lf 74775381278728) (lf 1958095) (lf 1958095)) (lf 132507124990128) (lf 107212988088350))) (node (node (node (lf 6198790635083801870468) (lf 954870335063883822) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 417811) (lf 806221308240166920) (lf 417811) (lf 417811)) (node (lf 14967070875) (lf 107763145932836) (lf 14967070875) (lf 14967070875)) (lf 16980549869)) (node (node (lf 85232590957989897410068490) (lf 1135030264486920288) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16980074669) (lf 792718200235491354) (lf 16980074669) (lf 16980074669)) (node (lf 59930162274341) (lf 792723699739787300) (lf 59930162274341) (lf 59930162274341)) (lf 3375401)) (node (node (lf 55528894275619) (lf 1144052853481914492) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736542807803314182) (lf 107761266884616) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1941739) (lf 8707854102468317904964) (lf 1941739) (lf 1941739)) (lf 3514795)) (node (node (lf 59926672416805) (lf 1080969474959999016) (lf 59926672416805) (lf 59926672416805)) (node (lf 64327672045637) (lf 120955675049996) (lf 64327672045637) (lf 64327672045637)) (lf 9224480056518695862450) (lf 139651064135806))) (node (node (node (lf 918828891648401540) (lf 878307492936286266) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1515699) (lf 98415418146824) (lf 1515699) (lf 1515699)) (node (lf 9298167940976811344076) (lf 13153992772) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9408965512754617893054)) (node (node (lf 14832345229) (lf 1144050657881211000) (lf 14832345229) (lf 14832345229)) (node (lf 1135009372759752860) (lf 882803945067020336) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 134706081079493) (lf 891802894763343908) (lf 134706081079493) (lf 134706081079493)) (lf 3522871)) (node (node (lf 99517413499013) (lf 9298275989428408090648) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512009) (lf 6493992579054663139336) (lf 13490512009) (lf 13490512009)) (node (lf 139104396091621) (lf 999907977518104646) (lf 139104396091621) (lf 139104396091621)) (lf 3162479)) (node (node (lf 11611185293) (lf 9298023798844391161900) (lf 11611185293) (lf 11611185293)) (node (lf 14430134471) (lf 8117306059743079727116) (lf 14430134471) (lf 14430134471)) (lf 16980549861) (lf 878304192388087836))))) (node (node (node (node (node (lf 286731) (lf 131951864545291) (lf 286731) (lf 286731)) (node (lf 61026184060967) (lf 9372062976718496792620) (lf 61026184060967) (lf 61026184060967)) (node (lf 122609976631495) (lf 7305703363693911605260) (lf 122609976631495) (lf 122609976631495)) (lf 16443416757)) (node (node (lf 13892968593) (lf 131954483085370) (lf 13892968593) (lf 13892968593)) (node (lf 1564851) (lf 12013633548) (lf 1564851) (lf 1564851)) (node (lf 9298167940976408625308) (lf 13154385988) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70927023808577)) (node (node (lf 1288081174635470870) (lf 810733704497758236) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4362592287) (lf 1112511165563125808) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 90168544067620) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 8412526037914533249156) (lf 8264898035527627112476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646729) (lf 8191093033839028895752) (lf 1646729) (lf 1646729)) (node (lf 9298240007368016167116) (lf 1062971565098647632) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3482023))) (node (node (node (lf 872488965) (lf 1144021518340046878) (lf 872488965) (lf 872488965)) (node (lf 1450033) (lf 1135039060378615872) (lf 1450033) (lf 1450033)) (node (lf 14295834777) (lf 891789700623810572) (lf 14295834777) (lf 14295834777)) (lf 8389615707)) (node (node (lf 14161207443) (lf 1008916280780783688) (lf 14161207443) (lf 14161207443)) (node (lf 8120705081) (lf 1112511163147206668) (lf 8120705081) (lf 8120705081)) (node (lf 140202699579551) (lf 129757271130206) (lf 140202699579551) (lf 140202699579551)) (lf 3383707)) (node (node (lf 12953313433) (lf 1144008873016803372) (lf 12953313433) (lf 12953313433)) (node (lf 1581247) (lf 108863664685126) (lf 1581247) (lf 1581247)) (node (lf 16175128777) (lf 891809488611885104) (lf 16175128777) (lf 16175128777)) (lf 3244363)) (node (node (lf 26940786647049) (lf 1080969474154692636) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906480325) (lf 882780302345797640) (lf 15906480325) (lf 15906480325)) (lf 140203773452463) (lf 3219847))) (node (node (node (lf 1237127) (lf 878307491996762156) (lf 1237127) (lf 1237127)) (node (lf 132504104607889) (lf 1117024664016584800) (lf 132504104607889) (lf 132504104607889)) (node (lf 6241869851) (lf 90170288537626) (lf 6241869851) (lf 6241869851)) (lf 2072701)) (node (node (lf 1261038683667218440) (lf 1008923977362178134) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1532059) (lf 12013928496) (lf 1532059) (lf 1532059)) (node (lf 1843423) (lf 882790194729222170) (lf 1843423) (lf 1843423)) (lf 3522841)) (node (node (lf 1008911880251736216) (lf 131956428898400) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 11953940559313576148996) (lf 7231754255613330292744) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117024664419893416) (lf 8117459212916736180292) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3490135)) (node (node (lf 12416524425) (lf 9298275991627431346204) (lf 12416524425) (lf 12416524425)) (node (lf 5839167571) (lf 8781650052977196253192) (lf 5839167571) (lf 5839167571)) (lf 2056437) (lf 107215269789760))) (node (node (node (lf 7379454317793767399556) (lf 878307492533633076) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1482805) (lf 806234502379896840) (lf 1482805) (lf 1482805)) (node (lf 68725718605909) (lf 129753378816036) (lf 68725718605909) (lf 68725718605909)) (lf 70927023726687)) (node (node (lf 981886983952621714) (lf 1135032463510175844) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953428125) (lf 891811143516471332) (lf 12953428125) (lf 12953428125)) (node (lf 15369789637) (lf 882795692287361060) (lf 15369789637) (lf 15369789637)) (lf 3309873)) (node (node (lf 55528894275589) (lf 7379508360984463310872) (lf 55528894275589) (lf 55528894275589)) (node (lf 8486430125394151096454) (lf 129751499767816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056427) (lf 1071964472044535876) (lf 2056427) (lf 2056427)) (lf 3359079)) (node (node (lf 11879686285) (lf 9298167911833444024360) (lf 11879686285) (lf 11879686285)) (node (lf 14832804037) (lf 6051225687487578062860) (lf 14832804037) (lf 14832804037)) (lf 8121131061) (lf 954870333587488792)))) (node (node (node (node (lf 1106053) (lf 1135014318951071772) (lf 1106053) (lf 1106053)) (node (lf 1450159) (lf 9150593962542034059310) (lf 1450159) (lf 1450159)) (node (lf 16711868629) (lf 7305793435686459179020) (lf 16711868629) (lf 16711868629)) (lf 974935)) (node (node (lf 113261375897744) (lf 900827140743299136) (lf 113261375897744) (lf 113261375897744)) (node (lf 1564823) (lf 738667308125552652) (lf 1564823) (lf 1564823)) (node (lf 53332690001951) (lf 129755660517446) (lf 53332690001951) (lf 53332690001951)) (lf 70926889394241)) (node (node (lf 14966579355) (lf 131951865495580) (lf 14966579355) (lf 14966579355)) (node (lf 8523341855) (lf 990899682174271556) (lf 8523341855) (lf 8523341855)) (node (lf 13208400238163494748198) (lf 990882086565675044) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3547567)) (node (node (lf 3154452519) (lf 9371702679952213475356) (lf 3154452519) (lf 3154452519)) (node (lf 1695949) (lf 7231916385199915925512) (lf 1695949) (lf 1695949)) (node (lf 9298226494919463764140) (lf 130850474541136) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3506547))) (node (node (node (lf 4630618117) (lf 878307491728326696) (lf 4630618117) (lf 4630618117)) (node (lf 35737416605737) (lf 9372081002112122585152) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711950489) (lf 1071933684510752780) (lf 16711950489) (lf 16711950489)) (lf 8523833403)) (node (node (lf 5838725143) (lf 131954818703432) (lf 5838725143) (lf 5838725143)) (node (lf 12416622761) (lf 1112518859728715788) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161129118) (lf 15972958318) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326217)) (node (node (lf 10537345169) (lf 1144013271063314484) (lf 10537345169) (lf 10537345169)) (node (lf 1581233) (lf 135804584968272) (lf 1581233) (lf 1581233)) (node (lf 16175112393) (lf 8781541988576371720240) (lf 16175112393) (lf 16175112393)) (lf 3178833)) (node (node (lf 10920724715757726105608) (lf 8265042150715703230492) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15906480269) (lf 8707754990291166740488) (lf 15906480269) (lf 15906480269)) (lf 9372026984762365821102) (lf 3359103))) (node (node (node (lf 13356032135) (lf 1026927928967725100) (lf 13356032135) (lf 13356032135)) (node (lf 8855301943827497320592) (lf 9372063005305799114848) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8255135771) (lf 10335420442) (lf 8255135771) (lf 8255135771)) (lf 70926889492573)) (node (node (lf 12416393353) (lf 1135024766928781398) (lf 12416393353) (lf 12416393353)) (node (lf 12953542837) (lf 655411) (lf 12953542837) (lf 12953542837)) (node (lf 15504023779) (lf 990876586591518746) (lf 15504023779) (lf 15504023779)) (lf 3440927)) (node (node (lf 10699552943005363372067) (lf 1144039659342381156) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 7822338331541218279556) (lf 8190984947447971807240) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8255283307) (lf 891820486949388356) (lf 8255283307) (lf 8255283307)) (lf 3293533)) (node (node (lf 102266259734690) (lf 1080973872335487006) (lf 102266259734690) (lf 102266259734690)) (node (lf 14698586323) (lf 1071931486695702536) (lf 14698586323) (lf 14698586323)) (lf 2056439) (lf 123158389719136))) (node (node (node (lf 1206980094170578948) (lf 1008913530995081268) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1387172460461703204) (lf 1112485874110955528) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 68725987057693) (lf 11811815472) (lf 68725987057693) (lf 68725987057693)) (lf 140204578824383)) (node (node (lf 156136825397274) (lf 1135033563021803622) (lf 156136825397274) (lf 156136825397274)) (node (lf 16980025517) (lf 990882085961695268) (lf 16980025517) (lf 16980025517)) (node (lf 125909316706469) (lf 8781532974780047196196) (lf 125909316706469) (lf 125909316706469)) (lf 3473717)) (node (node (lf 88255274414894044227608580) (lf 9298023787849274884120) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 44535120453701) (lf 6493947543058389352456) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792429613) (lf 1071965570347958342) (lf 68726792429613) (lf 68726792429613)) (lf 3539303)) (node (node (lf 15906218149) (lf 1144046258022760488) (lf 15906218149) (lf 15906218149)) (node (lf 1098999269653364932) (lf 8191048000041778364428) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 7852564565) (lf 1116999920173121560)))) (node (node (node (node (lf 1204359) (lf 878307491057238046) (lf 1204359) (lf 1204359)) (node (lf 16040468655) (lf 8265042170506912530496) (lf 16040468655) (lf 16040468655)) (node (lf 15101255833) (lf 8707745985290935238668) (lf 15101255833) (lf 15101255833)) (lf 2023639)) (node (node (lf 11879456909) (lf 1026927930309902400) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361316282518) (lf 1112485874379390988) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825364418591) (lf 14898937936) (lf 69825364418591) (lf 69825364418591)) (lf 14167680482238152835136)) (node (node (lf 14966841503) (lf 900806796556959774) (lf 14966841503) (lf 14966841503)) (node (lf 12819226783) (lf 108863664291910) (lf 12819226783) (lf 12819226783)) (node (lf 16040911015) (lf 8781713118765142343716) (lf 16040911015) (lf 16040911015)) (lf 3260741)) (node (node (lf 11745435815) (lf 9297942725255005323292) (lf 11745435815) (lf 11745435815)) (node (lf 1695939) (lf 8191147077034557440008) (lf 1695939) (lf 1695939)) (node (lf 1648386740300103782) (lf 1071977666184069212) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 3408249))) (node (node (node (lf 13221568645) (lf 1008913530189774888) (lf 13221568645) (lf 13221568645)) (node (lf 1369129474381414440) (lf 9371954905720602493000) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1117015867253227672) (lf 8781641047976964751372) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 16980599019)) (node (node (lf 10671546503) (lf 963886881576763476) (lf 10671546503) (lf 10671546503)) (node (lf 12416524441) (lf 1112519959240359948) (lf 12416524441) (lf 12416524441)) (node (lf 53332690051153) (lf 8117306067439661121562) (lf 53332690051153) (lf 53332690051153)) (lf 3260685)) (node (node (lf 15100780689) (lf 1135012668878323776) (lf 15100780689) (lf 15100780689)) (node (lf 581699) (lf 16576938064) (lf 581699) (lf 581699)) (node (lf 16712081609) (lf 1071953475720052784) (lf 16712081609) (lf 16712081609)) (lf 3293521)) (node (node (lf 11879653543) (lf 9298113862040845713436) (lf 11879653543) (lf 11879653543)) (node (lf 1695943) (lf 999873890375827464) (lf 1695943) (lf 1695943)) (lf 132507192107185) (lf 107215269134347))) (node (node (node (lf 9740205143286557491204) (lf 1144021519279570988) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 434227) (lf 1144052859924365436) (lf 434227) (lf 434227)) (node (lf 14832853147) (lf 130852219371546) (lf 14832853147) (lf 14832853147)) (lf 16980599021)) (node (node (lf 32437673615379) (lf 131956428505099) (lf 32437673615379) (lf 32437673615379)) (node (lf 12550840477) (lf 16577691740) (lf 12550840477) (lf 12550840477)) (node (lf 59930162520133) (lf 990876589007536154) (lf 59930162520133) (lf 59930162520133)) (lf 3227941)) (node (node (lf 1368227) (lf 139654084034686) (lf 1368227) (lf 1368227)) (node (lf 56630687899719) (lf 84671522357256) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040960235) (lf 1071964470836330564) (lf 16040960235) (lf 16040960235)) (lf 3277151)) (node (node (lf 128655344124066) (lf 9371756729744811786280) (lf 128655344124066) (lf 128655344124066)) (node (lf 8043744303020015894674) (lf 107761535320076) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056371) (lf 16107724944))) (node (node (node (lf 112711552966797) (lf 1116999922052169780) (lf 112711552966797) (lf 112711552966797)) (node (lf 466983) (lf 891787497708085256) (lf 466983) (lf 466983)) (node (lf 12839492374438441861148) (lf 130853695766576) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1148555360443678910)) (node (node (lf 10537361549) (lf 139654083887115) (lf 10537361549) (lf 10537361549)) (node (lf 1135012671697354924) (lf 98417297588260) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 16443547845) (lf 8191246171619522560036) (lf 16443547845) (lf 16443547845)) (lf 3408183)) (node (node (lf 99517413531813) (lf 9371954879332323426328) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512069) (lf 8117261021547782684680) (lf 13490512069) (lf 13490512069)) (node (lf 13429788191944845590572) (lf 8781641079862801956934) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3244397)) (node (node (lf 11879686309) (lf 9297942734051098345516) (lf 11879686309) (lf 11879686309)) (node (lf 12618104419007622332438) (lf 6493992581253686394892) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16712114405) (lf 878294296783290396)))) (node (node (node (node (lf 1597587) (lf 1026927928028200990) (lf 1597587) (lf 1597587)) (node (lf 16040583343) (lf 9150593972437638709312) (lf 16040583343) (lf 16040583343)) (node (lf 15101239497) (lf 8117459182130410602508) (lf 15101239497) (lf 15101239497)) (lf 2040053)) (node (node (lf 11879456909) (lf 1135014321366990912) (lf 11879456909) (lf 11879456909)) (node (lf 3825639449) (lf 1112497969007476748) (lf 3825639449) (lf 3825639449)) (node (lf 12913288357932668993566) (lf 122060555403356) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3326211)) (node (node (lf 10671595665) (lf 900814493138354220) (lf 10671595665) (lf 10671595665)) (node (lf 70922862583857) (lf 1112510067527876678) (lf 70922862583857) (lf 70922862583857)) (node (lf 16175128805) (lf 882802289357127728) (lf 16175128805) (lf 16175128805)) (lf 3211591)) (node (node (lf 15503581351) (lf 1080966175619760156) (lf 15503581351) (lf 15503581351)) (node (lf 1925315) (lf 8117450172732132589576) (lf 1925315) (lf 1925315)) (lf 140203907735783) (lf 3506553))) (node (node (node (lf 1105927) (lf 1116999921246863400) (lf 1105927) (lf 1105927)) (node (lf 132504104607917) (lf 9372062992111659581512) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794139) (lf 999876091680899084) (lf 1794139) (lf 1794139)) (lf 17114816731)) (node (node (lf 1253401) (lf 131955624009812) (lf 1253401) (lf 1253401)) (node (lf 1414197357364863026) (lf 12013748250) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 1585337444088922204) (lf 792718202181648410) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3490067)) (node (node (lf 15101075609) (lf 1117002668415320136) (lf 15101075609) (lf 15101075609)) (node (lf 1859779) (lf 76974940848136) (lf 1859779) (lf 1859779)) (node (lf 1117024664420122824) (lf 8707863098672456384560) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3539285)) (node (node (lf 12416524453) (lf 9371954881531346681884) (lf 12416524453) (lf 12416524453)) (node (lf 184724396580936) (lf 8191345235418162102280) (lf 184724396580936) (lf 184724396580936)) (lf 1007733) (lf 107213927612460))) (node (node (node (lf 7379382255801213173892) (lf 1008913530592428078) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1482931) (lf 1112466082901360648) (lf 1482931) (lf 1482931)) (node (lf 14698569883) (lf 108862657576996) (lf 14698569883) (lf 14698569883)) (lf 16980549853)) (node (node (lf 837756402579759250) (lf 1144037463741677664) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16980074653) (lf 98416626106394) (lf 16980074653) (lf 16980074653)) (node (lf 13134604257418382426180) (lf 8117360116132747804708) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3457321)) (node (node (lf 29140078370853) (lf 7084252369413516525592) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736550504384708614) (lf 108860778528776) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943843) (lf 990899678751719492) (lf 16040943843) (lf 16040943843)) (lf 3375461)) (node (node (lf 59926672416781) (lf 9298023796645367906344) (lf 59926672416781) (lf 59926672416781)) (node (lf 1531287651155091538) (lf 122055186694156) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 2007157) (lf 878287699444989976))) (node (node (node (lf 918828892453732493) (lf 900827140340645946) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1564857) (lf 135798813491208) (lf 1564857) (lf 1564857)) (node (lf 8265136760400524181660) (lf 120959433146436) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70927023841401)) (node (node (lf 1810589) (lf 1144052856904466556) (lf 1810589) (lf 1810589)) (node (lf 1135012671294636188) (lf 1112496871911751728) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 134706081079461) (lf 990882084149657636) (lf 134706081079461) (lf 134706081079461)) (lf 3359035)) (node (node (lf 125906229436549) (lf 9372062965723380514840) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512009) (lf 7231862342004387381256) (lf 13490512009) (lf 13490512009)) (node (lf 132507057823917) (lf 1071965571556163654) (lf 132507057823917) (lf 132507057823917)) (lf 3211631)) (node (node (lf 15906218149) (lf 9371810775139363586092) (lf 15906218149) (lf 15906218149)) (node (lf 14430134423) (lf 8191093036038052151308) (lf 14430134423) (lf 14430134423)) (lf 16980549845) (lf 878307490923020316))))))
set_option maxRecDepth 524288 in
private def p24801 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17c46cf436986760da21b2c33b06c9134e19f84d2869b0ce41a6435586720d521a9c33906a50d4619c83508813185c2044ee986723ba275dc3bd1d75378e0f78de29b470ce46d1478387b211fa3c0c09b00960edc3a147578b3612743c087830ead3bb60f18de08d571c4c3554eeb837a0612774c03d074a0fb428183549dcf132473c4eb988aa3ae273cc3a51cf1383e1d98e0e9dcb0e3c1cc847e8653026c0858ddf0292005c052832906620224771c213052d1e163ac87849dc3139c27b85dc9dbf0e9476ec33907ce0d5276dc6670b3538de1dd8451098a38da76cc2050b313b0e05083871d853b5e01781e109ba1a7276ac1a30a0e150a767c0691d9d3b4604e8ed09da715342cd4de99bd206b26eacdd50ae53b461d680fd006601ea764c36f005e3b241e14ecf804e3b3a357c7070d5d3b3e7648ec69d9b0fc405f84349d9703d46ef4ec98e621acc0374ec786e60f0a762c4bb07893b0e0688067838a0196032800f00cd3b0619c83a507ce00f41a74ebf8ac608440e84ebd808239526dbc27b0b8636dc37b418b837e0a5a0c1c18b0026060a75dc0490446023275cc4530bb93ade0e382968dfb09ec38786fc9d6b07b47354eb3852e012410c80909d6315242a384cf0a39388619c83a5070a00dc7104ea988ba04647544eaf8d561ace3d386b29d5b0cf41d14eab867200f41a8474d912a2284342889c8e2f1d343c187169d530384753c01701153a9631f867893e327c44f3868513e93a8e10e82969d4308840bd4e9f8442158c0e84e9d82a6075274dc56303a51e2e3c585c29d3300640c24e978442158c74546d18eba1b42749ce930bb93a563a587308eeb1dd43d387309d270cfc2b283a29d23159c2b285dc9d1f010c049808c9ce708847394e3388a238ca746c0430066024c0304e8b83ae00640484789867200dc1c183508e771e2439d4e89803e0e8a743c45d01c53a1633984ae9d071fd409487fe9ceb00e473a4e81867e177273ec0f11cfa01ea73fc4b908ed39f61c980e09cf7004407246bb8e0e1aea73cc3e708fd39de00c808c9ceb07b4040474b8f4e1d2a739c5630b5d39c604a8e63001e022a737c563074539b622884ae9cd708842b18de09cd30ce41d4803b09f60d42733c0430132022a15ec2bd1ccb158c0eb4e63875a025407e807a9cc3009c03844b38c2e184c2594e5f872a08640ab81d09cbb047418c80909cb703fc0a64e598136085c0464e3f822a38fa72bc3810c4210f41a5853e9cab009c02c4e53858e038a728c5dd05921912727c1eb1c9b054c0c24e4b9c8a01c2724c1f70491391e1328263004539166d585749c8738d40bd4e418a2a0de41b34e3f8442024271ec6470ae938ee110808c8dcf1d643734e398216038271bc115095537161d58dc49c6b044408982969b3706446cd47798eb21de2258c03d06a512b62588399095937ee30983151bf519e630986789c671314241472d8e5a0e32718c7130e6138be0178e2d80e238ae1e08e298d761c1c39c46ad8f261ab2713c7a70ee9389629c843a8583096406a82c09c47096416047af8f621eba70ece1d00e11c4e3d387129c430f9c1a74e1f8d921ac270ec6bb0e0e1c6a70dc7530f461cba3d6c60d1b351c36386870f0f591bb63cd86ec8dff1ec437f4e1981d6312a70bcdfd04d51c2638483229c2b13942ee476b8ed609aa709c613094619e414784089c0338041354e1181a2017a367c2590616035430482ad01561b3a707c4010955382e1f085dc9ba717f42be866284d3182415082688e8318242f28da70c3a382c3a046f38c0209d2367c10504f6374c36746a58d4a1bca135c25704d5383630986350ce91bd613d861d0dea382e3d887948d431a8438082be8dbf1e1c36f4e0988da381e06a8c509c0b1c2c3ccc79b0f311e7e351879e9c071b7c3c3879c84d31874134876b8dd61e5a3a2c7450f0e1daa700cdfd01851e263d486c28d4f1a9c3c485c29bff379c3604dfd8d861bae3d486ea9bf7190433c4df98d4e1bd413d47678f621d9a6fbcc63097a31826d9c27b1b661b026fac60504e937ce1c380d100c51b161b78a788d471a8c3624df184c2184c32085dc84eb097c13a4def8c520afa6f6c357173937ae0b081ac9bd31d9c3d886dc9bcf1ec43a04de58c6a19da5a5cb4b168e0dbc5a44de38aba37860a981d082a305440d04ddf88ae03826d8c38d00ea36c43914ddd944a294c3418a549bb700ec03d4dd9862219e26ebc40106c937563bb87158f261c521fcc60f07f1368e01d8da29ba71e6c37c436786760d9a6e8c03b075201f26e7c2b3056e052a6e6c02d03b601c46e5c2330d661e9c372469d80e21ad434e8715068d37263c1874c9b8f0cd426e8031068d37162ae83a29b87155c1d14dc183ea162a6dfc7190db31d6436c42c588b21772086c2c5021a037a6dec45d074501c603480709b7700c40d383711b73010402c4743841e02321fac3f50b861d0c6dbc7a90f151c763d1871c9b6b09ec3748db38f621bd26d8c7a30d6136be0e080609b5b0c6c31a8da48197032c14b46c98f461b226d5c7790eb21ae236bc7930dad36a618182bf84b20afa6d3c3c707e9369630984a50cf105ee1de809082e705cc0bd80229b470ea41a84da18c26169c0cfc19f0a39367e14d825702ca09a26cec1c3036e0a5a6cdc4cb0a1925a614d82a512d1) (q (ReplayFast.packedGroup 6 0x3ef63908ec69f7712f41df4fb983b201d27dbc64708f93ed623f8487087e191c36a87730ae90fd6020844107e93ece36f86ee9f63026c08a814a84a316e4128432981ea0ca27d7c3a10b153eb67d183c083f703f40fd4fab81a6033414b438d871a37242394fa989e63c527d3c3bb022a022a7d2c55b0ab20fb41f285dc8ef71b5439746db8db61dea7d1c6af0e711c8639087329f4338a40384f9f888e1be2789c1151e253e762ab85ae9baf158c7a446f79bae1bda355c37100561aaa7ccc1dd1f313e6e27983811b453e662a68f911eed36fe6df816a9f2b025c0f38f949f2f1abc02c411b8236022a7cac20f00fa02341ca801903a11aae6dd84dd0d553df622d8f7c9f27116c22c84ea9f231de437b4f8f88b60e8a222c03109ba0d22221c40506c90fd6222844300560dc41ad8057015a0d141a3835b06ba0f7426583f49f1b0e1c0324eef870a3bba7c5c04506760df43b84f898542186a7c3c48308fe17fc31b85dc9f0b0dec1264f8380963e0619d837b0ee13dfe1ec834489fb190418a867689d713ac27e85dc9efb159c1d14f7b87ce0ddc1a74f7980760ea41f38381069d3dde26e8f748987130c23e4f758a9a15ca75bc1b91d6d0c5e045831701193dce1a188969ee30fc405e8ea384323a8a771c11b023a0a5a18bc3171dc5101e35d807087af101c1eb4f6f89f612c2227c04700920a5a226c44d089e0f7c7b6c73d0e4937a60c88de90ef93dae6fc86dd03613da62d7851f0b653d9e279834c9ecb013c14b4dbd8aae36f27b1c3af040200e40404f6183ea01fa0fdc3af013e07ec03f4f5f83b601c27aec15909a5019e05080669e0300d478041499c6a05227adcdf90d82031a7acc1150776399a7abc099077a3aec71a8e669eab02640218e3b877a38ea7a9c4b502893d4626481449cb30ef472c4f4f8c8e11ca7a6c55b0ab2036a7a5ceb90bba156c1d14f498442075a7a3c4d5068d3d1619c83a707453ce62648f389e87068c02c4501874e14026cdc557076a16d46cd4f41803a0612280c5011d553cae0ed81a71e563af279fc1ef03093cf67308eaf1ca93cee2ae81e903a13ce602583b701361e3c04682131c6a0cc4069814c9e6f07640384d9d821602423d3c45f0bb9094604d87a7042e3aec08981111c6a367419882509e6b08846f14f338996064428685ef1e631da43a984e09d5b0eac2c3865b8cb6195475c8ead0bb93cbe1d584f109ca3ae4241847f0caa382a796c1db1b763cae7578e609e531c4c3568f099e123982793c4e101861b1c3b24f2583de162a791c3af00660274790c1f500f909361da8790838b07a40e285bb04993c1e0f7815303823c1a777c3a709e63bba781c55d03d23c0a78fc00f06a13c76046811f012119f618a86410cf938562788e148e4713843b087229e370e3c1cd858a9e3308141194f178116011c14b4f158aae16d42c54f13877612ba788c20f1bc5036e1f183eb0bb9033e22380da8197033c0654f0f8e363c3635d806e9e170db47084f09805e0dc475e8161068d3c1e01a8f0589ea0612354c71d0d513c0e1d385bb09e6162a780c1c100b93bfe0df82ba816702cc05b80229dfb068c1284efb87ce0d3a77cc64f0af13bde00b805e9deb37ec2d945158a2a0d8a301c351069e0f8c30184e70bb936f61dc8dbc9de702a40114ef18c9e15d2396c69f0e591aae35583469daf0dc41a24ea980723aa23d8c09f0f613aa60f680789bb70ea46ed47b183ce37420aac1550f613a5e3ac87689d0b131c2554e7380260742281c4ef0a061772720ce270df211ac2ba4dd78f0a16626d3c02700dd366e28a85ac8f67077c73047b189d21ea628884d28f4f026c10b83bd011d1e961cd81d08e1b0edc0258e3a8ca31c3432847a3876e012c04841a18a2e06823cdc1c100c51e4e1bd83668f2314541b3470780961c1a3c7c3b70096022a3c6c3bd1d2d053e0a787228d3b00bc34e42698bce09a23c5c3351dad1e1e1dc8e848efb18346cd47718766375a287c60d0a1d1436306850c868b0cd41a24349866a0d221a3c335068d1d8e3078da68c37182430d461d8c1218721fbc60f07ed19ae305866a86bf0cdc1af40dd80d6037206dc06b01b50d7619b835c84df095c137426d84ae09b21adc33706b501be034806e80e701a4039407580d201d23aec3bd1ce51c3e1dd8ea88e0f0ed472046e38e1e1b8a363c70f0d8d1b4e3cd86d28d3f1c1c34f46db8e0e1b6a319c7a70c651be63d386f8801b1e9c00640a38eba028a3a3c75d0e8d1cf63ae873c8d9b1d74366414f8f0e053a3b0c7870ec51d663d4878a8d371ea434d47538f521d82380c7a90e011b2e3d486ca8aab1ec42aa46bd8f621af2395c7590f651c863c987208dab1e8c36a46998f461a62394c7a30ef91c9e3d187528c671e9431945c38f22170a392c78f0b851c8e3c685c28aab1dc42aa438d8e520e3237dc72707191be6392838c8def1cac1c646d58e460e3213dc6fb04f51b4e37c827a8d7f1bdc13d414f8daa053a35ec6d3029d028e35f80a28d371af4051400d8d36003234fc69f00191a6634c800c9ddf00dc1a84de58c263792258c339096137663098dd886d70cec1b5436386760d8a33ac6130ce925a615389688cfb184c33e46778c2619da1ebc33d07ad0d3e19c834e8cf7184c33d40a984ca02a20cfc615033d147630a851c9b3f) (ReplayFast.packedGroup 6 0x60a871c38f0736163a78bce351e2d438630b80b9052d42ee2ae820f03a200642dd809b011a0e3c85d50df8756198407f8e32a1bb199c4ab50db805e0dbc86850d9a15a1cba86bc3471c6338c47df50bb8aba083c2c681d305aa093a6dfc0311b7d180e1c08602a13f383484f4fcd853e3f32846c5e30c39028e12e80a28d7b096c35e469b84ba1a6a134c25704d1422e0f990ba816302540585059861a4232826c5e720b1406e0f5904c8acb159480d4eeb83c63baa7ebc2a11fad3f8e1de8fe29bab37541a34e5d87763972821c3ad211507be2ae81ee9ebb00ec821455f8aca3d720aac55f02a943561cd858ca1a71dfc2cd416d805e05b24aec95b12721a344ae50d1a1a20f0a702c3ab1c09434671883469ebf1574330858e82db3d7c0ed86b90db205b2867c3ab0cc215742c650cd8882126a7f7c54d0b31387e1638fef01bd1dc619d8770819f03ac7f48e1f04ba096406750cb88a2131423f50c9897a0f12863c6470af105b612d8257005a05b23c1d04f0f063f9a862c03d1ef5430e020901ea1830dcc8244f7783ba3dda261c45109850436079810ca17f0b5416f8142a17b043c85e420d83ca0b0c10681cea17b117407980e0a177157416181d29c23010c04c8e10a173044c75b50b781c242d61cc808a83eb02540fa902c8a2b10041bd8514a167012c7c24e81867a3a02734c3811cd142c601490af834e3e8a195c04b065542b619b90a2a157115c07a8ee6a15313cc74b50a7874e0ddc7b350a58aba07427bdc3a51ef536fe6df83469f2f3e5c38d50a388821b522d8c1db00e916ae2d8839b0b55428620184aaa13f19ec6fd831105f5186e155861aa13b02b4061509b8dfe1ba284ccc4901d62f5284bc053036142562f6826aa1270c6433d50918c4a19aa847c3191f914236317866a9c0b19842c643239c0a0c8a37dc7150df539f63e780228163042c0788e7d00f6005c1c7808a80c301840588eb69c8f0884723508b820239d2844c02d1ebd421e0ec8e6a9ca7197c2ee40f988ae03e47295085852e3a8c16181cea107069c0ed8236a103069c1195035a06a137a83fc04b004541f60c4853103013bd613881bf0301399677a8e6480ff07c403f507b83e2020283cc39f0b6541de2d285bca0eb0adc0e44fa380820dcc7d15073876e012c3c7836502060fc424d4fa39f463b1a838c3bb022a39c2837c5630b65418e0e380649d2b012c39b90630f0a0e2c2cb44779d2a11da3bdc77b077d025e0f380969fff0cec7ff506d86220eec33d49438cce250a74cc00f1d313e8e7d18058a0d70dcc7638fa31d7941a671a8088a0cf372c0394e5b865e396a084c0a502120382832c1f100f303ec03c4de183d63782126c04b049913fe0ff855d209913b627f84ed0bb91d5e045808d020608143ab5063876e1cdc39787850e4e127424c810307e202441b5820520c3141c2ce505f812204ac046505d822a1004048836b095a081428386650b39416e25b83c49f5f0e4c7d75059854209b282bc20f011e0e6c0e9505584b20c2c37e50538322143e265850e9f2b0b1c0e94e8988c20b2c74441ef83de3a723d2c54d0aa61c8a100c4f5075e080478a4097812e083c7ca807d001e004c3d2808c9f2b083c1c783951ce63e527b0c3af1ec1414601583750689413e01783449d2f0e041f3902e8a9f132c2a78e970f5941360a982c703a9412e1d583a10af61212824c04106b9411e3238570a08b077c038478381d21e0a7b2c4f50b113c3623b8f0d0ea13aae04a81150f1d0cae19d83770ee1092e195824a84f30cac0dd825281930de475540c1819209e4060404d809a3d92821c3a9069d41063338596a07f1e8430e4fad9f5a015a81ec04106e2015a701c1ad1c06187281dc153031140e61e383de9e6f1acc79b4db7899636da81bc04b076e0d9228ac3b50a2940d630e87530f2d3a2674480e4a0670ddc1a6503186ea0f027edc4c91fb507b60f6807ca05f0e941a6502d875a03f403f502b88f617fc3315029894a409e18d867aa04b0eb40808080a047182415680ab0da50d56281803d06a940860f882fea03f0dd40158056a03b00bc038501b89ce14447ae50198e5e0f1280bc6b30e620f0a80ac6170c2210da809c0b50045404613181591d71403e1f48eb8a01b1ebc3ad500b9c620f0a7c4c5e71f1138760178e1d0689402630a86130b51401e1d083930102004c0ea469d866a1a721b0c40906c210f2802c54d0da9400e0798ff2893f040c1f8849ea003077c2ba4fff80961dc210dc1d503a20c4c10d82969ffb110437c4487881e0d92240c4810726121a05bc39503ad02c605b80b100bd391672280749ff7083c7fcc32f049d3fde2ae81d48e2f1c5c23c4ff59c520f127f9c39507260b1c7f8c0e51fdf00740ea4fed80820d6a7f5ce3106893fa60758fe7805e01ba723c3bd1d1d164629681848b1316241ca85908337008c723819b052d3f9631b863907453f8e1128113011d3f861bf804504993f7e1b783c09fbb0ce41d283a29fb70eb407e847e9fb318d43314fd78bce18727eac11f1fa7012c1db808c9fa30c642d28de486131a0c18483249f9f167c33d4fcd8156030a70dc3bf1c3612627e5c73307853f2631a86789cff110473f4fc7813e01fa7e2c45107720e8a775c03d02a613ec7754fc3805a07840384fc1877a16b27dfc4b7077d))) (q (ReplayFast.packedGroup 6 0x62a22bc04102110d8639983610d5a36ea1b0c02b0e621c4c1a390510bde1ccc356872f0e3a01047f6835d2186016405684cb03563c9a189c76109c103e60a58be101f2005c4e7804b007e402c264802b07861cc439787330e261c743569051068e01642f781a508ae2a4c5478bfb17ce3fb40358313078e2ffc22583610a9d115e01583c30e661ab43988713068e13547a343618a9a2ac2084c02b0e8903e6084900b066a0f0c397871d06262ffc1b08c010a9a440c5f3810b01f10d8680583c30e5e1c741898bff0e621c4c82883d9151e2a4c26483350b2642cc5fd913522062f9c1109142862738dc7c183f11fda2fea0c5d0b318410426264802b07861cc439b87130f0a0d1c26a84b31c620d8410287a50a9a166428387931562042c07a845714b6042487c8ecb0626072c7a081a303163e8c54f4ab1866a0f0c397910322a22faa3d2c02b0e621c4c1a384d509922adc5598ab117e6042c3d24ab195622ad45598ab70e621c4c82883d90e5e0cd48819135184a087410c83b706f63eac1b2843d080a39921b0c4b309120f0c398871320a20f6439784c9066a450c6f0854d22062a2c546915117d60edc1bd8fd30f460d941b38125022604441b05151866a0f0c39791030e621c4c82883d90e661ab438e87370e561e140158fa31fda430c1f880bf086e18645fa84bb1db6199c11686969bc31cc4389905107b2450c397833517e6440c2a58de0a287042c07a8ee5012138c625983c30e621c4c82883d90e5e1c7411083bd091213240bd808d1e3a044c09284811c623c068598bd89c6301047f6835d07e2141c21a84370a6e3f242d544b387861cbc38e87370f0a12cc7188bde8f270edc3c9436187fa14641b08e658c420a5a71fcfed218602b43b14e3189920eec08a8e3708a202441f88401095e08147f686651da63092259c02b07861cc4389834709aa414439986ad0e5e1c742c984b32166308402087459f463fb41ae90c3015a1d12259c3bd0992045471b8451096602441f88401080612bc3c382230b4e3fb42d28a9d22851e9607a8457021243e476581cb002200747a08ea3055e06222a8c5510f492f461dd8e3e9543158c7324a3189762d524e7c10b1d95052e0a58b3e8bb70444751449585fe072c17c414b8bb63d645f09149092a2a240a5449595222a945e88aa0829745240688be101323d6419a838700ca071c0dc8f571c6a3c040a583270b7a19ec45689cf1476124424a83bf0e621cbc38990051b8e30020a5c3350296050c25a80f3077e28c43974bd19c62371a518cbdd17a244a45f145dba29213240688be1013203fc0a2814d065a044408980d101323d641a0838700ca06e48a5914f0b9a176c5488ab90a0a137425d8a30a29f06e41c38eb721c24536308843aa2972a9c5528e349e032ffc8938c3c9d773f8c75d80cb1e01452604c804301a23c02350c6a10d7d0fd619a871d07ea1b522a7c3350e3a1b542a7835ca28f0dec8395145862219ea8a1c297031618842a0514187f61772799c04100561cc439787330e261c743569051068e412479980588e8b1d8c3a2877ca27f199c68c513d98ce36ec6475135808244d289bd137095d44a603591289edb0f1c7b69038a27715342ba51398a9a2da289bc665040a166a798c4cb1e62143289ac02b0e621cbc39987130e3a1ab4828834720923fb402c85ef03220f1c2a74f4783d63d0a77ac1bf04e23bd40c180251e8d44ce3ac87690ef944c63b387950c3944be3899050a25b0ef4309861520df0884837512b85da061a3cdc035070e1e6a894c4472009449e2a69120a24b1c643bc85789b7f13746df4dd589ba3752891c4dd2235448601884dd03ba3752543ca871d45447e2a69102a23b07ac735500ba016371a88dc54d1ba943ee76c87a294f70dd41b78a7a97070edc87d42bd857a0dc46b78f7719e50af65c18f771775037615e80dca2330dc464451178ef23be288acc8906e22d82889cb9306e2349a888c06b221f112c7cc41a182ae06827ccc3351f3144260a99108a21b4014397418b836a062a885c37516bd442616381eb039d054628b81509de700e40a98ef2a20f01ac88350078896126a73dc54d066a2e0c5ba8f770daf440c3b940078dae001c0b540f783e20b1c07b8ff3200e39ec04047018e021afa883c44b0ded44163338a28a20701ac7535101858e0bea87ed0fd1eed43fe7138f76a1fb166439487728cbf403c23f865f1d71403e241900f09013d060088f409e8700fc7a18e988237011c08d43178136012c3c78111062d43ee30a861700960daa87cc10b01c543de1d585892096163a87ac09b042a044c0444b79888e11045bc4bc9896e12f45e450f38662070c12950e58bae19e286ac02f1f433e841e14f4b87563d2a7ffcbbf1ffe2eaa7afc38f21a93a9e22586d49bbf06ec8724cd1888e11046684ad584be098417e4a5b84ca098407247a786de0f0a067c1f3019d095607a810b1d4e377a0b6c4610f4d033e12a80cf09aa05b427a8ac284ab033c85d825514b62b5407f84c91e5d2b761d0848295ab42ec8798adc957b062416c858e819f3d7c8798ad5019e2af2879c0f30216387e2ae8e1e9607007406f4add95ba033c5814f5f87563d7a878c3930742163a877c36d0ee143b6398905aa1d73fd403750e98776045404750e7802a00840c050e584e2) (q (ReplayFast.packedGroup 6 0x3cdc0c240ed806a36ba004c1cd01ee0254004836d01da0cd412a80f9057a34d48898cbf1a6e012c1db8eab06ce3f4c2a68d330a0e081488342bd81f200241b681cd04aa03dc04a80ed057a334c5ba8cd506e21534665833b00960edc1b283671fa610141fe8507040a3bcc2cc8cb521fe1dfa15ec0f900120db40e68255012a03b419a86f709660dc43a4800f00723e9c15e83b706ce3f4c2838205193615348838c96896703dc04a80fb20ca3aa40078fa709650af619a8d6f1ad61a8c15e4079807201e2259cbbb1cf62eda07cc1cd012a12cc40340f187de10e2058c0351c21002607681cd012a1bdc00480f90162003c01c80f1011632d465f83bd1b8e13740ee8cd50e321de47ba40b181f2073407680b1189d03e60e6809500121bdc076806b100e003c01280391f4e0224045838f077a03e437d85db088e1c3237dc095205a132407e81d9028a1bec06980cd16622ccc75148078e9207322edccff1b0a449c698400981da00240858c4e80131bdc0e6809501da01ac004800f0072176c2238c6f1c761c322edc1cd001200e4012806b022a1bdc04a80ed0bb603e44038d8119fe443c6c248078992201a07cc33501f1201e81681d901fa0eb464d86fb80d60cd42a691211a02440c7da87111efd176e00785db0399002608a86f7039a03b419a8e630012325437d880701f334cc66e80f91a6d201e223806b0e1b31847cc8c9a8df7025403c40098dee073407682210e1a1bec2238103012a0ef404680191d6a31bc0048c608e1b08843864755822a2cbc5968e348e1b0ef47478b608df7398c64a46f781da3262364c3bb022a02420fed01b058e037607983a101c500266e381dd034e36fc38880090d9203720e6cbdb01db0cd407681fd06da0dd41b781cd012a1bec007803301e23e9c5c88b9916de2e5c3c990b31fa601ac22586f68df702540588e111cc62dbc5c88b99172a01ac02583b721663aac7e9836716f21bde5cd82050a0e153437b41cd8df60dbc1ba836d012a0cd43a4800f002a00cc01c80f11f4e1f5440383b71fa60d9c1028507115a07343868b79096e41cc3aa8e2711ae2dec7bb8b6c91af0cd403591390df107361028335205a0eb40e683a3087e2da42a686f70b3201ac3bf90ff16d922b65e38b870a9a43f2403cbad17622dcc8888b808fab0dd45b3470d97862ddc2a691068df70dd41b7836d012a12cc70880950e1a2d7a12ac0331c2107f6076825503f903e6035844b0a9a03e212ac2550df6025419a900b0e92003c01c80f11f4e1f541e187310e5e389c389905107b2201c623912918d1201e04a8c690a9a440c65b902d099203f40ec8e3d09011f5680583351a2632e42a683c300d61cc439786f90e2644a421f90511a120f647ed425584aa31d23b6c3f10206433212ac0950e92003c01c8fa7194e02541e187310e6e1cbc39987130dce1c9c356905107b2095465084b70882451c89e4255812a40b426480fd1dca076404682050466069c63340f1801e004404a810b01e242da084c02b1d8e1cc439787330e261c74356905102120d1a0fec0ed04aa2d6c0be80ec80f307f403c425584aa05f437d874900722da42a6912116b11d2604a90648df7025471d800f20c91b5e30b86130959176e04a8e3a8967003c71d425582fa2d9a0c5c0d31d45052e04a814a82fb00cc1c38e108297088487440ed81da0db41ba836f0966052c54b8a95168a062c60340cb82223adc065806482970dd41b7814b06da0d042ed8bd900960edc1b3850702fa09545a68b53096e416c74a866716a909561db804b06ca10145c1809901a23f4c03281c7150d05f61db804b06ce141c1b2840517060cd436b8b530a9a05f47e98255040a441c5a0417d8a9a0edc02583670a32144c283836507fa10145c1833b02fa1e8c10285990f0a1cdc51883c482fb2974264810b010a04a40928e3516821884035844b087a3e641f48b43015217740df81530ace0aec011817d03a11b5e19a809901a2399c12a879b00ca044c75b8a9115662a2c7bb86a38a9a1b5a2edc36d0bb6012c1db83670ee22d3c04c80d11cce146403281c72295052e1b68341049a0db45a58a9f153a0264068814a8bb72d2c7ac8c2089672abc5558b511846062e04c80d100ca1e3c7e981c70bb503b60768bd48297418c7ab40f98df6371a076c18b00962f640a580f917c2062c025803f07861ccc356901f005601640d584b30e9203b2259cbd907861cc438990510e661ab4397871d1fda12cc71f418b829603e45f0833507861cdc397878503161db40768be30a9a440c35190a317b20dec365c5bd11591a8e60f8bed0f26042c28390fa81db00ac1e187310e260d1c26a87330d5a1cbc38e87370e561e1419a80411f463fb41ae90c303560fcc28386a30a9a440c52d84b7018642b436186cb01da16f440387d5026e235a52dc1a3187216f425d8edb0cce150411686190d2d1a8e01586a3068d1db60c58f010e93164c01583c30e621c4c1a387330d5a1cbc38e80411f463fb41ae90c303560fcc351c77d0a9f1db435180c283170f0c39b87850316153c3a48bd917be1e961db84c720b91d2661287459f0630f22a7c3c30e621c4c82887330d5a1cbc38e802b1f463fb48618e3f035612ce056874908af1b1c061418b80560f0c3988713068e414439986ad0e5e1c742c9845717a2) (ReplayFast.packedGroup 6 0x396400c871a8fab439412847a595da2bac12847918136083c8744783a1aa34023b8c4bb077d1d560ec8e5900323afa3a4c09b065e083c124473da13e250a39dc10f1c1d1c2637587088e4b193c89d471b83ca3afa38ccec317151c4600c801300bd0e36327854d00d20cd425c844121460e343b983430ae11c362ea86628def0b640ea46e18a26157a357c1b3041609222b8c54d0ae11aae30985aa8d4744341e1469d85b2039234cc4c90901189e1c5847289d31e2c68d44d783ca0922259c4dd224a371a233c10f01e60b1c74340a3840a028a226cfeb07850f2635987130f050d9627c84e90bb90af623e83e91c15088e5c18b1e839b0704727418b840a37320a7c04301323aea032c153076e012c3c9837b0a320d9420286a28013073463780650096002401782bd208a1ae43c2814f0a9a1e4c2838ed900ca3e0c004802f057a41140a7854d0d62073419a87a30216325c8818c4e829f01940e690b3193503d62a68a7d14fe1ca4802843f01da2edc8519103176a2dd4264810b139e029407a8017028a062c04440ed87760454263913721d101960e680651911028e0a981eb01fe07441ca848280cb0af400481df01da0dc434e84d709b200bc82286b50d5a122c0d28e1d0d56073403283350446411435a86ad0082015c358871d0d721de4034854d200a40048248fed08ce0f24313860d015a053c34c8acf089a028c392414f84b6053a111c1cd19350196032822282a30f3421e406580120af40ef8065039a00bc82286b50d5a05445b08c8906e23af434e81a309aa07ac74c4151801200bc15e90450d6a1ab403281cd02a2068c5b08c8909170dc475e4151839a03b488c822102a108c6174814682a3002415e81df1c3a0f64017904501da1ac438e83bd039a417c0468091024a05445698c8915a2390c3108fed07e210da111c009057a073407691190f163182076c1cd16c20196068809900860734004806906820af41c380ed1c22019400881a30372071c7aa82230226044408587550966122c598910f15bd088e0ef80d101323d64021802f00d20cd404482051936153411880750d721ac43bc86d51eee1abc2208223139e33fa118c54d066a03a40a2814309920c7411886e51c4e39047bb8cfe8967071c0dc838701a212ca111cd05223e32d20d0c22303411abe6c48f771a01122e5758aed1d6d11262a984490da90af664c81cd801200bc19a81cd06da0dd41b7848b057a2e445cc804b076e0d941b38771216614642028507172e2e6c35783618a9a01a403886b90d621acc3c290050e620d82357ca6d14de07640f08b7d02a61a8e8428271065a034c3108efe857b122c0e6836d00861a8c1db8b8306ca101404c80d11cce0af403246a389160734335c36f18d912fe2fe8504879b0f34204448b801207341b7837506da00bc03483350d5e1b8402583b706ce141c37b81df208a1ae435886b30ef21e14398870d078a12fc25d866b09761c9c1db804b06ce141c1b283f1066a122a335c2051fde2f3a245c7a30206042c335848b200a2f3a335c4a10716112c2cb8b7a897f1a8c2a690051fde15d42cb862704121194340866b201a12fa1b0c36107891c361db836d00961e4237bc36d06de1abc3ea46e1801207341b6836f22161abe017804301620264068806503461abc1db8b8306ca1e3c7e98405022608146e686e103be372c82246e195ea3ada357c1a301a20264021802f0d5e077c82286b90d661de43738731046608140468089077a044c08883c5096a071c8a78b251eee2b9a357c1a30132010c67c8b21164637340dc81c7040a41a21b0c48b0b2d0736004836118ea073435790d50dc21e2c0178069066a0f0c39887370e5e1acc38987851b4e413c1a383d90ada1be423486f719be3e0c1bd84c919c216f467184bb14651bde2b684d517060edc02581d900d21bdc3c9837b0a0e14641b28fef080a08143d18fd320be044c092843d0c4214ac14b825f03051bde7c1837d1a823a9c66146e18f1600bc03483350dee0f0a357c78b0b26435408490b30e1904263c58069066a010486d83c302121364357856d0e621cbc39990ad209e1be438e86ad07921b82386d08719b507360e6836116b51abe388871b0e3a1abc8608ebd21860aa40b08de88df71cc43998f291e651bde398872f0e661acc389871d0d5a01bc827834709b215b437c83c908d231b4370d06b2182430c1548191035a0f7c39e86e086c30024017825506c1120607f84808d473e0c5e34361801207343518361076e012c37b90d503b6345c1e187370e5e1e1439387a51a221e4c1bd850706ca0fc489f859d0b2e08141c587a30206128237bd0b306c31bdc86a836103b633e237bcb89078638a484446a380121a8c86a83c303b21cc4389815317060edc025879306f63bd428c8365080a2b6484246a3839a2d9c647836186c20f0a2edc0ad01861cec81c437d821607f215ec113158e3ada0e6c2bd039a00248a4837d03c2316a1bec0d101320e1c03281c703720d041be811302222b1c259d14f1d6e438426485c50ba21844078437d805e316c6e3871b0e2a1aec3998075077e03a47a942bd98ea0736004802f04aa034404c8043039a0edc1be836700ca14a449e4255a02e41120e6cc8f001207341e187310d66422463341cd806a054c0e080f9805e436c1e184d50e62)))) (q (q (ReplayFast.packedGroup 6 0x13962728ab08ac315843014daf8e6211941e24d9b86e63eb26c4c54d1f223dd26a0c40b206d33e62a6900096e707842a68b7299ef004477b4ce383d63a7266ac25f055e38d2669c2e705a60752661d12b030932de2d283190ced30960ed81df1a152efe5df8c8297d72f0c6ee4bc99bba2f245e1c68717852f2633f8a2697871a3452b4a218cfe1a145104bbf83c2077c66c4349805e3c3c1a44bbb990630140ee8bf8976b0cb40a64735896e110423a8dc90e6a416a5cdc09700112d461ec8f4e899f133c1b344c396a2152c2614b998406409236acfa51fb9111e017833500d2111c36a86b1016901fe080807e823304642574b9781d6369a5c6c02700e92df60558b7ba0aa40fa378c26b01de1b3437841af84da3ecc0d74b798c1a132c89949378cfe24da5bbc55909a5121e212848696eb08846cd4b738c9e392a5a8c339074a3f12317c62f057d0c5e1db8316816b03ac03740a987aa02d405441e783ce3f1a599cfbd21812cc6131826103c6073a592c1e1164300b47d04b1f80960edc1b34b1b81f63d8a58bc0fb1ec12bd60d38dcc84cb098c132833b20fd2bb6761800885170e9c1454501870214023eac38106a10a2e279837906a109f6144828704fa0a2c56d87d495d70984132810b01e6037a573c26304c2375a56fc3a709e6161a56dc1f315b3098c1308ff6959f0dbc8054ab785120a1c13e828b0fa91b161ba86c4956b085c1de85570b6e16b2559c3af00663c82558c4f11e952aae7758cf494df36ac7ba44c3874a0f9c2618a6f205d2a5630285dc84e7012c2a6837501da0f0c39b87850f263e0c2838bdf20822f920c1c27309f2060a533c02714cd2a4e0138fa0952344a43974a8f9ffa1cc47df4a8786da3b0253fc03d1dbd29f675c8fb694f713ec74b4a7986de4352537c4d5208d29b61b980291f41299e1b98fa094cb0d341a983951ce5296e2ae8f4494670b1c7ca81cf073639da518cf751407135474b49cf874e0e047b3484f86e607847d0474983c61d221c1c0370706384236dc6db0ae521164228163109d250e19784d6900f2f5c0168c5c8fab2b6c56c829682370eec08d47a5841e3cea26bc20f09ad04260858108868b1324525419d805e1acc389806f068e0d14074819c8cb31964729478383ca07423abcff500e11d561ec84448d3b060c7a0869c836706ec0d982968df70d1c1a2819d89aa0f6487b419b8336067414b43f5a06200bc03487310e5e1ccc35987130d5a3c2437d8347068a0fd4394c5ef07b61542387cbc9177e12ec5e245ab82ae075a274c6610756163a222c66121ed0e3630a86110a8d0ca626a90d08647406c5ab4249841e1e8a07acf83195103b6761809b041e3f4c07a80ed0287050c6b883711779050e1b78375176503d676180f4821303cc0a140f581ea0ef42dc87550136085c8748fe301da1f542b086790b56185412890d5166903d604d820f021203b4274809b041e03d4084c1bd100d03d607a81088293098413181d6821303b4017912321aa341a07ac1e103b203b404d820f1fa60cbc12481a3037a2e34683906b19f903b6761810901da03d419183710f020522191cbbb14fa29fc12841499ade2c6c58b825081eb03b40848ec30f020dd41b78bb114f629e412840ed82123b0c07a80ed0f024452076c54d0b263b0c017836f06ea05240768489071a199c25d870f0ee61ac47ba807509aa03a41918bab099207dc84f8a028647026c1db8b830f1e3f4c02587570216044c109844b14ca3c5c0fb8dde81db0dbc1ba81490a9a0db4761809b00d20cd41918fff0c9e44ec3b98729200a10fc0768b64829306f43c140f58a9a0424761809b00d20cd40a484450f4a250c1c68c6109ba15cc3b9872922063b6c1028fd306520dc407a432996362c5c66583291ad1250e5db83710f0235aa3d2cec31f060cc438ccb1706e229f2198c09b21d2085426381150dae3e9c02483bb066111162a68ec3005e0dbc1ba8445071a1c3c3b986b11eea01d426e80e9170229ac5338f3917091c3e1ba836f01360cd439491031db608147e98a7b175629e41948b72888b0dd41b7854d06da3b0c04d802f00d20cd41918fff0c9e44ec72287730eee1ca48028715087e11a40768445170d0c8e1ba8ec309922d941ba836f1d86026c7d38f83077643a408d804914f629e410a82971f560c8a0a4c1091d8607640f0870f02921e443c0838d12851c3e1b783750f022e02084c10909b3078c0de874889670aac701432989920ca2198cfab1e2e0c8e1988fb082130c8c32781090966026c19181090e1e00bc3d284d882130c8c3c08ec300d20cd40ec81e1021215343c8894321461cbc7dd8c60864700bc19181090e320ef42dc87d50a96375438c832302121e9686a87a48e330c8c084802f0f161362084c781044e07843aa8d0519f6042438c44d99f423412191c02f0646446c26e90d518c10c8e3c087910a9a3b0c113802f03b207844a1866702921dc425d87310e6e1c4c3c2872b068e3b6c26c856f0d2a1a4c18282a7064618720a4c09b19fe2bac576874909920cbc07f81b7038605224a1ccf71a022e1c3a488d7834641aa3c1c1d90e911c3e327802f00d20cd42a6911b2276137472287730ef203a407590a30e6e1e0c7dd870f196922b62a5820f1dd9201e1978e488fab026c10b90e91fc640243ea85ae8e37) (q (ReplayFast.packedGroup 6 0xcec12d8c27186202645aa802b1f451d667f8873904b60cec04c8b5500561d0c6188c2718f242bc60147398676324c3a187391fe200bc12d833b013200240a187591a0e2bec57b90d503b23d2c1948eba8eb33fc412d80990e8631e479681db14f22ef23a1c09b04b51ce67f8825b0e722cd404d8b3700111ce612d809b1fe2096c19d8739203a1acc398809902860f0a39ccff1001207641cf802103aa13d41cf83910042005455e461b873e0e440fc8f5284b7096c63c801b072e1d0a12dcc9d1e16096c7fa8b6a84b70cec6498ff100563c2c3e587b5066601043eb90d11d8e3e8c599844d0a6e1cbc39987390356183426585ef0fb21c74356825b0c363fb480f87950f2e02b43b387590e8211243be4f0b86720cec78581431a9e0dcc5d34ff5870e1f2a785c01500363c2a59bcb371eff0cf47bf8f4e9fe30ce46434feb874a0f9c8194e9388a20ce41f683e51d253f8e0798fd69fb7007c07082db01cd3f5e085862e9d0f0b1c0f98ff0821f03cc0878e869f9b00ac1ba90d69f8f329425d8c9e9c33386463f4fc588b613b2219c61108653ef67b083a706a1087e10f85630586075a313ce270e9612f432786271de1218e432868d10c5046622e83bb02313eee2f2861c9f6f0aa48464e01853e17b47004fb5a02e01ca7d9c35717553e4e307827b0e8e0fe22d1cf9302520cb4188861304c6113c2d1906c8de3035423786f08bcf0a842f34fb18d9a03ba7d7c2ad21193eb606a8104889f113c0484fa5853e42527ccd09b04d53e462388c509d0703547c84dfd8fbe3a0c3fd880f053e3f346fe90949f27091c2d281f30b793e4605581049f1f00c422645e78bce1dac7eb4f6b8bda1bc2749cf7d1d250c16182818f05463daa4ffc4bd1c091ebe21e84350c3e45023adc7af0eb527ee4fd89fe9df3185c8a6494b897a252c77c4f8d89ca370a22ac4551fca12127c3c115028d3dfe4d284ec9eef291c524868d14391a661f386989ecf3fd48444f63897638167fa90449b8b3fd47e14bb59ca6294608890b8949f3c5c7d58bb48cbf403c32f83e10cb1288e2ae8a0983e638121b1c6170c2a0d8a503c1f30aba371427284e8940b0e9422984551dc20d341f6839907423ae428984d300320d9a4feca4f14a21a3451142b7856e0ae421d49fb940a27f433f89fa940b1a1c3418a0493ff28244ff868d140d1396229839909c93d867c98e289ea73d2c2c64f519e96080c75d42d785ae07527a7cf4b03fe3aea12ec3ef09f209727a5c6570cba3a020abc157043242927a3c2df03dd3cee04a8b169e7304042224e2386f20f9481741058616388c08286d18da21c120d6c18f045a06b2022c04506fe018a726cfa120d607640d18e4c9e570dcc7954f378aba0ebc1d14e178c520b024dfc4fb070212c24ddc1d103a6056416480da934b159c1648ce28a37146c4d489ad0d0a269228dc51b13921a244dd451b8d0e1a444df404f809e146c1b3446588ca33e2328c2a70bca385c7e6430988de194418447598bca0f1c3ac4f3388b612a2063c0ad018d37fe2fd82b104e902ee05d9012818b02b41e383f71bfe03120d7c5f102c606ba794c69f1c1a1632793c6471e193c3e0ec8ffa9e132b1c197827d0ad23c22598c20f16613bce1c0893c8f4b04b404542639de63c3c13187a5156d3c860138e4a9e1f3bcc2b4832f1e1307942eb85cd04c2097c17b82f501fe198a736c3bb098a04547364f01876e012c81b852706d53abe33f88a08917009c245807094df29bc730448b9d5e122a77fc5830cfe227a77bd0530ed3132c3b4875309c53bd60f780089de72b9c13e85690b793bb63ee8edf8d0e1f6207dc0fb1bb5253601a81c104c6097c0f5818092971dd41e244a7894e0c6c05c86790baa10224a4c949129619fc4a64edd867a0ce41c8848307dd39de4dc8e7713813b662dd85049d4713d42de49998cfe26624dbcea30bc226da4c7c98d0cfe263a612cc2519bd3b362b78ca09d9700246924c25984a30d40ee8bfc9d9315242a285110b793afe65280eb17c93aee1c8839f0b1d3ade024808a9d570dd486a42c186160b02187c491061e4242754c39720f13a9e02180889227244c48a867f12213a8e2f285eb138d1ebe3d7905889670aac5e14229845212ca74ec68b0d02272274cc3af0b0d3a3e1c78393095d39fe34289ca937b26ec4de867f137d39ee4e1867f138939de34589c29ce70e441ce847e8967063c2594e658cfe27a2731c47108de22e272cc04904260222729c0d11f19393e3278e7e9c9300ec1d68edc9c8b07748404e4384223a6a34fc63d0ce90976303818884b7096c12e869e9b870ef46e1416f94de01ca0b4c55d03a501560148054800705bc00181689c83171c2e985049c7f0a3413f81c89c7b3e4c7d74e3180d23b22714c55707723d1270fc10b1ccd387680290189c171bfc0df473b898e117439d4d9b8082366a6f5c0d11ea1377619c8f8f0c0515861ca8560844b08940bd4bc3831e08a46f54a21944237745e18a289b73012c3644bc98052069c6dc4a218cca2f22357c6871441078e0f186ae9c070cdc881462f83e6387a13cc1f704f10c5e5c18316837f0c343174183837e060a3c9c04b0f2537a61d9905c9bc30e847c34ddf8c7a0e8a124c10b049137561f38ecc9b970e4c2554dc7866e40126dfc0d10f352ac601481a700b1) (ReplayFast.packedGroup 6 0x2b9619c839f004200545728ce3059e41f2426c32700fa096c19f8339067a007c429884d0ff21a14345885710aa184c7e48659217a194a03ec391002a01f25ddc23f04ee0ce4641825b05c20b9c16882e90b7a2eec0a0812d0fb21eec3ed87c50f861ef432782a101aa3daa5ddc2d105d20e7c0108ad916e316940eb44a5894a37ea59ac3390992194a572cbbf1775194e70c8bd689e30b540ea431f873e008466942778ca609dc18f825b067e0cf457282d11d7613c46f887a515b12b961cf802103e6075256ccad915ca237c33f88dc95cb1a1434588fe95b323ec47e868111b51e9600d839702821e92476c2cf03a91eae40e880511063a0c3f4427784ee098c3088f4b15b209de1cf839104ee07cc2c6427784ee068c57288ed0f5501f6040813500f91eae18f82e504ee0ce4428887502be2b8c3d54ae585d20c7a538c5ff07dd0c7e0f98339063e211c13b81a311da226c12d839f00420754538889702c23172538c33f067a14b42be84f1113a227c6f88eae91db008400a8f04833f0cfc19d85a1033d2116422815f02c221c230dc88f15ca14cc7b9431f84ee068c30d825b063a194c18f88ed15fa0ce468f8339067634741b98a7095fb2b947b98533115d2b96297852d177929c64318b8e91db096c329861b063e3aec0ec83391a3e0ce457f8afd1ea23d3c6028cd911da12f425d8d2121be348a476c02d0ead1b3e59a88b2863f09dc11786530ad2096c3678b3711da41b429b85250a5a0c7c35fc4df11fe1a2446e44df8d1e1a0c46f431f89be04ac18f44df8fb61a0c3ee431f863e0a8c0d18339002a006c26f87db11fe22cc4778825027a182c0c887f100c6014c0558a711eb5137e18f82a303460ce400a801b0d061f7445a88f111d2209c09e860d032217a426587f300c6137c02980ab0ea629c435f46cf84ee194c18e81a304b60e7c1ce8391067e0ce400a833d0036007c36785871ee623d43eb84f10a661a3c6f888af11b2221c09b812b027a202c07088210fda018c06a805316e11b3e32982770b6a1b3c56cc52d03e63aea367c25b045a0c7419f833b10b2368465b90931fe2188c320848903222b6436790330d1a418c25187d91112208c4668137015e3eb440646cf91f61f6c44588dd026e04ac09e880f104a1b3c3f84ad98d1e1a4447d47f7a06623ec34888dc8ca71fdc32948ed8d0e419442b47f7873e008437bc2ef0ded194e13b81a30c36194c3fb81a310c51fde19c87f71e962bfc53a81a715c9218e00a801b1be51fde57e8a73034e2b8a329c021002a13d40c345858ad209f47a5427790c609dc308833915963d2a13bc27710c6406412d833f067616143298fd11b420c6429f8fc9091223cc153869111b236b42518821119602bc3a0841f117d194e2c2827710c640642b4825b067e0cec32982630b6a067c3fb883f11da14ec4588f4b06720cec30b8b0b06ae23323fbc2a70d0e23a447885e3099640d2329c39f0722162c83288f28b0b09dc431825b0afa3c2c431858509e20e7c19f8021067a37c40ea427790c64064329825b073e0e4419e882f1dfe1fdc13b86131fa218d42c58ad91c2909de44e85691142226c342857d0a7614a444a8897111e22642f184cb09be1d7c3a987670f2e178c30e8277055a143c3f18357082e224a77fc65310c6160c44d4863a032194c2b4825b20d2411c82c8f730b6a14c429d8529177a3fc4431889d1dfe225c44f905d212617a4265868b102e122426f88950ebe128c6f3889306ae02bc1fc486384b641a482c904710c64194836c8fd0d0623ea431d06904b6194c82c8f730a62098c3098862a0d34064329856904b60cfc19d882f10823ffc809868f1b4220f441b883b0b6a14dc2969029212620c441c88130912128c2f484cb106a137c1ab80af0ebe379c1fc4eff913a228477f889aa0cb1a3434388ff0b0623e2831c25b20661a34341902911f9417612d889f113a19fc34588a12052225282cc39f072214e429a85868ca7194c82081f3208f0e7c1c8858d0a623aea820c39f004240fe16a882d85d207523fbc39f072214e429a858a8ca70ce401080150ca620f413185830afa20a441c818505ca20ac0b287ab95ca3d2a329c25b108220f42da8653107e19fc3458843106e0c4433b867b2052188c32084890946204c4168835015e04e47d687f68ca720f44208569073e0e44292852d1076163c41c84cb0bd2137c3b087ab05ce0b443fb882d0c52194c2378471106e10844195039826e1f62819c68d0d1e236a816c7ef0d1a1f8a812c08d0252024280cc39f004207cc0e8501390821a0c421500f82821f5a800c6130c6a3a02431c39f07223d2c0f9858e85fb04d417e485990c621627ffcff51081060629a81809fe33fc44774ff5905e1a3441f4ff191da1a3444c4bbd911e22c434688b28c37096c2dd8bbd15b6186a5dec39f072207e42c686110c262ef47edc8f911e61a1c44d4bbd85aa2ef27b9c8f511e61a3444d4f5386723d4c5cf4f3f9e7e23627a9c339067635441b98d469e7f23d434588f29e1723e434388f2977b0e7c01081e903a92cde47c868311e92cd602987f095ef0e747ed4abd85be07523dac2d703011d667b9889080f70e4400a807d05ce01ea3a1c391002a41ea39cc2270011096e12d80951fe21d0c010801500121d6427a873903463cfa39cc7391fe2))) (q (q (ReplayFast.packedGroup 6 0x1e6c64a8b6306de41ac0d180f884ef1844327847101d622fc62a852d1e9d07c61c880e90c36184412f8dff04b62f743278f7f17c1062619c833d0c0e0fba06bc42109e101ee0f8818901ae03a4378827700f60be416384e2882f1afc450889f0d0222520aec15d113509de1cf80210dee09dc12d84170e5a07c459b85392026149429b8339002a006c19d88ff116623bc34488dd085e105403186cf1bda233a13bc25b082e1cb41cf839d03e2184412f85fb1d02191426f82cb04ed1cb60f8861104be17ec740841701ae03a403d825b073e0e441cb88a1113e1a0444a8e8904ed105e20b81f1067217d456590008de30e741c884830842121220bc0d701d2105c00f807b07220be46fd90bd1c66138a20bc1f101ae03a41ce8391067e0ce419e801f0bf637c407282770906105a324c8f50d1e236230dce751bfd09de0f880d701d20e446ff8e751669059e0b3874c83e3035c074807b04b60e7c01081891ee6186c44e889f0cfe1a2c45088950ade09dc3208cb703a207c459a427781ae01ec30d825b0312227c44e867f114209dc19c8f731906193c324839f00421bc440b8b7120b91bc643e80d505823ec4382465988461f8a30dc0d701d20e4400a907b01ae03a412d81890fee15ac2b78b348bc30e7c0108b708adf0e7400f80e5094a03822b5d06d0d1a1a1c47f44f9827a1f1a1acc6130c6a098c74041898312035c0748391067200541ac80d701d20e7400f8e3889c70ce420bc0e9072200541acd07b0ca508fe41080d5110d062619f8339067a2b3411f4181804200540c08188866708ec0e8431f91b21a4447942d7867e0cf432c416782ce237c34388da82cf1a4434488fc82bb23e434488d881af035c07f831e81b33dcc7ff853111ce1a3447240d7863e0b5c1cf807b01ae1ff444f40d78672096c13b8417107601ec06b8761112e0364417816302c213e206cc5391135035e19c825b04ee105c41d86f10c8e01ec3db8333067622747b9867f1906228432784e30a5214ec2988899111e225c1ab83590ade15ac4498847094e0bb416d8af7102e219c43e8cc902ce057406b80d90e59138e03d825b113a1a2c44a867f114209dc19c86471ee6320c7fa85e1112e186c28f84e3113117862b7816309f3211c176886689c70db403d827706720cf419d850706ae15144498e411c25105e12d82770de20ce4323807b067e008400a833d0676138c44e8f730c1219fc2f0868b1906228444a864f0f6a330c7fa861b09f2147c1558df1113221f40c883571126129c20b881716fa1f8a3dac53b03823d4c44744e389c6181601080150a5a14e466144e380f6226a16bc31f09c60b5c17687b503d618123dac25b0d1a40e481946058672096c13b883b0de21a3c3b0860511b2238c43a84151196058c3da883c907733b43278ce88f6b10ac29588af06ae23aa378c3390676352c3278d468c0b09dc3b0825b0d1e0ce419d8c830c9e351c67485390c0a149429b86f102c620dc41d883106ae105441a46f190de21cc4348357082a21b2302c33b0672351c46985250a6e238445485f186ae105446442d784ee0b5c30285f10a721d8442888e30ade1bc22f8c2770ec2096c19c8c830c9e33a43da85f10ade211441c47b5867233a413b8761105237fc42242d7873e008400a87b5073e008400a86050a6a0b5c0c4460584b61a34323807b073e00847b9860520d9138e1cf84e3063e1ff617987f980422af2271c4e3063e096c47d868711fe01ec7b9839f00421fe4302c7fd03a1057e19f833902be058443c88e70c0a14123fec39f004232dc32081d48ff3096c03d8f7304ee0e7c01087db048216f416d8f488f7f09043ed44e3863e1efc27182ed0ffa1fe443c82770ec2239c420816310992b962fc83ee909b0ce462e4761867e0ce43b047fd8fc2008400a82ed0ff2061a271c7bf0042005427187e1030a1fe629c88f48fc314b447a44e3863e09dc19f83390be2138c3b0c5f70a0917c61cf802105ad138e3df88e710aa0e7c01088790be2367c0b286ef0ec223d40e8819f11de132c27147bf863e09dc1cf80210bea198c31d82f303a91bc619c8c82863f0c7c3fd87bf101a184412f85fb1d0226946ff431f8f7e2034378807b0ffe09dc19c833d05360c7c40785f507de198c7ec88010c7620442f9826b0ffa382c374431f8de209dc12d8339063d1efe378807b0ffe09dc12d868d0d221a1c407880510223f646d685ff0c021fd440087fb0ca21f7c402813d0f751bc603d87ff04b60cfc19e86f10f7e203434388111016184c32c47bf80f61ffc378833f067a1844405865984c61962378c25b073a0e44241880f090a1a34210880c8bdb1a14479410591b2202c47c888710421fb406a80ab09220412278c39d0bf23b7211fcacb0cb101ee11f807b09e204d43eb44f1873e0084278807d073a007c3df80e102521f5a03dc23f073a007c17082e705a20ba443a880b01ca221c47a85ed0f7e01ec094813b028220843f688d9053e1bc23dfc80b073a0e4419c8653201e120a18fcc7f0c9e320a11fc31f04ee08fc168839f0042075c11085bc863f09dc18f86110a6e14e403e8263073a0e4419f8339002a006c00f832f15ca20a442487bf026a04a409d81410ff203843f0806300a62d1c5ab80eb0cbe2e7a18fc27704c62eec03e831f065e2b9442681410f7d) (ReplayFast.packedGroup 6 0xd5c5d641af8a5a096c34081af11a610bc296842b1152005400d833b0fd6149429c88e100c620e402985f116bd06be29b825b0d021994305839d002a006c1cb833b035e095c13d88b90852103c3f48539118e12a4292883700c602b446a805305520d5c0c8905314ee2eb43b786690df909ee13181ad0cca06c4217842110d609ec0b1829a84f7108420a88b70a5a09ec14dc539106509ee3f38021002a006c19d81a300a6061c0318b8106ae149445e4257914e108445141af84b61a0413181ad0cca01ec1a188a70a4a14e44558831036221a40d78415114906be0b1829d00f60d0c2f48625078e06bc352826c836318441cf839d0bf63a041678644835f132c30585c304ae096443482cf10fd06b633280d700f6096c20b842111362244296842b112e0d0c44740d780f6096c18e80d70cca1a0c20b856b166e10ac210852d024722cc06cc8c30686239a06bc0d711fe096c06c831d11f60a9c09188e70bc606bc89881ac835f035c47f825b01b21fdc18e88fb054e048c47381af177a104c46785e30c1240a427e882511160c1c12c80af0dea096c7b9827b0a763ffa0d7c8fb00f6096c1a188c3211a1e543d087671bce06b4814882509fa222c0d7840b119d06be30480af20aa096c19f833b031a14747f8819306ae21641fc8489212506b67b985930b4a167c42c8ff103261eb2091c1ad04b60c7406c80d711fe3dcc28f8ff10fee23ec1538123035e3ffc13d8bbd0632169465b867b2052190424484a3104a222c467830704b20d5c0578f92835b096c18e80d901ae23fc7b9851f1fe223ec1538123035e3ffc13d8bbd00f6216411681ad10aa0afc0d883030b260a6a181c6e30f421b743b3850d0b82187215fc33b06ea0dc43ed82411a4d06b611682a706760afc0d881ad06ea0dc40ad815f0b76349a15fc2a70dba1b8c37f87a10c3a0cfc19e85bf0bbe36a4151cdf111150a6e2bf87bf0b7909ee7b98191031e3fc40cf8858835f096c2988f728247036412d831d0a5e3dca06cc0d70fc2035c03d825b11ce0364324842b11660d0c21088c281b3035c47f852511de239c03d833f067a14e429b884111660d0c46185f91be2222c0c8860d0606096421487f1054a014c20788cf015a36cc06340d784b60cfc19d868f01ae048c06c827b100a1afc3248da1196e14b446a85c711a614e441b82a3032214dc453861b08521fa402981af10de0ac4302827484f7036406b812300f6108413d829b0856067c21184150632169465b90290cf6188c3208489085e14e415f81f1060e0c4c41988bd0fce22dc182888086270d0c41c88e10fd62324442830585460644056835704b23e4a15fc831114622a43f288a510fe22ac15181910bd602b430783c704b20c0c6db429b84f601ec13b82be84f7096c18e833f067a14d42fb8521085e14b459b88bf107a1fb447584151be20a8c30681911196221c1e380ad04b20c0c13d874707ee0d5c57e40d981ae048c12d807b05360c4c21084e301b22cdc215852d0845036603d839f072e1054252902901b2188c217842b060a148429685ac860b164c18288af1062228c45488a510fe167c2f583c704b219365bc88aa860b09dc2cf864d0686218441c88e10fd6232418288848c9b217441988bd0fce22dc4408305845a183402980ad0609138e215853909c622ba211c8b511d20d0c462431384b61a3c19d86bf0c92217c25388c70a72096c32488370546063c11685250a5a14dc46a88d3114e186c1ab84290a1e1fa43b786e3212d0c1612c8304857f10ac457429b80360e5c04841f1903e0d0c40c4133915614a4418412384b61a3418e801b072e20347b9856b024604cc4448641196e0242099c25b063a07c4816825b02661fda0f8c62904b20c7412d868d0fee15ac14d812310460c1c7b982a5015607c43698107820e167c2d28ff103262162083c18d04b60cfc19d851d1fe2064c42c90930912041c36882be8537096c7b9833f067618343078ff1119a167c28e84a3051a19ea0f8c25b0d1a048c41183070e0637ba091c25b02461fda06cc31b1b49035e06b80d904b61a343fb84c90312102c43b8423119a1fbc0568e0081b303a412d856b0c260c747b982630d1a01ec1ce8391090a2304238874317ba03646318f7f194203b463881df03d6214a06ccbdd0676322c12d831d1ee61a3403d80d9194216ec6388c9501f3076c53c40d982b6096c2b5831d1ee601ec19c856901da137463888e501b208b47208cb710b1035e0748021002a1bc406b80f903e20a6c29985370a7a238c0c388bf10ea20f40b1847118c50a6e07c80e90de2035c12d831d00f61cb426f85250a7214b43a6864f0c9a11c443588bd106622ec14d90950996058c18986ee8e9b40845ee44df867622fc457847109be322a396c0e901ae096c347801500361cb445788a70a7210bc031472d84b61a3c00a801b09c6018c217861b80f6096c32488b90a5a15be1a188d289c701ec29a853904ef238c1a188be83e303e407480d7067607c4731847101d622fc46285250a6e15bc20a88bd114631341ab88b683e303a4378831d00f60cec64582ff03b229e464a40f981d21bc406b861104b61a3c03d839f07220e5c19d825f0bf637fc7408e8903e209dc64580f90c9214e429b8863114e137e1b88b6281f30cec6458dff00f6008400a801b085e)) (q (ReplayFast.packedGroup 6 0x16f42c985250c9904ce0998539116104ce077805d11660a9445481ad0bc60174459825b034604cc077824504c60a9c343861d116a1e543cb8fd120021d9c375885b0c02064c43487ad1b3e164c42485830b790a9607782630bfa096c80088b50d0e06b60a0888e825b06b446040ef8fae143415280ef0f9a1f5c131812d0bfe40042c88eed04b50a96210846e835b22c41a188e481df0f6403d81ad0a1a0a94217835901dd0a960d6850d054a10542e0835907b2164403d825b0fa2108c1a1868711611706286812d067a0cec31a8e1286b3164412d8edf0fae04b42fe8358854b06b41ec87d70a1a11bc21c41ad8b221434215842d035a0a9415387ee835b04b40d685c10bfa1f422e0c5910fae096c2e086870a5e23922e0c7d704c604b4800852f11d116fe2fe860110e106b63eb8263025a06b43ec85c10b7e40022e0c25b0b221a1c3ee41ad8fb217bc0d6457f86ae2ea212fc25f0c0217722b7c69104b51436286825a8a0b0cfc19c857d0a091436286857f0f8e15bc3e7431f863e226a2bfc12d0bea15fc3e745bf8c021f0a2c8c50d0f8d15fe28687c7025a1a243eb835986b21f722b7c6910fb115ae449848d114110a621488428a1b410409644f98bda2362271c5f52001137e19c833d094f11ec53844a58bfe4002247c371176d12166f3876288df01ec296842b01dd10a62148491102510a6244848d07ee20d220bc37106de2e4a1fcc33f067a097c54a43f7867a0cec05c8408855b0ab4152889c81af035c02e889e818b017406288fe87eb123c468415f82b6057a1efc55d1d0d0c4e015903c8623080c79c426b8be609aa14fc29f04d50c3e30c89b6860b0ab484e4303863a2faa170c681061d01fe1d6807e857f0ab47dd40c989f6032214ec3a71f51013e1da804e80bb191c02e421b86de0fd2032cb8300c906be0e3914e831b012c6f44181872a3782098c38d1d6104b602e87da820f211441c882b02ca20a2077c7d10f960d0c3e6407d8ade22e2030c5690011017606280d7073a0e4419d80ef00ba228403088951136149444c81070fc601f43ff8147090611bc25388930a7214dc431882f111e014c7d9407d81ae03bc02e80ff00f9041e296889700f610a444883430862223a03ec89b0a5a225c03d813111220d0c29b888e80c3035c02e810700ba035c0778421112217ac20a889300f60e741c887ff090a11c427c8891078e0cec3f18c8b07be1cfc21586c7111e0dc4060405d81de0e741c8805d084204e40a0848500fa01842eb84c71bb101f606287dc80c30c9c09c801f0842005409f8141025a0ad430880210036105405e8297031a01f43e2806105c237fc0da85910fad01f61cf802105a2086c27e4061803e0e740708061102a1fec43580d51f21018612c801f073a038403e818108e21f9c40c8061116d060662880d50f7901f612c87f50fbe200c030c30b053e02ac7d2860f1b69017619380c500ba175c13188f915ce19da02ec05d00c20b9c07784f105a214b419780c5073e00840eb81f30a6e01ec83b842280c303bc197807d00c104c619c833d15c901862968ebb018a0e7c1ce83910042075416782d3053a0604241881111be215c43d88e908de0594612405d873e0e741c8802100ba07541698483073e0084476839f0722163407781810ec213c4428880b11c6398c766405d81de0e741c882d105ce120c278813100ba007c1ce80e511b2221c0d7880a80bb184400a801b024e04a4030853d00b906be45f8e09104104c607782e709e20e741c88483018a23e430881310c3e3a0433688d91016398c7e38c9482631f5c07780c511f219ec17382e109e20e741c8848301ae01ec1cb8129027612ac6fe841909bd03be12d81310d16031406b81af11422254077827b898e37ea077c25b02621a2c06b81af112a03bc09587c681df035c0d7825b02621a2c44a80ef020f04dc3e340ef81ae205c43e862904b61a2c44a87ff0582035438187050d9a03bc23888910cb20c2c12c80c501ae228412d8f730156041c81141af84b604c434580c50042005400d801f035e03a413d8ad91e7e39f41888129027620743f4829d11060964314830b1c2e1eac3818489204645147e785a511aa064c42f427b84b61a2c0d7812d028204fc3eb87bd0fba1ee413d829d0f8909ee05583110fae0964314830b05823eb43818489204645147e785a50fa6064c3e041af835e04e40a087ba835f008400a801b003e201409a8e7c8263035c1cf8021113a04c417088ec8263035c44e887704f606bc0988fa50fdd04c612d8f3f11b6035c44e80c511fa0e741c8801f024e04c441180e1101a120c237829d1c0e222214ec39f00420a720d7c25b01ae227406288fd04f63cfc1cf80210dd21bfc0d787ef024e04c4411880d1c2e222414ec64105a20a6e65b81d0835f031447e833b035e02ac0568823094e23320d7ce0110ed031606b825b0cca031456c81af0cfe227413dc1410fb106c67cc82c0835f199412d80c501ae227c56c81410fb506b63b5908c818b19940d680c504be06c2062c25b035e09ec21088bf00f621d420a842b085e232c45787ed04ee0a7c29a8521107a23ac0298357018909ee47a868111b106be29b852d035e239c332807b073a005400d8397067622cc1a188c304f6149429c8429081e2374477884100c61b3c46784a9091a) (ReplayFast.packedGroup 6 0x414096812b018d04b6096889d10ce21f43f185e50582426c14f412d92d204b4343887b0ca21fca096c877111217cc0d840c79046205c3438826810304cc0778081018e098c0968abf025608fa096c2631015031e04087a5003603bc063825b1fb60bd42c1812c820b231446086871121020612d8261018e1e9400d80ef073e00847ed808104820cca040c01b04c2031c3d28fdb05ae04cc0318391002a041404080091e9619845608a8901d62b5a082c1cb0b060412099c0ef073a007c09580e0820b16f42938ea8818f18442fa8e80803703bc0638141018e18d400d861304be041413d82f4820b031c09b80ee818f018c099853d01de041406380090486095a099c0c7026617d480087391e1104ce00d86130c6a097c06390e7026604141cf833f00420cec11d854082670cfc19c84be820b064c00dc0c701de006c12085bd05ba178200dc0c70c6a018c00d85f50cc60bcc212842b1ce5006e063800904b603bc00d8397047a08e418f8dad0121031e309858481570cec5ac8c63158a317c5618bd31bee086a03ec38700c70a6c033813301de0cec1508063098e10bc210812b082a063c03e852d03e2108c1678497054901f619d813300ce1084263818f02860e7c1cb826b0a4214d42d488f90fda20f4333805316d1018e03385f50c2209dc740863b067604cc15080630286188c07780ab00fa057409d8129020901f6099833b031e050c031806701de14e42968525018e04a417e840f03e2108c248807c818f031c0a3841d05f9031e077812507ee0d0c3f488c71106235441b88df00a60aa430780ad018e096418681911b650d0e19d84bb085215ac34487f311a223c4029857e8157019c09980ef073a0e5c79984af081e04a40ae852d01550a8604c80ee84ef04cc077833b04ed0a6e03380d90bea04cc077833b200209de04c82a080c7019c06c85f5026603bc00a801b067604d4097813704b609dc29a852d00c60574150900084ef096c0778137023e04bc09a806701b217d4099839d002a006c1cb833b04ee018c1509001095e063c17e840f015701f4055875884ef096c03385f502660e741cb853902ba40041438fc90956103c13b40d981ae0e7400f80ef026a04a4070814100ba031441288dd101e0e741c8848300ce0cfc19e84f101b2230c6f88e091115036603381330bea17dc06c418f831e0dbc1ba8bac831f123c6b5412d84820022055c6890845019e05580ef04b6019c7ed814107e9019e09680ab018a17f412d813301de0e4419c833b0afa1414298818f02ce0d0c73a8009027a019c14d80ed16960dd45ed434385e60bc487342d79022203434387fe831f0ba417290e6825b02ac096834306b104b6077814101de04ec096818f0bfe0ce419e83ef1df2063c055825b05ae0fd627c88f886b3059c12d4343825a137c0c743079fb6096a17ec2fd11be0fd441342fd85fa2074246881a85fb124424b88c6859f23a44648497103d0a961a188b6831f02ac062412d8156031409980ab084604b41cf8021031e40fc3ac418f8d0e096a055c0ab031e0912150c6c50e3102ae055818f033d0a6e14d837106de2ee214dcbaf06ea35b2122c0ef0282035a0c7c339067a0914253818f015609ae13b8132848b091418e80ab04af0c7c12d42458c2618d412f80ab048a095c43a425f867e0cf412f4257831e02ac0998257094a09da12bc2a10b9a0984055839f0042096c4168256831f02ac309818f0c6a0fe412285e710e9095e143863506720cf418f86791b5a128c2448817112602bc3a0889108f60fba122c0ab11e5016e02d9074847736840e8419f9e7e096a0c7c05d11ea02ae30980ef04c6063c09d825b00ba067c11d87f1048a21e416783f91116188c0a08129026a2374412880f015603541608fad0e0a12e47d8424581de098c11d85a3073e00840d68641053506b613380ef0b460bf20cfc18f00ba03bc09d85a3033e21543f888fb11ce3ebc3cb86eb035a21e40b2904c835b03bc2d1839f004223b20cfc0ef031e168c0c9c39f00423f440e8418f84c604cc077818f01ae3f4480084a5047636b42ef860103e204b43ac82a7060e067c43588bb10ba06b442582410b0616f42c9859f117a064c89887ac835b08ac3848d9e833f04cc15385df068616fc30e87970dd609aa0c7c263031e08ec06b418f831e04cc13188970686067c448418f84c604cc0c781ad04b61fdc11dc5fd200106b613188d3068622e40cfc4a501ad063e131825b0fee1a4480085ff0bfa04b2099c8af04c6063c099819f035a138c06b41ad8266063c44788a70ade22c20cfc88f114e22d4344825a831f04cc077818f033e04ec4578263200217fc2fa843c833f063c09988a7067e0cf445a88af04c6096c34288b10c2217d42ee863b073e00844164133826622ba0c7c05d116504ce0998831031e22c4155825b00ba22cc15288a90bc618743ce86df035a067c2c185bd0a8a167c45a868705d2223a0cfc8b1106222a442484b310b6067c2a241ad81de08ec120885b178621220c7c83101de098c25a833f067a1844217852d082a095c02e87e5115222942f788b3055202b430783c70bea40042ee88b50c4618ec43f8259061a1e9444781ad0476216c0c787011b5106b602e88b30c22098c7a5805d11661844131833f067a17d42ee863b10fe0964311852d1152))))) (q (q (q (ReplayFast.packedGroup 6 0x412411085630a0e09ee2d986651bf609ec24e42cd80662f5a164c3ab0992198407f8f2f0b0d08ee75c823a858342c45a342ada1620a860198bd285373f0c3598731219231e2136c1db005a12f43ab41fb80662f920fac3a709e62b7c5a8834c83cf16d42ab83a709e62b7c1a683510bfe004c12b826b0e1d040606d89ce81fb036c3d740fb967e00ce0be80c500660dbc1b98b5c81ef1cc4136409f888212dc23b905a80c73b0c5b3403381ee00cc07e83ad03ce018c01982a10066018c04f90430599027e0198f7900c600cc04f803301fa018c1d680fb03ce31d204fcc8303f631aa031c0331ef200cc07e8ed1075a118c04f8e7507861ccc35682c100c5027e04f803301fa3b441d68e7505922d7204fc0331ef2027a07dc03302021e9a04fc227013e0024641409f83ea00ca04ec6ad1f9500ce04e8383013a1ec4019809d18e22d8c8588e6918c5027614d8c7f006702743d88032813b0a6c6258033013a0a6c19b8c8302ce321456682271e12094204ec033013e2c5a019c033053602747348c4a813b0a6c58d8e69066e320c0b38eb51909018e0318c5c80670a6c1568f23066e0b3c04e80331895027604e816701f6391c64242cf8066320a156c29b055a031463542ad85360ab485880c518b90ab60628b5c85370a6c15642cd959e316a164cacf16b10b160ad8104855b025c1628f3b055a31d2162c2c31d86027c58b8b6685873cec00442c1805601047638fa3089a43443978733035617bc38e86ad1fda176c80f42ad80563e8c0d38104855743647df42a980562ccc7d181a7024506460048d5c824700ac1b98fa30322048a0e5c3bd074a072a072c3bd0aae16d480480e4854b1354151c55d03e613a20e5c451039503be01580ee85433de4635429b8ad22e6a018c36f0061080e341895682031cc4389866104062e6408080250df5024e32781610ae1017e5768cec80670ea43c483851eba00cc04980431d1a017c29185310822254449e8357128909ee081878c84ef432460d426da1922e9a135c3b90362091212fc4d504b70ebc2ae8dc084af14445bb424784420742122c3b920120b140cd406380c62d72121c06b1f3d09062a886f8847f0b240ea423d897a43aa11dd0c708f908e627782299d72072a00ac015140d086e00a84548167005405940bb802a02ea0f8c0151e6d073600a8dbc8397005473741b1802a3f920d6c0151ef905ce00a8172833700541d14023802a008a01bc0370335067e2a68069005a07847e18e4b0d621acc6d78dc6833713ec0e641938e5e416a0c7c2c3043a074a0c4c7250eea43220c3c661030e076453c4187833a1cc43d3418583fe3d920b5c0a709d9039600a85b50aae0eac6e180e509ca1724288901109a5059e54883c2806300c4868400b80160e2436d816a82c71854355415f8e3a1ab47f68057070237520aecee3089d050e2248f6c826710d429b8436825b13cc7244123a1a211342f78f30820f06a42a7410580560dcc3d38fa321a21134599872f0e6617bc265871d0d5a13847f683130eca02b4154845681df0dcc3d390d1089a2ccc39787330bde132c38e86ad09c23fb4189875f015a1212072c0150aae0ef41d58f8d1d59036607982c721f1035e2ae81d681ab026475340c78c0e0abc13a40c5812a03ea055c2cd0c050206341868712b101f620b8d2706ea2e4203dc0150632066a033c0151d4a377c33c406386e62f2202ec06908ca4012010c2c701e62c0c0eb401b8c2e10ca00ac07b002a006c06b401f9fbe1c841ae401b80ba006c00a801f11f6109400a80d8803f005400d861900ce007c29d842710821fc4010852f11ce3edc3cb86eb0312005442088e70bc60aac43c816304d9008600d83e90c3200541ce80210722120c1718879003e0cfc19e825b15b237c40d6401f8c32007c010c01b0842107c033401b81de050400d401f802a067a00dc01b002a00840cf401b8036005402e88c301de0e7419f833d003e091409a81290902237440780e1104a11b4628861f01aa0a8a010c01b002a03bc2d1824700ba008429685370245008602e8015073e0e4403388fb0a7614bc2c785bd0b4a2104461886510aa057c2f282288037031400ac0630036020400a80c704b50056175874300fa020473980810036018c077839f073a0e4419f8021002a0e5c212840d095202ac09482e505fa096c1fa82630a7614bc12381870012160c32d810715e502ae040801b06b101f6040801b00c603bc12d807d027610c40b3407d84b6020400d8063073a008400a839701ca12bc0a3807d07ea14f4299841905fa0b940c38c6505d2041a03ec06300fa020400d80e5028e096c0778021002a14ec2978247001215a42c1818505ca041c0558c6081cb096c0778129018f057429b816681030204031842b05de018c00d8081025a04cc06382e5060d031e00f801505ca03bc1ce8021085614bc12d82d70a7604140c282d901ca04ac063818f0d0e2224429814311c9063e446885711d2050e06a8161188d04ce0408063085a107c172801b11421f8c448842b055a104c44980ad05ca22740778741092e04ac40b412d85e20202082c843107e1a1c417408181020bcc1cf87f88103018c216801b0f4a020420f88010ff61f7c2f9829f0dd61e5c215880d05ae3e22040c063083e020431d86230f4a006c077842b04b6) (q (ReplayFast.packedGroup 6 0x39402f80ad001a29e40ec836f005e095471890db0552113407484d50eaa2e2202fc00d06de00bc12a80ad00be03e403483371c62436c3d3844d0e6e1cac06085ef04fa08ec122847108d21dec26684e10ebe1d4c2aa87970c561a4c34a82a70c3909166868af1060d08ee06883d9096a11b480a83071a19030622685ef00a2343c236847108d21dec26684e10ebe1d942aa86a50d8e18c413780c101a20e1c4b5896705b225ca02fc00d06de03940c3836f005e09541a0805e81cb03e400640ad801a0dbc017825500d21e9c7d08e3121b611340ec81db015a0024067824501ca17bc1b78337020a0f6c236846914d208ea072c72f0e3a0dbc017844d21b617bc0348337170a2bbc072424586de00bc22683d921b6135471880e9088903965998fed01de14240a140ad801a0dbc0178fa103b61e9c39b872b089a076486d8e3104aa01a41a0805f019e02b4072423b8aa21dea072c5ef01d200341b78337070e03941ed846d08e211a43bd85510c1618243498af881cb164c1b78d0f1eb2026439e8d08815b0dbc017825506823e840ed805f089a0f6486d84d51c6203a40ec8444801b003405680d580662f52056c00d01ca31dc0068c5b001a035411d80ad048a31d44e784f318e2091c14d802d07861cc435980b518e6119c624429b86e62d6a123c3d9074e2b1c25b844116b6299c564837303b23d347df858f0e62191c3a58472848b2c940cf8373172908ee006823b18b5064e8518192847702b406a800d1dde31d40cf8c7081ab02b4006830c815b31ac006c29b048a003484486b30e620f140ed802d1f420db4056827d096a034477c80d4815b091400680ad048e42243598731078a076c0168fa106da1ae43c286e70ef203942b4854d1eea44ec26a823b190d035604c8e530346071c0dc8dcd1c6a081406a429b848a00340568f2b16b9033606980cd1d65091e05680e5190902b6122800d01ca02b412390890d661cc40ed802d1f420db435c8779146209f41e284b507ce3a5c00d84f709ce0a6a123c383048e3cac13e90890d661cc41e281db005a3e841b686b90f0a1b9c1568a8117820e9c27989cf06a2003c009870f178a0eec36481ad040a036c11a8b770d124182156d0890d661cc48648b6a848f076c0168fa106da42243598731078a1ae43c286e70ef23cac2b4854d033e3dd489d84d5178a08ee2de868f0d0208dc76a8596815b091400680e521121ae43bc81db1e5600b40568e21047642a45e5423b950a2a0c1d28e05096a0f9c74b84d509ee139c11d40ad994642243598731219232ba006cc5d048a03946348247001a42a4633400d87060c4c5ac833706e601041e18ecf20d62ccc398872f0e6606940d585090e3a1ab41ad8057015a01a406186c10d861af400683cb0d3603ac631427b9c422d62123c383059d091616682d70541079e10e811301a903de3548fec81cb079c15680f7048a336456380e51a4a3f0c359873115fe0c1c7638b8e848b3d542648245005a3cac5398a7501ca2e8c7028ba70976091c5d0424596fe2b8c16080e5048903de15681e701ee09ec7ac8b13162a0c1a13dc033077a0e1c7088e1f004a194c03786b30e62416c5888b0f060d03de07b8d21171e0dcc13d8d2318f212f41e0873108ce1acc5cb8cba81ef0ce47959089173e1acc07b433999d22dfc1b9827b19d60ce425e8cf086730f0439884670d662e5c658424599da3cac5d141e7855a079c122830d958e0c32122c381074a0f9c1a780251d2e139c27b84d5048a09f4186c38105fb0f9c74b84e709ee132400d829b9d7203fc73c4245a08a38140ef86b9096a1de400d85790c8e11f45738eb883cf0ab414d827d03ce09141c08b05061a34ea122c27d0702091417e85570b6a273c1d384f315be0fac1a8801304ae09ac58383bd0362036a17ec27d048a34fc58482fc848b0e0425b844118b600b463a85570b6a0a740fa81d9080e1d420f3c383055a0a6c19f833b048a3cac84486b30e6209f41c083c5097a079c5e6424584fa0e0419c84bd1a2a346457d8e291ec23ef42ab85b5139e0e9c22d801307d6095c122433986260ce41e2433b855a0a6c19d833f84fa0e0419f8f2b17822a04186433f8702342c578830d8aae16d44e783a709e62b7c1de830c86770cec19ec33321110cee189905b06731cc4359807103b20a746334313804e2d6214dc31307060a6a199c6b321d90a6e199829b19be2e54016884e85370a6c5638ae105fa3382199c33319be2e5401681e106e638b425d8c78866712dc6e28c5a86270e0c189431f8aca036a189c2cf005a3814160912d15ce12d4123870e859f2d64160c373004e0952156c03305820b3c26483e71d2e0e0400d84f709ce0ab41d28ac704510ab671083a500660ab452e8229877a08a2167c033059e0b065fc8a99180a2a6c160830781323d5c0e38e52859f00cc167830718150c360d8835105c70b8c06d430780660e0c5a28a97158e09ec60682fd898e091a13dc373088212dc7df872f0e3a1c9c824850704f50b8e0098256859f00cc16782e321620bf41c184c714be2974123c1150ac63a843c680190092091c10f82d11f560b6c0a342fd87062d3a171c03307060ab45a142cf859e0b5e858838301f509ee2b18221077a122413d42cf891200cc5fe905b088212dc1de83830e5e2d0c38e872706e6) (ReplayFast.packedGroup 6 0x2d6c0ef807301d60c8a056c1fd16ad00060569017013a00cc07280ef00e200041128033001a0cdc1e1872f0e3a0d6c1f881eb1cd60df45b48b570a9a03ac8818b631c6e2d92077c2250066077c5ad40e5813a089401981a916b502760308225001a14045b3406181de0dcc04e800d0066089407780e500c20dcc0208e5503461d24082406181ca320c030800d028713d41514123865e054c107820d0e92078c3c181bb07363c5a077c23901cb003407284d90011039603080e50065018600684d9044a00cc0778061020b2d741608c6a80c30184077c1c501de00cc70c800d09fe320a077c1c5006604140c880cf04820104019802f06de01a4006815b066e0f0c22690db16661cbc2f7860d0246132c38e80ef02860d6a120c22516c50416006815b00660894075810516ce13fc5ab41c5838a00cc767823996ba08968a4800c8423432464341c59c6200ca0d4c1df1f69064e305860f1c3503ee1de8238816308ac34a4033806644740064037898e19b4789403380662f8c01b80ad89b2003201bc0fb001a00cc0048037015a0db41b98ec101622d1a056c009001a00cc056819322922d1a0c9c009006602b460b83c30e5e1c742a68037001a0cdc7f683f11c6e30548818192815b00dc53d800c806f0034019803706da0dcc0588b3e806f00cc0568009001a0cdc01b8c1302ce064e1be8be8806f003401b80ad07861cbc38e8337006600340e28fed07e213ec01e81a9032507ee07982cb01c5064e0068033015a0cdc1c08bdd0a9a059c0c9837d17dd064e3658192838b2d340b3837d168106a61dd8115020f0e042638dcb06a103ee07d8569020e0b140064107801a140416640fb801a452407d40c38aba024e0f98f9480c73d6460a405f89d60d3202cc31b0449015e7f18cb080630f6c120400d8066003402f8bd2803f13cc1d3838106a2004c4e783eb0aae095c1358ade801b007c3c8800c803f018c014804106e6017c006803300ae00c40618093048a3efc25b87310e5e1ccc00f8d9b0e261c7435683471fda01643be83f3020d030e0af8373201600a40208033187630d45548aad1f7e12dc22087310e5e1ccc00f8d9b0e261c7439386ad0a12142c8288fed00b20f741ed83f30352030c62186c10cce37e4353849d0aa6192c18586328063015c02f8033038a2f7c00685bb00be026c264803103f5071603183732016017c056405780c6017c006803300ae07147818c14838b0dcc01981c5042109161138f091546094461b42118422026c2dd8ef28423089c7848210838b00a404d85bb1e06164c0198c1b0cce255c7d19093228a3bf202bc06306e60034113805f1e1200cc02b8c17155e30ec04d82511882071461a8fbf0e5e1c741c09049041e1f2449485950555071602f8033001a026c61d806306e600cc62184bb09920e0449d405780c60dcc006822700be3c240198057038a026c49e838104232a6c1288c188127089c7848092838b00cc2dc8be281272a9c1288c3c80af018c02f800d00ae0dcc1e1872f0e3a3fb43988e2700523e8c019809b038a30cc0498c3e838b15341e1872f066e440c3988e27006607140498c1317da0e0408587c9122e124c351409381261c920e2c033183630e41c087c90555015e006806301360104014837307861ccc3568057017e132472d415f8b7603560f4815e818308440e24063801a017c0198ec3167d017e02f80d50019017e006805f01da3b0c12280c11fce407407481d9048e3fa40318b56848f42ec5e04063821618bc03140c1844e3c24359873101823f7a122c00d00be03b4072806281830cc4387405f848a00341138f090182017c76180d506622e1a02fc2271e120cdc02f80d51d8601a45358b8504a212dc2208b8b1c3a3c0c5c4405f848e09ec013805e848f0dcc13d42458182317211dc1f91ff103e625b844103e9035604d832f11ae135a060c00d018200b47d181a30136250a060c0c1001a03e406a4187877606dc0e1815c81ab3c0c76182271e120cc406a82271e123b0c0c38b69033f44b41284187813600b40cf820f030e01c405a8b5703b228ca0c3c6b30e6243245e640d597823f0c35987310e1e0f12060c0f9001a030406a81d92175057e04d8ffa81ab299c2dd8ec3044e3c240168b9f01360cc45d08f0f066601c2060c0d51d8629b41138f09173e2e8c53a819f018103e60af80f9001a16ec59081d9219d057e07c800d1e06057c00640f9801a03e40b0c38102c103e600680f906da057c0b0c2271e120bf20afc3731d862d7207cc02d1f4203560f08c82818309445d2405f8082132474b83e7070213dc273801b1d723b9c0748da70d62057c35a40318976251a006c03101aa00c462d800d0062017c060836f14f238c486d8f8f03b203a426a816107b241ac2228b9501d63f8c5b740e586de061a060c05f001a0dbc53c90db03b213540b280c080bf0034018836f0f1631d2018c03100be0a82056c03317c100c6006805f006600c485884d5001202b40ec8165167e0dbc060c099070e394c49681c7037209d437985c521c6335473340ad8066017c8588b3f001a017c00487a70e6e1b9c1b7803317ca02641c38e53127a247c0d185390b0608dc49f868d1281017e07280c100be02b4006836f005e09540048a7903b238c486d82a901d213545c58b851e2a03ac7f98b6c8183))) (q (ReplayFast.packedGroup 6 0x8ec1d582790cf6424c79481130f46000479d81ff181e3d9c67242798476084e10981728477003417e816b02e612ec3338a4b0002255c04a812b026e27141e280ef181e351c7b380eb19ca07f4662416b82d6003406a823b0cf6424c0d981130f4600045c8423b81aa05ac0b98667042a2d6a0b5c16b02e612ec333800d0052035411d83750ee21cc43899051068e1354129867b0d3e383484981131d3216243d181d900020c2c6034253949628ec216842b082625ec52a8a45057e1e7c182423b82e6199c25d80d5001a08ec33d909302261e8c0008d1c8477292c00083c51a3a03be74a850701dd06ce04c81b2842b02644ab416b82d6085406a8f3b17ed08560b58b1b01aa2f52109c4bb05ad06ce33d909302263a9a0b5c16b01aa316a0b5c16b02e606cc788914916b506ce0ff80cf005e12ec333800d06ea1dc4868844d21d61cdc39984d50bde03a43c2872b0d5a162478d8f43213e191c5258a3b0d26104c82f8609148a08141e385510b3505ae0b98667001a05ac66c809b0476424c4ab416b83fe05cc25d856904fa199c00681b322922e3c53a816a8367009c87580e9213e255c04d8c6a82e70b3c184800d1e7605cc25d82d882e7288c00684bb190a05cc79d8be282e731a4017837d058905ae04d823b042a084c0fc832f04a609e40d98f17008e3c6c7af81730cae05aa186cbb50f1d0c2e1ba8e2e8613003406a8c7685fb19ec849908a85c7292c8a28a1c859303fc33083ab09922b7416442d99ece2f8a16bc66706890b3e0068c9a859b19f4849816885973ff4869415d82ba0b2c348868914a90b2e0ae8a290d0a2892071c0f301c50b168758ca301d6315a160c4bd0976356a08bc9c1022e269a138c91b126608b4495426f87f609c2053c0a71f5609ba156c29b19150aae13d8d69097235aa150c68f054109c61dd82708177004405d403788b600da0a7c94d029d0aa622c83d681df0edc07741878ace061a14fc5f3053d05260a489ba80cb07ac032418d898e0632153c3a51d250a863128308802b2b6c00a429d86f2281214dcbd901d6313213dc4bd097635ca138c1151d0909be1ff80bc84d7349c25d8d2a84bf184c31f85dd07a60f3c21c40bb87aa02ea11fc7351af900fe01f8d72817702ec204417f948e08fc524417588b23f12059c27102ea05fc059404d86c6013212bc9f10d021a2c4f9424b9d7e3162123c4b7187d091612284b9097a34ca122cd39097634c2120ca4b14921a0c50e404d809a110c14b423f8cfe292a11cc95512a61a3449942258152008a0fac9ad135619fc4d441e3934e26241168992810325740408937126907364f88e6513c9003679a800c838b26f474e8e7f138d06ee4fe86af149a1a0c50f4191942627541168a0a82bb292c52386871439041632e85dc801b3cec00640f986ea4342077c04b163e104c1b5409d813a276a060c31b1f9100360068b75018102864c6868f130d02764f3868313d1007e0258d9c801b03bc5ba801f001a317a049c3f10931007e5ba801e80bb004c1a7401f801a007c645403f897635e200fc00d014206ec08281c5003e0dd402e8093034e076c79e803f17a200346464093801a31b202ec02d0aae12dc7df8e2d0e62076c359822101263fa465e401f837604142b4827d001a027402e84bd003d017605081c5005a0ef42b4827d001a155c2da900901f2069c84481db0d721adc3738dc903220db40e68d491a9e088411b85ad0b5e0c7428b86731f56057426381150c42280402e8f76839b3d1421f81f4832338ac84440f98b6a155c68e8d2b074e08940e68190813b06ec08283bd001a155c2da9009013a0db463690890d6e1acc6e4873101f243246a7409d805a15a413e809d03c508c61b68f1f0d9108967a28adf087e3c9a082c5570b6e15a413e8104803f353c2da801f191908061368bb283c712dc7df8e2d0e62076435980b5053a33120e2c00d16bd06ee0068bd881433c8c7f080a083531b9c78c40a18b6a02842ab856904fa0e1c06884c91df20b22050c00d01423222060c00d1911028600680a11dde15a413e8bd9018206a45748cf503763fa404e8cb283771acc39890c919f906a600680a117b2322c636826d192503066728d471a3a09b46a740a1814203020c8c0eb197902ce0598296830f07cc11f41178d0e271204ec1f320060272006c00d0aae16dc0fc82271e12045c1dc9009042e2ad47ce85170ce6061c125815c822f00342db81e91c8637ec3ae4105877a402412840ef8b6a155c50440e5822e1e1a006c00d0b6a155c0008ad315a231bc1de80e516c2010401380ef18fa0e9c14e84f315be07640d880710d6a1ab42808c6115620db41a882e3069903be0008c6f1e5a3cd463040e580022b445698306813b07cc04e8f1508be118470a409d81e60f7a006c0e501de02742da800118de2d840068f9b18f900360008c61034e01041b8825f001903be0008e4717b50396000820117b502760008bda80c317542e383ee80bb0bcc1184033802e037a006c02b1f2e0d1a000c00d00c213ec0198001004e0dcc01e8e4c800301840008225001a2a1c5b18061001a3bac030800106da003401e80e509f60d441ca8033044a017404e40e580c200041b6800d09f612c40aa822514c2298c4d280da80bb0cdc07286b90d621acc3bc873116d22d6c02e83c481cb) (q (ReplayFast.packedGroup 6 0xcbc04d810b021239647d590f5002e0432055c183037a06e2044c10b0112023c00b800f071e0e6405580e6837b0314197837301360cdc1c083311e0630ec55784b70882083c0f284d71466093c5f8853100d61dec532854b029106e60c180971e06308a0c1c06d065e026c000802706620e0410781e509ae28cc127853114ca0a6c1ec823d047d027e327809e829f053c0c141b38136062610781e51465060e3c081b2829f3c240cf40b3812e02ca0a6c1830bb902ce0598001181e3e0c0008c0f182a12dc13b872f0e4e083c15f40d1898e383a059c0b301a2057c0a640ef8b7603ba0a6c0010f0233946a581e101e306246a740d19e1200040e0825100021e046a640b39e122f5c5ae8153041a07dc19781bd159a03445cb8da7189603a480d81fd058e442417d82f50742082c059869c81a31acc3988210819706e40658001097a12dc6be4035870600d2065c00104b102e66ff82fe806b03c405c814f15fe026401a826301a20e1c72987110a62079a05cc14f01322acc0a6814f001a3d6404c80f1006a02e40658e5318f214e412282e301a20e1c7ac866b077e1cc4389904f07b210e40d7c3f118e231dc63984410cce386a0bec3990029053e0a680f1000200d41368c6c829b31bc078c09901e202e626480d1006a098c07f8deb029a0c9c7298387035e02e471240f182fa00d413182c9029e0a84078414f81963d64078814f008603443cd8bdd037300046bc8cf504f63d9a0a7c0cb001203c40a780351eb22f7c04c826301a2394c1c38cf7038e06e47ac800d17c6091c22082ca83cf07cc0f3855d04960752165c04301322f945448bd90cce38d41b78e1b1ee23a9a0a7c0cb01e2010c6df814e848f12f4123414f8002053c649426d9fc216f2078cc7d006a00242ae81e70132098c06883871ca61c4429c853103e6075412586170b8a1744078424b838e06e404c8a511e2e42fc87140cb806a098c1644035806a3bbc06541b3800232420a7c00104da317a065c03504963d640564063897a12ec6c84035870600d2022d1170d7100d60be803515da31aa01ac063019600d40688321008a0b3a065c0630642092c5768c1719da00046a58f8b06463582031caed01962a6c54c83210496018c04c8f5909760b241838e53181e30640d98a51066e153433388f71d4e292c10284c90596304a065c32100022bb412580d1019600d4022814e81970ccc7c580cb100e3d8a199c00119ca3d640168f631a910c8e25d8f66829f2c2c04c8f59029e35240d990dd1a990c860048c7c835f03440d78e528637270c09b8a48849732741258f8b009d0c4e1968327052d092e1828f2304950c3601685b08497092c182856904fa0b265c180990619092e64e824b18f20c142b48c9d04fa00046be8b29059235e425b8f671e0e33f2184c00118d90c160038c7886033fbc63b42e38002301a16cc61506d10b5e1b68507163d07065c18b0a800f00240038c86808b070402242cf8002323a15fc37b01750aae7228cee8543000463d4279800235d2003ccad018a001a12ec00117b109667b38c5e800f0e0c003424b8002309a064c4b71871013e0008c92800f327465580c904962d5460181dd0002309c55d8ab906ee096461c8f7b21560f9c7f584c9001e004c5fa84d50896001c62283b5009e087c1b38fab0a4210f212ccb551806069c0ee8001184e12dc82d87370e5e1b9c39382558466094e10280ba849732740008c93019232746558b6b06ee077c3d980270d7238143bc84b504960e947bd83e71fd6003c00d84d51f0a3dd42bc8b3d0c8e0a7423e424b804e381425b87b30d621c9c35c86e70ef20ddc68781a71b9a420c1028e05096e2ce40ef879321660edc0259037003e1e8c28385191b2e3c741f88cd70206044c8708cf91eea0d8422584a10532136c15088088193327465582530002309c01e8f7b187226fc06483d9072a1cd480d824a84a73274655800104a62ecc01382551c0a0db425b8ec11af1094e5b5803d1ef6009c70284b7194908967f78e45180102ee81b876d0f45002e025903702a60df41124007834e00a40058f751b12001c3bb401d803a02ea11dc0db096108561e8825c81970dfc00480991fa61e3c5c18b13043a08640654213801230520fcce911fb905ce14e90a7076e1b5207cc02b01f105ae34f86750c7e066a049c3b70096199c25d872f01263a5439382050a0e1e8c24f836a815b288c7f180ad192e02b40b58f3b17bd05ae056816b190200bc0b981f9097a34240ed8eab0e1e07cc04c892483f33d9c8758cb901d634220b9c0010ad209f40b98065055505ce1e287310d66327c7f48c5282d702b406a8d391a460914660802f01d643aa056ca2302d602b479d8bda82d705cc0568fe3192a199c00684b90aba07cc0c7867b149605ac4e280eb189d05ae09b895681df026c18b81f921e502b60b98667001a12ec0b580ad042619ec33e867521260a3c18081130baa188c3d18409099203ba109c2130159024e1db804b0976199c39b872f1d2a1e1439385071db60dac1c58092815b003417e80ac81df0b8c50a8a0d13a2290c1908259040e183c05786a0815b08ec0b581730976199c12982150cce12ec52580ef1e76292c000895716922eac0958f67005e43ac07580ad170103be07783c484a700ac1ba8253089908ee0b584bb001a) (ReplayFast.packedGroup 6 0xedc00a8f83005e00fc013805f0e621acc037809b004e39840ed8ce9016a015a04dc4ff0ca5023614e81c680cb416c0498c4280bf0f1401782c11abe00bc25b8d648063024c60d402f805e1ce4046402f80be00045af8f3b001a017c5b4802f17060edc00a402f80be2cfc0468031005e017c2b4827d1fc6026c032870f1ece2e1204dc70f016500c606a808d01360f0c39886b31fce1cdc3958785005e11348688fa103b6017c07380311709039e2ae901b01ce2d5a02fcf3b01ea017c12e40f581ea0a9407c40f5801a059c651816702b215a413e800d020a13547e680f482b305640b3c0f909aa15a413e810506ea0f0c02f8f8317be024c5f2415980be00345f141058aba07cc1db8b83075e07c412d858f0dc23c0431c83d30209017e015837500be0ca4151405f80be05620b1c197089d0566036800106ea0f0c39886b31b4e03a47eb82ac80bf017c015837507863e8439881d90cc2067202fc15900be15a413e800d02c63aac0ed80651a19058e0ac8f8300be00ac006816303b6059c65484b709fe0b120b3c00d18d1058e1ba800d1cc21acc3988fbf195105661ba805f078600ac7d081db1f0605642b4827d02c6024c0328d0e82c70194684415986ea017c1e187310d66369c39b872b0f0a03e4015844d1f4200c6236846907b617bc0ed80cf00d215a419a803102b2182c304819304561a5c59d415982b2154437c859b0b3218b42658722806317bc19a846900610566305860d0b390236046805f01dd053625d8bce81cf02d45b1408d8f02023206ac04b21dd02365ad805f80be00fc004808d01aa00fc1ba802b089a0f6407c84d50621035602f80d5011a00fc1a08c79015a2f541ba83c30e621acc07c84d5005611341ec8fe71f4203a40ec904b09d1035686f808d80be00fc0048f3b00be2f5402f808d007e03540048c79048a34e481880011a5200340498d3c81ab017c63c808d048a00fc06a903101ce01a4015837506820cd418590310e621acc3898fe7068e11a437c856d1d95035601f83750002017c63c808d048a00ac1a080ad21d603a407580d51fae32f206ac00d048a06bc780408d80be2f5402f803f0002023469480d50a2a34f206ac0011a520dd404dc3c30e6e1e140c6408d80be31e425e803f0002017c81887310d662e5c636873b1891017e04b805f007e05341a080d50136083c78881e90aba074400c8159011a0e6426486610756163c23e83e91db1053601f8781059e1e0426c837501da0532073d12f0e6101ee309807a80bf025c784819f00be00fc784816302be059c000837502e62c8c1988d7b1f7e1cc43598b9701ce33320b9c37504920f0c39886b302123f9a0b3c15f00021e046ba416380be057c00087811845017e01f8f0900be058c0768001153e048a0b1c05f007e09cc07688ad186e012c1ba83351f0230f47df8731048609245f9405f807e03b41ba805f029b00048058bfa80bf00fc076802b06ea017c61b8c0109ba435c3a2405f866a402c5fe816704922f9a01fc03f00be2d6a07dc153134a07ac0a6908480bf00fc63580c5007e017c0b181731dd21c1c1d28f0900022c0407d8a7e82e7058c006803f0e0e05cc0008d2d19b63f0c3598731035a0f141358c78835b058c0e5805e82e71c1c1714163807e0c2402f90c500be00fc0d881730002058a0b9cb8303623c240d681731a7e350c63c81b981263b120d8c0010362301c69781b919b5071e0e38fdc83cf0de41b1829d03f1079607f90ca82c742a4696405f807e017c638403f82c600fc5ae4163807e058c07741238136048a0dec001175d058e01f805f03622d8a01fc097007d02260148c5c807f00fc04490b305410226784805f007e1c1c0de83a5042e16e474b8163011105860008a9f074a3a5c044c4e709ee08a201fc03f0f020a8201fc05f1e121e040b08f0304f21e440448001155600047e186b30e6200fc1e240898f22307c1b98c37186607942a6809b15461cbc7018bed041e02220f2c771187106c678481b0838f3fac1fe84f71d21070e35c86b30f0a1cc47f782d7078506f60008c8a835b0ecc1bc836306f20e941d982a7035a0d3c817801105523b820dcc1e1140629ba0d8cf7b001e0ddc7f583e7074a06c20dbc61705b106c607f84c90036197c77284ce829f00f41aa8503081a0d42055c3811dc20d3202fc0ab0612017c0558c6a80bf02ac383837906562c7c28380c500be053c1028c7921921cdc3c2830118e9053e58f8519206e0edc0258f09003e3f4c3d1905f024a044c8708621087a0f6484c873518e5017e1bc903707fa101458f85190a260edc0258b831e120e9c853805f07d6036c243840b08223d140d8825f18f212f418981ba80bf0e9c2ad8f4d00bd02ae055878101df00045af40b3878a1cc435980b516ad02ae04b80b3029e02ac7848377163e141c19583b700962e0c04d831721ea3f4c140820501de06dc7f7877f0f0a1acc39b809b078a12d452780e91b4e091a0dbc1b7096e329a0dbc24917c2009c08490ea83130de485384f3081e15220c1c15903a104360799100821303ac62a40ab812e04341b9809b066e3c24055854d03060cc40c481b700d62a3c5538108836f2a34084410d9e12060c04b8f09153e0426107838101360cbc0f284d7049e070c0db85290a6238d42af8a6520ae036c321814881cf)))) (q (q (ReplayFast.packedGroup 6 0x2d7c00284b5000e2e0c00180e9002a39e4530829c802b0cac00280070e1d000e1958003003e0014017803f002a077c003816f09aa3fac387401f800e00045d88005065605345e34005805e00fc00a80010006077c0038f67078a00143988737071610fc3598e270dce1e142b9857500e617a423580e916d200e41028ee717560edc6dc8b65003e112c5ab4039805e00fc000800303be08cc77b8fee800b00bc01f8003002a38140028069000e38745b4400b895e12b422c800a802b005401bc00701dd00561bb8707163e2e0c1db8007000600bc01f82270ad20cac0628b5314ba2d3c0dc83050a3e00545a683a5053a388c817819b07da3a4200acb1f0a0e000c82d84b70e6e1cbc3c2872700c9002e22d814e800f002c0038057006e00043838a9d02c2000c017803f000200dc02f80070016015c3838c271842013c60f905b0e62189c4a5809f07b21354074838106a60d341568011072638e2005c00b006e00040038bd88017001c02b800b000e015c1bc8b1f076e017c01b802f007e089c0018569002a018c01c84bb060a098c28f902f1c460fb40f34063800e015c00a83a506f22c7c2898507206e0fc45c183b7006e017c017803f00060f1439b872f0dce1e143938039044a08147e987a3003e040c095811f093610fc2258fdd08fe2a2c1f2818080730de481b8b83076e2a940464015800e00dc00a80390976032201cc015000e017c01b824718650056003805706f22c7c283903707e20edc01b802f007e000c1e287370e5e1b9c3c28727002a00e47f782050f46007c05d8103200e2fb201ccc01186e07740d38254802b1cc47138007006e017c017803f000630f45ff8c330a9a07747788c3e800f03140038015007209941bd9037080a0ff43c985130a320314031406584a63fba031c02f0002070407d4015802a025403f40158f26141c859802f007e031402f8003044e15a404a8fd3040a018c39b83c505820052031c7850dce00bc01f80031fde0aaa02fcf83006e00045ec907100be00bc01f8001000603146a38d4d00c633940ee80f080c7025403c405f8296000401b8bd8809f07640ee8e6b17f500de013806d00ae018c01b802f007e000c0ef80710d721de40278e9709aa15e43238698809f00bc01f800303be01c435987310002013c017803f000627fc7b18d72809f00046bc905b1af900de017803f0006077c01380710d721e143bc806d00ae00041c0809b02b600f427d83510726131c7898665006e15347ba8cf900be165c2f4820700c900de036806300ae026c1c0802f007e3b0401b8003004e00040598d76806f026c0aa806d00ae0e0427d8ec1096200bc01f8003004e018c00080f5009e27fc111803701b5026e0368057005e00fc001806301360e043d986b90ef2032c2618037022a131c36b80270002035410286c9001e012407a860301ce0e4c0728faa81eb2c744ff8b2681cf006400783810ac203f427387a881ab009c0008af519ea27fc67e40cb8702000467d8af5040a1b2400780cb1aee0e9477d40cb804e0004059c9ff1afd026e001802f007e1ecc35987310d721e140ef80570ad2089c2a68a9314de0f141b684d5096a017c102859307760454364800f06a20d4c0838e8f081e19942cb85070b7a14fa02fcaf500bd024e029890080c7015c031800b86f200f4005406380c6024c02b8707000600bc01f87b30d721b9c013809b15ea420c10287a3063a0de458f804b076e1c1c2b4822720be044c2de867b060a05744ff8f630a423fac6c9409b9a263d8c68d40938656015e017800100ae31ea02fc1df14de1ecc35c877919f217a43c286e700023fbc11981a500c9015e02b802f00be42cc60c405f800600bc01f81df004e015c7c1805f1525015e001802f007e15a4113806300ad01963b4850e80c7000c2a68593005e00fc2b48227004e1ecc0ef8a931c0a392c35c81c306da1e141028b1f1b72141c2cb86810029017e1b6824d1ac63d8c6b340579f06084c0dc8c1a802b16f41824003800600540de8001002a000c0178b9d1f360054001802f173a015c2808b8080af000c00a802f173a015c8548baa80af0054001802f1692080401f401580060b3c02b8015000604b40034057802a42a4017803f002a00040018c0f00ae050c672405780023d9c86f8d490976353a00ac02f002a000c7cd82a0806302547d34015802a14040018031005e00fc00080cb17b100c600a802f007e000c1dd8a5b08ba00041568bd909e60e9c1c08351004a0004875803119ea12f467e403195ea076c1028231152500560018007805e0a82001c27d00062d9c018802f16b9000e0038003005e031464140079e76000e0178003001a1c1c641400380ae0de413e801517060edc81b80031f06001c0468c34800f30ec0328c4080070de458f8513206e0edc5c1827d1f06017c046802f007e000c6ca8d99067a345a001c379163e000c6888d0b20b6024c68c4003805e00fc28c83b7170609f411381a72112076c57a8f670d72081410480630dce1b647e987a3003e001c8418e3502523f5409285290a4a0a6415d832504ce1c2c0018799211a262c0848ca080bf269427d823a80af09f400a802f1905005600a803186f20a2c27990a7001e004c37081b7030e036a00ac02f1f062e0c1db801500ae304c60a8c19096e00c41e240579706) (q (ReplayFast.packedGroup 6 0xa401ac6771cba0c640078019016e180a014c18101de0e0430986650776116c31e86711e8a16f40b7854d03be1ecc35c87790f0a3dd4769859709aa081428385430a7e0ae42274025817e0eec04a83a904120472005c00b004a05340b987910585009608a83bb1ce200543c880248017001405f81150016012c72e867708b60342005c00b00521e440c04029806a3d6422884c51c6e0fc43c88065031a002403e8028806b06f4198803480173d640058102804b437c004400b801600940fd814c804b076c11384c521be00240aa804100a9002e11380bf000a13f40058451098a38dc1f8802500ae01fc004837100530eac0ee8fec804b13142288027044e001433280bf21be002407881590a9a077c3d98e4b0d72191c3c280a31da5002e113814d1dea00da002c0bf1eb204547368103098e1e442568401001616f479d8029004a05cc0388027000a053401d8f2d00de017401b40059eb239b40818029022a02fc2638e8f0f22002c2de8f3b004a05cc78983a102321b5c0de83bb000a377401b81fd001e069c0ed830d0d9206a435c4025805202fc73684c71e26116c0de81150dae07a43c8800b0b7a38547478f3b074204647ac81030776018c0028ddd015607f4007802507b21b2410280fd087e01bc35c86b70dce372423c84750c8e43c40ec9067046a069c347803880c702fc3c8800b0b7a3cec07e8029022a131c256840102323d64081806301aa02ec796803b019201747f340639eb2040c01380b50076131c08a84ad0802023201dc6b10e3a3d640818115098e12b41f88fed005b0dc409640298f2203d2005c0bf1cda045426384ad08020fc4789845b087e0e8408c8e8f0dae1e440f48f59020606f41dd802d030231e40c38065016601040358063007e00a4034818d00e6064c6e387731bba1c9401d81e1001501ce0168e6d0f223d640de81e9022a131c36b8e8f1e260e8422d84ad07e210040c081190166040c032804100c600fc0148069031a07cc71e406980ca002403e8f3b06b6002c38f8e1501d61acc7dc858a80c7116c1d0814f031a01a4004402d817e041c7ac810300c600b40d3802e80c704542638e8f00c607b4018406380ba39b42638f1308b6045425681e91d1e06f40a7879100c6131c78981151d1e06f41d086d700d305d479240638012053400a814302b2193c039405d9cda131c08a8e8f023203a473a81fc805b02fc08a84c7095a100c200802d01d20174031828d00d2106c20e813080d303a408a84c7095a100c36b81bd06263e1a031c02d00c6045426384ad08061b5c0de821e80c703a426380d3065a3e1a02ec115098e1b5c3c881bd1eb20eec71f816301a60acc7c3402d817e045426384ad080610041f88f13087e1b5c3c88f59020606f41dd8489036238fc0b182b91b9e0acc04a815d0372018c01c802d03b6122c6e680f700d2050c102836d00ba067a0d8c9cd13c626244f781b113da088c0fb82df13b1088e34482eb13b906c634082e1201a06c20b1c163052d03de07b8ebc843f0eec75941ed801e02540f642118bea198a0fec0fd03fa041205fc115098e1b5c750878d15ce00640248e9f043e0b4416d8fab1f0d015673086b90d6a1b9c35681a72106015418e80bf0421052e111868f0d1227d208ec677023a0892073c4fb007a1f52034c0e700c606e42a6833700d236c2027c14b009d08a607d83bb097204220a5cf2d0295089618c808e8447278434089de842f258c4d88053131108561a4812c84270854011421181fe3e1a0b4c1ef02d2069c02b416983de05a402b82051b9a0052107c0191bad01ce0ef807281af006406b420d8d1e28da105c3a10ab2156c2bd82bc8413116c31e819a840f153476d41839d22060c2ee420186e20d1a039c0731b5633e20e0c0ad01f50526306860f06be070206ec381074a132474b83e709aa139c27b801b14fa15da010c2c701ba008202ec1f30aba0e9c852814900b907f607580ca83f73cb403841f9921e0bcc4aa41f78eb606c20b6c16d04c2037a02fc5cb0e1900d601a805e829f185c0a740a7852a029a0f8c02d16e5048e5988122811300ac04441e988b209ba0f3c46103f507761e4871e8003000466841d18002362a0e5c001185d071e0008c2c8387000459641c180022c620dec00115a106e60008c30836f000459741b1800213020d7c0011a0506b60008d86833f00046c6419d800232620c9c0011a6906360008d1e830f000469b4181800234c20b9c001185105be0008d8282cf00045954161800236020adc001185505660008d5482ab00046a2414d800235420a5c0011aa5050e0008d58825b000463e411380022c32084c001192d041e0008c9a820b000464a410380022d8207ec00117b503ee0008c9c81f3000456940f5800231ba078c0011aad03be0008d8481cf00046c740e5800234ca06ac001198d032e0008c4e8193000465a40c58002333a05dc001199502ce0008cbe813f00046b7409b800235aa046c001191101fe0008cf280f3000460e4071800235a2032c0011a4d018e0008d7080bf00045c940578002339a027c0011a0100fe0008cdc807300046834037800233fa017c00118c1007e0008d04802b0004608400b80023022003c5c704e90016747800a80073b0c01a400180023b0c01a8001805e00040038b5c800300dc8598001000e) (ReplayFast.packedGroup 6 0x59449740d9800a0362040c06b1272255c03185390102256c1788269125d022e045804b001a000c002802900d6055c16680d91272255c031853900a23d1c04040d9801a02de0848667020d02c60ad86670395022e002804b001a451409c812100520bac16980b1011600647fb40b181a6012c01482291ebe438c2968948809f14b4871404b8036013c0b7806b009605cc0ef8029124a02c4034404f833a012c014806b0c9e03f40ef804f0a9a02c4083405d80ba393a058ce9f003238ea02ec05d000500ce00d80e9006607f202ec4b90c9e01ac3a787510ef21e1439586bb0f66072c39282070cce02c2025c0291ba200fa014c04b00523cec6ed803e805302dc025890f03e601a471d822100ba006400282d105ba00a46fd8525010102de06c80fc8067042c1638033016d036600d81fd01a607cc00181d91cc2067435c864f0ef244ec08382c700b9035e29c8910809707cc02582db00bb083c71d404b800600fc074806905ce017402540d38036041205bd0f9021642d202ec05d0c8e07e202ec239000a01ac2158421085e02dc138805d0442424c10181f8816f0ae429a8353069a12c4007838f00a2086482f404b926607e43478946805b006c0698005005a0e9c0258393016e03640fe89c30d061a3c34689c5137227046fd842b085e0bec17c821702ee37fa05bc01b01a600140168393016e035c06ec0d903f9035e1d3804b00d60e544c8822f031e397c4c48fc9022e035c15c8050816f006c0698005005a0e9c025806b07260b7417780b703fa267c4cd81eb01ba423c4e281170d1206fc4dc8703085e10843768963053e26d206ec395012600141c781d703c60064028809120be0ae4060815c81af271408b8689137210ac2108f6e81ab006c0b9864f038d034e00d800507260e3c06c81fd134e034c110875d1e3a37ec10740d3800a00b41d3804b00d60e5406989f9031e19ec51480d503be074433381ac81ab056c88281ca81a7006c1c980d903fa269c002802d074e012c17982db126600141ca838f023e04dc06790931d1500b600d81c10761006e016801b074a00fa00dc4c901a603fc00d40d1870200fa00dc01b1cf206f422980d081a700b401f401b805a002408983e70702006a067c0cf04821a3c3448a5681a30f9c772821b0155033e1208a290d02289a065c681142d03262898b1e817f37ec3c6408d855e0142016c4c901f205f40018a2304c602fc1d580c907ce0f6479d80fd005a076433084e9090613540748214805b03241f3812d14463cec07e8263017e0eac0cd83b701920f64016848301d22e3435a8715004e3b5c046402d944600b486f800d0caa160c70680cb1242248c493848d0211032e5118263017e0eac0cd80c907d20f84043818281930eac064402d875600b4064c66108f900b600183ab1446098c05f819b076e0f9c1f880c9005a0eac0cd83b7011903260468f3b01fa0eac7f6871f079204b204dc13500ad0116022809a818b0abc0bb80508187277434789ec80c708bc48e405180a2018a001c0030205026604c81028087010c08140bf872a082a053c111014d02f60b680e0809b0edc02640bb877a3da2010c10b004102de08580e2816b01240d040b3808e02f2051c3bd0b5102761de906e812f042c0f34093843216aa047c2211d3501fe3178085018501f62ae81f30b1501968139093011d00e601c81ae809f000c7908102808b0014032815b0006040c002804e807f00240964039807e00dc01c87b303be0112039c0731b7600da03dc14b0139012e025830480b7012c02d407780963b2203ac04b1d450026025800880e7012c0c0406b809603d2034c04b0b79019602580e480c7012c0e4403f809600fa02ec9031262014c48c402b805601744c0868f12e10176340868912dd015e0dd80570d161a143488a2e80af015c344868f14b1015e51586811459012e38d878100950006000816108960312025c04b02be0672025c05d009603b403180570226048a031ceeb005d0176046805d020e012c0f080ed025a15340d980cb0096089c7848ec30206009c03681b31c061dcc35880dd03fa01d202ec0050211015673d89c08097025c07e4041833a03ec0848e4f020900ee20f8d40806b3ddc01a868f0d16289201aca270d22294a018c90b01262412015c97712ea1a0c4b64029877a2a82012ce9f05ba375a00fc283079a0ada005c02b0e2e3b5a002c1bd017e04541dd800509fa131c00580950062046c874811d002e003c00c807b041218f40ea80d300ee0512005c0fd017e002c7ac81030f2200940148f83000a13f401a8187013e03c479681ef003d00d63c880f5017e002c7ac81030f2200940148f83000a13f401d81d903b6043c0b480cf03de009c03f80c9016a00d4223403b804a002c7ac81031cc21ae43c280bf0f2200a47c1800509fa00ec02080bf000a13f4332859b040a035c3644041819e152c01a81ef00fe07cc0d3818b03a500ee0f98168806b1ad438a86b10e3a009c02082011e5a3b5c0a48728805300240ac814301e2063400a81df0c9e15347904025817e1e4426380050c2606f408a83bb065600942e9845b041218f43388f45214216f40668eb30502147472b4025817e001427e8613037a00d2005c00b004a0e941f381e4804b00140058025017e13f430981bd1eb20454081879102e6))) (q (q (ReplayFast.packedGroup 6 0x417a01ac005001200ac1cd80330a6207cc87140338012004656f80ac801300ec015800900d214a404e801b00520264013800500da00d2004c03b00da00fc015802900120ae429a853d0a56001404c803909620d4c1a680510022003c1c78393072a065c78e805d1f8200cc82f80c28073006c01d80290132009c002806d0842033c01ac01703fa01bc35b8dc90081002601c80090606011c01a802b0052001404c81371bf60bec17c82af018a05dc6fa81990a7d011e1c0812c8077034401c802b008e14d42988303006a12d401d8095005100ee00d802901aa0c6c00b81fc807300a401581a3007200ec0ce4039805600e429d8531008f03f46d1803e807701ac0ef82370dca1acc73080988073289c0ce801b0c9e0412019c28d032e3f0433d4017821600140798097002d00ae00d8029012a00ac025803b0066098c1c0803903fa025c0238141027610f477c83e301b63b842a2807709a20e9c2c74047803600e4014809503fa00ec0864039809600a40198381000a00ac0298069077a42cc01c8135025e04dc02b843d087616941f18409008e3c7201cc03b005201ac015803900f6071403a8141045e27ea01cc03300a601a401d80051bf6023a019c03b009600a40358005005600cc050813702820e0402a81e30a8e169c84f40338036012c0148099012a001401580e903fa042c04b80171442050409d803302fe0e0401c40179bf619d433c80df002e016201dc1f300960014015838100fe021c01d826300d202141de80a50136167c33785450696019a04dc02b0052026c0e240a5805201a40358005005604dc09580bf00f601d411680a50a8a16844ca8999132d029628f809c8077012c1c0802900d600ac2a385490142139c09b8141007601546d081e2810f00ac02581f300fe0e040148099010e028409b813d042d02860158029006a04d473b408780960e04014802b04c601a405a912d010e10f40978fab024a071418a878c810f158c11083bd000a00a4095905f0f1a003c6fd80bb06a501fe00d8381005202540fe809715d6022c010845f044201a403f408587020f8c03f806901f20c7a03fc38d1dc21522029c04b074e00a404c806b00a601ec0d380e7005d014e006804b000a00ac84990270cf619d43d1828d0ba614741c084f30a89012e01f804b03e6006c014800d012a0014166805300f700a40158033026e263c4c5405d803603a471c81fc8097006c0148095007e012c029cfe303f9012e025802b0052017403a813500a501d6015802903ea05040e2405d8036012c02e86090052026403581a50356001401f800d005613f48499145204e19ec33a87a3051e1754030840900ca26744d18983061e02bc5bd4065825e04dc21b405d803600a40028063007e0034015805d21264514813867b0cea1e8c4d4828f0baa01840978137081204ca02ec02b005201740a081350389017601580291352014e09b8056809700a404c806b034e00ac18e822f045a017402586650d061a1c02b8137138d012e18e802900d60174002803f001a00ac025868d04d2014c8498057026e272a029c9f7132e0bb40c8404b863a0014015804b00a6424c3478a1080bb006c0148095007e03a403f81fc80a7001401580290096424c4ca8137141d012e015802900ae04dc4e440398072014c02589810d1625fa025c6810d0a25f201cc0390d021a2c51f4039947a1a14520402b805200ac094801b005200ac042806b0132049404a812b023e042c0fe81e30a6e00e4025805301422612025c96512be1a3c4b040399366268434789ae805700ac0028039001a0bf201cc02b000a37ec3c6801b00520254002803f013200ac035867b0cea424c0349145051a0e042e987a30a3a150c26a84fb00ba04bc09b804b00ca03540d38038805700140154063815a00fa015c02b009f1d74292809c805700a4001804f00ba04bc09b80cf00f600ac29b806280bb00a404a80a500d6017403a81e300d2378c0f980b880eb18440148087043a020c10c8495019a37fc1588147134a01d40f58415014e02cc1b28f40814b006c07481fd06fa00846ff8494809f032c014808107320e6c04380a5009e030c17382d303a5032e0a08028809f0e6c0f9804f01950296014808b8036025406e408180360ad430880290102025409a808b03fa2bac1638eb3014a037a045c611056a022c10c8029010604d40a0805d1d66029c061855d03e6032c29685250c3e157c8788e50819702b41d3858c818701a44dc89c30d02271202ec01b005202540b381c315b6017455b408b803600a404a844f0042059c0e18adb156e07f402e40818c220a3c143828d0625018e029806280eb054c0f5908480cb030c4f1406380c628640658a1a80c7018c51a86891481018e341820c809725e451c805313d900ce12b81cc8063006c2e285cf0cc500a60148031009600340028033016e249a019c00d228a37ec032867b0d3e38341c7827f21c60bdc2c680751be900c60258f3b00660014025800d1e7601ac0318081122a02c40ed808b121e0c9c00180d304c6035c30885390a6e00c409f81271f5624341148eb681af2444489826905ca241a045c063010224540358909121e08bc34380d712090206002804b001a00a484f40638096022c06c832d00960034002827f0cf601ac49c808100c6255c29882af129e) (ReplayFast.packedGroup 5 0x13c28d40018006000401480950036067407e8105020e07c40174001800a00340008b83001206da000c0070cba195c0028f3b0002002c0068045001300bc0038f3b000a018c2c1806b001200040d3800f13a6076c07e400f80d602c4333812d1e5a027a006c005000e0e9c279838106a2004c007857b0b0600bc05b806b0012000400381a713a627ac0b286f713ad002e1bd80c9206e0ff42ee82630312018a004c007000a3832000c007000238346f28e5d051a09fc02880428003006c00380090cae00441318dd30af614ec29485830b02055c00d80290132005c58f8005000e195c006805100b60a0c00085d909a6102400984390c0629c2000c01b00520264028805b002e001404a80070cae003432e86470bba0404044800b025a10f421c84b5026e04ac00e83d3017a017400080fd00de3c3435a80710d5a01ca005c01b0052025404c8005000e191c1ec83d1003e0f3c25a81370256038402e8001004605cc03c800b0029008e00d8029000a000404c808900d6001c3238f0d025a01c47968036802f0a141498050802300140048063001f0e9c279807c801b184415c85390a6a14ac0288063051206544e78b7701b5002600d8029013200240038069001a084415c86370c76024c028400d803600a404a803f000e00c402f809902ba04dc08b802d03fa025c575902b0155002600382d505d20acc014809900a206540cb81ce800f00a401580070566001404c8129028204d4004800d00a201240cb809102f60e648a2808b0185003600d8029012a001c09a8141001a003c0e2837d03f9003e00d8007064e00a409a814102520254002802b0566184c8a28dd9002e0ef42eb81fd089e169473b400d800a002401f84fb005600f4003853d0a7214ac1a8838f072a003488e9144801b001c0148129000a028c0404009801200a4003813b02820264002802b0566014414881990f26003429d853902a23892006c02b000e0acc014809900a2065c094804901220e6c0028010801300ac0da8029000e04d40ff8ad5064e003400291450276050404a802b0566061427a853b0a723894878804d038a007402e4007800a001c004800d015a00cc4e7869f144210840674007803600d4004800d005600a429d85290a722c7c007800703fe00e402b813d026e0bfc0bc81711fc6378c0418213004602a421c403980360014014867b0cea427c14785d500c210240324007805614e40028009001a00e401d84fd0cf619d417b827f000d00ee0148099001200ac02b813705fe055c046403983e60022007c02b0a6214e429d80050012003401483a7139e14041a8816b018e003c02b8137092a)) (q (ReplayFast.packedGroup 2 0x243008004801300040048003007e00f481d40098036000c00080070bfa00164d286628007006c79d8007000615ec08280290132001407e801b0002001c3238027021212e42208f0d203607f2001c0010a02001405640018002001400d8029012a0ef400380250442006481280210122417c78e81fd0182) (ReplayFast.packedGroup 0 0x7d800103d6006c0018001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24801 : (runProg 6 (evenMask 217) (s24801,get4 s24801 0) p24801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3894 := (m.poolC true [7] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6687 := (m.poolC false [46, 63] [58] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h38 h39 h56 h71 h74 h80 h85 h94 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s24801 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4156,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1140,(R Z5490 u56 56),Z1140,Z1140⟩,⟨(R u108 Z2201 108),Z6957,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z298 u69 69),Z4480,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u91 Z1380 91),Z6008,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2378,(R (R Z7252 u10 10) u74 74),Z2378,Z2378⟩,Z3267⟩,⟨⟨(R u94 Z717 94),(R Z4733 u8 8),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1553,Z6460,Z1553,Z1553⟩,⟨Z2586,(R Z7541 u104 104),Z2586,Z2586⟩,Z3591⟩,⟨⟨Z930,Z5056,Z930,Z930⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6797,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2793,(R Z7803 u104 104),Z2793,Z2793⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4240 u56 56),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 (R u71 Z1190 71) 85),Z5736,(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R u108 Z2261 108),Z7004,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R u80 Z396 80),Z4552,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u27 Z1398 27),Z6078,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2408 u39 39),(R (R Z7280 u10 10) u74 74),(R Z2408 u39 39),(R Z2408 u39 39)⟩,Z3331⟩,⟨⟨(R u80 Z806 80),(R Z4805 u8 8),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1624,Z6590,Z1624,Z1624⟩,⟨(R u116 Z2675 116),Z7646,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3645⟩,⟨⟨Z985,Z5138,Z985,Z985⟩,⟨(R u101 Z1901 101),Z6843,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2839,Z3864⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4308,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1243,Z5788,Z1243,Z1243⟩,⟨(R u37 Z2278 37),Z7034,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R (R Z587 u10 10) u16 16) u44 44),Z4612,(R (R (R Z587 u10 10) u16 16) u44 44),(R (R (R Z587 u10 10) u16 16) u44 44)⟩,⟨(R Z1470 u30 30),(R (R Z6172 u10 10) u74 74),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2460 u16 16) u44 44),Z7338,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3432⟩,⟨⟨(R u80 Z823 80),(R Z4866 u8 8),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1712,Z6715,Z1712,Z1712⟩,⟨(R u116 Z2695 116),Z7680,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3716⟩,⟨⟨(R u116 Z1031 116),(R Z5187 u56 56),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z6871,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,(R u57 Z2916 57),(R Z3996 u8 8)⟩⟩,⟨⟨⟨Z190,Z4400,Z190,Z190⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5962 u10 10) u74 74),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2322 101),(R (R (R Z7207 u10 10) u74 74) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u94 Z3204 94)⟩,⟨⟨(R Z666 u69 69),Z4676,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u94 Z1537 94),Z6356,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R Z2563 u52 52),Z7507,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3514⟩,⟨⟨Z896,Z4914,Z896,Z896⟩,⟨Z1799,(R (R (R Z6756 u10 10) u74 74) u104 104),Z1799,Z1799⟩,⟨(R u101 Z2740 101),Z7760,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3776⟩,⟨⟨Z1114,Z5372,Z1114,Z1114⟩,⟨(R u108 Z2144 108),(R (R Z6914 u10 10) u74 74),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 Z2947 57),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4175 u56 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1157,Z5508,Z1157,Z1157⟩,⟨Z2222,(R Z6974 u104 104),Z2222,Z2222⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z4504,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u91 Z1384 91),(R (R Z6036 u10 10) u74 74),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2382,(R (R (R Z7257 u10 10) u74 74) u104 104),Z2382,Z2382⟩,Z3274⟩,⟨⟨(R u80 Z751 80),(R Z4757 u8 8),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u27 Z1560 27),Z6484,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2606,Z7552,Z2606,Z2606⟩,Z3615⟩,⟨⟨Z934,(R Z5084 u56 56),Z934,Z934⟩,⟨(R u37 Z1883 37),Z6803,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2801,(R Z7810 u104 104),Z2801,Z2801⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4256,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1202,(R Z5749 u56 56),Z1202,Z1202⟩,⟨(R u108 Z2265 108),(R Z7010 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z455 u74 74),Z4568,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1402 27),Z6089,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2429,(R (R Z7285 u10 10) u74 74),Z2429,Z2429⟩,Z3351⟩,⟨⟨(R u80 Z811 80),(R Z4816 u8 8),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u80 Z1640 80),(R Z6600 u128 128),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2680 116),Z7654,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3666⟩,⟨⟨Z1003,Z5145,Z1003,Z1003⟩,⟨(R u101 Z1938 101),(R Z6848 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2853,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4332,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1248,(R Z5848 u56 56),Z1248,Z1248⟩,⟨(R u37 Z2290 37),(R (R Z7176 u10 10) u74 74),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3160⟩,⟨⟨(R (R (R Z591 u10 10) u16 16) u44 44),Z4628,(R (R (R Z591 u10 10) u16 16) u44 44),(R (R (R Z591 u10 10) u16 16) u44 44)⟩,⟨(R u94 (R u85 Z1482 85) 94),(R (R Z6188 u10 10) u74 74),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z7356,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3441⟩,⟨⟨(R u80 Z827 80),(R Z4886 u8 8),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R Z1737 u38 38),Z6722,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2699 116),Z7736,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3724⟩,⟨⟨Z1036,Z5191,Z1036,Z1036⟩,⟨(R u57 Z2070 57),(R Z6877 u128 128),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2932 121),(R Z4009 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4432,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1329 u30 30),Z5975,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2336,(R (R Z7213 u10 10) u74 74),Z2336,Z2336⟩,Z3221⟩,⟨⟨Z671,Z4692,Z671,Z671⟩,⟨(R u94 Z1541 94),Z6368,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u116 Z2571 116),Z7525,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3563⟩,⟨⟨Z905,Z4988,Z905,Z905⟩,⟨Z1815,(R (R Z6762 u10 10) u74 74),Z1815,Z1815⟩,⟨Z2753,(R Z7770 u104 104),Z2753,Z2753⟩,Z3786⟩,⟨⟨(R u85 Z1125 85),Z5402,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u108 Z2155 108),Z6922,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 Z2951 57),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4188,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1178 85),Z5584,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2253 108),(R Z6993 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z4520,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u91 Z1390 91),Z6046,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2392,(R (R Z7263 u10 10) u74 74),Z2392,Z2392⟩,Z3283⟩,⟨⟨(R u80 (R u71 Z755 71) 80),(R Z4765 u8 8),(R u80 (R u71 Z755 71) 80),(R u80 (R u71 Z755 71) 80)⟩,⟨(R u91 Z1586 91),Z6548,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2621 116),Z7558,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3632⟩,⟨⟨(R u27 Z945 27),(R Z5098 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1890 101),Z6820,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2805,Z7834,Z2805,Z2805⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4276,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1223 u56 56),Z5768,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u108 Z2269 108),(R (R Z7015 u104 104) u128 128),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u57 Z3123 57)⟩,⟨⟨(R u91 Z544 91),Z4580,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1424 91),Z6093,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2433,Z7310,Z2433,Z2433⟩,Z3372⟩,⟨⟨(R u80 Z815 80),(R Z4849 u8 8),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u80 Z1649 80),(R Z6622 u104 104),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2686 116),(R Z7661 u104 104),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3690⟩,⟨⟨(R Z1014 u52 52),(R Z5153 u56 56),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1957 u104 104),Z6854,(R Z1957 u104 104),(R Z1957 u104 104)⟩,Z2857,Z3881⟩⟩,⟨⟨⟨Z141,(R Z4356 u56 56),Z141,Z141⟩,⟨Z1252,Z5852,Z1252,Z1252⟩,⟨(R u101 Z2304 101),(R (R Z7182 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3181 u30 30)⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4648,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u94 Z1528 94),(R (R (R Z6202 u10 10) u74 74) u104 104),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u121 Z2525 121),(R Z7372 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3465⟩,⟨⟨(R u65 Z859 65),(R (R Z4894 u8 8) u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1761,Z6728,Z1761,Z1761⟩,⟨(R u37 Z2712 37),(R Z7742 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3749⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R Z5294 u56 56),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u121 Z2100 121),(R (R Z6901 u10 10) u74 74),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2937 121),(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4448,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u94 Z1344 94),Z5989,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2348,(R (R Z7232 u10 10) u74 74),Z2348,Z2348⟩,Z3253⟩,⟨⟨(R u80 Z699 80),Z4708,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u94 Z1545 94),Z6380,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u116 Z2578 116),(R Z7530 u128 128),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3569⟩,⟨⟨Z911,Z5011,Z911,Z911⟩,⟨Z1822,Z6769,Z1822,Z1822⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7775 u104 104) u128 128),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3801⟩,⟨⟨(R u94 (R u85 Z1129 85) 94),Z5415,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨Z2170,Z6929,Z2170,Z2170⟩,(R u57 Z2955 57),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4220,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R u71 Z1186 71) 85),Z5715,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R u108 Z2257 108),Z6999,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3052⟩,⟨⟨(R u80 (R u71 Z384 71) 80),Z4536,(R u80 (R u71 Z384 71) 80),(R u80 (R u71 Z384 71) 80)⟩,⟨Z1394,Z6062,Z1394,Z1394⟩,⟨(R Z2403 u39 39),(R (R (R Z7269 u10 10) u74 74) u104 104),(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3317⟩,⟨⟨(R u71 Z765 71),(R Z4788 u8 8),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u91 Z1597 91),(R Z6571 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2630 116),(R Z7565 u128 128),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3639⟩,⟨⟨(R u91 Z971 91),Z5114,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1895 101),Z6826,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2829 u39 39) u56 56),Z7846,(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4292,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1230,(R Z5784 u56 56),Z1230,Z1230⟩,⟨(R u108 Z2273 108),(R Z7026 u128 128),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z557 91),Z4596,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1429 91),(R Z6098 u128 128),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2438,Z7315,Z2438,Z2438⟩,Z3378⟩,⟨⟨(R u80 Z819 80),(R Z4858 u8 8),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6670 u128 128),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2691 116),Z7673,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3696⟩,⟨⟨(R u116 Z1025 116),(R Z5174 u56 56),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1998 101),(R Z6860 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u116 Z2892 116),(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4380,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5872,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2313 101),(R (R (R Z7187 u10 10) u74 74) u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u94 Z3194 94)⟩,⟨⟨Z634,(R Z4660 u56 56),Z634,Z634⟩,⟨(R u94 Z1533 94),(R (R Z6222 u10 10) u74 74),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2558,Z7502,Z2558,Z2558⟩,Z3495⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4901 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1775,(R (R Z6750 u10 10) u74 74),Z1775,Z1775⟩,⟨(R u101 Z2732 101),(R (R Z7747 u104 104) u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3756⟩,⟨⟨Z1095,(R Z5359 u56 56),Z1095,Z1095⟩,⟨Z2117,(R (R Z6908 u10 10) u74 74),Z2117,Z2117⟩,(R u121 Z2942 121),(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4464,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u27 Z1365 27),Z5994,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2354 u38 38),(R (R (R Z7237 u10 10) u74 74) u128 128),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u94 Z707 94),(R Z4720 u56 56),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1549 94),(R Z6399 u128 128),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u116 Z2582 116),Z7536,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3575⟩,⟨⟨Z923,(R Z5052 u56 56),Z923,Z923⟩,⟨(R u116 Z1847 116),Z6774,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7786 u128 128),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3816⟩,⟨⟨(R u94 Z1136 94),(R Z5460 u56 56),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R Z2195 u44 44),Z6949,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z2975 121),Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4160,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u94 Z1141 94),Z5493,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u108 Z2203 108),(R Z6958 u128 128),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u71 Z332 71),Z4488,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1381 91),Z6022,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2379,(R (R Z7254 u10 10) u74 74),Z2379,Z2379⟩,Z3268⟩,⟨⟨Z724,(R Z4740 u8 8),Z724,Z724⟩,⟨(R u27 Z1554 27),Z6469,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2587,(R Z7543 u104 104),Z2587,Z2587⟩,Z3593⟩,⟨⟨Z931,Z5062,Z931,Z931⟩,⟨(R u108 Z1859 108),(R Z6798 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2794,(R Z7805 u104 104),Z2794,Z2794⟩,Z3823⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4244,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z1193 71),Z5737,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u108 Z2262 108),Z7006,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3105⟩,⟨⟨(R Z429 u10 10),Z4556,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u27 Z1399 27),Z6080,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2414,(R (R Z7281 u10 10) u74 74),Z2414,Z2414⟩,Z3337⟩,⟨⟨(R u80 Z807 80),(R Z4806 u8 8),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R Z1627 u16 16) u30 30),Z6592,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R u116 Z2677 116),Z7647,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3661⟩,⟨⟨Z989,Z5140,Z989,Z989⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6845,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2840,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4312,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1244,(R Z5819 u56 56),Z1244,Z1244⟩,⟨(R u37 Z2281 37),(R Z7035 u128 128),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z3149 121)⟩,⟨⟨(R (R (R Z588 u10 10) u16 16) u44 44),Z4616,(R (R (R Z588 u10 10) u16 16) u44 44),(R (R (R Z588 u10 10) u16 16) u44 44)⟩,⟨(R u94 (R u85 Z1475 85) 94),(R (R Z6177 u10 10) u74 74),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R u108 Z2462 108),Z7341,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3433⟩,⟨⟨(R u80 Z824 80),(R Z4867 u8 8),(R u80 Z824 80),(R u80 Z824 80)⟩,⟨Z1726,Z6717,Z1726,Z1726⟩,⟨(R u116 Z2696 116),Z7685,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3718⟩,⟨⟨(R u116 Z1033 116),(R Z5188 u56 56),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),Z6872,(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56)⟩,(R u57 Z2929 57),(R Z4000 u8 8)⟩⟩,⟨⟨⟨Z191,Z4412,Z191,Z191⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5964 u10 10) u74 74),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2329,(R (R Z7209 u10 10) u74 74),Z2329,Z2329⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z668 u69 69),(R Z4680 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u94 Z1538 94),Z6362,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R Z2565 u52 52),(R Z7511 u128 128),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3515⟩,⟨⟨Z898,(R Z4917 u56 56),Z898,Z898⟩,⟨Z1812,(R (R Z6758 u10 10) u74 74),Z1812,Z1812⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7761,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3780⟩,⟨⟨(R u85 Z1122 85),(R Z5399 u56 56),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u108 Z2145 108),(R (R Z6915 u10 10) u74 74),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z2948 57),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4176 u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 Z1175 85),Z5519,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2250 108),Z6976,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z4508,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u91 Z1385 91),Z6038,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2385,(R (R Z7259 u10 10) u74 74),Z2385,Z2385⟩,Z3276⟩,⟨⟨(R u80 (R u71 Z752 71) 80),(R Z4758 u8 8),(R u80 (R u71 Z752 71) 80),(R u80 (R u71 Z752 71) 80)⟩,⟨(R u27 Z1565 27),Z6536,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2613,Z7554,Z2613,Z2613⟩,Z3616⟩,⟨⟨Z935,Z5085,Z935,Z935⟩,⟨(R u37 Z1885 37),Z6804,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2802,(R Z7815 u104 104),Z2802,Z2802⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4264,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1203,Z5750,Z1203,Z1203⟩,⟨(R u108 Z2266 108),(R Z7011 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u57 Z3116 57)⟩,⟨⟨(R u27 Z518 27),Z4572,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1403 27),Z6090,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2430,(R (R (R Z7286 u10 10) u74 74) u128 128),Z2430,Z2430⟩,Z3352⟩,⟨⟨(R u80 Z812 80),(R (R Z4822 u8 8) u56 56),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u94 Z1643 94),(R Z6606 u104 104),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u116 Z2682 116),Z7655,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3668⟩,⟨⟨Z1006,Z5146,Z1006,Z1006⟩,⟨(R u101 Z1939 101),Z6850,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2854,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4336,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1249,(R Z5849 u56 56),Z1249,Z1249⟩,⟨(R u37 Z2291 37),(R (R Z7178 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3161⟩,⟨⟨(R u80 Z596 80),(R Z4636 u56 56),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u94 Z1483 94),(R (R Z6194 u10 10) u74 74),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u57 Z2490 57),(R Z7362 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3452⟩,⟨⟨(R u80 Z828 80),(R Z4887 u8 8),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1755,(R Z6723 u104 104),Z1755,Z1755⟩,⟨Z2700,Z7738,Z2700,Z2700⟩,Z3743⟩,⟨⟨(R u85 Z1070 85),Z5192,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u57 Z2080 57),Z6881,(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u121 Z2933 121),(R Z4012 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4436,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1330 u10 10) u30 30),Z5976,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨Z2339,(R (R Z7228 u10 10) u74 74),Z2339,Z2339⟩,Z3234⟩,⟨⟨Z680,(R Z4696 u56 56),Z680,Z680⟩,⟨(R u94 Z1542 94),(R Z6370 u104 104),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2573,Z7526,Z2573,Z2573⟩,Z3564⟩,⟨⟨Z906,Z4992,Z906,Z906⟩,⟨Z1817,(R (R (R Z6763 u10 10) u74 74) u128 128),Z1817,Z1817⟩,⟨Z2758,(R Z7771 u104 104),Z2758,Z2758⟩,Z3789⟩,⟨⟨(R u94 (R u85 Z1126 85) 94),Z5407,(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u108 Z2157 108),Z6923,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z2952 57),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4192,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1180 71),Z5606,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u108 Z2254 108),Z6995,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u71 Z380 71),Z4524,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u91 Z1391 91),Z6047,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2395,(R (R (R Z7264 u10 10) u74 74) u128 128),Z2395,Z2395⟩,(R Z3285 u56 56)⟩,⟨⟨(R u80 (R u71 Z758 71) 80),(R Z4766 u8 8),(R u80 (R u71 Z758 71) 80),(R u80 (R u71 Z758 71) 80)⟩,⟨(R u91 Z1590 91),Z6550,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2623 116),Z7559,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3633⟩,⟨⟨(R u27 Z954 27),(R Z5111 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1891 101),(R Z6821 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2806,Z7835,Z2806,Z2806⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4280,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5770 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2270 108),Z7022,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3129⟩,⟨⟨(R u91 Z550 91),Z4584,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1425 91),Z6094,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2434,Z7311,Z2434,Z2434⟩,Z3373⟩,⟨⟨(R u80 Z816 80),(R (R Z4855 u8 8) u56 56),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1659,(R Z6624 u104 104),Z1659,Z1659⟩,⟨(R u116 Z2687 116),(R Z7662 u104 104),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3691⟩,⟨⟨Z1016,Z5155,Z1016,Z1016⟩,⟨(R u101 Z1995 101),(R Z6855 u128 128),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2858,Z3891⟩⟩,⟨⟨⟨Z161,Z4360,Z161,Z161⟩,⟨Z1253,(R Z5869 u56 56),Z1253,Z1253⟩,⟨(R u101 Z2307 101),(R (R Z7183 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4652,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u94 Z1529 94),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2537,(R Z7374 u104 104),Z2537,Z2537⟩,Z3477⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z4898 u8 8) u56 56),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1762,Z6729,Z1762,Z1762⟩,⟨(R u37 Z2714 37),(R Z7743 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3750⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z5326,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u121 Z2102 121),(R (R Z6903 u10 10) u74 74),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2939 121),(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4452,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1348,Z5990,Z1348,Z1348⟩,⟨(R Z2350 u38 38),(R (R Z7233 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3257⟩,⟨⟨(R u94 (R u80 Z700 80) 94),(R Z4712 u56 56),(R u94 (R u80 Z700 80) 94),(R u94 (R u80 Z700 80) 94)⟩,⟨(R u94 Z1546 94),Z6384,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u116 Z2579 116),(R Z7531 u104 104),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3570⟩,⟨⟨Z913,Z5019,Z913,Z913⟩,⟨Z1825,Z6770,Z1825,Z1825⟩,⟨(R (R Z2776 u38 38) u56 56),Z7782,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3810⟩,⟨⟨(R u94 (R u85 Z1130 85) 94),Z5416,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨Z2188,Z6930,Z2188,Z2188⟩,(R u57 Z2956 57),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4224,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1187 85),Z5716,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2258 108),(R Z7000 u128 128),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u80 (R u71 Z387 71) 80),(R Z4540 u56 56),(R u80 (R u71 Z387 71) 80),(R u80 (R u71 Z387 71) 80)⟩,⟨(R u27 Z1395 27),Z6064,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2404 u39 39),(R (R (R Z7270 u10 10) u74 74) u104 104),(R Z2404 u39 39),(R Z2404 u39 39)⟩,Z3319⟩,⟨⟨(R u71 Z768 71),(R (R Z4795 u8 8) u56 56),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u91 Z1598 91),(R Z6572 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2639,(R Z7566 u128 128),Z2639,Z2639⟩,Z3641⟩,⟨⟨(R u91 Z973 91),(R Z5123 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1896 101),Z6827,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R (R Z2830 u39 39) u56 56),Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4296,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1237,(R Z5785 u56 56),Z1237,Z1237⟩,⟨(R u108 Z2274 108),Z7028,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z558 91),Z4600,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1446,(R Z6100 u128 128),Z1446,Z1446⟩,⟨Z2443,Z7333,Z2443,Z2443⟩,Z3380⟩,⟨⟨(R u80 Z820 80),(R Z4861 u8 8),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6687 u128 128),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2692 116),Z7675,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3708⟩,⟨⟨Z1026,Z5175,Z1026,Z1026⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z6861 u104 104),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,(R u116 Z2898 116),(R Z3980 u8 8)⟩⟩,⟨⟨⟨Z184,Z4384,Z184,Z184⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5906,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2316 101),(R (R Z7203 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3201⟩,⟨⟨Z643,Z4664,Z643,Z643⟩,⟨(R u94 Z1534 94),(R (R Z6224 u10 10) u74 74),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2559,Z7503,Z2559,Z2559⟩,Z3496⟩,⟨⟨Z883,(R Z4902 u8 8),Z883,Z883⟩,⟨(R Z1787 u39 39),(R (R Z6752 u10 10) u74 74),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u101 Z2734 101),Z7754,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3758⟩,⟨⟨Z1107,Z5366,Z1107,Z1107⟩,⟨Z2122,(R (R (R Z6909 u10 10) u74 74) u104 104),Z2122,Z2122⟩,(R u121 Z2943 121),(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4468,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u27 Z1377 27),Z5996,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2367,(R (R Z7248 u10 10) u74 74),Z2367,Z2367⟩,(R Z3262 u128 128)⟩,⟨⟨(R u94 (R u80 Z711 80) 94),Z4724,(R u94 (R u80 Z711 80) 94),(R u94 (R u80 Z711 80) 94)⟩,⟨(R u94 Z1550 94),(R Z6400 u128 128),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u116 Z2583 116),Z7537,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3578⟩,⟨⟨Z925,(R Z5053 u56 56),Z925,Z925⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6777,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2781,Z7788,Z2781,Z2781⟩,Z3817⟩,⟨⟨Z1137,Z5461,Z1137,Z1137⟩,⟨(R u108 Z2197 108),Z6950,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z2976 121),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4164,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1148,Z5506,Z1148,Z1148⟩,⟨(R u108 Z2205 108),Z6972,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u71 Z334 71),Z4492,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u91 Z1382 91),Z6024,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2380,(R (R Z7255 u10 10) u74 74),Z2380,Z2380⟩,Z3270⟩,⟨⟨(R Z747 u16 16),(R Z4752 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1558 27),Z6472,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2592,(R Z7544 u104 104),Z2592,Z2592⟩,Z3595⟩,⟨⟨Z932,Z5077,Z932,Z932⟩,⟨(R u116 Z1860 116),Z6800,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2797,(R Z7806 u104 104),Z2797,Z2797⟩,Z3824⟩⟩,⟨⟨⟨Z35,Z4248,Z35,Z35⟩,⟨(R u71 Z1194 71),(R Z5747 u56 56),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u108 Z2263 108),Z7007,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z443 65),Z4560,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1400 27),Z6082,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2418,(R (R (R Z7282 u10 10) u74 74) u128 128),Z2418,Z2418⟩,Z3339⟩,⟨⟨(R u80 Z808 80),(R (R Z4809 u8 8) u56 56),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R (R Z1629 u16 16) u30 30),Z6594,(R (R Z1629 u16 16) u30 30),(R (R Z1629 u16 16) u30 30)⟩,⟨(R u116 Z2678 116),Z7649,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3663⟩,⟨⟨Z995,Z5141,Z995,Z995⟩,⟨(R u101 Z1936 101),Z6846,(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2841,Z3867⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4320,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1246,(R Z5834 u56 56),Z1246,Z1246⟩,⟨(R u37 Z2284 37),(R Z7036 u128 128),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3155⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4620,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u94 Z1476 94),(R (R Z6179 u10 10) u74 74),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u80 Z2465 80),Z7353,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3437⟩,⟨⟨(R u80 Z825 80),(R (R Z4879 u8 8) u56 56),(R u80 Z825 80),(R u80 Z825 80)⟩,⟨(R Z1734 u38 38),Z6719,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2697 116),(R Z7733 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3721⟩,⟨⟨(R u116 Z1034 116),(R Z5189 u56 56),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R Z6873 u128 128),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,(R u121 Z2930 121),(R Z4004 u8 8)⟩⟩,⟨⟨⟨Z192,Z4416,Z192,Z192⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5966,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2332,(R (R Z7210 u10 10) u74 74),Z2332,Z2332⟩,Z3211⟩,⟨⟨(R Z669 u69 69),Z4684,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u94 Z1539 94),Z6364,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u116 Z2568 116),Z7522,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3546⟩,⟨⟨Z901,Z4919,Z901,Z901⟩,⟨Z1813,(R (R Z6759 u10 10) u74 74),Z1813,Z1813⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7762 u128 128),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3783⟩,⟨⟨(R u94 (R u85 Z1123 85) 94),Z5400,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨Z2148,(R (R (R Z6916 u10 10) u74 74) u128 128),Z2148,Z2148⟩,(R u57 Z2949 57),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4180,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 Z1176 85),(R Z5568 u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z2251 108),Z6977,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z4512,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u91 Z1387 91),Z6040,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2388,(R (R Z7260 u10 10) u74 74),Z2388,Z2388⟩,Z3277⟩,⟨⟨(R u80 Z753 80),(R Z4761 u8 8),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u27 Z1566 27),(R Z6540 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2616 u52 52),Z7555,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3619⟩,⟨⟨Z936,Z5086,Z936,Z936⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),(R Z6805 u128 128),(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨Z2803,(R (R Z7816 u104 104) u128 128),Z2803,Z2803⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4268,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1206,Z5751,Z1206,Z1206⟩,⟨(R u108 Z2267 108),(R Z7013 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u27 Z522 27),(R Z4573 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1404 27),Z6091,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2431,(R (R (R Z7291 u10 10) u74 74) u128 128),Z2431,Z2431⟩,Z3353⟩,⟨⟨(R u80 Z813 80),(R Z4828 u8 8),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u94 (R u80 Z1644 80) 94),(R Z6610 u104 104),(R u94 (R u80 Z1644 80) 94),(R u94 (R u80 Z1644 80) 94)⟩,⟨(R u116 Z2684 116),Z7657,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3670⟩,⟨⟨(R Z1011 u52 52),Z5147,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1940 101),Z6851,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2855,Z3879⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4344,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1250,Z5850,Z1250,Z1250⟩,⟨(R u37 Z2294 37),(R (R Z7179 u10 10) u74 74),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3170⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4640,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u85 Z1493 85),(R (R Z6196 u10 10) u74 74),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u57 Z2493 57),Z7367,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3456⟩,⟨⟨(R u80 Z829 80),(R Z4888 u8 8),(R u80 Z829 80),(R u80 Z829 80)⟩,⟨Z1759,Z6725,Z1759,Z1759⟩,⟨(R u37 Z2703 37),Z7739,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3746⟩,⟨⟨(R u85 Z1072 85),(R Z5204 u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u121 Z2093 121),(R Z6882 u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2934 121),(R Z4016 u8 8)⟩⟩,⟨⟨⟨Z247,Z4440,Z247,Z247⟩,⟨(R Z1331 u10 10),Z5982,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2342,(R (R Z7229 u10 10) u74 74),Z2342,Z2342⟩,Z3251⟩,⟨⟨(R (R (R Z692 u10 10) u16 16) u30 30),Z4700,(R (R (R Z692 u10 10) u16 16) u30 30),(R (R (R Z692 u10 10) u16 16) u30 30)⟩,⟨(R u94 Z1543 94),(R Z6372 u104 104),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2574,Z7528,Z2574,Z2574⟩,Z3566⟩,⟨⟨Z908,Z5005,Z908,Z908⟩,⟨Z1818,Z6765,Z1818,Z1818⟩,⟨Z2760,(R Z7773 u104 104),Z2760,Z2760⟩,Z3791⟩,⟨⟨(R u85 Z1127 85),(R Z5413 u56 56),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2160,Z6926,Z2160,Z2160⟩,(R u57 Z2953 57),(R Z4108 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4204,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1182 71),(R Z5689 u56 56),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u108 Z2255 108),Z6996,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u80 (R u71 Z381 71) 80),Z4528,(R u80 (R u71 Z381 71) 80),(R u80 (R u71 Z381 71) 80)⟩,⟨(R u91 Z1392 91),Z6054,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2398,(R (R (R Z7266 u10 10) u74 74) u104 104),Z2398,Z2398⟩,(R Z3288 u56 56)⟩,⟨⟨(R u80 (R u71 Z759 71) 80),(R Z4767 u8 8),(R u80 (R u71 Z759 71) 80),(R u80 (R u71 Z759 71) 80)⟩,⟨(R u91 Z1592 91),Z6552,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2626 116),(R Z7560 u128 128),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3635⟩,⟨⟨(R u91 Z964 91),Z5112,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1892 101),Z6823,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2819,Z7840,Z2819,Z2819⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4284,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5772,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2271 108),Z7024,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z554 91),Z4588,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1427 91),Z6095,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2435,(R Z7312 u104 104),Z2435,Z2435⟩,Z3375⟩,⟨⟨(R u80 Z817 80),(R Z4856 u8 8),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6626 u104 104) u128 128),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2688 116),(R Z7664 u104 104),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3692⟩,⟨⟨(R u116 Z1019 116),(R Z5161 u56 56),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1996 101),(R Z6857 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u116 Z2886 116),(R Z3894 u8 8)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4364,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1254,(R Z5870 u56 56),Z1254,Z1254⟩,⟨(R u101 Z2310 101),(R (R Z7185 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3192⟩,⟨⟨Z621,Z4656,Z621,Z621⟩,⟨(R u94 Z1530 94),(R (R Z6209 u10 10) u74 74),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2541,(R Z7375 u104 104),Z2541,Z2541⟩,Z3483⟩,⟨⟨(R u65 Z866 65),(R (R Z4899 u8 8) u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1763,(R Z6730 u128 128),Z1763,Z1763⟩,⟨(R Z2722 u21 21),(R Z7745 u104 104),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3752⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),Z5350,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u121 Z2106 121),(R (R Z6905 u10 10) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2940 121),(R (R Z4033 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4456 u56 56),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1357 u74 74),Z5992,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2351 u38 38),(R (R Z7235 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u80 Z701 80),(R Z4716 u56 56),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u94 Z1547 94),Z6390,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u116 Z2580 116),Z7533,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3572⟩,⟨⟨Z918,Z5040,Z918,Z918⟩,⟨Z1831,(R Z6771 u104 104),Z1831,Z1831⟩,⟨(R (R Z2777 u38 38) u56 56),Z7784,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3811⟩,⟨⟨(R u85 Z1131 85),Z5417,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z2193 u44 44),(R Z6931 u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2973 121),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4228,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R u71 Z1188 71) 85),(R Z5734 u56 56),(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u108 Z2259 108),(R Z7001 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u80 Z390 80),Z4544,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u27 Z1396 27),Z6066,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2406 u39 39),(R (R (R (R Z7271 u10 10) u74 74) u104 104) u128 128),(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3322⟩,⟨⟨(R u71 Z770 71),(R Z4798 u8 8),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1606,Z6578,Z1606,Z1606⟩,⟨Z2646,Z7643,Z2646,Z2646⟩,Z3642⟩,⟨⟨(R u91 Z979 91),Z5127,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1898 101),Z6839,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R (R Z2831 u39 39) u56 56),Z3862⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4300 u56 56),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1241,Z5786,Z1241,Z1241⟩,⟨(R u108 Z2275 108),Z7029,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z560,Z4604,Z560,Z560⟩,⟨Z1447,(R (R Z6169 u10 10) u74 74),Z1447,Z1447⟩,⟨Z2449,Z7334,Z2449,Z2449⟩,Z3403⟩,⟨⟨(R u80 Z821 80),(R (R Z4864 u8 8) u56 56),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6710 u128 128),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2693 116),Z7676,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3713⟩,⟨⟨(R u116 Z1028 116),Z5176,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R (R Z6862 u104 104) u128 128),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,(R (R Z2909 u104 104) u128 128),(R Z3984 u8 8)⟩⟩,⟨⟨⟨Z188,Z4388,Z188,Z188⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5954,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2317 101),(R (R Z7205 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u94 Z3202 94)⟩,⟨⟨Z644,Z4668,Z644,Z644⟩,⟨(R u94 Z1535 94),Z6245,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2560,(R Z7504 u104 104),Z2560,Z2560⟩,Z3508⟩,⟨⟨Z892,(R Z4903 u8 8),Z892,Z892⟩,⟨(R Z1788 u39 39),(R (R Z6754 u10 10) u74 74),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7756,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3763⟩,⟨⟨Z1108,(R Z5369 u56 56),Z1108,Z1108⟩,⟨Z2134,(R (R Z6911 u10 10) u74 74),Z2134,Z2134⟩,(R u121 Z2945 121),(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4472,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u91 Z1378 91),(R Z5998 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2376,(R (R (R Z7249 u10 10) u74 74) u104 104),Z2376,Z2376⟩,Z3263⟩,⟨⟨(R u80 Z712 80),Z4728,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u94 Z1551 94),Z6454,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2584,(R Z7538 u128 128),Z2584,Z2584⟩,Z3579⟩,⟨⟨Z926,Z5054,Z926,Z926⟩,⟨(R u108 Z1853 108),Z6794,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2790,(R Z7790 u128 128),Z2790,Z2790⟩,Z3818⟩,⟨⟨(R u94 Z1138 94),Z5462,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u108 Z2198 108),Z6953,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z2977 121),Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4173 u56 56),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1155,Z5507,Z1155,Z1155⟩,⟨Z2207,Z6973,Z2207,Z2207⟩,(R u121 Z2982 121)⟩,⟨⟨(R u71 Z336 71),(R Z4500 u56 56),(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R u91 Z1383 91),(R (R Z6034 u10 10) u74 74),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2381,(R (R (R Z7256 u10 10) u74 74) u128 128),Z2381,Z2381⟩,Z3271⟩,⟨⟨(R (R Z749 u7 7) u16 16),(R Z4755 u8 8),(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨(R u27 Z1559 27),Z6476,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2594,(R (R Z7545 u104 104) u128 128),Z2594,Z2594⟩,Z3613⟩,⟨⟨Z933,Z5081,Z933,Z933⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6801,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2800,(R Z7809 u104 104),Z2800,Z2800⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4252,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1201,(R Z5748 u56 56),Z1201,Z1201⟩,⟨(R u108 Z2264 108),(R Z7008 u128 128),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z447 65),Z4564,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1401 27),Z6084,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2427,(R (R Z7284 u10 10) u74 74),Z2427,Z2427⟩,Z3341⟩,⟨⟨(R u80 Z809 80),(R Z4812 u8 8),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u94 (R u80 Z1635 80) 94),(R Z6598 u128 128),(R u94 (R u80 Z1635 80) 94),(R u94 (R u80 Z1635 80) 94)⟩,⟨(R u116 Z2679 116),(R Z7652 u104 104),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3665⟩,⟨⟨Z1001,(R Z5144 u56 56),Z1001,Z1001⟩,⟨(R u101 Z1937 101),(R Z6847 u128 128),(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2850,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4328,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1247,(R Z5847 u56 56),Z1247,Z1247⟩,⟨(R u37 Z2285 37),(R (R Z7174 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3158⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4624,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u94 (R u85 Z1481 85) 94),(R (R Z6186 u10 10) u74 74),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z7354 u104 104),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3439⟩,⟨⟨(R u80 Z826 80),(R (R Z4885 u8 8) u56 56),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R Z1735 u38 38),Z6721,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2698 116),Z7735,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3722⟩,⟨⟨(R u116 Z1035 116),Z5190,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u57 Z2067 57),Z6876,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2931 121),(R Z4008 u8 8)⟩⟩,⟨⟨⟨Z193,Z4428,Z193,Z193⟩,⟨Z1307,Z5974,Z1307,Z1307⟩,⟨Z2335,(R (R Z7212 u10 10) u74 74),Z2335,Z2335⟩,Z3219⟩,⟨⟨(R Z670 u69 69),Z4688,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u94 Z1540 94),Z6366,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u116 Z2570 116),(R Z7523 u104 104),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3550⟩,⟨⟨Z903,Z4981,Z903,Z903⟩,⟨Z1814,(R (R Z6761 u10 10) u74 74),Z1814,Z1814⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7768 u128 128),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3784⟩,⟨⟨(R u85 Z1124 85),Z5401,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u108 Z2154 108),Z6918,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 Z2950 57),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4184,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R u71 Z1177 71) 85),Z5569,(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R u108 Z2252 108),Z6992,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z4516,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u91 Z1388 91),Z6045,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2389,(R (R Z7262 u10 10) u74 74),Z2389,Z2389⟩,Z3280⟩,⟨⟨(R u80 Z754 80),(R (R Z4764 u8 8) u56 56),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u27 Z1572 27),Z6546,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2618 u52 52),(R Z7556 u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3620⟩,⟨⟨(R u27 Z941 27),Z5087,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1889 101),Z6819,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2804,(R (R Z7817 u104 104) u128 128),Z2804,Z2804⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4272,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1212,Z5752,Z1212,Z1212⟩,⟨(R u108 Z2268 108),(R Z7014 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u27 Z531 27),(R Z4576 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1422 91),Z6092,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2432,(R (R (R Z7292 u10 10) u74 74) u128 128),Z2432,Z2432⟩,Z3359⟩,⟨⟨(R u80 Z814 80),(R Z4837 u8 8),(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R u94 (R u80 Z1646 80) 94),(R Z6612 u104 104),(R u94 (R u80 Z1646 80) 94),(R u94 (R u80 Z1646 80) 94)⟩,⟨(R u116 Z2685 116),Z7658,(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3689⟩,⟨⟨(R Z1013 u52 52),Z5150,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1941 101),Z6853,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2856,Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4348,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1251,Z5851,Z1251,Z1251⟩,⟨(R u37 Z2296 37),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3172⟩,⟨⟨(R u80 Z608 80),Z4644,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u94 Z1527 94),(R (R (R Z6201 u10 10) u74 74) u104 104),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u121 Z2516 121),(R Z7371 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3463⟩,⟨⟨(R Z852 u21 21),(R Z4893 u8 8),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1760,Z6726,Z1760,Z1760⟩,⟨(R u37 Z2708 37),(R Z7740 u128 128),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3747⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R Z5273 u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u121 Z2096 121),(R Z6883 u128 128),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2935 121),(R Z4024 u8 8)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4444,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R (R Z1332 u10 10) u30 30),Z5984,(R (R Z1332 u10 10) u30 30),(R (R Z1332 u10 10) u30 30)⟩,⟨Z2345,(R (R (R Z7230 u10 10) u74 74) u104 104),Z2345,Z2345⟩,Z3252⟩,⟨⟨(R (R (R Z694 u10 10) u16 16) u30 30),Z4704,(R (R (R Z694 u10 10) u16 16) u30 30),(R (R (R Z694 u10 10) u16 16) u30 30)⟩,⟨(R u94 Z1544 94),Z6379,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2577,Z7529,Z2577,Z2577⟩,Z3568⟩,⟨⟨Z909,Z5010,Z909,Z909⟩,⟨Z1819,Z6767,Z1819,Z1819⟩,⟨Z2771,(R Z7774 u104 104),Z2771,Z2771⟩,Z3792⟩,⟨⟨(R u85 Z1128 85),(R Z5414 u56 56),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R Z2168 u74 74),Z6927,(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u57 Z2954 57),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4212,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1184 71),Z5710,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u108 Z2256 108),Z6998,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u71 Z382 71),Z4532,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u91 Z1393 91),Z6056,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2401,(R (R (R Z7267 u10 10) u74 74) u104 104),Z2401,Z2401⟩,(R Z3289 u56 56)⟩,⟨⟨(R u80 Z760 80),(R Z4774 u8 8),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1596 91),(R Z6570 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2627 116),Z7564,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3637⟩,⟨⟨(R u91 Z967 91),Z5113,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1894 101),Z6824,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2827 u39 39) u56 56),(R Z7842 u128 128),(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4288,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5773,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2272 108),Z7025,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z555 91),Z4592,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1428 91),Z6096,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2437,Z7314,Z2437,Z2437⟩,Z3376⟩,⟨⟨(R u80 Z818 80),(R Z4857 u8 8),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6628 u104 104) u128 128),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2690 116),(R Z7665 u104 104),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3694⟩,⟨⟨(R u116 Z1022 116),Z5163,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z6858 u104 104),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,Z2889,Z3930⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4368,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5871 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2311 101),(R (R Z7186 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u94 Z3193 94)⟩,⟨⟨Z630,(R Z4657 u56 56),Z630,Z630⟩,⟨(R u94 Z1532 94),(R (R Z6212 u10 10) u74 74),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2547,(R Z7387 u128 128),Z2547,Z2547⟩,Z3491⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4900 u8 8) u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1773,(R (R Z6748 u10 10) u74 74),Z1773,Z1773⟩,⟨(R u101 Z2729 101),(R Z7746 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3754⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z5351,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z2112,(R (R Z6907 u10 10) u74 74),Z2112,Z2112⟩,(R u121 Z2941 121),(R (R Z4036 u8 8) u56 56)⟩⟩,⟨⟨⟨Z293,Z4460,Z293,Z293⟩,⟨(R u27 Z1364 27),Z5993,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2353 u38 38),(R (R Z7236 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u94 Z705 94),(R Z4717 u56 56),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1548 94),(R Z6398 u128 128),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u116 Z2581 116),Z7534,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3574⟩,⟨⟨Z920,Z5041,Z920,Z920⟩,⟨(R u108 Z1846 108),Z6773,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2778 u38 38),Z7785,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3813⟩,⟨⟨(R u94 Z1132 94),Z5429,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R Z2194 u44 44),Z6947,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z2974 121),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4232,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1189 85),Z5735,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2260 108),Z7003,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R u80 Z393 80),Z4548,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u27 Z1397 27),Z6068,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2407 u39 39),(R (R Z7278 u10 10) u74 74),(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3327⟩,⟨⟨(R u80 Z805 80),(R Z4803 u8 8),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1615,Z6580,Z1615,Z1615⟩,⟨(R u116 Z2674 116),(R Z7644 u104 104),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3644⟩,⟨⟨(R u91 Z980 91),(R Z5134 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1899 101),Z6842,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2837,Z3863⟩⟩,⟨⟨⟨Z88,Z4304,Z88,Z88⟩,⟨Z1242,Z5787,Z1242,Z1242⟩,⟨Z2276,(R Z7030 u128 128),Z2276,Z2276⟩,(R u121 Z3143 121)⟩,⟨⟨Z565,(R Z4608 u56 56),Z565,Z565⟩,⟨(R (R Z1469 u21 21) u30 30),(R (R Z6170 u10 10) u74 74),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z7335 u104 104),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3408⟩,⟨⟨(R u80 Z822 80),(R Z4865 u8 8),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6714 u10 10) u74 74),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2694 116),Z7679,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3715⟩,⟨⟨(R u116 Z1030 116),Z5177,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R (R Z2032 u38 38) u39 39) u56 56),Z6869,(R (R (R Z2032 u38 38) u39 39) u56 56),(R (R (R Z2032 u38 38) u39 39) u56 56)⟩,(R u57 Z2915 57),(R Z3992 u8 8)⟩⟩,⟨⟨⟨Z189,Z4396,Z189,Z189⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5956,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2320 101),(R (R Z7206 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u94 Z3203 94)⟩,⟨⟨(R Z665 u69 69),Z4672,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u94 Z1536 94),(R Z6262 u104 104),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2562 u52 52),Z7506,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3512⟩,⟨⟨Z894,Z4910,Z894,Z894⟩,⟨(R Z1791 u39 39),(R (R Z6755 u10 10) u74 74),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u101 Z2738 101),(R Z7758 u128 128),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3775⟩,⟨⟨Z1111,Z5371,Z1111,Z1111⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z6912 u10 10) u74 74),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,Z2946,Z4052⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4476,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u91 Z1379 91),(R Z6000 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2377,(R (R Z7251 u10 10) u74 74),Z2377,Z2377⟩,Z3265⟩,⟨⟨(R u94 (R u80 Z713 80) 94),Z4732,(R u94 (R u80 Z713 80) 94),(R u94 (R u80 Z713 80) 94)⟩,⟨(R u94 Z1552 94),Z6456,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2585,(R Z7540 u104 104),Z2585,Z2585⟩,Z3589⟩,⟨⟨Z929,Z5055,Z929,Z929⟩,⟨(R u116 Z1854 116),Z6796,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2792,(R Z7796 u128 128),Z2792,Z2792⟩,Z3820⟩,⟨⟨(R u94 Z1139 94),Z5463,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u108 Z2200 108),Z6954,(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u121 Z2978 121),Z4148⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24801 ok24801)
