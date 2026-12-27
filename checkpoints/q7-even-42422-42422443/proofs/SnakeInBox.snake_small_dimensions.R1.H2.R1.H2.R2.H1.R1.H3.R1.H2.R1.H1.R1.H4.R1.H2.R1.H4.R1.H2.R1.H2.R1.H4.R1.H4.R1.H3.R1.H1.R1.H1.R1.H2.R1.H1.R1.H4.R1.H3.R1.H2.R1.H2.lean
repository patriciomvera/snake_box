import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s19373 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12617932860) (lf 57349) (lf 57349)) (node (lf 2751766537) (lf 8781713118765142343716) (lf 2751766537) (lf 2751766537)) (lf 16711852233) (lf 3195173)) (node (node (lf 221195) (lf 999873890375516168) (lf 221195) (lf 221195)) (node (lf 466967) (lf 8781641085360360095824) (lf 466967) (lf 466967)) (lf 1892455) (lf 3506533)) (node (node (lf 14429642899) (lf 8191345237617185357836) (lf 14429642899) (lf 14429642899)) (lf 9298010295745849426076) (lf 16712114357) (lf 1116978477548699676)) (node (node (lf 12819095707) (lf 8117450179329202356244) (lf 12819095707) (lf 12819095707)) (lf 876623) (lf 9408965512754617893054) (lf 1144019866924875840))) (node (node (node (lf 1335431) (lf 1062963868517138483) (lf 1335431) (lf 1335431)) (node (lf 130304812884133) (lf 17180917802) (lf 130304812884133) (lf 130304812884133)) (lf 53332555767837) (lf 3350935)) (node (node (lf 1171597) (lf 8191345235418162102280) (lf 1171597) (lf 1171597)) (node (lf 4362543129) (lf 130856782774366) (lf 4362543129) (lf 4362543129)) (lf 109412288176133265261609002) (lf 3252619)) (node (node (lf 1253525) (lf 9445399576558056931342) (lf 1253525) (lf 1253525)) (lf 17114325151) (lf 2039929) (lf 6641611585233067819048)) (node (node (lf 1581213) (lf 9445732846229017837588) (lf 1581213) (lf 1581213)) (lf 5436465223) (lf 8657838145) (lf 693629112828510216))) (node (node (node (lf 11074084997) (lf 15972810803) (lf 11074084997) (lf 11074084997)) (node (lf 130854635823270) (lf 114362363281476) (lf 130854635823270) (lf 130854635823270)) (lf 105784551419033653416149022) (lf 3260747)) (node (node (lf 14161207443) (lf 5682263784414951669772) (lf 14161207443) (lf 14161207443)) (lf 67624059232283) (lf 139654017630382) (lf 774706007795548188)) (node (node (lf 102265051635858) (lf 7674728318260832927758) (lf 102265051635858) (lf 102265051635858)) (lf 1613893) (lf 70926889492573) (lf 1135009372222488634)) (node (node (lf 10773348921001831055364) (lf 8707745992987516633114) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 14430150867) (lf 3514795) (lf 81367283351572))) (node (node (node (lf 13355786375) (lf 8117233999950018412552) (lf 13355786375) (lf 13355786375)) (node (lf 93091568025198314593337380) (lf 8117504250012521594950) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 15504023779) (lf 3178845)) (node (node (lf 6641530511650192507012) (lf 103363488743436) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 68723570860061) (lf 2023603) (lf 7379508363183486566428)) (node (node (lf 103914386186389) (lf 140747018862606) (lf 103914386186389) (lf 103914386186389)) (lf 117661167575174) (lf 139104664527037) (lf 9298023803242437673012)) (node (node (lf 8412526037914533249156) (lf 130852219371546) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 16443416725) (lf 3326223) (lf 1112503467505221658)))) (node (node (node (node (lf 90119) (lf 936857586157355078) (lf 90119) (lf 90119)) (node (lf 101716168319113) (lf 13288128554) (lf 101716168319113) (lf 101716168319113)) (lf 136353804779672) (lf 3309867)) (node (node (lf 147335430619140) (lf 103363220307976) (lf 147335430619140) (lf 147335430619140)) (node (lf 1515687) (lf 8781650092559614853200) (lf 1515687) (lf 1515687)) (lf 131407143297191) (lf 3457383)) (node (node (lf 7895918115861830975622) (lf 122055186694156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8523358271) (lf 16443547861) (lf 9298275991627431346204)) (node (node (lf 12819095695) (lf 108861583835156) (lf 12819095695) (lf 12819095695)) (lf 876635) (lf 70927023841345) (lf 954873078608461896))) (node (node (node (lf 872488965) (lf 1071971072536854608) (lf 872488965) (lf 872488965)) (node (lf 129754989961356) (lf 108864268189756) (lf 129754989961356) (lf 129754989961356)) (lf 12839366271999406669852) (lf 3178821)) (node (node (lf 1712269) (lf 9445723832432693313544) (lf 1712269) (lf 1712269)) (node (lf 12953526453) (lf 140753461313646) (lf 12953526453) (lf 12953526453)) (lf 1639378441399517284) (lf 3219847)) (node (node (lf 1253513) (lf 7674539167076483022862) (lf 1253513) (lf 1253513)) (lf 11806492703664705601592) (lf 16712114361) (lf 7822320299542938452008)) (node (node (lf 2617548835) (lf 8781713109969049321492) (lf 2617548835) (lf 2617548835)) (lf 6375989319) (lf 141304291885304) (lf 12013600776))) (node (node (node (lf 13221666949) (lf 9445363544462503018504) (lf 13221666949) (lf 13221666949)) (node (lf 167130062766120) (lf 120959433146436) (lf 167130062766120) (lf 167130062766120)) (lf 17047478430) (lf 3211601)) (node (node (lf 46730922074131) (lf 81373255860236) (lf 46730922074131) (lf 46730922074131)) (lf 138001394393243) (lf 1056879) (lf 774711505353768988)) (node (node (lf 33537051025429) (lf 7674737325460087685134) (lf 33537051025429) (lf 33537051025429)) (lf 11953940559313576148996) (lf 114852675792889672658419772) (lf 1135012670757371968)) (node (node (lf 125905424130211) (lf 8117504225823265783834) (lf 125905424130211) (lf 125905424130211)) (lf 1744981) (lf 3227913) (lf 936847138716516372))) (node (node (node (lf 13355901063) (lf 693629112224530440) (lf 13355901063) (lf 13355901063)) (node (lf 103916265447573) (lf 8781587036667273412678) (lf 103916265447573) (lf 103916265447573)) (lf 59930162520133) (lf 3162463)) (node (node (lf 7822230220957683957892) (lf 9445615748240659480588) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11658630518499585720348) (lf 1859795) (lf 7379535384781250838556)) (node (node (lf 12684861581) (lf 8117261028144852451348) (lf 12684861581) (lf 12684861581)) (lf 44535120453701) (lf 2089087) (lf 9371846808334429126708)) (node (node (lf 6912548903) (lf 103365099356196) (lf 6912548903) (lf 6912548903)) (lf 14967038163) (lf 3375385) (lf 90163376373796)))) (node (node (node (node (lf 286739) (lf 990906273405468723) (lf 286739) (lf 286739)) (node (lf 101166412513416) (lf 1062963868517138474) (lf 101166412513416) (lf 101166412513416)) (lf 8255152219) (lf 3359031)) (node (node (lf 43433863667727) (lf 107761266884616) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466519) (lf 8781713142954398154832) (lf 1466519) (lf 1466519)) (lf 9076870067985174806694) (lf 3285391)) (node (node (lf 1261038683667218452) (lf 140746884644876) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 12953575611) (lf 991351) (lf 94568603975710)) (node (node (lf 122606218043535) (lf 114359142055956) (lf 122606218043535) (lf 122606218043535)) (lf 1941713) (lf 8658067577) (lf 1026937269984690260))) (node (node (node (lf 1409392645) (lf 1153042459476590643) (lf 1409392645) (lf 1409392645)) (node (lf 7449468971) (lf 8781641074365243818044) (lf 7449468971) (lf 7449468971)) (lf 138553297895580) (lf 3293509)) (node (node (lf 1812111379) (lf 129751499767816) (lf 1812111379) (lf 1812111379)) (lf 12953526441) (lf 138554371768492) (lf 3383707)) (node (node (lf 85232590831888008332066826) (lf 7305649321597894688782) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 12953559225) (lf 8389615675) (lf 1026913080728879144)) (node (node (lf 87650737709102135901454371) (lf 990876586591207450) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 6375989263) (lf 141304157634752) (lf 1112503466565697548))) (node (node (node (lf 1006706695) (lf 639585916695986184) (lf 1006706695) (lf 1006706695)) (node (lf 417827) (lf 122058944790596) (lf 417827) (lf 417827)) (lf 70925010329681) (lf 3162451)) (node (node (lf 83418980840616371454885892) (lf 7674539165976971395084) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1126003273486450842) (lf 1056849) (lf 8412471988117571960860)) (node (node (lf 51131384569883) (lf 8707800029585975410702) (lf 51131384569883) (lf 51131384569883)) (lf 1630279) (lf 139105067180221) (lf 136350985551968)) (node (node (lf 95119098552453) (lf 120956614574106) (lf 95119098552453) (lf 95119098552453)) (lf 51132995510293) (lf 3244301) (lf 12013699092))) (node (node (node (lf 9740205143286557491204) (lf 8707556831907562078216) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103915996881045) (lf 122059079008326) (lf 103915996881045) (lf 103915996881045)) (lf 130307497681061) (lf 3408225)) (node (node (lf 1677910023) (lf 108861046964236) (lf 1677910023) (lf 1677910023)) (lf 106115557187765) (lf 8121131093) (lf 9298023790048298139676)) (node (node (lf 1302559) (lf 7231862348601457147924) (lf 1302559) (lf 1302559)) (lf 1477224663142154248) (lf 141304358887647) (lf 9298059835337991585850)) (node (node (lf 11745435815) (lf 114360215797796) (lf 11745435815) (lf 11745435815)) (lf 14430036119) (lf 3162395) (lf 11006828580)))) (node (node (node (node (lf 1106053) (lf 13959299123) (lf 1106053) (lf 1106053)) (node (lf 10994736874783047434250) (lf 1071977664975962154) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 8255135771) (lf 3522871)) (node (node (lf 9961593105864873598986) (lf 8781541966586139164680) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 9076653869361316282518) (lf 130856648556636) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 8255299691) (lf 3424627)) (node (node (lf 10268893321) (lf 7674512145478718750734) (lf 10268893321) (lf 10268893321)) (lf 12819325087) (lf 2040055) (lf 9298023791147809767454)) (node (node (lf 12953313437) (lf 8707854076080038838292) (lf 12953313437) (lf 12953313437)) (lf 1613965) (lf 8658067521) (lf 1135043453861691488))) (node (node (node (lf 4630683653) (lf 15838576691) (lf 4630683653) (lf 4630683653)) (node (lf 61026049810447) (lf 7674737355146901635140) (lf 61026049810447) (lf 61026049810447)) (lf 53332689936415) (lf 3227975)) (node (node (lf 10134659219) (lf 9445795890026731372552) (lf 10134659219) (lf 10134659219)) (lf 9150449853405299277976) (lf 140203773452463) (lf 1135001674298916888)) (node (node (lf 102814874558611) (lf 846754799298101262) (lf 102814874558611) (lf 102814874558611)) (lf 1153027620231151800) (lf 17114816699) (lf 98967590010932)) (node (node (lf 1351717) (lf 8781496940485470027802) (lf 1351717) (lf 1351717)) (lf 1513262256791076936) (lf 3252619) (lf 9529876494))) (node (node (node (lf 4764852231) (lf 78074452492296) (lf 4764852231) (lf 4764852231)) (node (lf 1466531) (lf 130855037943876) (lf 1466531) (lf 1466531)) (lf 6913040483) (lf 3408215)) (node (node (lf 117110136283283) (lf 90169349013516) (lf 117110136283283) (lf 117110136283283)) (lf 35738222026781) (lf 2007267) (lf 900814493943660572)) (node (node (lf 51131384569869) (lf 8707854072781503954958) (lf 51131384569869) (lf 51131384569869)) (lf 98531217821732469624815622) (lf 141304224653533) (lf 7379535397975390371892)) (node (node (lf 125906229436549) (lf 122056126218266) (lf 125906229436549) (lf 125906229436549)) (lf 14295916693) (lf 3162383) (lf 84665818234906))) (node (node (node (lf 13490266249) (lf 8707601867903835865096) (lf 13490266249) (lf 13490266249)) (node (lf 9002857885867424759972) (lf 140750776959046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 134705543946405) (lf 3539297)) (node (node (lf 10268893331) (lf 114358605185036) (lf 10268893331) (lf 10268893331)) (lf 139100905971869) (lf 7852564565) (lf 8412670146501176623132)) (node (node (lf 10551960982613777399830) (lf 1071938082556952596) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 13490512009) (lf 140204578824383) (lf 9298113881832055013440)) (node (node (lf 15503515783) (lf 122056797306916) (lf 15503515783) (lf 15503515783)) (lf 16711868629) (lf 3359007) (lf 122052099334186))))) (node (node (node (node (node (lf 90117) (lf 936856486645727300) (lf 90117) (lf 90117)) (node (lf 31338833158153) (lf 936856480001851434) (lf 31338833158153) (lf 31338833158153)) (lf 14295834777) (lf 3309861)) (node (node (lf 352267) (lf 9127149576) (lf 352267) (lf 352267)) (node (lf 93696104730989123072213014) (lf 9445723872015111913552) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 13208400242012121219110) (lf 3359079)) (node (node (lf 10671546503) (lf 120955675049996) (lf 10671546503) (lf 10671546503)) (lf 9298023808193998979228) (lf 16980549861) (lf 1134992876326617116)) (node (node (lf 14966579355) (lf 107762072190996) (lf 14966579355) (lf 14966579355)) (lf 647179) (lf 2105473) (lf 9298276011418640646208))) (node (node (node (lf 1335443) (lf 1062963873282097232) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 7305793462074738245692) (lf 130303739076749) (lf 130303739076749)) (lf 68725987057693) (lf 3375425)) (node (node (lf 1171593) (lf 120955406614536) (lf 1171593) (lf 1171593)) (node (lf 8120705081) (lf 140752387571806) (lf 8120705081) (lf 8120705081)) (lf 1941613) (lf 3424633)) (node (node (lf 101715094446217) (lf 6051225688587089690638) (lf 101715094446217) (lf 101715094446217)) (lf 1581121) (lf 13872528070710259515448) (lf 6862972514117985091624)) (node (node (lf 1581209) (lf 129752305074196) (lf 1581209) (lf 1581209)) (lf 6376005711) (lf 141304359002361) (lf 74770213584904))) (node (node (node (lf 10000375941) (lf 15972884590) (lf 10000375941) (lf 10000375941)) (node (lf 385065) (lf 8781587035567761784900) (lf 385065) (lf 385065)) (lf 105785658228184424664121374) (lf 3293515)) (node (node (lf 14161240211) (lf 7231790286609372577804) (lf 14161240211) (lf 14161240211)) (lf 34638576050203) (lf 139654017630382) (lf 7895918118056491204636)) (node (node (lf 102265185853586) (lf 107761669537806) (lf 102265185853586) (lf 102265185853586)) (lf 55531042054213) (lf 70926889361469) (lf 900825490133680192)) (node (node (lf 10773348927599102173188) (lf 9445615755937240875034) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 14295916691) (lf 3383707) (lf 846758097833058324))) (node (node (node (lf 10134610055) (lf 81372987424776) (lf 10134610055) (lf 10134610055)) (node (lf 93091568025198314593337364) (lf 8191291226307494019142) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15504007331) (lf 3195229)) (node (node (lf 7822122132367603810436) (lf 7674728317161321299980) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35738221977629) (lf 2056419) (lf 9150395794262824747036)) (node (node (lf 10537312397) (lf 6936669407425293664276) (lf 10537312397) (lf 10537312397)) (lf 126457260597382) (lf 139104127525053) (lf 7822320306140008218676)) (node (node (lf 8412526040113556504708) (lf 140747824168986) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9003002017000365523092) (lf 3391763) (lf 990876586591281178)))) (node (node (node (node (lf 155655) (lf 990900781685899334) (lf 155655) (lf 155655)) (node (lf 828755251310133384) (lf 1071965570347876394) (lf 828755251310133384) (lf 828755251310133384)) (lf 136353670561944) (lf 3326251)) (node (node (lf 147336437276682) (lf 7674728314962298044424) (lf 147336437276682) (lf 147336437276682)) (node (lf 1515671) (lf 129756331606096) (lf 1515671) (lf 1515671)) (lf 1108016365720846502) (lf 3539303)) (node (node (lf 1253401) (lf 9445732841830971326476) (lf 1253401) (lf 1253401)) (lf 4228341791) (lf 16443547829) (lf 7379454321087469649950)) (node (node (lf 14966579343) (lf 8781541973183208931348) (lf 14966579343) (lf 14966579343)) (lf 12175328519692063621130) (lf 8658083961) (lf 9298113886230101524552))) (node (node (node (lf 1409359877) (lf 1071971068510322768) (lf 1409359877) (lf 1409359877)) (node (lf 1062952877763625100) (lf 114361826410556) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 12839492374438441861148) (lf 3195205)) (node (node (lf 1712265) (lf 122054918258696) (lf 1712265) (lf 1712265)) (lf 12416622761) (lf 16980484325) (lf 3416479)) (node (node (lf 1515673) (lf 84671925010446) (lf 1515673) (lf 1515673)) (lf 12953575613) (lf 17249018041) (lf 900812290893873192)) (node (node (lf 2885984291) (lf 9445795896623801139220) (lf 2885984291) (lf 2885984291)) (lf 7449731143) (lf 1157564759124410560) (lf 16577003528))) (node (node (node (lf 13221798021) (lf 5460875831733246869512) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 8707854102468317904964) (lf 1466419) (lf 1466419)) (lf 139652943757470) (lf 3244369)) (node (node (lf 46731190542357) (lf 9445399575458545303564) (lf 46731190542357) (lf 46731190542357)) (lf 138001528610971) (lf 909393) (lf 6641584557038233780252)) (node (node (lf 51129237069845) (lf 108861181181966) (lf 51129237069845) (lf 51129237069845)) (lf 11953940565910645915652) (lf 141304224768237) (lf 1144019870012129344)) (node (node (lf 99517413499043) (lf 114359544709146) (lf 99517413499043) (lf 99517413499043)) (lf 51132995625029) (lf 3326217) (lf 990873288056397844))) (node (node (node (lf 13356032135) (lf 7231817306008113594376) (lf 13356032135) (lf 13356032135)) (node (lf 101716973625493) (lf 9445669823322025230406) (lf 101716973625493) (lf 101716973625493)) (lf 64328745918533) (lf 3211615)) (node (node (lf 7822230220957885309060) (lf 7674737324360576057356) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11658900736126696767516) (lf 1859763) (lf 9297996768450533867548)) (node (node (lf 14832607389) (lf 84672327663636) (lf 14832607389) (lf 14832607389)) (lf 40136939708425) (lf 115457138711704186634616894) (lf 1135006070466150452)) (node (node (lf 6912532515) (lf 107763145932836) (lf 6912532515) (lf 6912532515)) (lf 14430134471) (lf 3408153) (lf 990882084149420068)))) (node (node (node (node (lf 548883) (lf 990906279244038224) (lf 548883) (lf 548883)) (node (lf 101166412497032) (lf 1071971067906097194) (lf 101166412497032) (lf 101166412497032)) (lf 6241869851) (lf 3408183)) (node (node (lf 9961448981879698046982) (lf 8707745983091911983112) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1564839) (lf 9445795929609149972560) (lf 1564839) (lf 1564839)) (lf 7449976939) (lf 3482023)) (node (node (lf 10268893333) (lf 6051198666989325418510) (lf 10268893333) (lf 10268893333)) (lf 12953575599) (lf 1040503) (lf 1135001674701570078)) (node (node (lf 122608365592719) (lf 8781587009179482718228) (lf 122608365592719) (lf 122608365592719)) (lf 1712269) (lf 70926889590881) (lf 9298185950421209350228))) (node (node (node (lf 2483134469) (lf 14898937907) (lf 2483134469) (lf 2483134469)) (node (lf 3154436111) (lf 122058407919676) (lf 3154436111) (lf 3154436111)) (lf 1826911) (lf 3342661)) (node (node (lf 1812127763) (lf 130851011411976) (lf 1812127763) (lf 1812127763)) (lf 16711688377) (lf 1957999) (lf 85768349646859)) (node (node (lf 85232590957989897477251082) (lf 8191093037137563779086) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 141300197728441) (lf 8255266875) (lf 837768498280611892)) (node (node (lf 11208532131) (lf 10335109146) (lf 11208532131) (lf 11208532131)) (lf 7449731087) (lf 3162371) (lf 9395658764))) (node (node (node (lf 1543577607) (lf 6936615357632695353352) (lf 1543577607) (lf 1543577607)) (node (lf 417811) (lf 8707863109667572662340) (lf 417811) (lf 417811)) (lf 70925010313297) (lf 3391829)) (node (node (lf 99516071190675) (lf 8117261023746805940236) (lf 99516071190675) (lf 99516071190675)) (lf 1126004372998078618) (lf 811091) (lf 810742501396086812)) (node (node (lf 33537050976269) (lf 8781587005880947834894) (lf 33537050976269) (lf 33537050976269)) (lf 98531217821735768226848834) (lf 141304224719085) (lf 138550008840288)) (node (node (lf 125905692598437) (lf 8707854079378573721626) (lf 125905692598437) (lf 125905692598437)) (lf 64327135043605) (lf 3260685) (lf 9933086740))) (node (node (node (lf 9740205152082650513412) (lf 9445426594857286320136) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702859460773) (lf 8707863110767084290118) (lf 134702859460773) (lf 134702859460773)) (lf 125909316706469) (lf 3440993)) (node (node (lf 5838675991) (lf 8707754992490189996044) (lf 5838675991) (lf 5838675991)) (lf 106115557138589) (lf 8121131061) (lf 7822320292945868685340)) (node (node (lf 52228882915343) (lf 90169885884436) (lf 52228882915343) (lf 52228882915343)) (lf 13490512069) (lf 141304358887615) (lf 1135009369001033786)) (node (node (lf 15503532199) (lf 8781587017975575740452) (lf 15503532199) (lf 15503532199)) (lf 122609976631495) (lf 3195163) (lf 16577232932)))) (node (node (node (node (lf 1204357) (lf 13960110160) (lf 1204357) (lf 1204357)) (node (lf 10994736881380318601226) (lf 14898937898) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 1810525) (lf 3178813)) (node (node (lf 11745222791) (lf 114358336749576) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 140752253354076) (lf 1515577) (lf 1515577)) (lf 7449960491) (lf 3473779)) (node (node (lf 1253527) (lf 8191020979543525720078) (lf 1253527) (lf 1253527)) (lf 17114325179) (lf 2089207) (lf 1134993975838244894)) (node (node (lf 1302681) (lf 9445723839029763080212) (lf 1302681) (lf 1302681)) (lf 1941725) (lf 70926889394241) (lf 1144050653250650208))) (node (node (node (lf 4630814725) (lf 15839158380) (lf 4630814725) (lf 4630814725)) (node (lf 131403384938639) (lf 108864805060676) (lf 131403384938639) (lf 131403384938639)) (lf 69825498701855) (lf 3375433)) (node (node (lf 10403094675) (lf 7305550241306580729868) (lf 10403094675) (lf 10403094675)) (lf 1531963) (lf 17047609574) (lf 7379562404179991855128)) (node (node (lf 837756402579759250) (lf 936826793187688462) (lf 837756402579759250) (lf 837756402579759250)) (lf 565315) (lf 139654890217658) (lf 1135006073687605300)) (node (node (lf 55528088969251) (lf 7674728324857902694426) (lf 55528088969251) (lf 55528088969251)) (lf 1712329) (lf 3260675) (lf 12013649934))) (node (node (node (lf 9597689991) (lf 8707502788712033533960) (lf 9597689991) (lf 9597689991)) (node (lf 1466515) (lf 140750642741316) (lf 1466515) (lf 1466515)) (lf 7181475939) (lf 3424599)) (node (node (lf 99516339658901) (lf 936825693676060684) (lf 99516339658901) (lf 99516339658901)) (lf 68723839311931) (lf 2007251) (lf 1135001674567352348)) (node (node (lf 10537361557) (lf 122055320911886) (lf 10537361557) (lf 10537361557)) (lf 98531217821735768159698950) (lf 141304224653501) (lf 837768493180338228)) (node (node (lf 6641602578041397330052) (lf 8707863086577828479002) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14832803989) (lf 3211535) (lf 846761396367941658))) (node (node (node (lf 7379454317793297612932) (lf 882780298319052808) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 9002857885867424759956) (lf 8781713137456840015942) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1099008066820260036) (lf 3375461)) (node (node (lf 10671562903) (lf 8707800028486463782924) (lf 10671562903) (lf 10671562903)) (lf 9298023808194401697964) (lf 7852564533) (lf 963856088607408156)) (node (node (lf 10551960982613777367054) (lf 8117414150532183326740) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 14027399365) (lf 140203773386943) (lf 9371900858127027437632)) (node (node (lf 1384489) (lf 129753378816036) (lf 1384489) (lf 1384489)) (lf 14430150809) (lf 3440927) (lf 417834))))) (node (node (node (node (node (lf 155653) (lf 1112503470323793988) (lf 155653) (lf 155653)) (node (lf 3825541129) (lf 13153894442) (lf 3825541129) (lf 3825541129)) (lf 117661972889752) (lf 3162411)) (node (node (lf 1155085) (lf 1062924286098227208) (lf 1155085) (lf 1155085)) (node (lf 1515699) (lf 122059750096976) (lf 1515699) (lf 1515699)) (lf 131407143526599) (lf 3408231)) (node (node (lf 14429708439) (lf 8781641047976964751372) (lf 14429708439) (lf 14429708439)) (lf 4362592315) (lf 16980549845) (lf 1144000075715575836)) (node (node (lf 10671546511) (lf 8707745989688981749780) (lf 10671546511) (lf 10671546511)) (lf 745539) (lf 8658083965) (lf 9372062987713613070400))) (node (node (node (lf 89070240841860) (lf 1062963869255565392) (lf 89070240841860) (lf 89070240841860)) (node (lf 130304812884109) (lf 107764756545596) (lf 130304812884109) (lf 130304812884109)) (lf 68725718556701) (lf 3522881)) (node (node (lf 1712271) (lf 8707854069482969071624) (lf 1712271) (lf 1712271)) (node (lf 3825541145) (lf 130857722298476) (lf 3825541145) (lf 3825541145)) (lf 7315742821) (lf 3449251)) (node (node (lf 10268876937) (lf 693632410759413774) (lf 10268876937) (lf 10268876937)) (lf 4362592317) (lf 1693423836756623416) (lf 7379508369780556333096)) (node (node (lf 105563720745112) (lf 130851816718356) (lf 105563720745112) (lf 105563720745112)) (lf 7449747535) (lf 141304359002305) (lf 990866690986631176))) (node (node (node (lf 11074117765) (lf 7305541231908302716936) (lf 11074117765) (lf 11074117765)) (node (lf 532527) (lf 9445669822222513602628) (lf 532527) (lf 532527)) (lf 17047478486) (lf 3342667)) (node (node (lf 7748434236364146507923) (lf 7674512144379207122956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 67623924883483) (lf 7449976913) (lf 711654509474201628)) (node (node (lf 1286173) (lf 8707745986390446866446) (lf 1286173) (lf 1286173)) (lf 11953940565910847266882) (lf 68727329235005) (lf 954868685662224448)) (node (node (lf 95119098552483) (lf 7674737332057157451802) (lf 95119098552483) (lf 95119098552483)) (lf 14430134419) (lf 3178761) (lf 891811142442729492))) (node (node (node (lf 11208351879) (lf 8707529810309797806088) (lf 11208351879) (lf 11208351879)) (node (lf 93091568007182266614972436) (lf 114362497499206) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 126459139874978) (lf 3277149)) (node (node (lf 7822230220957885309074) (lf 8117450174931155845132) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 68723839311925) (lf 2056403) (lf 9297969746852769595420)) (node (node (lf 12684861589) (lf 7231817312605183361044) (lf 12684861589) (lf 12684861589)) (lf 126458200121478) (lf 9445872513900345000124) (lf 900818887963639860)) (node (node (lf 8412526040113757855876) (lf 8781713113267584204826) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1761367) (lf 3227925) (lf 12013748250)))) (node (node (node (node (lf 286727) (lf 13289021510) (lf 286727) (lf 286727)) (node (lf 101166412513444) (lf 990906273405468714) (lf 101166412513444) (lf 101166412513444)) (lf 6376104027) (lf 3309873)) (node (node (lf 1206980094170578948) (lf 8117450172732132589576) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1564851) (lf 130855843250256) (lf 1564851) (lf 1564851)) (lf 1108012517094375590) (lf 3539307)) (node (node (lf 13745439023113) (lf 129751768203276) (lf 13745439023113) (lf 13745439023113)) (lf 4228243487) (lf 16443416757) (lf 810742501530304542)) (node (node (lf 14966841503) (lf 8117504222524730900500) (lf 14966841503) (lf 14966841503)) (lf 1712325) (lf 8658083937) (lf 1135017065582428232))) (node (node (node (lf 2483101701) (lf 14765416540) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 120958896275516) (lf 1433647) (lf 1433647)) (lf 12839492372788973043740) (lf 3227973)) (node (node (lf 114358739894408) (lf 8707863076682223829000) (lf 114358739894408) (lf 114358739894408)) (lf 12416622745) (lf 15906676909) (lf 3539325)) (node (node (lf 1269787) (lf 8707556835206096961550) (lf 1269787) (lf 1269787)) (lf 141300197744829) (lf 1153058410315284664) (lf 9150485872852442087464)) (node (node (lf 6644080675) (lf 90170288537626) (lf 6644080675) (lf 6644080675)) (lf 5302181903) (lf 141304291885248) (lf 1071955126732570632))) (node (node (node (lf 7231862348606289805445) (lf 5682236760618164142088) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 434227) (lf 8781641078763290329156) (lf 434227) (lf 434227)) (lf 53332690051153) (lf 3260753)) (node (node (lf 46732801155093) (lf 7231817308207136849932) (lf 46732801155093) (lf 46732801155093)) (lf 855787295844221082) (lf 1056877) (lf 7379454319987958022172)) (node (node (lf 33537051025421) (lf 8117504219226196017166) (lf 33537051025421) (lf 33537051025421)) (lf 15369674949) (lf 141304224768221) (lf 116559776055380)) (node (node (lf 125906229436579) (lf 8781587012478017601562) (lf 125906229436579) (lf 125906229436579)) (lf 46734814781461) (lf 3178765) (lf 999897533499818004))) (node (node (node (lf 1122313) (lf 8117261021547782684680) (lf 1122313) (lf 1122313)) (node (lf 134702591025317) (lf 120959567364166) (lf 134702591025317) (lf 134702591025317)) (lf 59930162274341) (lf 3318163)) (node (node (lf 1677910035) (lf 8117459182130410602508) (lf 1677910035) (lf 1677910035)) (lf 11658900734477227950108) (lf 9224480056518695862450) (lf 7379562406379015110684)) (node (node (lf 103914386137229) (lf 8707556838504631844884) (lf 103914386137229) (lf 103914386137229)) (lf 44535120453641) (lf 141304358985967) (lf 1144013269855109172)) (node (node (lf 6912598055) (lf 108862657576996) (lf 6912598055) (lf 6912598055)) (lf 14967038151) (lf 3424537) (lf 11006271524)))) (node (node (node (node (lf 548899) (lf 1112510068198965328) (lf 548899) (lf 548899)) (node (lf 58827831861283) (lf 1153035862406725674) (lf 58827831861283) (lf 58827831861283)) (lf 8255168603) (lf 3424567)) (node (node (lf 9961593097067773902854) (lf 8781532959386884407304) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1564823) (lf 122060555403356) (lf 1564823) (lf 1564823)) (lf 7315742763) (lf 3359091)) (node (node (lf 84122774184073) (lf 666610812995141646) (lf 84122774184073) (lf 84122774184073)) (lf 17114341567) (lf 974951) (lf 7379508364282998194206)) (node (node (lf 8191210140077751713934) (lf 9445669795834234535956) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1810629) (lf 70926889590849) (lf 9372081013107238862932))) (node (node (node (lf 4630618117) (lf 14899634270) (lf 4630618117) (lf 4630618117)) (node (lf 4228243471) (lf 129754989428796) (lf 4228243471) (lf 4228243471)) (lf 69825498701911) (lf 3162439)) (node (node (lf 5570256915) (lf 140746616209416) (lf 5570256915) (lf 5570256915)) (lf 12416524441) (lf 7449960551) (lf 7379454317788934766616)) (node (node (lf 85232590957988797898440714) (lf 90169483231246) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 17248559293) (lf 17114833147) (lf 864790096044884020)) (node (node (lf 15235063971) (lf 1071941381091835930) (lf 15235063971) (lf 15235063971)) (lf 1712209) (lf 3195139) (lf 12013633548))) (node (node (node (lf 2617319431) (lf 7231763262812585050120) (lf 2617319431) (lf 2617319431)) (node (lf 1482931) (lf 9445732872617296904260) (lf 1482931) (lf 1482931)) (lf 1585337444088922204) (lf 3490133)) (node (node (lf 99516339626131) (lf 84671790792716) (lf 99516339626131) (lf 99516339626131)) (lf 1548349) (lf 111830139851395718072385586) (lf 837764099160358940)) (node (node (lf 51129237020685) (lf 9445669792535699652622) (lf 51129237020685) (lf 51129237020685)) (lf 98530627489893313900199942) (lf 141304224719069) (lf 139649520484448)) (node (node (lf 125906229469349) (lf 8781641055673546145818) (lf 125906229469349) (lf 125906229469349)) (lf 12544308438262509879316) (lf 3293453) (lf 1153002877057654804))) (node (node (node (lf 9740205152083657170950) (lf 7674584199774221926408) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 134702859460757) (lf 129755660517446) (lf 134702859460757) (lf 134702859460757)) (lf 134706081079461) (lf 3490145)) (node (node (lf 5838659603) (lf 8117504218126684389388) (lf 5838659603) (lf 5838659603)) (lf 139101174472885) (lf 8389566549) (lf 900805693824106524)) (node (node (lf 52228882882575) (lf 936830091722571796) (lf 52228882882575) (lf 52228882882575)) (lf 110514274869385) (lf 141304358756543) (lf 7822320312737077985344)) (node (node (lf 15503515811) (lf 120957285662756) (lf 15503515811) (lf 15503515811)) (lf 9076798001593970114710) (lf 3277083) (lf 114361222430762)))) (node (node (node (node (lf 1335429) (lf 13959618640) (lf 1335429) (lf 1335429)) (node (lf 10994736881380117200906) (lf 15838576682) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 53332555817045) (lf 3277117)) (node (node (lf 11745353871) (lf 8707800026287440527368) (lf 11745353871) (lf 11745353871)) (node (lf 3825639449) (lf 8781713149551467921500) (lf 3825639449) (lf 3825639449)) (lf 7181459499) (lf 3506547)) (node (node (lf 10268876937) (lf 81373390077966) (lf 10268876937) (lf 10268876937)) (lf 12819226783) (lf 2023655) (lf 783720904437121064)) (node (node (lf 1581215) (lf 122055723565076) (lf 1581215) (lf 1581215)) (lf 1810573) (lf 8658034785) (lf 1466487))) (node (node (node (lf 9463472261) (lf 15838666860) (lf 9463472261) (lf 9463472261)) (node (lf 131404458745999) (lf 8117504248913009967172) (lf 131404458745999) (lf 131404458745999)) (lf 69825364418591) (lf 3162443)) (node (node (lf 14161191059) (lf 7674485122781442850828) (lf 14161191059) (lf 14161191059)) (lf 34638710399003) (lf 16040902830) (lf 9298023787849274884120)) (node (node (lf 86871888846994) (lf 9529802766) (lf 86871888846994) (lf 86871888846994)) (lf 581699) (lf 2072701) (lf 1144013272942362676)) (node (node (lf 55528894275619) (lf 8117450182627737239578) (lf 55528894275619) (lf 55528894275619)) (lf 5839167571) (lf 3318163) (lf 9530433550))) (node (node (node (lf 10134560903) (lf 6051198663690790535176) (lf 10134560903) (lf 10134560903)) (node (lf 1482805) (lf 8781713136357328388164) (lf 1482805) (lf 1482805)) (lf 7181492323) (lf 3473751)) (node (node (lf 99516071190661) (lf 9395585036) (lf 99516071190661) (lf 99516071190661)) (lf 33539064504349) (lf 2007219) (lf 6862999529118679597084)) (node (node (lf 12684861595) (lf 129751902421006) (lf 12684861595) (lf 12684861595)) (lf 127008023060679) (lf 141304224522429) (lf 7379562419573154644020)) (node (node (lf 8412526040113757855906) (lf 9445732849527552720922) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 16443416773) (lf 3244303) (lf 936833390257528858))) (node (node (node (lf 106507) (lf 936823494652805128) (lf 106507) (lf 106507)) (node (lf 9002839869819446395028) (lf 9445795924111591833670) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1062975421309026468) (lf 3391845)) (node (node (lf 10268893319) (lf 8781587004781436207116) (lf 10268893319) (lf 10268893319)) (lf 9298023808194401697948) (lf 7852433461) (lf 9371909845535072895004)) (node (node (lf 10671579287) (lf 103364025614356) (lf 10671579287) (lf 10671579287)) (lf 936859236700815496) (lf 9445881521099734106302) (lf 1116998268757999680)) (node (node (lf 22542605918217) (lf 130852890460196) (lf 22542605918217) (lf 22542605918217)) (lf 16711868617) (lf 3522847) (lf 1466410))))) (node (node (node (node (node (lf 286725) (lf 13154803780) (lf 286725) (lf 286725)) (node (lf 92919941079177) (lf 1062957271447273514) (lf 92919941079177) (lf 92919941079177)) (lf 136353804877976) (lf 3195179)) (node (node (lf 1206980094170578948) (lf 1071931485487185928) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1564857) (lf 8707863116264642429008) (lf 1564857) (lf 1564857)) (lf 131407143526567) (lf 3424615)) (node (node (lf 14429642887) (lf 9445723834631716569100) (lf 14429642887) (lf 14429642887)) (lf 4362592287) (lf 16980549813) (lf 9298185919634883772444)) (node (node (lf 14966579351) (lf 9445615752638705991700) (lf 14966579351) (lf 14966579351)) (lf 876611) (lf 70927023841377) (lf 9372081002112122585152))) (node (node (node (lf 1089541) (lf 1071971067906097203) (lf 1089541) (lf 1089541)) (node (lf 103365704188044) (lf 8117459208518689669180) (lf 103365704188044) (lf 103365704188044)) (lf 12839492374438441861204) (lf 3547567)) (node (node (lf 1155209) (lf 8781641045777941495816) (lf 1155209) (lf 1155209)) (node (lf 8120639513) (lf 140753327095916) (lf 8120639513) (lf 8120639513)) (lf 68726792478821) (lf 3187075)) (node (node (lf 12416393353) (lf 6936669404126758780942) (lf 12416393353) (lf 12416393353)) (lf 8657575997) (lf 17249018101) (lf 7379562412976084877352)) (node (node (lf 1335331) (lf 140747421515796) (lf 1335331) (lf 1335331)) (lf 5436465167) (lf 141304358969537) (lf 9127223304))) (node (node (node (lf 11074183301) (lf 76974940848136) (lf 11074183301) (lf 11074183301)) (node (lf 532521) (lf 8191345268403510935620) (lf 532521) (lf 532521)) (lf 14967029918) (lf 3178833)) (node (node (lf 1220629) (lf 8117234002149041668108) (lf 1220629) (lf 1220629)) (lf 138001528627387) (lf 909421) (lf 9371657643955939688476)) (node (node (lf 15944730714125) (lf 9445615749340171108366) (lf 15944730714125) (lf 15944730714125)) (lf 11953868501719538221060) (lf 68726792364093) (lf 105564659777600)) (node (node (lf 99517145063587) (lf 108861986488346) (lf 99517145063587) (lf 99517145063587)) (lf 117661972979858) (lf 3211529) (lf 936830091722645524))) (node (node (node (lf 13355835527) (lf 9445399573259522048008) (lf 13355835527) (lf 13355835527)) (node (lf 103916265447589) (lf 8707800060372300988486) (lf 103916265447589) (lf 103916265447589)) (lf 1876069) (lf 3342685)) (node (node (lf 7822230218758660702340) (lf 107761535320076) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 68723570810909) (lf 2056371) (lf 7084387479601361141788)) (node (node (lf 14832345237) (lf 7674539170375017906196) (lf 14832345237) (lf 14832345237)) (lf 1646665) (lf 9335178535360133824700) (lf 9298059832039456702516)) (node (node (lf 3154452519) (lf 11006197796) (lf 3154452519) (lf 3154452519)) (lf 12618104422856248672278) (lf 3277077) (lf 1153006175592538138)))) (node (node (node (node (lf 548871) (lf 16577511494) (lf 548871) (lf 548871)) (node (lf 92919873962120) (lf 13959299114) (lf 92919873962120) (lf 92919873962120)) (lf 6241869907) (lf 3391797)) (node (node (lf 1171471) (lf 8191237149027105013768) (lf 1171471) (lf 1171471)) (node (lf 1466535) (lf 140751448047696) (lf 1466535) (lf 1466535)) (lf 1108016365720617126) (lf 3309933)) (node (node (lf 31337759285257) (lf 130851279847436) (lf 31337759285257) (lf 31337759285257)) (lf 8523341855) (lf 9298276040562678857908) (lf 864785697058848798)) (node (node (lf 122606218076303) (lf 8191291198819703324692) (lf 122606218076303) (lf 122606218076303)) (lf 1810641) (lf 8658083905) (lf 9298276015816687157320))) (node (node (node (lf 4630585349) (lf 14764925020) (lf 4630585349) (lf 4630585349)) (node (lf 3154468879) (lf 8707854098070271393852) (lf 3154468879) (lf 3154468879)) (lf 12839492374438441811996) (lf 3260741)) (node (node (lf 1204243) (lf 8781650052977196253192) (lf 1204243) (lf 1204243)) (lf 16711622837) (lf 16980484269) (lf 3359103)) (node (node (lf 32437673631771) (lf 738668407033200654) (lf 32437673631771) (lf 32437673631771)) (lf 17248559295) (lf 8523849851) (lf 9298059825442386935848)) (node (node (lf 2886000675) (lf 936833390257455130) (lf 2886000675) (lf 2886000675)) (lf 7449862223) (lf 141304291852480) (lf 936847138179645452))) (node (node (node (lf 1105927) (lf 6051171642093026263048) (lf 1105927) (lf 1105927)) (node (lf 483379) (lf 9445723865418042146884) (lf 483379) (lf 483379)) (lf 70925010329693) (lf 3342673)) (node (node (lf 83418980732527781374738436) (lf 7305604284502109274124) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1126004373065261234) (lf 893009) (lf 756690505747988508)) (node (node (lf 51129237069837) (lf 114358739402766) (lf 51129237069837) (lf 51129237069837)) (lf 1026937276696404100) (lf 141304224768189) (lf 1135023665873649748)) (node (node (lf 99517413531813) (lf 9445669799132769419290) (lf 99517413531813) (lf 99517413531813)) (lf 64327672045637) (lf 3195149) (lf 9932529684))) (node (node (node (lf 9740061028098481635332) (lf 84671522357256) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 134702591025301) (lf 8781641079862801956934) (lf 134702591025301) (lf 134702591025301)) (lf 13134604257418382426148) (lf 3375457)) (node (node (lf 2080579607) (lf 8191246158425383026700) (lf 2080579607) (lf 2080579607)) (lf 11658900736126696718364) (lf 8389599349) (lf 9150449837458353291292)) (node (node (lf 8117414155484147122316) (lf 738671705568083988) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 44535120437257) (lf 141304358985951) (lf 864793389479493690)) (node (node (lf 11342766243) (lf 8707755005684329529380) (lf 11342766243) (lf 11342766243)) (lf 14967038103) (lf 3522841) (lf 12013830180)))) (node (node (node (node (lf 77978150488493595035746308) (lf 999913478498795600) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994520702000933650442) (lf 14764703786) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 6376087579) (lf 3473719)) (node (node (lf 9961593105863866925062) (lf 108860778528776) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1368215) (lf 129757136912476) (lf 1368215) (lf 1368215)) (lf 7449960547) (lf 3391859)) (node (node (lf 10268893333) (lf 6936642382528994508814) (lf 10268893333) (lf 10268893333)) (lf 12819325103) (lf 974935) (lf 7379562407478526738462)) (node (node (lf 1302685) (lf 120956211920916) (lf 1302685) (lf 1302685)) (lf 1941701) (lf 8658067553) (lf 1135032458745249888))) (node (node (node (lf 2483200005) (lf 14899142750) (lf 2483200005) (lf 2483200005)) (node (lf 7449468943) (lf 140750105870396) (lf 7449468943) (lf 7449468943)) (lf 53332690001951) (lf 3211591)) (node (node (lf 82814444134824463330082835) (lf 8781713103371979554824) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16711622825) (lf 7449927727) (lf 94568201322520)) (node (node (lf 85232590957989897410068490) (lf 8781388847497343172622) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 17248559289) (lf 16980598971) (lf 954862088592457780)) (node (node (lf 1017911383462019235) (lf 8707709964190497603610) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 6510223433) (lf 3227907) (lf 9396215820))) (node (node (node (lf 4764803079) (lf 8117206978352254140424) (lf 4764803079) (lf 4764803079)) (node (lf 1532083) (lf 129755526299716) (lf 1532083) (lf 1532083)) (lf 1585337444088922192) (lf 3359063)) (node (node (lf 117108525670547) (lf 9445426597056309575692) (lf 117108525670547) (lf 117108525670547)) (lf 35738222026805) (lf 2056437) (lf 864785696924631068)) (node (node (lf 51131384569877) (lf 120955809267726) (lf 51131384569877) (lf 51131384569877)) (lf 98531217785703672605851654) (lf 141304224719037) (lf 1144050656337707128)) (node (node (lf 99517413499013) (lf 9445723842328297963546) (lf 99517413499013) (lf 99517413499013)) (lf 14295916741) (lf 3326221) (lf 738675004706947098))) (node (node (node (lf 9740205152083657170948) (lf 90169080578056) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 134702322458773) (lf 130855172161606) (lf 134702322458773) (lf 134702322458773)) (lf 130307497435301) (lf 3514795)) (node (node (lf 5838725143) (lf 8191291194421656813580) (lf 5838725143) (lf 5838725143)) (lf 139100905971885) (lf 8389566517) (lf 9298059818845317169180)) (node (node (lf 52231030431759) (lf 9932455956) (lf 52231030431759) (lf 52231030431759)) (lf 14027399367) (lf 140204578824415) (lf 900825485033406528)) (node (node (lf 15503581351) (lf 8707854084876131860516) (lf 15503581351) (lf 15503581351)) (lf 14430150857) (lf 3293467) (lf 120952453488682)))) (node (node (node (node (lf 1204359) (lf 16577593424) (lf 1204359) (lf 1204359)) (node (lf 103915460010125) (lf 15972810794) (lf 103915460010125) (lf 103915460010125)) (lf 68725987057749) (lf 3309885)) (node (node (lf 95668115988614) (lf 8781587002582412951560) (lf 95668115988614) (lf 95668115988614)) (node (lf 8120639541) (lf 129757271130206) (lf 8120639541) (lf 8120639541)) (lf 8255266859) (lf 3539315)) (node (node (lf 12416393365) (lf 8781316789903305113614) (lf 12416393365) (lf 12416393365)) (lf 17114325167) (lf 2023639) (lf 900814494748966952)) (node (node (lf 1286297) (lf 8707863083279293595668) (lf 1286297) (lf 1286297)) (lf 1941645) (lf 8658034753) (lf 666607519627640840))) (node (node (node (lf 10000343173) (lf 16577822828) (lf 10000343173) (lf 10000343173)) (node (lf 104465350049934) (lf 8191291225207982391364) (lf 104465350049934) (lf 104465350049934)) (lf 105785658228184424664186958) (lf 3195211)) (node (node (lf 10403111059) (lf 78074720927756) (lf 10403111059) (lf 10403111059)) (lf 33539064422427) (lf 17047609518) (lf 1134990677303361560)) (node (node (lf 102265185861787) (lf 103363622961166) (lf 102265185861787) (lf 102265185861787)) (lf 680003) (lf 68727732019293) (lf 864793394579767354)) (node (node (lf 10773132748219717271556) (lf 107762474844186) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 102157552558725185994768402) (lf 3326211) (lf 16577052686))) (node (node (node (lf 11208302727) (lf 666607514460258312) (lf 11208302727) (lf 11208302727)) (node (lf 33538661720085) (lf 9445795923012080205892) (lf 33538661720085) (lf 33538661720085)) (lf 7181459491) (lf 3539287)) (node (node (lf 117110136348821) (lf 7305757406889440149516) (lf 117110136348821) (lf 117110136348821)) (lf 68723570860085) (lf 2056439) (lf 7084360458003596869660)) (node (node (lf 14832345243) (lf 130851414065166) (lf 14832345243) (lf 14832345243)) (lf 126458200129735) (lf 139104664527069) (lf 864790090944610356)) (node (node (lf 8412490009117514285188) (lf 129752707727386) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14295802005) (lf 3293455) (lf 936847139119169562))) (node (node (node (lf 122891) (lf 990866690986557448) (lf 122891) (lf 122891)) (node (lf 516153) (lf 120960238452816) (lf 516153) (lf 516153)) (lf 1099008066820014244) (lf 3457381)) (node (node (lf 10671546515) (lf 9445669791436188024844) (lf 10671546515) (lf 10671546515)) (lf 9298023808194401632412) (lf 16980582645) (lf 1026906483659112476)) (node (node (lf 10671579279) (lf 7674728321559367811092) (lf 10671579279) (lf 10671579279)) (lf 745551) (lf 9445881521099733975230) (lf 1135012667535917120)) (node (node (lf 2751782921) (lf 140748495257636) (lf 2751782921) (lf 2751782921)) (lf 16711868569) (lf 3457315) (lf 990895278289027123))))))
set_option maxRecDepth 524288 in
private def p19373 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8dc55e469b82e619b400580948d33008c070469780a217342ec80968d27025c00682188d1b01f458445b9806a16e233fc031161919f619d8b628cdb0204589463d8a2a2c9a10bc083042d0876041821c8ad7145455644838a2a120a1a3c33b068d086e041821a8463020c118434b86760d2a1a2c33b06890d2619d834887cf145c1f345238a2e2ad2288c5110a45144e289856a86b70cf41ad4137810204da09ac081026904ce040813286a70cf41a94359867a0d621abc33d06ad04c60408130813301fc04c4261849a0982132c24d04c9024e03f8092812b01fc04a4355867a0d52045c07d0115023603e808c8c4f095c5a545fd8c4e17f22f7c6270bdd1886352863c8bc71a942f145bf8c4216fa305c6210c15178631085e08c2b1aa430a45b58d5216d2300c6a90c0106c634981b08cd31a4c33f46518d561a5a05bc6ab016d190e355867c8bf31ac42fc461f8cda187a2dbc6a10b6d18e63508638877f1a9c1df45ff8d4e17fa2d9c6a70b651906353866889ab1a7c26a463f8d3a135231ec69909a9185e34d84d489431a3425043bf8ca20efa1c5c6410715185631f838a8c27190c1c545ff8c7a0e2a141c6170505178e30a82828b77184c14141b18bfe06c205bc5e3016d005e2dd80168b6b16d400b45bf8b7e005a2dbc5b7002d16ce2d98016957b0eb403f8abc85a7095c16945818a3616022bec51b0af9031612d80c484f7095413d448d8a3a1232248c51d0921122e28e848a891f147424741b784b206da558c51f15610fd628f83f489c3138459f4b0d80fa051c0588b0d01192d9e14c811f04d603825b2c62b0b8d2d8e01a846d0b71017e02e805f0531172e31085ca96c30f940858404958728cc2288a2a94fb0dfc2a3842a94e7015c59e41e585061354561861283bb079400e81dc80ef29f4539807714ca29ce1d083a3099e29ca30cc2830c4e18625afc02301cd29f65af8a7d07422a2c53e83a116c12d7e59d8b5e96c313345474a7d96c2299c2688a7c96c313342678a6a96bf2d7c1d083ab15192d7e5af8a67074a29ea5afc4c7099e29a2348c5c70b9f1aa42e746658cca1a4431740878052021a5aec9a307a2295a5adc573047a12fa343c6a50d0d1a5e34b84d496b300840ef407787522a1203ac077000201d25abc0d10bcb1a842f245f18be21a9c314465b8d4a196a5aac1f104810b3e12b82ce96a70064010822903bd2d460f0826b05312d3e2bd844889b313642718566969b15c425f4b4b8a6e0b3a5a4c44f08552d1e12e81c296230ac419c438387060dfc588461d8d2218722ebc6210bad198e3548662968b02ec09e4b43805202225a0c51f0a36111259fc28f09d6122a043c0870b9a173c35386a90be2171c098800b00e52cf601480728beb1a442fa4b3b8316155e2b884488a9f153c2ab84ec967301841ba8362966f14ac2044b3583ee0902024c12107be02ec02480e296670cbc19b82989663096c12c8024965f08040df4b2d9652027a306c66d0c192cae0c58446961300d45844b29830a062414c4b2783d22ab2347c66d0d1d0d3e025834e95cf146c18d8ae68aff146c2bf4b25856e0842166c25705992c8e145828703292c8614b829303291916322838a963f18ac3244b1d806a2c6e0448b198772175c310864e859b0c641664b178d2a038258ac0890ba201cc2e4c6a10b911abe35886ae9627105c0b98130962302c40984b0f960e0222315c6a90c552c360988b0b956e1732584c087068e2c1e2eb86210c652c1631c86a10bb91ab61da80ac8c4b189431386ac8a4b14442924b03863a08fa4b2c14f12c913fe28c84fe8ce3183c3384b0187da111a57fc12903492bf60f8823e95f7146415b84fe95f30c7c25e4af785260a1c108452d8a320adc2964af58a3214b2579c12101c12bc60ac897c95df055c4694263849a098a329c6ab0ca52ba612a82f50552141c13d497b8a3a2ba2351c6a50d45195612a82a904f517061de85c10caa0f524b1c963029e25ea2b2c5070ac92bb6230847a8bdb1a942f64689818e044232ec65d0d261a2234ac5190a020abc29645c38b861a5426a4aeb8c1e17aa574c4610919183e355860e95cf14e42bf46118b86184414146838d621a0a560c11105062b042f444ff89fe14b2273c4e705312b9629a84ec95c704a403d4ae182120a62559c25715652b7e12b851b0a7213b213cc25504f109f612a827c95bb049403d4ab38a722aca56dc6830d6217a232bc6b10cad179e34885e685a3095c29b82d095b3095c166447f8a0a159a23ec47d09b211fa56bc50908f52b5615a821095a70fb41b0462d8d4218b2109c2b104220a4c19c420f841e0a24109421981060862302c6a70c0916e604485d10b7218b41a44ad18ba62b3e34886648c130cec236803b069116f62de8608959b04740704acb8c62180e33686028c0f1aa43034ac9846e025a33bc6770c0d022603e8088958f00ec100836b158b015c0394231893608c410c409780fe025a32cc3e709aa1964561c6ab0d2d18d6353863495831ac43084abf8c0a1a9c2e64abd80b2025a55dc083012e0e0410c4ab98b9a176635385d88233046414c4ab78d4e17c22f9c5f30cef1aa42ed46758cee19d255ac3bd07cd07ce28e81f305312ace18d82d2892307dc2484ab183e60d742464aaf88b211ba556c45909052aae0e281d10049) (ReplayFast.packedGroup 6 0xc1d2c3a7126a0e944fe83a313f22cec26889fe8007000c62089f88007000c252cc3d13e9000e61984a5081a192432385cf0006131646c8345806a0222001c5cf188e1acc315866306760e7c02189fb0006109c1e4812101c602ec4d68081098a1852001c425068e000c1a246b38cc6173c1a0833b184610ac46c839f13f611f437f86b317f1311e0a2816318462362622c3f103e531066208c3f86de0da461f4c43881a0e8c30a4c41987a27d4253cc330c8e176425284a702e2062c49a809500b2014461fc9ed17da21da608cc3d13ea309460889ac987b0e6c4fd838f1877133c4f84c3987f20d8261bc3a70d5530d602c8356986712941dc4c3182be04f2617c05906a930b60c1844696ff2ad406882df0859279e2a3842c8fe7104c5bf46658cca10b232dc145071e27d40a7865b13590c6613480e0824b05145a280bb02820c6401f87f30fde047407089e700be09a44f48159024a27d24f3c145168a05fc49a818313f20ec401f80bb02820aec0b88025034e279c11780990bb6181c10b4b67892a0872253c4a713ea0e541c7839d13d627c458e88d8894f129c4f5838d073227c446c83b90c92173c352897316962d9c4d644a78676129c4d68b4b12e62ea45cd88d90c5a0e4c32583b913e1129e19d8081082630b432483b913e20e4c1c888d913f6053c01a8c250b9a17442e985ff0c5a2b3c1a484a7085530b620980810676173c30a8c2511b20e7c614c9fb098b12544f344a588a627fc22689f9067613144d680810826129443b8bed014627b449a8059185205c404a85db0bba185431c835506ae0f9425a8b8113f930a62ab84cb13f91296040802f094a30a431b89350316111c1f283ed13da30ae02b8354898b114c4ff844d13f20cec0c18557169627f44b984c5175227ec1cf88d89853014403f802f094a171c2ed8c2780e6090c04b44a588260cec2e7862b0c2a30941a488d9094a0e7c4fd4c25829e308e01a808c96ef0cec01a83d102aa02342e685d10ba617fc3168acf16ee0d2a610c0190042078a60fc36907710c262c48309065130760778c1b819a04421a2c3450676129c2ff4c198a6a15fa5a4c40d1691191603f8173082e191404a4c17806602222c0c3210b01196e0bf8b4489a71a1c32d848309a60f9a5b1cb630c792fce02b840d17e52b6e0888adb0c7904ae2dd83b8823704ac08d8298982b2df42e24c1382b630460c18b448b6f16dc2e8464f96fa191a2f0c5e10c9d16ee2e5864e816f16d405b85ba981f15c42254c0d8c4e050a0e0c1ab0381302e31c864a9813062c2244c07801a2fba602c0510d4208bc2de85df012519162f08644980708241038aab180302e414c4bff801a01ca5b2c36b005e2d92565cacb03812ee61d58bb897fb172c0394b65958e11b45b24bfb807611b41a54bf9894e18525fbc059075a02525fac3f106c12fce208840f005e0dac1aa807101e60d1c1a4835506ae0f3c22c865897e308dc04c4bef892a08625f6c06106f22b4a564c3b315910a7e14f851097d70fb424583648ceb033c00580708c7f19d431f4b9b80722e6a5f4c3af0bfd2f9e1e384ec855b0ab413d4be5847608f414c4be3839a00925f0c06300ca0a625efc0af019d2f7601081e097b7011c13c4add807e2b725ecc11505312f5e035829887070e0c04a412587b604940714bd5812a2ae40464bd380a201c255dcbc701190b1611781ab15750b0e16182c503c92f465838b0c837b06f40684bcf82e619fa5e2cbc515792f361d8817301312f2e05d80e11793071c0124bc7960e0d225e2c5db1787173c0444bc181c2038c2868278977f0d5c116848109792ef605e84ec968f0f241a18b4701c92eee03e849b1686175c3224bb9893618525dbc3b10d512e8e1d88ba29757008c0ef4b0584022eac53940eb86ae2c1455e40e581d6006c0724bb584022ece5a1869116791a160bf809e8c87015c01485cd0ba218d42e4862d06ae29cc1a4834708b207a424184f90d0a190c2374bb182fe2d2a5d7c04703be008c0714b7b828e2dea5d6cac717571a445a14ba982aa0f443464ba78bb62e962e78b42974705cc04a4ba187a2033a5cfc55309d91a4e2ea85cd0b7a17643494b9d957e08c25cdc3d1068d2e665c78b978bb6173c0454b958b9a02325c9c5b10b5e14d42c04b91832e027a18dc31b0a721602230c4610915185e23786690c2d2e3e1178abc96d30ecc5b445bf8676015c1b585bf0c660d1a1ebc3d707ba13b2093c413026904660938118971b18cc5c5c5d701192e261f88108970f173c0464b858c6a17125c1c5bd04312e062b8844496ff02c40a58130820703fc081802496fb176404a4b7b816204c2037c0cd00dd2de628483e2836311a40d84b77894e10b25bac1ab04312dce31484130bfd2dc6030802496df0fb41af4b6d845e2db42ed809696db181c03f8495045e185400a821896cb2d941a44b6b86d60d1a305c2190c1619125b4c05115912d9e0a7808a96c719443424b4b82b62d1259fc3e506b52c9e0d980249627150421646a582aa00c4046447982b61a92239c47308f213b2586c3d106952c260238b66956b104c0588134955b00a404646b1882e19fa355c0510129047e089811f053106f60de85b28d53014404b46a780ce027a352c0bb01c51a8624a822f043506c60d882828d3f14e418d82ce8d3b)) (q (ReplayFast.packedGroup 6 0x15265fe8632838710345f4406f80de070a298c0bb027513ee0358b26869b0d3423d839b07c50c2629785490611098e27d826289df10dc53e42a3854613bc16d8531065215263128548989b0c5c25f40cf819e2ab2608c605156e086c10b8389002204d2583c03501122c1c5fd408b88263044585808a98970abc13d40f181e2312a13cc2af0a0209e22fac3ad0be9187604682ed0c3a174a625c0ef01660dfc04a4c498aea06342244c47971e281a620c159011504c60d58230816702cc07781308c23014c3084c1580ce00922aac3f109120a62193c3b10aa90bae19382ea8a9b153427649e98d52079c0288095005201c4077830d13d12d6660a80708bef00645ac438787562e2a1c2c06106c50bae2a182ea80270e140098387187a0afc2fb8c3f8b7a087261ec2bf02a204d261dc0bf02fa04f2619c27103b530a60b283350605306e10381b303b530460a78130980308bc04b4bf988ea11c42764bdf83662c225dfc067090a0d8a05ac3ad0169184e24984990c2d17d602c85d90c6a2efc04b438b8102125415f838b0c2617d42de813500222d9a5edc25d057614f41804bd7805e0dbc1a34bcd806a0d1a05ac6350bb20164617809507ca02d25c5c05706ad2e1e2158b7d9716199a5bdc37315a52d7e0338ad29633156c2584abb853a306a53ec0f70a4527fe0348bd693fb039405d8501055e2f6c07149f9852e08424fac69b0b9927b60c7814293d70dbc02883a70b9a17442ec85c9012e0254039887701de0c340f389e9854a2b024d6c051074e04ae095807092e7015c1b580708c230154308401d804600740734935808e2d7c0f1464d8c9a0ee246ccb1901191d2603383608e7f0dbc1dc473580322f72399c04701ce1abe01181e08d570eb4617455f874e0ee22aac1730d5514460a9808c89e3157c2aa8aa685c713c428842dd926a250c236895c85b30b8c16c86d305ae1b5a16cc2e305b20b7439a44f7816200c4357813485c71b5439982e30e7d13d627a874f09ee1cda27ac4fd09ea1cea3a0c8d90e921cec16b874091b3236439f82df0e69236616d82e50e6503f64a58173138d03e607e80f9004921de1b7802f00e1211633f87c88fe30e9c04b455d82d61574218469b956e17641d8869a894f2f3425385db000a2e1a3f6c05100b221123b8c03515751ace08080248d5f17d42e9808c8ce32364236890c8cdb0144049466b8d5e19ba04cc3a701310b9e17382dd0ee113ce01c8346853f13cc14f4663806a2c3c1a346518a3a146c25d462180a201ca2dcc04701c114fe05c80e0898b0cec2dc44a7979a0eee2f9866c874b011c07280e304aa30021c9c05f00f509861fa835d0815000e00189eb072e27ec1c68c3a819f01445be85cc816b05c42234003894e174c56785d10c5a173455b800313e20e4c46c8035072227ec1c789f50fe21fb41d2837f098a26b40a78261026202d4067834b085210b4234846b0a8214fc310867313e2115c1d8866a819f13144d6800313e20e3c4fa839311b2053c1d2837f094e173455b8261026202d4059800b02660e444fd85d10bca18b42e98acf019e0e042e485d50d1e00d43f887ed079e198c20f83bb13d20b042548469068619442f58671015621da338c07d00e2021c15281108777000c4f8838f13ea0e4c46c839113f6129c2e68ab70ba2179431685d3159e0e9426289ad019e25cc09083c902ca039400189f1072623641c789f5072227ec25385cd156e17442f2862d0ba62b3c1d284c5135a033c4b981210792053c1bf82610262002c2ec83bb014a102c49a8ac90d2a0ec404989fd13f208b45a64663800627c41c789f5072623641c889fb094e173455b85d10bca18b42e98acf074a13144d680cf12e6053c1a0847d14fa27a40b286ff06860eec37a4261800627c41c988d9071e27d41c889fb094e173455b85d10bca18b42e98acf074a13144d680cf12e6053c1bf8171024209842158a7d0a8227a44ff865b82ca0cd40d2426182e20e444fd843913f2111c1f689ed075627f42ab84cd13fd033e0a7837f006a0f4458680b116f61294216846b01a2033c21c85410a8e0a74130867108ad13161d2837f094e174c56785d10bca000c4f8839311b200d41c889fb071e27d432d84c5169625cc1e8842d0a82151c4ff89e9066a05740d2813d02162f7a262c17f0989196e1c789f5072623640aa89731696196c262c183126a0ec44fc44a7800627c41c984c4874b000c4f8839311b200d41d285cd01110e9600189f1071e27d41c988d900fa0e944fc840d067617fc1c88c28874b000c4f8839311b20e3c4fa833b074a2ea44b986630b9a129c335c0a51269129e31a838f13ea0e4c46c84a7088e0f941f68c2f13d9198e00189f1072623646238c10894f2adc2ec8171030602544d6800b0883053c2098130874b0d9c00189f1072623641c789f5015621dc1b589ed07da2b4c223804f00ce05c40c18935012a26b42ed85cf1849000e1d28c3d13ea000c4fc8c3f094d000e0018973187a27d41e8840d089a129446c839f088112960aa86a515a210a2220c4cf13f504963158b9a80071294001836913da0dbc43b8bed13f20e8c206844d0882173c0538c4711b21acc0a7812513591106001836913da0dbc43b8bed13f21134206836700c20d841f283a30cd611040b880a3169624d40b989ac8007) (ReplayFast.packedGroup 6 0x4cc4d14283916e00d425988b1011217342e886350b9218b45e6834909f22ebc4f7413382ce039202ac0a318d228044dc88b118f6319c54f80350112198c2ea85cd0ba2173c1e4860d0b7a187c55b85c90c5a19241a484f918a62a5c2ae8a3508ce20ec41e88390f4a06e40428a1d045204cc353822d047608f408d805505d205140a9854c80ab2cf403a8249001a014c02a82a1064a0864141845b0cd10ba60fd824703ba1f1c12e8c3105d20afc4ef413382e205fc4ef8417057e05340994a01937231a405188b1096606e401a80890cc617342e886350b9218b41a484f9186a29d245bc4cb140229ec5d688b6975f2eb453a454d83f62ebc4d144f189e2153263dc4d1154d31a60508c6898f3058c0704c778316027a634cc6911f131d620983d1029610a2639c26b01c931a60508c6898d7147c28d844a97fb019c635465f8cbe17bc5fe4c678316319a638c12118df059413880e498db151c0a8842a8c7b015c31e4c6b87da062c22583650972027a634c4cf121918f6017863d00e521de59981a48c7b30ac1ab887701e618f2633c57107da112a618c17f18612ffe189833897e71464204441986fe10645b183568cf3124c0e145fd8bfa19e23f4c33b0c6a2fcc2ff416d82da09c43f480230b711826017860908da080431985890b962ffa32cc3cf07961962627cc4f097516ee2dd873e98c712241b2463d8a46197431e49ef986a27ba61fc20113f530f60da84648687020c1a14c358742015c5c5807303fe2aba60ec06707da0d925f4c5770a752f8e01181e2975703242d946698cd211ba557caaf0ad61a0c33d47f9898e2a32318c7f90c6128c623687f88247048c5184b57817e0092597c25504b20782587c5710b5d137612a825909ba13ac23d81e096170824103829882c305840a04abf83be07841388228946309ac2dc438b882605441c549b989962a923f1c04104121f8a418c02303b5204611e86a68ff312543fc41c1805e080423681c08fff09c451547f98b7a180c0e0824316e91fde1b488f08fd7299c1b5889c8fd3087c61947e7817e050a3f1c26b03b51f7605d81610b710e2604083888fb729941b5889a8faf016c0208b308fab07645f147c780362eaa3e1c25504b2078a3d3c035029e2df4209814f08551e9628e851f00ce0d923d1c17f027d1e863d0814d02b227523d0c9b9029e28c22f8c035029a0afc61f808c83232e6c2f887f2822f018c0c883ef0172045c08446458a3a0d9230ec3ab18550e2620b85fe8687103424d8be8864710ac217837f06860ee2127c25504ae0c02126c25b04ae050207dc0ff01f616e2122c64507360294127824d006a02242ea861f0c3a09144088a2b16162d5c0ac87dd0f8e0ba4090817f02b60c8c0d24245806a094404485d50c3e16f4127824d07122c2c3d087a70fb61f5c1748245042d1e865ab80350112173c324817f01461e943e087a318260dbc3ea4389806a0cec03e825104a602242e685b3009e2adc2ea85bd049e1fdc3e18217071208b404f817102fe04dc3f1461d8c3a08843d0803501121754301817f01461e943f48b2f0f45187632280a50c391e9e3d38b0b02b21f6a3d3c7ff029a1f8a30ec8190c3a0dbc05187a68c3b18743ecc46709891f5e3ec8b0b0fed1f5662987f88f972c3c1a547a584a6093c1288035067601f404485d50b9a16f42d98217009e08b404f47a18f4a2c2c3eb8c170baa180c59780a30f411e963f58c170baa180c59780a30f491f0e1278251006a2afc044461d896214f43ea839b0f962c2c5ab861d0f862ec43ed461d849e093401a81590c391f2e127824d006a1ffc04485d50c3e0bb40a9814d0f962ec43f147d58962158c3ea881116162d5c3ee8bb10f8d1f56258855b10622c2c5ab87d509a21f9a3eac55b176213443ea48318962156c2b184d110612c7e13381dc9597057416941058a3e041414c47fb86922c7c62946458ff61ee22c4c03b15950c262c483088b7f0ec43224595805e16fa00bc07d002d022e0a7808a854716541514bcf882e2f3a27bc14709ed306e14e8c1c9773020c5dc4b2f805a2cba593c3ad164d2ea62098c3c802700540094511807214421dfc33b17510cfe19f83be961b00e45864bcb8082306a55ac3ad1869155e0c18556863f052c55a419383260c7c04f47fb97961fea62fc5b30b8a01ca55fcabf043930fe2ea849b187d2f2e01a8c5f157e022256ec06106f22b7401f80bb004a07bc5e54531829e318a0c0c15b030214c418881a4979700fc05d811d02b601ec07082ab17960832585c14f184a2c2c6314c65807e047423c4c6384a6093c09345b784a6094401a85b718452be657c84ba802f094c128824d0062055400b80d08633047c18c4c6186f22b725abc03504a6093435283d116ad30ce0238c3297a300d45e886a498bf093c128822f042d2d5e0aa8b570ba11a3619d868c802f179c00b4b2f84a20934597487780ae21da62ec3a106da2e2a62dc18302ba04f262cc40d0949199e33385d70d492cfe2408b3f088d301e0308ae28c47301c60043298c22188c1944c578d2201d262ac0d30049314e1d1844d077131460338b7a87530cf420683a90bfd313e2408b8a985f1034216464d88520e8c567864c984f18a431985d90b96309a565cacb06912ff65cd8110964f0dac6174a7d87da1012312c3b10129))) (q (q (ReplayFast.packedGroup 6 0x1f441df88268e3b0ed41b38c070c4505ae053825904aa08840b581e308ce1ed43e88bd11059144605385f10f6a1f4446c88010a2217342ec8abd1019177e02883a704ae0954117820118021c7439187210bbe0894306880105ae0922410c28f050a096441048d9845e1ff22b1c183028505ae12b82550ac605ac18048b7872e20ea415c44d18b1209e1cd882c904b0144600482184aa08440ed403d807a17c2378c5710b591b9e147828d050a0a442374699806223622f8c25904b62dc2164c6f105be1b9a008c035011a17c42e68011156e2ea20b0c0bb05920582038c02904e2011c02b8a7300e207ec0858699186519661b68a4081eb03d432c4819817605823ffc2d305fd1fde019803112e11fae1b48a768fd31fdc47c47dd8a3e101a3d4c963029a05644b444e7828604f40ae82ce89bf137c273477785ca1b6a360cbd10f911aa6354814d02b2274a354c9b7029e28ba340c3a1183d0dfe0a7869a83cf01841bc807b0a5a102a09ac2bf0269025615280510d5202540f38680843b02ec0ad8140826b0dfc1c0813500220872358c03502b22df4349432388a6150c19146938a862d2231ec3a118ba18f425a87e88ca700d404485d10c5a0d242e786490b9a18d42ec86630ca6157a161c49b05851a0e5a1803513d51a06077830d158119ee2cc87768cf302ec32ec15b01c1194e32984ee8ad7018463044ef956a1aac5fb8abd03da15ac32e84ee8cd70c5425f42c3806a0b0a32bc2d305f5194e55e84b715690b060a080c309d9018e0238b2f0042018c5a841e585820792311c81b06d22032309c159029a27221a1c34302b22e521edc15b07b518261b58a788b83060c5804555876217fa285c9fd08150ab628582ac8a472dcc5cd446f8f561ea414c443982a628b2218caf1132d10660288b58882b054c0ac899a87b702ec58443d596861a445e943cd879211e21dec5190a3616ba1c4c5b10b5a14ac2b989ff06c215541b1438793fe2b4a17bc4010b610b0e1d9821b8472069e3498088831302242ea85cd0b7a176431141858c4e1a7c2d6413782421a62099c2bf029a30445ca410d845a05c404940c984e21f72057c20118ae305a045c2bf182101de0f88b2480ab10c4263843118d200d40448055014601dc064889b0baa16f430187a500ce206c5468991024202bc116823d0476283c24a81c1043608644f881a7008e009405c80bb0532272c15f8a2b0662059404581a4815f00d404485d10c5a2a345fe8a850242206c2e68ab70baa180c03386a7172205c40bf89cb082e04344f880470116122427d836306ca02bc1fb8137141e039415f87fe821b18245fd8201168d022e0c2818902e204843d28b29161209ac05780e501160f6c53f40c98862131c02a8a8d086231a401a808900aa01dc06385d3159e17542de85cd0f4a206c064822d047a08ec08d8a0f092a086c15d8bfd150a17042668a8f021a04cc4e580ed1456054c1618a7f02be04fa161c3d1081a279a099c33b07120afc21c8a2b18ea0cd453f816b034904366348055018e1704542808508de03b4515822902a61b040d0815f0e1e29fc16d83d1185d03b619a815d0349032603386a718ee170203bc05514ca0bdc6348035070e02242e885c90b9a0154076807d06760dac5b280570c8613143318071040a07fc23584690192031c08683ab00ee27ca086c635171630ac1de80f3022217a42f586830cae194c24185230cf20f52064c38718d20bdc1b584c508d211ac01a80890ba2172432181ff040a2d942e6805501da131c4f98c6906d6198c1e4803500ae01c43218635156e0154042807d0676264c1df855d079a032408680cb1502069c413882b08ce07ec0998a13003630c44e682c3083204d217bc0ed00aa028c1c384c7113d03b60768c69070e028c02a841481db0bdc30984b300aa299403bcc69006a02242e885c90b9a18d402380c7010a01f419d836b00ae190c262807103f608142338abf034e01dc2d9835701da2b6a309c0a300aa184c44d899118d200d404485d1009e008400c85c90146015404287db098a198c59e83bf08ce0f240fd813314fd184e6348035011217442e480a300aa184c0fd889b14ca190e1b58a728c27028c02a87db00aa2644309822d18d20e1c33183c9098a11a42358467006a0bdc02a83bf079a02242e885c90baa16f40428a65103a20645078a7f00ae29cc24a8bef043601c410281ff034e043409982c3003630c44e5461398d2015463b809f0b8305c40bf846e8abb2eac038446f93222a1435889ca85ef028c02a889a8267077c0f0822905ee04ca20ac7db0aba13121c3c0a300aa31a43f5889d14ce190c548803507562eb4412882100fa0cec5a186630b8217342e883cd07a618d431683870c3a0d2422c83e50c2611bc59585ff0cf62a1c20a85c28b8300d41d58bad00fa2d0c33185cd0ba218d42e4862d070e18741a48459077a13e423786130d021fa42e0464394ce2eb401a84b3011201dc3214669836a00922aec46d13e1153624a8a0e8933126420a85fe8a2707dc24744319516015602a836f099e028c45842e98a2619ac22a428386d20dbc44b4055899e0152099c16b0861015663480a300aa0a0c26889b9006a2a9c45889fb18ce30fc60b8a9f0baa17442e786630c06172432483c9167a01d4629800d02162a5c0df825d019a) (ReplayFast.packedGroup 6 0xdbc3fd496584b6030c5fc496382fa1f9a472c995089e263a3f4c7e912ca260246cc67712f612ea3abc4cb121d1d462658a588ccf199c21646658cca2c322c5c7570eaa162c3a848d38ee228ea3abc58d0b3a1d5a466c3fd078d231e1d8840d16d914de29b85668fc71f8c011812280bb01745ab44b783da12da21ac1a1033a10d2461c969028e234a04fcbe1013d19de25d81f7097d086622c8024831308bc0c48007892a001c00082190cee3002460c2df0da5209e28f8bf2902f156c13882211851164e0c581a4828f205c0a385931395208e1bc84850709164e40b81470062209c4118055118224ac2c989b29183051c41389de90471fa40a38822916f0cd4378482787361fa2411c395137d205e1c787e886bf147c28e835e8fe3022455c8ac88fd305540a389d08f97133c01342b5856a0adc20447a98a0e09ea3cbc0b108260f445cd86290c5e2adc2f38acf16fd1936226840d0c991e4e1b68b048f2301441d3802f06de309a31ec36f18a618d431e478d86d202d605a86288f1701ac24483628f13132c5578c5c82bf057c04447098a8e2e1a2c3c55109d9155603f855485d3107c2c382e88e0f0acc57a42798e0a011c13c426584ca2bac55d47058a02312a359c501055e09f2083c1070d6500f63d7803d10111bee37d840d102d137614782850422137237ec0510df91a5e34b8b428d2300a404486910c85049e12a825b024d1c0e2518701804e206a37fc60716e90ca616b83288dfb17643f846fb84ae096c20989ed0fbd164e1d381888a4b164c29246f5806a1f2a32cc6f50cb21c0237ac59d0b2e1c2221ec3150afd109646688e50296230a0efc04103bd108e211843c88330e9c1b784188847108c21284210f19108e3c584230f110c3e37a830e8df31fa447341df840e077a297c52f029e052c465452f920e051c4cd443b827e0402187c7070df2107c37f42e98a5e10ec18782e88deb1bd421084230f251bd63c884250f2d182e006860a8de72b0c51b46c780d6318a32cc5910cb11a1e343848283bf06cc0ef4493829a05644e8421b8766124c10d465f8cbe25f4470815514591b160aa89828d87146428d85a88cb31c242ce8702887b1bcc37b841f0de90a0e141843d0cb228ea32fc65f0d8623040a888c68d870524577465f82a61ea221ec283112110d621a865f0df610f4382465f887610dc37e44358d8a1b0c21a86c6896f12dc55740dd81ba31521f3c5d10b9217342ec89e8854b1034226865c82570e84017836b00ae1a0409586490c8e192c31586350b920d1c6158073079603cc152865f07cd20360178bc71685202e1d386290c5a176431a864b17ee1aac21b83b88c2f11b430b48078aea0c7422448018402228a3fec76b05ae1dfa2f0cbf70bc21a0234cc1550d311fe603e840d07622dda3fbc23d013d13a628483e309d22b5a3f9c25505560a623f7c33d00ae0db462f47e5805a080456247db8402000a3ecc46d00051f3626787f88f8b133c4dc428385061f6a151c305054513f619e8bb888cb11c4232426589fa09923cec0350fed1e6e0c68b4e837b009c4114037806e06f23cac03b168d021e04080868c17020c3054675805619d23c2c67b0f191cfe1e78aae89df176431a84ee8c9f0e9c028864f0e7d03ae02c8571097e12ec116848101d5194e1b486528ef715cc2d64723805a08040394465836a1214232412b87420db4095472195f208fa373c3b317e10f5601483d48b1f163c3bd85990f29163e2c2858f0ef119761e884a48c4b133452d4491892207dc27582988c2f00d45c6834a8be705cc3f985f317ed177e5d383268b13116c30b455d805615722b1cb330711062611781888a230154056446f8b9a17645b4418f831e1122231c12114f911660fa84630919099614e80cd04c90af628a845916c50a4614882bd0efa163c3cd42bd8b1a16843c242918b3e16742c5878084bf011c13881e284b3100461c424b80822f7403d4231829e0232080c3c502020312112c0510c49082e033836282d700fc12a825b023a1972013c8b7004e201a0b3c25504b62bca0afc0070461049e01f8acc809b095c12d8562804f20ec45b8027009a049c1478285042214443da4127804e0a3c1468285052211bc41d8027116e01341b787d9051e0a1410882590e410136373804d0fde048439187b504020484063802f06de092c12a8089015e198c58a85d50b9a0f24006800b00a6180c55b80e50b1206fc55d814502ce056c14e85e90bd6183c131879d105a1f9430882bd024d0136373802f06de0a14147820b076a1f443f7816b06fa1fbc1008285051e082c112804d0f6a057c58a80510f750896147828d01421ff43dd823f0bbd05ae10082550e4a097c38f816b100208943da472384aa096c0218c788e3b084412c462383161a9a12cc25904aa011c0f0451184b20954022822303b50f4e1e98aae82d7198c06680ae82bf096412d8c14804f20ec1da816b004e00fc05187bb0a221c7431187d117da1c8c41a83d1179e057a391c835179e20ac0afc7e5105a057c126471d8112173c324871d104e0efc62987cc8e3b1c741df865317da0e6c405471d97da194c3e24511814e1ed20b5c16b01461eea0b5c0a704aa096c0b5811d01c2056c0b287b5006a1ff440087e5045e04ca0b5c83b014e14443da816b051e0a14106871d0e43)) (q (ReplayFast.packedGroup 6 0x4c41868a04812f025c52c830d842a000c1868c170b9a176434e85d50b7a04c43c98883014624f2186c097099e094e1cb8aa4842b025c0d6c0390ead05261d087e5170a30aa04bc1ad0292000c04b89430f26028c4484149835a025c0a441ed8316303a0a4c4cf029207ae051839712b9052626780030f2605220bcc36d0072314c48484d10316303c48840978006025c0bc8c170b9a17645c78ac082f3025c01c8ac4812f06b404b8003182e17342ec8b8f142d03ce0ac8692812f06b407983a10006305c2e685d9171e13442ec8059012e08b450d8b4d144103ce0d680f300b20e84206844d0006305c01985cd099e2c6c2ec86350c820d9c04b8b8f045a05e41f28a0502520e5c20283c907be20ac4d141af87be31920d6c039099e239c0d4c397121905e61ad843f090213020b4cba50c9104b62268b1a821f00e442340f3876a00e4068c08f015900e61ce8038810313bc2dd404995ae256201cc4cf00720e7c54b4039814e00e426780d1076a02841cf8ac3128900e626780d100720db41b4839f112500e601c839f099e034402480f3025a132c04084cb14ba311c2ee85d90c72191c3558c5307ca13445298b8114bd03ce4c28865099603cc08740d1814e133c068836d02930e5c45840d1873e028457984cf01a20e7c50e8b8f0bb2191c62984d10f8a0e7c54f8557154d04ae48f891b0aae2482087c55f135102065cd86291016176431a808081eb132c45940f389661e4425b84d1173626644d58c530aae267a068c39d007300e41cf83991005032e3458c528073133c01c408197ee2af455a86ab061a07b407b817909a617ea01cc0810072032c05089570372094c50b40cb809200e406580a1014e215c43680b1035e21fa065c0a710c100e60408049076a0e7c02a8039093a24b4405878d13b500e620980cb00722e6c1e880b102960524314862f146a2adc2f38acf02d2087c18f80d117b610b2065c0491345020607989d101ea015c079810f076a0cf404080b1073e01544ac89f70196120c340802f00ae0e845638201099613442e287ef08aa18d40d681a90ce61a1c1ab40cb816200bc1dd880b02e62f5c0658418821f01244cb40f381ea03cc0178057021e2e6c31985cb0fb601ca087c04912d503ce017805707420cf4040812b17360f44058814b0322148c314862f0c66165455b863504a2179c2e5845f063e0d5c1aa86750a660c2c10a8515096a07ac079810f0c321282095c12b01420f4a095c42b0256132c2778002877701641dd445d866a28ca07ac0a101ea029c42c43d38092247207ac0a701e906be01c84cb00b201fc19e8b8f0bb6177431585b50c7213cc1a481ab035e0f4c55a40f59146012407a845c893b25b45cd89d284a700bc3c88b8f17ae0d242ee84f90b9218e41948620824b133c4424049873a012207acb8f01ea176c092885c81eb06ac01d805900fe0cf45c786ff0bb617742ec849d093e18ac2da86390c8e2e6c1a382530d56314c3cf80f488bb117442f8b9b10161e34440445d88ba157e3c88b9a88bb25bc3e084cb08ba2bba024c049014e0ed41a8839905050126024839f099e02844ae404980922bac1cc8a4880930e7c3e2839f15d601242f1855f08a6133c5788aa68093058c02c8c530c8e17645c78ba3136601245024aeb814e2bac1cf84cf152d0e9663983a495d70e7c1da805515d62bce267895c95d70e7c57587c50966134426784b7154e314c578c065153d2bbe34084ef805e1e442774aeb899e22c22f1c5f50c8d12de017807f0c92191c2f1862b0bb218d45eb8349157a2ad41e784b695b70da41b6888c95af015452544c18ad21302562c39511cd1bfe37f8b8e958701544ae4ac1872a281237fc22f0dfe176a28bc5150a2e0d4a55fc49f0c2913be5eb83490fca13bc2e24ab989a2261a2c4c349068e13e41e58588950f03045fc43bb87762e8a53dc47f0815299e1e884288d171a6c323442b82e617821c5c40d089a10aa009c0130715178e0168057067a191c128845d8c8e117431a851518b9120e01686490c8e192c31585c906920d1c03981bb0ab9117603f802d00ae0e841b6833d0c92191c32585d90c6a172455e8bf718ba30ac03981ed061a03dc10185e30c3217ec345848308ba1854621841302f128be18a85a51831280622686988f1315c446c432983fe1e22182c305065116ce2a58b9e84a3094412985b293fb05cc1d8814f17a914362868654869700bc1a541f583ea07e401247e586da1f924fdc7d9098927e62e38a0493e702a447349f181d2100c0704803899e295a3e5c7cb1005178622685e093df0e843408c0b06ad27b60f884bc93d71f2c40d49e9846e279e01a8bc492e728ac1b48a288fbb14643ee47eb8f8a1f34545451b8a32146c2d545b7851627e21c4c02f12e503ae1de838880cb0eb4075406380ca018a28ec33b0b6d124628e8490802305340084499875e1262284c7eb15190d36284834c86230c4415482f106712726189866a8fd303bc13244258fd210924dcc027100526de051894293372e64502430183420c024c7c0350f2f08bc5e245c7875a0622237c46f0111140e5e185c68293052401c879688f7140c23d49818396075c01247778ada16ba375c8d1118a052c47a42c985920b5c17286ea8da71b4c3bb86d692fb12fc33b8b0292e313444884969805e) (q (ReplayFast.packedGroup 6 0x94e1e88918800b0eec34d8005172908560a888d080af0e6c02b41ed87ce1a420dac44f11fd06be34f84be824b0df436c4057872e015c01c839f024a29044c78a0e810700fc05d815b1782038415481a480af0e5c02b803906a206bc1414057872e128c041803914fe12cc1a88a41006a06d444d837d00ae2eb404486630d2220342e685d107920f3c0ff86350b922abc1c48b6106b106d601c81af8146253a0d4c2c90dde1a5436f412b8e4212f2041c1a9025602a404141a9825622fa06ec1b5008e018c33481e101ba035406c83a482d31f6c44d412d8fb6211a095c0a1014a049601c88f8810700e44a7408186d600bc2a4834880cb0a4c4bd8af8809323ec58c88fe8073133c0248039072e0e5454b4049899e012401c84cb04a50126267812500ca02040248b42810304ac032803901020e5c0968159010628d2096c039072e04941b683a100ca2ab42e6816909a218d46298aa718560f940d4412b824a0db41d08065007204ac3528a010d321734229863518560f94096839703532a7c0f6895c825b0e5c553412b80720e5c4d140838242020a092c4cf058e22c41cb803880e3053c4374039899e00e2024c06500ae0db42e685d10bb2172455e8243167900e6024803914ad0126032812d07a6012401c8065058e263c0924049858e00e41da84cf025500e61cd8049011e0b1c01c86ac809301c40328049035e01c4524806503520db41d08aad0b9e19241dc85cd0c6a30ac1f2807118a6114c265894314a2296c0f68a5883530f4c038c07100ca04b604081b9042901c60388065058e0da41d083d7114501c62678065058e02040dc8071042a228a038c2c7076a0d5c038812b80aa216a038c06506d201f419e83a11846173434685cf0c921a0420e85ff006a0d5c31a85170ba218b41638081037209142c4849f1105012626782c700ca02040958145009210640968a4b111a2b6c11080290a0601c2096c145058e01941d0814f08560db40148439035204b4529443986da019404083a10442205c03885c90c960ee4229835b138510ae42a8bb110d5106652486c500c90d6e09080c8809304ac04083b508320124110835b085612c42ad843189a22a6a215c36900ca119c406435b810208841b482c700ca13141ad846716311066032836907420f5e3318421163904ae0958a49058e019404083a1076a0d441e9836d00ae2ab42e885cf0b92192459e83b908a60df452d8a57066a0884123874287a70b1c448412b80ca02041b4868d079231c40408065058e0da43b8846703720ed40958049044212c42ad821506b71344454435787420da40328c230b9a18d428b85cf0c92174431685c90ee21a3403e80570a3a18f2095c06506d20efc1d08c230b9a18d428b85cf0c92174431685c9156e1dc434682c700fa0ed41a8837d099604ac4b585310c7a218a095c06506d21a3461185cf0c921a0420f8c5308a60efc1d085cd0c6a145c2e8862d0b921dc4163807d076a057409586f700aa156c122863d10cd0ca613881650b710b1e267817883d70b1c29d415f8b9e181c0af41af949205645124179899605e41ca81eb02f20e5c032832906ae06bc3544357952e0194040814f023a03244ef432983d605e41cb80651346055454b41eb83d605e41cb8065173228720f5c1eb02f10c7e2188155087106a60aa814f130a304c4e0417982f2295c1cd81a8857b134452d4179857a05e2186c98f143905e60d483b5073605e20d4c30d14ae0c340d48065010229242688a5b063e260c40b8a05144a05645cc431f80ca05544cd430d83520af63298064835b263c50c41a9863e0ed40bc89b700ca02041d08369006a028c4ab84d1077e258448e8817127e0564044868d163a17342e883c9156e18d4316830c82f32b0c52b410f84422c62039c3d70aee1112032c4cf007224341cd84cf0072043c0398903007205e40d684d111ce24440328909101617842158b9b02e223545a588c882f30ed41a886f8821f00e40d44073899e01ca041c3df18dd01ce01c890d021e00e41cb890306da06b42598081037200e41d0833d0f6e1ecc47388dd09a22444039868118a605e448486370ae2313a039c083005e015c1b6808103720e8419e86490c9618ac0a481790b922f5c1a489ef00e60f3c1e582bc821f0ca40874355882631b21a9c01b0d5d05e6041802f0c5605245eb8589083a18520a4c411157d045e08c8ae0812f2cfc25e40818006045c04b83690072132c1aa8353121e211c3f28149010217241f288bf0c960e6c0bc890281030da41d080810fc90d4e267835286ab1344265809700760da4267811700720d4c4878911014622fc032890910160d1c1e4839b120610ac5cd88d518ca23221a9c03912190ca601c80a3117d045e08b8002842b0d142e885c90b9a18d41b48663098a13e426783290c85045e10a83530996025c1b484cf004e0d041da83510f26305c2e786630ca619241e484d111660df43d58859114622d41df8c5310c622ac0908117169a102c2958be486a7025c26582150006305c2e685d1156e18d431684d106d2198c1e4865307422c7418f80a3061b0da41d0895712c22e6c226891d12b631942b8892b061a12ea18fc0a312bd0c36240835706a6002c1f2844102e2112a10ac097099e194c1cd8131876a2b0a04bc2150006305c2ea85bd012e) (ReplayFast.packedGroup 6 0x28f451f8543089e1d4a0abc8ff150626545e88a4482a7054c47a81571189054e0ac815313190856309821511e9089e53f8bd111c906d647a81b511ed085e05e83d901cd080e1ec8bf883fb1b6c46086d4816f02dc444415182a2235a0dfc04717c606fa08fc04709f60a644ff83f1023e04220dfc0470b72308407483fb13e20d820ddc4151196055c483417782ee1dc452a8a4f130e06de1d18a0082ef242c4748907109200bc3fd4105820a11442268a4f0ee2241a082c10512021dc452341618e721d4c1728746820b114c4d0890b17a22952066c10513fe0d8205bc36f144902be1fb8364810f05d405b40838d3e3134167400d831a15ec2254009873e000c0048057001a299203ac94f0d362a12029c165063100ce0338684801b0e5c0048a410736002447c80090106226c004800d129e305c02885d50b9a16f42ec82c5141d0036041800902d21e94033881b14fe2d0c2ea85d30c062b3c0068367177e1d245af83eb07e22a142068033145603f4547844f0cba264409081650f2a1bd4214842708ce053c29e89cb02c21a142768be507c209bc294850e80672d7c3a48bbf103605241eb400d9686174431685c90baa180c033803b179a02bc39183bf0792042c0068991037e0974072803302ca28aa019c15b172208b41dd402d96862ecc2e682430df900261cd8003010600b4451808301a200b400483971491002601689570376002401682450106019c1b78033100220bc60b80af176a20342ea866302160034029860d0c060f240df825d053a033455d89970bd217ac07286110c1e2e44131822d064a0922016c177001206ec0168075010600cc22683a30946009c58d836709a22efc3a48149116901d60dd8009005a11341d184a3004e080c1b3836f177e1d2426883eb07e203f41cb8a5a805b06ec041802d17fa22aa016c1bb001200b45fe845300ea08b401988370fb620cc50d8c17035617541db860d0c0616f40578bb3049206fc10b82a1060901d6353817102fe1f6c4ec83b700e900b60dd8bfd037600242518027010e08b450d84d1005a2a8c1b38bbf0e9205261f583f101f9021e04186a7032e05fc10787db13b2053c3674075829e104c043402d806606ac5a18b1b044e1752004c9030376128c013817700120d9c5df81b70e91002619181fd0376020c629864b0b92192422683a3005a1f6c107872300ea0034004800f00a6310c0a488e706e61caa0a4c7b70f6618ac300834706920f3c1e5845b11ba05240df84d50bde2aea191c1bb02ee2ff4484422787022e0a0fec083108d06ee0dd805714d906ee1e98083037607f41a0836f06460db4229808300ae29c4107837d14f20804113871e86db020c0dd81fd06de0d04107837d04021caa113c36d044d07f602b81fc864711341d1820380662c6a0fec397147506ee02b889682ef020c056417582e6113432740b786de0cec016805100fe1134629864f0c92192c241817502ee18ac2e48bd7069218841e5820303fa06ec05b40838146020a15ec3fb06c1020e053839b010601841bc836107d60fc43c5882317da0af41f38419103603f419188f914fe2a3c5428991081a113c32e4419857a0e5c52043e7810601841bc836107d60fc441182bd072e28ac520881b01fa23e45f683d794fe2a3c3588a84874f0f4433242bd87360af218fc9e307ae053451b42bd8946009c0418061072e0e9c18f82bd17da0de441183610f160fc41f580fd07ce0c8c4ab895b054a2472191cbed06450f9e2688946857b0e9c25180270106018415e837910460d841f883eb01fa0f9c2188bed0006106460b443f829e10e64fa8c2487cf128c0138379104601841b083f107d603f45f68add08620f9c1e8882b09a22a8a215c6c705310af62518027010601841cb82bc864715ac0b28add041a0cc45918afe863f0e9c0418397063e0c8c21589570946009c0308bed06f2208c1b083f107d603f449f895b0d622582215c39701060e9c18f89430647128c013806106462fb41bc882306c20fc41f580fd08560d142e68a2d13a22a54249869a88572fb41a284198b9a13444f1814f07af278c34d8aa28647128c0138061057b0de4411836107e20fac07e82bc863f0e9c04183d70946009c0308bed06f2208c56e836107e20fac07e8431006a0c7c04685d30b9e2b3c32483e717a20f444158a3306462a8a1f3c4d1134d0f5e1d384a3004e020c030839717da0de44118add06c20fc41f580fd0f3a292404485d3159e2ae40aa8a2514a21a4c52d43a78946009c041806106f2208c1b081b787e20fac4b880fd86be1e2c59985b301d502660db802481070e6c02b8a6500ae0e5c4788a3b0006015c4a58a6d074e134460b8a790b9a04a4320808306da0cd42ad8a710b5a11342068569088605c407680fc8107015c2688a79182e173c32483e70b9a17644b98a09006a04a411781330132271c0b88557010629c44c483d107ad0f9e0948035077e198c6298989079229c401f847906da2d344e38a29045a04cc50443d7905626221e9c05711e1022e15f808a8227011c1388165022614fa175c221021e156c46c830305f615b4565408b82a20bac045861a8777283c019813313950ee601a8132874b05640a789268743017c060802486db156c45b436984422c7a1abcad107150b1e60684b08553204c37d88450fbd))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc02080611662033404580af02de06840cb85b10b5a1c142b9869f0ada139c4b180c2815f0024258807700820184598808b015e0cbc19b81d1033a028c030826d022e09be555807902020d8208bc061008201ec1a984fb022d09b661d813d04de0d4a057c08b015e1c142d840af80ee1bc405180090082018459880cd04da16b40d28573032a2c8c14b80ae85271a7c6268ad884db01840668c3b0b5a15cc34f8b0b06a605020e8c1cf02670de403d40c396160d4a03bc009015a1e94033808b08ca12c41cb807704aa1c144c081d1026605bc0d08b91017e04e40618be504da13b429d8be90972082c1b382cd05460a161b687990b3e1dfa099c7050266196432f817f0f460c440d241d18e0a16c42d481a10a1a067434f843b080d04ce52d88b5151e0dbc166407789620e5c0568067011600240e8813302de06840cb8b91063a2aac03b813905660a4425c8c1d05520454149828486db16642cb85910ef90ace0b78a3706da12e40c782b286db082c1b382cc863b019c3fb808b02de0e5c00481b906a6050c273869f09ca135c0c783e3063a163c1b6838b076e0ee62d0858d0f0d0ede35f87e90e350e2e15482e5070316142cb878086db0db43b585a10ec10db62c285970ed90c7651b82b385660b364d38a5b12220efc54d42c98d761c5c3f48774835306a43b342b3850a098652d836f116906a63b487150eca0ba43b1413383a20e5c00480ad011606a40ce82130d4e0d4c1168bff027a0acc32f8659026506a605684a3034a02740bf84bd0cbe0b3424482630a422c9413082a9059206a42cc86e4855313445154261946e0b240d482470d95074600480ad00ce022c5ad81d102de06840cb8b910b62061403b8353028507460568b5b0962002403382a9155616dc0e8825b04c209bc59285b08553002404580ad0f4a019c25182a9033a0cdc35383530e020c7216fc6f70dd20b7c37042a9815a1e9425185b1034a05c404e817f097a1224154852b16510aa601382a90f5d0b6e16486dd0dca0b6c36f4323945602dc36682470dd90c16056819b10210a8e1b6829388a2114c54a428d87c2039207ec02317bd034e02380bb09f60f6a066c51f0c8902be1bc80cc81170024057806101a6011c14980af00c20a8c03c836101fa0f0400483f901a6035c18282c50fee056c328828d028a11945f6814907c213b42bc84bf045a022c1918aab0b150c8e4f18961094e244207ec0af00c20a8c03c80d3060a0b143fb815b050e0a5408e828d028a01841b08009072e11945f68149081614b457d84d7010603f414e831f822a0edc142429d853a28aa07ec0fd022a0a1421884d1089a2a8a07eca2b146628dc07e84510cf50a4e06a8292822f0184328812b06ba045a182c0090ca202bc03084a30546081c104807906c20fc43808298854715ac0574115822a1ff43b94115822a0b9416f876e822b1d6c16d875e815f04dc05740fd94560a8c51640db8596020a057c009022a034c3288305015e09ac06a80db13fe03f20e3c981096103f632880ad063a2e42057c009022a011c0908261015e2c9407e8732815f0024023811501a6056c1cb8121060a071c06b80ae84c30a240d9812303c102be0048651015a06840338b91004a08b405784b9063e0714130431f80ce0ae418ecb8917c904ce0998a3684c316bc1308a2b0b160c8a130c5af063a162c51b40af80ce02bc10541c78012011c069815b022a0e5c09080e70e66007c05c80bd02460ac40048465015a2e4420381c7097609845588a7c838f08b4328800908ca071c25c8c1d18320c7c1b6c28514550c8e4e78a15148a0ee447f431f85420c76268813393c6288445a8a5b122200bc0994115851e045218cc677047e12fa189c2a114550c160cb80d2850b23e41eb8a40838f16c42b68b9e822b0a1438e40fd964a1cd412c40d38ca2002423280fd04aa09dc08a82c5038e02f406984ed0af212fc18981a485470e2c268866112220c7c4b0408b946627645518a950116286a0e3c00901fa071c030804705272f242b54249842a23e43468a40842b08543468a510c9a292210ac9090c9a240a0e3c115026f0b1440880ac822b002407e8651026e04542b54151842a28aa08ac26b04aa27fc02381c71616045405c8103171104de00480fd04d60954056811f8ca2002408f80b905322f9424484bc823f011c27d8b29023d048e2db8151042103f6004804708ca048c14680fc824700243288123026e16dc1498a2b008e128c0b381210cf216e40728215003e008c12c8ad903c609bc2578248826f002402381368247011c0918207041203ec14c825b159903ee03080fa8247011c59781e1004606cc070812317b10a4e004804708ca128c01382a301fb0a4c08e85b9004602f40f0807901f90a561978bff0cd503f608e80e5058a0a1c14a865101fa0f842768aff0af22ffc25f4293850e0a4c0238211026f04dc0f042c586420c7425f42a38012128c0138651008e048433c85b901ca2b6400f8023017202f40f08b0b04de05360d28259029909be3288b11066e2ccc0a8c1f313d9053625180270ca2002423280ad033a027425f826f0b62098c15084d1029a0544483414d82b205344eb42a18b620a762688a3684df141457242638b62196451b824985921b8c36f86e505461b7207dc0b907e2045407d81088487) (ReplayFast.packedGroup 6 0xc0205bc6510cee12ec14c89ff007a0d7408d819d021101de004801d0442006c258847508ca0bec03b80b705ee16b42d888cd15bd02de1cb807706ce007400482210606051417d84b108ea119c3288033073e2b9c33b84bf01b60a4457a870304420bec18b811b15ce0d9c18184b108ce0b540dc84a305360ae4200814501b603a40cb80e080ef007400482210606057417d8077156616b203bc78b003a0024110830302ba051417d839f006612c423a84670ca20e5c57384bf062e02dc03b8af501870a4406140b796f2139416940778536088417d831715ce0c0c38184b108ce0b540dc84a3023602dc0a2819700ed02de0cb80b681d316841c083b8816f02dc15480e189ea05043aa83090e8d01de0d480db05921e142cd83b8807b27fc5fa8298806700740b28033003a00241388221095606fa019c01d001209c4110824f060602bc03b401d873e007409480e1003a01840048041006611d423b846708ca015c1bc836107d62de401e814903cd00f62518027007a26e4360881281cf046403080cd008201ec1b081c9020e2c2a070c01d001200cc07380e1003a018406680091392068c0d080fb0b7215ac12d8b0a81c3038400e80090066039e0ea856a81c30384074801d006604740ad80e7095600740048041006611d4149874100c2079c12c831281cf007408e800900c20334020803301ce152c08285f117f10416020821681cf007408e8061019a002402080330b5a16c4598856d17f202f412c80e681c3007400480e1006503a6019801d0012128c0748bcb0fc6041412b802705b228aa082c00901f601840668299058a04740d240e9801203860e9856a80ef006c02380e913e216e43c58ad503b6008415e401d80ee068400e40db82ee055a061c15704c205da05bc26102ad022e34f8318803b04ec03b81450ca20024019847708ce02b40338b91047600740b784ab016e1c143ea808b027225945f4853b0972082c1b383130186055c1428243044e06d2061c105050a05da05bc033015a0024232801d00ee12ac061819f032e04ec0dc80b70e821a7c0418185089213941a68132816f00cc05680090ca20074381807702de12ac06180671722065c09d8a2b016e061414e40b78286258c00d80db17c90076056806700ee00cc004801d01aa1f5200ec07702b60a4c09d803309561d045158009015a01dc09d80471042030c0cf80b7003a076c09180db856e0a8205bc009006611dc05b807702b60a4c09d80471042051432883c904062fa40b0401b803620c2057caf70562048a03bc13b001200cc23a80ad00ce038405780770e0a09ec15687d50516040406283c3080d01de0708009006604ec0568703015e197c149807709561944004847503fa036c51b87070cb1036e0ce86a70476019c59d8b3314660fc41b284b9086901de0708009006604ec0568703015e197c149865108ee128c16c80b70db212ac14e80ad00ee098c0d2852b07fa1b1c59440af88ea05fc3d184ab187604f434f80af0036008c08f870503aa195414885ab01b61b2412386d6823f076c15b82b1052216ac06d86d3146d038605680c30012019c09d8651008e059c08f8121051609ac33c80e101ca03f414980bd03b60ac416c814d145504ee2568032822f054c51540db837628da057c0830a720b2c33b84de811716c42d481990d3e050c3f3825b166500ce01981290ca200cc05683050e06066c353823b023501de056819b00ce1a9c2d685b109720ffc1b240338116036c0b7819700ee00240198041014602bc25782090f52078c01181ae8067194404580db032e05bc03b8009015a00cc061823b0c4e045c2db87f3095e0b1c00d8be2822f002425787c70285036e08b8077001204ec1098209047e036c14a833881b70024020808b04121ea425787c301b60b440e8423f80c201e41b08385001208243eb80c31889084e03b81170276128c57b82130c4e12bc38081230556074616c829c816f02dc515413b822e04ec03c8009008201841b084650be2052209dc0770a96154c32881170116002423284a3015a2bdc313813b0cbe12bc1cb8701167613b409182ab05620b6451580b702c20adc11f4161842a28aa09dc1d102fe096c09d41178012045c0b041d18ca2154c2a580830581058603b808b0012128c05680670186189c3d1865f072e12bc38081dd0e0a141c57481d10aca14d40b041d18ca20024232854b161e13b40e88367049208fe1f583c9080d0746004846502920d820b0c4bf013a0692099c14102661bcc35b87390e221fa43a6413382c204cc387874505d21d2a0a0c73b0d721d3c3f4871282670b9439e870d05d21cda05fc2df05ce1d641708766815f01840048041026501de03b8061001201041cb808b09622cc405780a3028205bc0cb81af03a205bc05f81390342018406681b906a601e45858361169e08fc1fc826f04da0a8c154c5a10b2e1af438c87790fd21d82151c115055109be16687850b420b243ae423f847e09b4142836d0b3a16843c1426d863e28da11fc2cd050a0db42ce878e835f13ec0a1869f010612fc165823e82830024258807700c201040e8807701460024258804100c22cc404580db04de002403b81178082018409940db80c203340208c3b022e0d4c58582c501b604fa08bc13d028213ec58181ae81870b1440840af8012)) (q (ReplayFast.packedGroup 6 0x86422c80c1020e02e41f180790809019625180570036009c02e80f90b4601945a68807063100ce1cb80630946015c00d802701f201740198b0f013500ce57b85b70b460adc0198b248107156429e8a29161e022a031c06300cb0e5c04d406381f22c3c04184a300ae006c013805d01f2156c00485190b460194020806316b619dc25d8459091a078406e870480c7002404180650946015c00d802700ba12bc031409b80ae006c07c839f09460272032c4a300ae006c013805d01f2168c28c800901060e7c2ad855901ce02b45ad86770976189c22c848d1452037438281e100960df4032818f02de197c37486e105ae1bb2041c0090136015c00d84a3004e017407c85590f12029c23b80828137006c07c87890946015c013805d001211dc233809a813b009c02e855b0ab214f40458a288137156c2ac853d01b6022e5328a71147623c4536840d006a11340ac8b868107119c070406594ca29c44788a6d036e2622031c0410f8e17dc0ef82190255009e013880880bb017403180f90ae2272459d831880c7017437880f880bb018c05180f9017a0174004806300ca006c041807913920c642d386510082088419b812900be022c0e581c7013a101c06c850c81170d4c0f08219036604aa041c05d01f2002403289c90632169c32880630082020c10381c516160464083840880bb018c051800900ca088407c80bd0ca2018c020877b063201742b682f7025216c41fe85270a56017c045809b00f20d4a04dc705017211e406a81950349022e3348be680bb015c00d800900ca088c11080f9017a28a4328839b00c60104045809b041207140e78b0b00be0174601816f0cbe0b6a04dc04101f616c404d8705055e04741c9409b8496067c05f40838036015c4078337065e002402081a30725018e07c806315ee02bc09182b70b61018e004801b01ce0194110822301f2015c0318083072e0df451480ad139219441cd83370342067404f809b17ca30ec56c80bf038e02e4286842314d9020e004801b00ae119c23b839b01c1018e07c800900ca088c05e80ad0442020c2d88b5b0a36140438282af0b5a018c065856d177a071a041c5b10012015c00d822114520e6c041869f022a2994536844d14e1032e61e848709722cb2041c01b072e0df40418008817b12b4032c0f900360024258865100ca0414065810111b215b45fc847501460cdc066805f0caa02f43ea41018196002407c84b10ca2006c03288d90ada2fe408280a3019a04042d840cd97960332065c00901f212c4328801b00ca23642b68bf9020a042419a80ca8213010410481c907422c2a065c009020a010407c86510962006c46c856d00ca0e7c23383970736015c05180fb05d60734133805f004a259406581450ffd032e46988ef11d623b445d80cb119d03ee1b3812901f616c2082c01b0962119c1cb839b00ae0382080c705055e02f402f87d481f714ac1c940f980ae006c53c84d114c903a61a985b8819b25ec095409d878a0332041c221010600241cf80ad072e146400d80e7097619dc25f848d164a027411e80dd06a6050c0b7865f017e0c8a041c4b1097619dc110848d09c6020a073c39705050386532889714da29c44b48a3a81b728ac46f8a271466288c01a89730ff5033608383f481870de407540b793920c6200dc39b0035007613985610a1d006e0048465003a006c03080c3019a010411087c306f204a42058361078202da066c01b00120334104801d0442030c08784ff09610336004801b008201841bc8ae28187002400d801d018601040308b31095603341bc878b007a0d841f58bf90af207aa061c01b00120a1c144804100c22cc4066837901cd02de32884b10ac2161a00dc009003a02dc1cf870300362d041108465096215842a884ed07e6111c0c580ac816f002400e870300362d0405b857b0aee2fe41f986c7088e061c14c8331003a002400d8703016e15ec5a0857717f20fcc3638447030e0a641338c2d0956088432b40b78cee112425f8c09160501263c5835f0079006e004801d0442006c2a884ab0ab6012417a843d03ba19dc15882108093007400d855b073e012409b8c1880ef1a5429681dc8093007400d85610ca215440048465073e1c0c27684bf09560884024807703ba1f1c2fb82f907d60d841e38403034a02740564049803612ac004801d044219dc1b48ad50ab62bec2b086510aa211941cf870309da12fc1cb84a3015a02740d2814507d60ad4203836707920a4410a80490d1a291203bcaf70b6e0844019c1f303e2130a00dc0330012007411084650ca212c423a801b04aa099c0e681d900ee0bc417989c9034627fc01280b7018610f438384e5069a101c080819d027d02de32886770a762a1c14c40778012007411084b1003607640e6826704aa119c3288033072e0e7c03b80b7018715b42b98bf913fe009406083c5085502de00e800904420e7c1cb80330962119c00d8267039a076403b825508ca2b9c34a82ff02ba194409b89ff0afe00942728101069a031407c840680ef194433b84bf0b5a095434a829100ee051429782ff02ae0c5c14c8c3b084a230c439896913b9006e004801d044212c42338033072e0e7c381801b015e2bdc091830305f60adc0a280770b622b9a03bc5ab0185006e004801d0442006c381807706560cc419a80b715ce) (q (ReplayFast.packedGroup 6 0x28f202dca81029e0182020c03f072e00145f6803f0012028c0208b9700b501065f680a300ca010203aca6113d22532032cbed0146253c4f48a6480830024020406382a2304c08b4061939a304c4c9405f9826264c000897480b7290c02d8a38807f00140518bed007e018402f84c712a20004508406191f6131c47e405f952229a44a985c7142501164e689c5125227a44dd403f800a2fb4051803f0ae21e6c18c403f952629ac47f8a150b8e2552005c275051900160538004800308dc1d9849b02be069c2ed8000800b00f41cb8005122200f4051800914b62aa44b082c314410016002803d007e002c0048756807f00f4002800b001200fc19a855b0b6216b4293852b0636011403d80a3028a05743a88063184617342658064807f00f41cd803d000a002c0518005007a00243a88009007e132c5508a99054a269201fcadd099600d43d0808d0b9a0194550400b91f229041cd800900160cd42ad85b10b5a149c295831b008a01ec0a2815d014600d401f4045866a04a42b5881702ca028c56e820d16420692005ca2b008a045c0518009151a29fc122835100da00d404685d3159e17342ec833b00fa2a1440e8991129e126420681c3077e299c1e88ac90dce125c1b8842d001610dc31d8545067e170a022c03501462b740a8803f8112173403a89ca800b00f40028009094605e4008c4cb14ed001601e8a8f0736004402f8005066a156c2d885ad0a4e14ac01f8a3f147228f44dd897f014617cc4a0403f91f20014004831b00f605140518009007e25240308a62800b197c0228a3f0146001202fc0110252002402f833502ba156c06085ad0a4e14ac18d807b85fa0bfc110827c80bf2a140088a2b0012011452188e3147228f44bf833d00620d0c501405b8d3a2502022c009022e028c47c8a65007f308c2e685d9007e1a34022869d00b50116129894c807f142434e894e802304a4022803f00222a1201fc7b10fc2201440a87dd104e053c1e483670d1900460228009014600fc0a28165002100fe0228129024e028c01f800900f60cd42ad8817034a16b459185810642017c2718195052e03fc04c407b82a20046008800591c628e44dd8005128100460a88a2b00f622f44a6892912a6004449d407b91f2018661185cd0bb21a6c4e2869d1399011640f816b0252060463280bb007e19e40048b4b033a05f45c982af0802017c14c807b03de009201ec03d008a295c267803d148201160308045073a1442030c083013a01140de8aa701aa01843e2883f06f2208c1b0878b07d60fc459984f1018502be0ce8184813b133c041c0831515021e236863117f5020e0418045007a0e74057408380aa253c04183b1014e02f447c4045807a027452b809d008a2a5a000c0011591011604180bf00aa027401e80db0a22021c4ae8045089a22c4017836f02ea1e444d6834713be2e6c4d1810b0799021e02a808710b60b744b44087800622c441c883d010d036e0538083017e015404e80d512ba1134206890d01b6197456e89a281b7243421f89de817f2a2c04ec4cf007a290404180bf00aa027205fc0a7017d03662d883150b51032e0c48a16817f133c01e80831482015405f88f8815f1444520403d807a032c05780d5807229d201ec399072a00f2060c5af17260c840d2403d807a02bc06581bd0106243454b837500c21f1441f8aa706c22ce4242878b07d60fc459980eb01b214f451a8c4102b20d5a01ec0af0196020c01e8a3501822a5c1d1890d1162257462080cd80a217342ec8c011439030606580af007a03340de80830f4a28d41d187c5121a2a5c55388b102b210340148b87163614f41b387490f160fc42b1403d815a1e9405780cb037a020c3e2890d152e2a9c060803d1345030619a81b706ce0302066c0af0196020c2268a968197133c05740c1877a0332057c0af151500f61b983df02421e2c2058b5b0a5600f2057c083018202bc54783990195027604e889a8197226c47c8b430b9a03541ca8a6511f201f40658a7e81ab226c1ca87cd11f229fc5a185d3159e17543478a0f092a0354515854702b230bc25483c908ce0dcc1a740d586e6207c40d833501d6035404e400f881a1254463800f0aa9027653f894f013a283a06cc54f01d5033606a80ea815f03040418a8f019a02844a78395113601440578a7e819b0e543e68a7f019a103444d88f91686174c567881b02d2083c1b980d9145608ac0ac85470d9210b40cf8197015a0f24408840b0a56012206cc81f10360cd407580ad01ab1d245df83eb0a9d033644d88f91686173403e8a65019715341d440c18106029c47c80a3017f253c1d880bd8312283a057c8c7141d027602888c68137091c177408b87620622041ca9f099e2a1203cc333065a0122032c95f0d362782031c4cb1541017626484d100122a3202dca8107a2264a02bc4d109922a32020ca69148623f44a9898f142500ce1f48b2a803b11d400e402788e230f200dc103032900261cb80410146006c07c84a300ae009c02e80330b4a19dc25d848d001223641cf865116b6156407380af01ba28ec53688f1077e2622020c0f90946015c00d802700ba00cc2d280b680670e5c02b801b0946009c02e80f90ab60e7c041800900c600cc10380410946015c00d802700ba03e42a985590a32168c1cb806516b6016c25d8b0b0232) (ReplayFast.packedGroup 6 0x87c0b6832900461e6c12f8aed15fa12f2039c009020200240ae403b807601ca05ac00501a100de09a80128057016431440218fb61b4200bc131002e295c00b8983029a008401b8017005602242e685d900a20434312408b82e20e0a01bc01701160086010801713e500860738017802e268c05a8021002e053401b806f077e01fe1c78a9680df02a448640378676014403f836700de1e2c054883f10760fb41c785c115a624340068a97028e277c024811b07a21a945e880b1056a10242e685d108ce0abc2f28735006e000a05ac0171346008400b814d0152243454f83b1071e2a5c06686a480df0dac53a40218202005e037801700420534017805102d202d44c4837707da0e3c2e0835f0f1600344cb80890fa225ac2e685d30236104c0a785d9159e29f408683c91626269a05ac02f075a0dac04487cf0fa607b2037c1050043032c00b814d00a201b403786a517a20efc05a85cd08ce1f641b385d9021a052c1f68ad30f160d7c0068019004201a426e829902360ad420482af03c1052e2668a7880df032c00b814b029a00bc028815706ee0fb41c78ad30f160d7c006882d13fe046c04482b514fa10242ea85d109d20abc30185c90e6a01ba0abc38f01ee29b20a5c14d0196005c017805101ee020c04485c1160217340a380d502e2176455b83828197032c00b814d02ae059c1bb83ed15a61e2c2e0835f0152003420d88d50f6a104c0a589ff02360ad4202840909d214ac15789110e6a150433883a682cf02a405a88f082af0e3c05489028197005c065815707da1b1c2e0800d02ce2e6c3178acf07a20354209814b032210b40b88541181e02e20b3c5c107da106c1b3835f15a627ac06a811b13fe104c0a5840508120ad4274852b055e02e439a85410fb20e9a0abc14d002e032c05a8082819703d41ce8064816b0dac05a8b9a802f005c4ce801702ce05344cb8051118e25da00bc1670676053402880cb02ae2a541e886a517a20efc0aa80170ba611ac234836706d62b3c5388837106a133455181750a7a151c22e80ea82eb10bc21681030822103c31f41578196055c05489088197059c1d881750ff2032a0b5c3770f1605aa0bac157015205340b3890300a200e20b5c11b00920cdc2958a7b01d5055e05d8167029a01440ab406f805e1f643ed800300de1bd207bc02f011217442e485cd0c6a1764028807f075a171c4f38bf7164e08d411980f7005e0cec128863506d62eb4348880d0cc6145c2ae8205036105a605488c882cf0e3c0ae414d812e224404b814d02ce225c4c78882812f02ac002405980b20eb42ec863517ee2af40b8822d012d05360b3816102d222444588377068a17342ec814d15a6013c08684cd116905a6055816082cf058405580a9108d058600280bc816f28bc05b415d899a00f20abc0f5118e02620a9c0c903362d1209ec495045e04f2029c019003e014c4ff412f8c0a176411786a1025e19b2045ca05011629420a8c88f011621ea0a6c883011622aa0a4c1ad14dd05064828345149904f61d884170c1616fa01dc03b014d04362b88b4d021a1122003c3b30472001c10d413b898e229209cc0ab114104de26380fe82670b0c053413187220022008c01102a1045e0088116825700440b4412980221baa093c0111519048e0088a2a823f00443d7411d802223f208cc0111011045600887c8821f00443fa410b802220a2084c01111a1041e00888da820b00444c841038022115a080c011151503fe008889c81f7004447a40f98022204a07ac01114fd03b6008888a81cf004452040e380222632070c01115110376008889e81b7004454040d58022272a061c01112cd030600889ae817f00443ef40bd8022226a05dc011150902e60088a8e814f004443e409d8022283204cc011141d021e0088a1281070044532407b802223aa03ac01114c101ce008887480cb004447c4043929e004600883b5000900e646388dc8023133c01c8011008629d2031c895005b000443d401180220e6401686ac80c308bc50f402d808600b40314043872e0042016cc510023004452b8011076a00243a84011899e0044458801100c601840088043099e0e74016803900ca23ca016c05106de00b2032c39d160205c461b85db174a2432021c0610022132c267803914ea0ed40de879117ae0f241a083ed00ca2a9400686c7152e20fc08d8b5d080e058c02180e301ca02e4157829880cb1e445eb8a97107220f448683d10d050186267806080c70ed4268803c80c304c4008c3b50012004407a405f8586220a008c4cb073e00441da805e802300e41da800900220e6c04283b5015a00bc1b783b500120184265806307462c6c2268a9880c70ed40048aa080c3019c1da80090c46062c1f6844b06ca064c59a405f8012243a02ec63718550106020837316f60fb45b7835f00d6122c2718b01088a06342be838702362cda020c04106e60d7a020c3730f160fb45b7800d090a046c0398a7c807f05c46074005807e0174002403f800a134400284cd151500160028bed007e00e402080090021016e0c180ec808b0cc41958298808300fc0028bed01aa133c01fc0a7007d00ee01d8086807f23e401f839b008200fc0048005014601144aa8a8302aa053c02f89ce808b0e5c0318bed066a0514051804503062bfa022c009028e016c022814f00ea)))) (q (q (ReplayFast.packedGroup 6 0x36000800d098e243a016c391001702d4005839f0201002e2638040800f0ddc5b7400180620e44018839b01ea002c0828097000e029c000802c800f00a40168097000e2da400085db0b9e08c460980c0806300c4014846f005900c60168097008900b6006802d012e22ca016c02d00820e3452c402d805a002c4d280410722025c003804106ee2b4c0358b6f07da0484204846108c60f241af8341010a13845928021154a2c1c001402187da0484204846315a601a403580210e6a063406f88770d2900b6014800b005a00c44c5402d805a29dc0148097000e1e5c0a48039182626d201cc84110860182016c38f0081001e003802900a21fc401c4007805a029c0168039000e03fc1cb82c301d900b6016805f007100b601c838d0059011626388b08073003401c8a99008a00341c780e1010e0ec40294039801a00e402c4053845e1a5a01cc00d024e0034031805307620e44037803913c901be022805302b62d0c2e685d9044a05c45a24063808a0034014805113fa2a82030c029046217442e485cd0bb2002c1d68389012a190a02cc00b134900c63cb8978801f00c40aa8ba08017002c02880310fe2003c020c00d024d003e005800d071e010400780590d4a17342ec8061176e2a82030c00f001a0182029c00d15410106029838d008101660068a9880a7003c1c88341071e00340058051010a014c54e814101ee173453785d9156e1704580814701162752029c00f001a002c02886a5077e17341b585d900a6024c0b88b0114ed014e00580530d4a173455b85d9077e0dac0288155001e003411780910706282c2e089e080a7002c35285cd0bb20efc1b58155001e0034067882502e22c045054041801a003c52c4039831226d2007c03108de002e0b080ab0072003c0058062801f0e5c007402b82aa199a007c00f001a00aa007c041001a00e402c80ab112a003c1ca8052801f02ac0074059898e010601c80ab071a224a007c031011217340068041115e003c4434041806202242e685d9001a00e444a87ad008222645c7888680a704ec00688a6808b003445940398072131c01c8097008a0e44099404580720b0c04b8884807300e41a0800b0156049a01cc341001622ca015c005026e0372011c1590e11005e0468ad106a900560aa814f0185004e01483af081a2eec044801517390036005838d011e0034042800501590036005839900c9002e00b80230016004c015400b80162944022800d007200a4028802b071e002c02989fd137d014e2ef89bc808b00e400b800d00162d0c2e685d914a208940b88b4a807300ac098800d0156002c0a888928057039c005c0170046002c009802a80432fb402384dd07da04842318b6f15a610241c383e115da014c295822900ed002e0068023002e00ac098838f007200fc005802100a200d44ef89fd153d0086098807e8017003401c83450b9a2adc2ea85bd008a005c011802b011e0e3c01f805913b2053c0058a33006e286a005c1310156059400587d9041e11f40104059801a00e40228017004600ac1c7803f00a200d44fe88c71365011600b800d004600ac1c78039007e0d142e685d9152a0ec41938189136100fe1bb813106be02ac090808502b6060401d824d00920a2c069822b0a160f2437a87d9152e28d4107800302b208043644039802e00ac0118131071e02ac0068039007e22b4452887100e210e201fc017001a008c015803f015622aa01fc03901560e3c01f83450b9a0dfc0078868807f02ac19d886d027204f443f403986ee04c41c7878b06be02ac090815b030200e41268049115a229414580d310f2305c2e98acf007628d407988b9166605ac2958776807704840c0837702b609341af80490516034c3c580ab00a60cc413480e5041e096415c403982b60934090818102b60ddc1af80490516034c3ec86f5079211e4072840b04d209e2015c009001a02140028510804704c40118a3b001a008c04b802b112600a43cb8a06805700344fc8023801a005c04b802300560c3453a402b871e00ac44b8a6d00a22d0c2ea85cd0ba2187c2ec8ab70b9200e460989c7029e00ec33e866313f60f5459e83c918e203c451482650a8e026a01dc051021a13343044039912e2d0c2e68a71001e2822015c3450b9a176402c8bf70bea05c41b588ab02e62d2c4374023801a02140684019960e19f41008794801b005c0118039001a004e1bb8ad30032007c09083ed08122c045c08197162d00360988023001a02ac054884711ce02ac09687ed0ce200ea006c017008e00e401180ab015204845a0801306ee0fb453e878b16de04c4569800d08120f8457684dd00a60e1c15b8b52802704c400b8023007202a4473838f182602a4015890311e20eb4486801311c100ae05580a918e20f2442388f1005e0dac01583468027004c46a40398072008c1c8806e8073008c05580a9071e240c42380510072242201dc08111e1002e090832904b6007c08982710192059400580ab06ee0d7c1b1878b15da011407481a516460842009c01311b9008e0398065001204040118123002e0e740028c1301ea02f404c80d5057e004c1d68083099a30141f6803f0171008e07380090202008c00b839d02c600146098009025611f410787d90e621b4407a842100760d2c31480d5025e0262011c0170242058c0058009011e) (ReplayFast.packedGroup 6 0x3c09084a30016010c1c6836700be00fc26287a7019e032405a400180222d0c2ea85bd0b9a2adc000800f00860e34251800b0836136423d8121000e005c0428229003a11fc2b3840b0a0e0d9c02f8935019e131200ec56d016e16ba000c00b0946106c00785270a6e08740008036801f001c021801f00160184018801d005201b4007401d80c200c40218377001600bc014805300d6003404883d1081a04c4252802d089e00ac01c853d0a8e03ac03c808e80170074005402f808600740558017001500a61c680428043010c00fc0ab002100761c78042802f004403880610062021c003800c802b10340114011811a02f2003c00707220052003c011000e00cc0188c130082005400e80ab0b82003e035800f0c66175c5a1807e801f018c037836b0101001e00380110169001e0258011008201ac0088015001e02a4018801f16861744316802900da00740a7800701020dac5d68b6b00b2000c1e4801718e2023a003c011015a048400a808b015200c402083ed000e0ddc2318ad308120f241f081f9164a185c57680210005003e008802d003a104c02080110866012c02680b1006600c45a184f70cfe174418585e500d6197400784cd005e17f4081404d80220242025c015002201f2020c38d002900d60548030803b004400e800a806702a400a402f81de0332013c4cd0071009601a80291121007e008802c803b0e3c00ac0430023029404a80a3014a005459583ed0866062c2c183fb07ee0fe4008812b041e007c00e8282803f1cb438586b50e560a9c07781030ce619bc35185ed0bf20a7c2928111019a1c9439780c7060e2ba4393401596560fb405280110b06028c0c58433002a007c095820f06fa0a0c396870b0e561ca408186730cde1a8c2fc82e304fe0a04066401f814a007604b801c802b2cac1f680a50022062c2c18097014610cc1fe83ff0256083c00a8283003b0e5c3f540158e161ad4395872901de040c339866f0bda17e460d80cd0e4a09fc34486b280230294017801500222cac01283fb003e0f040c58c6b012e028c05083ef073602f41f1801d008e00cc2a584ed004e01042c980d703ea123a020c32f066e124404f4033812e007c01280a1165600441e0801507f20e6c05180bd003a0fbc0c58c6b0b5216c406c856f066e13b404f8491004d00560088b2b004a0fec050802f07360f8400a80a3003e0a0c1e480650d1a039a00ac01500b6045a017c01f012500961f68b2a803f0044595809707ba0fb41e0818b18d627ac224856f0aea11cc2768c3d0a26123c144809e80232cac1f2818b18d6025c051801100660fb405e89eb089215bc2398399069e0d9c04181270c3a010431b40118142024c1cd80a30022019c027801f16560f940dc8097005e039c05e802501f6036c03a809d07560dac0af805c805f062c0c7814318b61a7a012c025023a042403d81070756104c1b584fd00b9009601784a3011217342e886350b9218b4041802f06d618741ac8a73068e0d240f4873e803b013408580bf01f21f2c08f811908260cec03b40118146039c02a839b017a004402580f880232cac04b80a101ce01541cd83ef07da00cc63b818b18d6028c2248c490ade00740088240803b062c63580e700aa00cc224856f17f231dc0c58b4b089215bc624809716aa139c3e38353044212bc38282cf0b62068409f401197f207c40fb81b3004e13b4293855300a2007428780250022075c13b816f01a101de1d58bbb021d012e275828f012e02845988beb023e012c02381190f9601dc08a4097814a2cec04ac0450171024e02a80e6802b04a40a3801501c50236052806e81170294029405f86f601aa01fc41b0156034c01d83bf0d1a19f401a808d079217542e685bd156e000c037809100b231c4049803f006f023c05a8037011501661df806f0122016402f80811686203409086910baa17342e8866308ce11ac23487d903f608140ff861f156e17241e4841f083a10841e580470e660e2423c8c7104ba02d404782ef05da02cc19281e48127131c03840878026022a03fc6a500fd01f6055806e80ef0dac1df406981420182031c091173601aa030c0a9008500ee0a7815502b2051406980350156022401d85d50186026c03f815300ee28c404a403b81a62d0c2ea8603029e05540ac81450076021c05380c502420d6c00c8096807705540ac81450076032c0008121099a2d1410e8181015e28da01dc0d3168617542e6814f02aa051401d80b502a6024201dc5bd0c06053c0aa803500fa018401d81c10181018651880928077125440c8c1305762d9c0d58061098e0ea4034803b00c5034e1c6806a81a30a0c092400180020e92067c00105b90336000817a8197000448b40c580022492061c001109903060008922816b000449540ad80021efa053c0011271026e0008852812f000449740958002213a049c00112250246000891c811f000449f408b800224f2043c00112290206000894a80ff0004425407780022142038c00112bd01be000885880d700044a14069800224da031c00112610186000893280bf00043de405980021ee2029c0010f75014626d835304ee0312022c0570012133408040438002010a020c5cf1686019201cc00112c100c600088be805b00044ae400d8002256a005c95700030004054800a8003003401680011219)) (q (ReplayFast.packedGroup 3 0xe001802c80030084000800b00da005c098802c80070e440214001808600d402180ab001e048400380430016005c1c680250022022c00086c3002a034c01d8c230baa174c3018acf001a1034001808f0a8e008c617803f07920dac20580810a5603ac19780488007003c09080070086002c00b80110116059432d8019058a000c02380c9022603f400d40158002001c021800b0946003c1c6802506ce00fc00a8165066a0bdc638847d019e0c3a00ac00b001a00540474001803a168c00781210002196c005897d002d007600781210a7a001c021800b00222d0c2e98acf003a102c01d83c9185e003200ec0010a7a) (q (ReplayFast.packedGroup 1 0x2c002400d800e000402b800100e5002e000804507360004003803c800b0014008800701ea049c05d80130131000e0348064800302940018001004d) (ReplayFast.packedGroup 0 0x40018005001a001c004803c800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19373 : (runProg 6 (evenMask 217) (s19373,get4 s19373 0) p19373).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [51] [24, 58] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h22 h24 h38 h52 h56 h72 h80 h85 h102 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s19373 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6518 u52 52) u116 116),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1001 24),Z7564,(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R u108 Z2263 108),Z3489⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z6813 u85 85),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z1365 27),Z7806,(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2594,Z3782⟩,⟨⟨(R u91 Z554 91),Z7022,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1551,(R u121 Z2976 121),(R Z5175 u112 112)⟩,⟨⟨(R u80 Z753 80),Z7251,(R u80 Z753 80),(R u80 Z753 80)⟩,(R u37 Z1880 37),Z3263,(R Z5737 u112 112)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z6617,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1139,(R (R (R Z7629 u52 52) u85 85) u116 116),Z1139,Z1139⟩,Z2342,Z3613⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z6869,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u27 Z1400 27),(R (R Z7844 u52 52) u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2722,Z3854⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z7052,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,(R u91 Z1598 91),Z3052,Z5327⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z7286,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,(R u37 Z1959 37),(R u56 Z3284 56),Z5965⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6693 u52 52) u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R Z7744 u52 52) u116 116),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,Z2404,Z3666⟩,⟨⟨(R u65 Z447 65),Z6901,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1457,(R (R Z2857 u103 103) u120 120),(R Z5058 u22 22)⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z7129,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,Z1712,Z3172,(R Z5452 u22 22)⟩,⟨⟨(R Z906 u22 22),Z7359,(R Z906 u22 22),(R Z906 u22 22)⟩,(R u121 Z2093 121),Z3337,(R Z6181 u85 85)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6758,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1329,Z7770,Z1329,Z1329⟩,(R u121 Z2516 121),Z3742⟩,⟨⟨Z506,(R (R Z6988 u52 52) u116 116),Z506,Z506⟩,Z1510,(R u121 Z2938 121),Z5117⟩,⟨⟨Z703,(R (R Z7169 u52 52) u116 116),Z703,Z703⟩,(R (R Z1813 u97 97) u103 103),Z3202,Z5606⟩,⟨⟨Z933,(R (R Z7393 u52 52) u116 116),Z933,Z933⟩,(R u108 Z2159 108),Z3390,Z6264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z6570,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1029,(R (R (R Z7601 u52 52) u85 85) u116 116),Z1029,Z1029⟩,(R (R u108 Z2274 108) u112 112),Z3524⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R (R Z6835 u52 52) u116 116),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1380 91),Z7810,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2639,Z3789⟩,⟨⟨Z560,(R (R Z7027 u52 52) u116 116),Z560,Z560⟩,(R u27 Z1560 27),(R u121 Z2980 121),Z5190⟩,⟨⟨(R u80 Z758 80),(R (R Z7261 u52 52) u116 116),(R u80 Z758 80),(R u80 Z758 80)⟩,(R u37 Z1885 37),Z3268,(R Z5754 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6622,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1145 u85 85) u88 88),(R (R Z7701 u52 52) u116 116),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,(R Z2351 u38 38),Z3632⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z6873,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u91 Z1421 91),(R (R Z7851 u52 52) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R Z2778 u22 22) u38 38),Z3868⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z7060,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,(R Z1629 u16 16),(R u108 Z3094 108),Z5373⟩,⟨⟨(R u1 Z833 1),Z7290,(R u1 Z833 1),(R u1 Z833 1)⟩,(R u37 Z1969 37),(R (R Z3311 u112 112) u120 120),(R (R Z6014 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6730,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),(R (R Z7755 u52 52) u116 116),(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,(R (R (R Z2432 u103 103) u109 109) u112 112),Z3690⟩,⟨⟨Z463,(R (R Z6913 u52 52) u116 116),Z463,Z463⟩,Z1483,(R u56 (R u24 Z2868 24) 56),(R Z5073 u22 22)⟩,⟨⟨Z677,Z7137,Z677,Z677⟩,(R Z1735 u38 38),Z3180,(R Z5462 u22 22)⟩,⟨⟨Z913,Z7371,Z913,Z913⟩,Z2117,Z3353,Z6202⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6766 u85 85),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1345,Z7774,Z1345,Z1345⟩,Z2547,Z3750⟩,⟨⟨Z510,Z7000,Z510,Z510⟩,(R Z1521 u22 22),(R u121 Z2942 121),Z5128⟩,⟨⟨(R u80 Z711 80),Z7182,(R u80 Z711 80),(R u80 Z711 80)⟩,Z1819,Z3211,Z5616⟩,⟨⟨(R u27 Z945 27),(R (R Z7518 u52 52) u116 116),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u108 Z2197 108),Z3432,(R Z6349 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6605,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z7609 u85 85),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,(R u37 Z2284 37),Z3572⟩,⟨⟨Z320,(R (R Z6844 u52 52) u116 116),Z320,Z320⟩,⟨(R u91 Z1385 91),Z7815,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2646,Z3823⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z7033 u52 52) u116 116),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R u91 Z1580 91),(R u57 (R u27 Z3003 27) 57),(R (R Z5215 u22 22) u112 112)⟩,⟨⟨Z768,(R (R Z7268 u52 52) u116 116),Z768,Z768⟩,(R u102 (R u101 Z1934 101) 102),(R u56 Z3275 56),(R Z5796 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6669,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1152 24),Z7721,(R u24 Z1152 24),(R u24 Z1152 24)⟩,(R (R Z2378 u109 109) u112 112),Z3639⟩,⟨⟨(R u1 Z411 1),(R (R Z6878 u52 52) u116 116),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u91 Z1425 91),(R (R Z2801 u117 117) u120 120),Z3881⟩,⟨⟨Z640,Z7086,Z640,Z640⟩,(R u80 Z1644 80),(R u57 Z3112 57),(R Z5397 u112 112)⟩,⟨⟨Z852,(R Z7326 u85 85),Z852,Z852⟩,(R u37 Z1973 37),(R (R Z3316 u112 112) u120 120),Z6072⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6735 u85 85),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7759 u52 52) u116 116),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2443,Z3697⟩,⟨⟨Z484,Z6924,Z484,Z484⟩,(R Z1498 u85 85),(R u56 (R u24 Z2879 24) 56),Z5082⟩,⟨⟨Z681,Z7149,Z681,Z681⟩,Z1765,Z3193,(R (R Z5491 u22 22) u112 112)⟩,⟨⟨Z921,(R (R Z7384 u52 52) u116 116),Z921,Z921⟩,Z2135,Z3375,(R (R Z6218 u52 52) u116 116)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z6776,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1350,(R (R Z7787 u52 52) u116 116),Z1350,Z1350⟩,Z2574,Z3759⟩,⟨⟨(R u27 Z520 27),(R (R Z7005 u52 52) u116 116),(R u27 Z520 27),(R u27 Z520 27)⟩,Z1527,(R u57 Z2949 57),Z5146⟩,⟨⟨Z724,Z7205,Z724,Z724⟩,(R (R Z1843 u44 44) u52 52),Z3245,Z5670⟩,⟨⟨(R u91 Z967 91),(R (R Z7542 u52 52) u116 116),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u108 Z2205 108),Z3441,(R (R Z6387 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6613 u52 52) u116 116),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1065 u22 22),(R Z7621 u85 85),(R Z1065 u22 22),(R Z1065 u22 22)⟩,(R u37 Z2296 37),Z3579⟩,⟨⟨(R Z324 u8 8),Z6854,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1393 91),(R (R Z7838 u52 52) u116 116),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u37 Z2714 37),Z3837⟩,⟨⟨(R u80 Z596 80),Z7045,(R u80 Z596 80),(R u80 Z596 80)⟩,(R u91 Z1591 91),(R u121 (R u91 Z3029 91) 121),Z5266⟩,⟨⟨(R u80 Z806 80),Z7280,(R u80 Z806 80),(R u80 Z806 80)⟩,(R u102 (R u101 Z1938 101) 102),(R u56 Z3279 56),(R Z5850 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6689 u52 52) u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1164,Z7733,Z1164,Z1164⟩,Z2391,Z3645⟩,⟨⟨(R u65 Z434 65),Z6882,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1446,Z2850,(R Z4964 u22 22)⟩,⟨⟨Z650,(R Z7096 u85 85),Z650,Z650⟩,(R Z1654 u88 88),(R u121 Z3144 121),(R (R Z5436 u22 22) u112 112)⟩,⟨⟨Z883,Z7351,Z883,Z883⟩,(R (R Z2033 u8 8) u38 38),Z3322,(R (R Z6153 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6744 u52 52) u116 116),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7764 u52 52) u116 116),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u57 Z2490 57),Z3718⟩,⟨⟨Z495,(R (R Z6955 u52 52) u116 116),Z495,Z495⟩,Z1503,(R u121 Z2932 121),(R Z5092 u22 22)⟩,⟨⟨Z691,Z7160,Z691,Z691⟩,Z1789,Z3198,Z5588⟩,⟨⟨Z929,(R (R Z7388 u52 52) u116 116),Z929,Z929⟩,(R u108 Z2147 108),Z3382,(R Z6241 u85 85)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z6803,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1355,(R (R Z7793 u52 52) u116 116),Z1355,Z1355⟩,Z2587,Z3764⟩,⟨⟨(R u91 Z541 91),(R (R Z7012 u52 52) u116 116),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1545,(R u57 Z2954 57),Z5159⟩,⟨⟨(R Z747 u16 16),(R Z7225 u85 85),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u108 Z1853 108),Z3252,Z5723⟩,⟨⟨(R u91 Z982 91),(R (R Z7557 u52 52) u116 116),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u108 Z2252 108),Z3460,(R Z6429 u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6538,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1003,(R Z7589 u85 85),Z1003,Z1003⟩,(R u108 Z2264 108),Z3495⟩,⟨⟨(R u37 (R u1 Z213 1) 37),(R (R (R Z6814 u52 52) u85 85) u116 116),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u27 Z1377 27),Z7807,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R Z2616 u52 52),Z3784⟩,⟨⟨(R u91 Z555 91),(R (R Z7023 u52 52) u116 116),(R u91 Z555 91),(R u91 Z555 91)⟩,Z1552,(R u121 Z2977 121),(R Z5176 u112 112)⟩,⟨⟨(R u80 Z754 80),(R (R Z7253 u52 52) u116 116),(R u80 Z754 80),(R u80 Z754 80)⟩,(R u37 Z1881 37),Z3264,Z5750⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6618,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1140,Z7688,Z1140,Z1140⟩,Z2345,Z3614⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z6870 u52 52) u116 116),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u27 Z1401 27),(R (R Z7845 u52 52) u116 116),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2753,Z3860⟩,⟨⟨Z605,Z7054,Z605,Z605⟩,Z1606,(R Z3074 u52 52),Z5328⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R (R Z7287 u52 52) u116 116),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,(R u37 Z1960 37),Z3291,(R Z5977 u85 85)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6695 u52 52) u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z7746,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,Z2406,Z3668⟩,⟨⟨(R u65 Z450 65),Z6907,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1461,(R (R Z2858 u103 103) u117 117),Z5065⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z7133 u52 52) u116 116),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,Z1726,Z3174,(R Z5454 u22 22)⟩,⟨⟨(R Z909 u22 22),Z7361,(R Z909 u22 22),(R Z909 u22 22)⟩,(R u121 Z2100 121),Z3341,Z6189⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6760 u52 52) u116 116),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1330,Z7771,Z1330,Z1330⟩,(R u121 Z2529 121),Z3743⟩,⟨⟨Z507,Z6993,Z507,Z507⟩,Z1512,(R u121 Z2939 121),Z5124⟩,⟨⟨(R u80 Z708 80),Z7177,(R u80 Z708 80),(R u80 Z708 80)⟩,(R (R Z1814 u97 97) u103 103),Z3204,Z5608⟩,⟨⟨Z934,(R (R Z7394 u52 52) u116 116),Z934,Z934⟩,Z2168,Z3403,Z6269⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6578,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1036 u88 88),(R Z7603 u85 85),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R (R u108 Z2275 108) u112 112),Z3525⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z6840,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1381 91),(R (R Z7812 u52 52) u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2642 u116 116),Z3792⟩,⟨⟨Z565,Z7030,Z565,Z565⟩,(R u27 Z1565 27),(R u121 Z2981 121),Z5198⟩,⟨⟨(R u80 Z759 80),Z7263,(R u80 Z759 80),(R u80 Z759 80)⟩,(R (R u37 Z1888 37) u38 38),(R u56 Z3269 56),Z5759⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6623,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1147 u88 88),(R (R Z7708 u52 52) u116 116),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R Z2353 u38 38),Z3633⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z6874 u52 52) u116 116),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,(R u91 Z1422 91),(R u102 Z2796 102),Z3875⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R (R Z7064 u52 52) u116 116),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,(R u80 Z1635 80),(R u108 Z3097 108),(R Z5375 u112 112)⟩,⟨⟨(R u1 Z836 1),Z7291,(R u1 Z836 1),(R u1 Z836 1)⟩,(R u37 Z1970 37),(R Z3312 u120 120),(R (R Z6016 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6731,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,Z7756,Z1254,Z1254⟩,(R (R Z2433 u103 103) u112 112),Z3691⟩,⟨⟨Z472,Z6916,Z472,Z472⟩,Z1489,(R u56 (R u24 Z2869 24) 56),Z5075⟩,⟨⟨Z678,(R (R Z7141 u52 52) u116 116),Z678,Z678⟩,(R Z1737 u38 38),Z3186,(R Z5463 u22 22)⟩,⟨⟨Z914,(R (R Z7373 u52 52) u116 116),Z914,Z914⟩,Z2122,Z3359,Z6209⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6769,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1347,Z7775,Z1347,Z1347⟩,Z2558,Z3752⟩,⟨⟨Z511,Z7001,Z511,Z511⟩,(R Z1524 u22 22),(R u121 Z2943 121),Z5136⟩,⟨⟨(R u80 Z713 80),(R (R Z7184 u52 52) u116 116),(R u80 Z713 80),(R u80 Z713 80)⟩,Z1822,Z3234,(R Z5636 u112 112)⟩,⟨⟨(R u27 Z951 27),(R (R Z7527 u52 52) u116 116),(R u27 Z951 27),(R u27 Z951 27)⟩,(R u108 Z2198 108),Z3433,Z6377⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6606,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1041 u88 88) u116 116),(R Z7610 u85 85),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,(R u37 Z2285 37),Z3574⟩,⟨⟨(R Z321 u8 8),Z6845,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z1387 91),Z7816,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u37 Z2703 37),Z3830⟩,⟨⟨(R u80 Z592 80),Z7039,(R u80 Z592 80),(R u80 Z592 80)⟩,(R u91 Z1584 91),(R u57 (R u27 Z3012 27) 57),(R Z5220 u22 22)⟩,⟨⟨Z770,Z7270,Z770,Z770⟩,(R u102 (R u101 Z1935 101) 102),Z3276,Z5805⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6673 u52 52) u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1154 24),(R (R Z7723 u52 52) u116 116),(R u24 Z1154 24),(R u24 Z1154 24)⟩,Z2382,Z3641⟩,⟨⟨(R u1 Z417 1),(R (R Z6879 u52 52) u116 116),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u91 Z1427 91),Z2806,(R Z4161 u112 112)⟩,⟨⟨Z642,Z7090,Z642,Z642⟩,Z1645,(R u57 Z3123 57),(R Z5431 u22 22)⟩,⟨⟨(R u65 Z859 65),(R (R (R Z7328 u52 52) u85 85) u116 116),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u37 Z1974 37),Z3317,(R (R Z6085 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6737,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z7760,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2449,Z3708⟩,⟨⟨Z488,Z6926,Z488,Z488⟩,(R Z1499 u85 85),(R u57 Z2926 57),(R Z5089 u22 22)⟩,⟨⟨Z688,Z7150,Z688,Z688⟩,Z1786,Z3195,(R (R Z5492 u22 22) u112 112)⟩,⟨⟨Z922,Z7385,Z922,Z922⟩,Z2137,Z3376,(R (R Z6219 u52 52) u116 116)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z6778,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1351,Z7788,Z1351,Z1351⟩,Z2577,Z3760⟩,⟨⟨(R u27 Z522 27),Z7006,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1538,(R u57 Z2950 57),Z5148⟩,⟨⟨Z739,(R (R Z7211 u52 52) u116 116),Z739,Z739⟩,(R u108 Z1846 108),Z3246,(R Z5691 u112 112)⟩,⟨⟨(R u91 Z971 91),Z7544,(R u91 Z971 91),(R u91 Z971 91)⟩,Z2207,Z3443,(R (R Z6388 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6614 u52 52) u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1066 u22 22),(R (R (R Z7623 u52 52) u85 85) u116 116),(R Z1066 u22 22),(R Z1066 u22 22)⟩,Z2329,Z3598⟩,⟨⟨(R u72 Z332 72),(R (R Z6859 u52 52) u116 116),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1394,(R (R Z7839 u52 52) u116 116),Z1394,Z1394⟩,(R u37 Z2716 37),Z3839⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z7048,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,(R u91 Z1592 91),(R u121 (R u91 Z3038 91) 121),(R Z5296 u112 112)⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z7282,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,(R u102 (R u101 Z1939 101) 102),Z3280,(R Z5851 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6690 u52 52) u116 116),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1193,(R (R Z7737 u52 52) u116 116),Z1193,Z1193⟩,Z2392,Z3652⟩,⟨⟨(R u65 Z437 65),Z6892,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1447,(R (R (R Z2853 u103 103) u117 117) u120 120),Z5002⟩,⟨⟨(R Z665 u69 69),(R Z7099 u85 85),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z3155 u109 109) u117 117),(R Z5441 u22 22)⟩,⟨⟨Z887,Z7354,Z887,Z887⟩,(R u102 (R u72 Z2050 72) 102),Z3323,(R (R Z6154 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6745,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7765 u52 52) u116 116),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u57 Z2493 57),Z3719⟩,⟨⟨Z497,(R Z6963 u85 85),Z497,Z497⟩,Z1504,(R u121 Z2933 121),(R Z5100 u22 22)⟩,⟨⟨(R u80 Z698 80),(R (R Z7163 u52 52) u116 116),(R u80 Z698 80),(R u80 Z698 80)⟩,Z1791,Z3199,(R Z5591 u112 112)⟩,⟨⟨Z930,Z7389,Z930,Z930⟩,(R u108 Z2156 108),Z3384,Z6249⟩⟩,⟨⟨⟨Z191,(R Z6808 u85 85),Z191,Z191⟩,⟨Z1356,Z7794,Z1356,Z1356⟩,(R Z2588 u116 116),Z3775⟩,⟨⟨(R u91 Z544 91),Z7013,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1548,(R u57 Z2955 57),(R Z5165 u112 112)⟩,⟨⟨(R Z749 u16 16),Z7242,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u108 Z1855 108),Z3257,Z5724⟩,⟨⟨Z989,(R (R Z7561 u52 52) u116 116),Z989,Z989⟩,(R u108 Z2253 108),Z3463,(R (R (R Z6433 u52 52) u85 85) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6540,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1006 24),(R (R (R Z7593 u52 52) u85 85) u116 116),(R u24 Z1006 24),(R u24 Z1006 24)⟩,(R (R u108 Z2271 108) u112 112),Z3517⟩,⟨⟨Z247,(R Z6815 u85 85),Z247,Z247⟩,⟨(R u91 Z1378 91),(R (R Z7808 u52 52) u116 116),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2632,Z3786⟩,⟨⟨(R u91 Z557 91),Z7025,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u27 Z1554 27),(R u121 Z2978 121),(R Z5177 u112 112)⟩,⟨⟨(R u80 Z755 80),Z7254,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u37 Z1882 37),(R u56 Z3266 56),Z5751⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z6619,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1141,(R (R Z7693 u52 52) u116 116),Z1141,Z1141⟩,Z2348,Z3619⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z6871,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u27 Z1402 27),(R (R Z7849 u52 52) u116 116),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u56 Z2754 56),Z3861⟩,⟨⟨(R u108 Z606 108),(R Z7055 u85 85),(R u108 Z606 108),(R u108 Z606 108)⟩,(R u24 Z1608 24),(R (R Z3077 u44 44) u52 52),Z5342⟩,⟨⟨(R (R u80 Z826 80) u112 112),(R (R Z7288 u52 52) u116 116),(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,(R u37 Z1961 37),Z3294,Z6005⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6722,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z7747,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,(R (R (R Z2429 u103 103) u109 109) u112 112),Z3670⟩,⟨⟨Z455,Z6909,Z455,Z455⟩,Z1467,(R u56 Z2862 56),(R Z5066 u112 112)⟩,⟨⟨Z671,Z7134,Z671,Z671⟩,(R Z1733 u38 38),Z3177,(R Z5455 u22 22)⟩,⟨⟨Z910,Z7362,Z910,Z910⟩,(R u121 Z2106 121),Z3351,Z6198⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6761,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1331,(R (R Z7772 u52 52) u116 116),Z1331,Z1331⟩,(R (R Z2537 u97 97) u117 117),Z3746⟩,⟨⟨Z508,Z6995,Z508,Z508⟩,Z1513,(R u121 Z2940 121),Z5125⟩,⟨⟨(R u80 Z709 80),Z7178,(R u80 Z709 80),(R u80 Z709 80)⟩,(R (R Z1817 u97 97) u103 103),Z3207,(R Z5610 u112 112)⟩,⟨⟨Z935,Z7395,Z935,Z935⟩,Z2170,Z3415,(R (R Z6278 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6586 u52 52) u116 116),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1037 u88 88) u116 116),(R Z7606 u85 85),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,(R u37 Z2278 37),Z3550⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z6842,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u91 Z1383 91),(R (R Z7813 u52 52) u116 116),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2644 u116 116),Z3809⟩,⟨⟨Z567,(R (R Z7031 u52 52) u116 116),Z567,Z567⟩,(R u27 Z1570 27),(R u121 Z2982 121),(R Z5209 u22 22)⟩,⟨⟨(R u80 Z760 80),Z7266,(R u80 Z760 80),(R u80 Z760 80)⟩,(R u102 (R u101 Z1932 101) 102),(R u56 Z3272 56),(R Z5772 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6658 u52 52) u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1148,(R (R Z7719 u52 52) u116 116),Z1148,Z1148⟩,(R Z2354 u38 38),Z3635⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z6875,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,(R u91 Z1423 91),(R u102 Z2798 102),Z3879⟩,⟨⟨Z618,Z7065,Z618,Z618⟩,Z1636,(R Z3100 u116 116),Z5379⟩,⟨⟨(R u1 Z840 1),(R (R Z7316 u52 52) u116 116),(R u1 Z840 1),(R u1 Z840 1)⟩,(R u37 Z1971 37),(R (R Z3314 u112 112) u120 120),Z6022⟩⟩,⟨⟨⟨Z87,Z6732,Z87,Z87⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7757,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2437,Z3692⟩,⟨⟨Z475,Z6922,Z475,Z475⟩,(R Z1494 u85 85),(R u56 (R u24 Z2874 24) 56),Z5078⟩,⟨⟨Z679,Z7146,Z679,Z679⟩,(R u102 Z1755 102),Z3187,(R (R Z5474 u22 22) u112 112)⟩,⟨⟨Z918,Z7375,Z918,Z918⟩,Z2126,Z3372,Z6214⟩⟩,⟨⟨⟨Z141,Z6773,Z141,Z141⟩,⟨Z1348,(R (R Z7783 u52 52) u116 116),Z1348,Z1348⟩,Z2560,Z3756⟩,⟨⟨(R u27 Z515 27),Z7003,(R u27 Z515 27),(R u27 Z515 27)⟩,(R Z1525 u22 22),(R u121 Z2945 121),Z5138⟩,⟨⟨Z714,Z7185,Z714,Z714⟩,Z1825,Z3239,(R Z5637 u112 112)⟩,⟨⟨(R u27 Z954 27),(R (R Z7535 u52 52) u116 116),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u108 Z2201 108),Z3434,(R (R Z6385 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6608,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1060,(R Z7611 u85 85),Z1060,Z1060⟩,(R u37 Z2290 37),Z3575⟩,⟨⟨(R Z322 u8 8),Z6846,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1388 91),(R (R Z7833 u52 52) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u37 Z2710 37),Z3833⟩,⟨⟨Z593,(R Z7040 u85 85),Z593,Z593⟩,(R u91 Z1586 91),(R u57 (R u27 Z3014 27) 57),Z5237⟩,⟨⟨Z776,Z7271,Z776,Z776⟩,(R u102 (R u101 Z1936 101) 102),Z3277,Z5816⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6674 u52 52) u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1156 24),(R (R Z7727 u52 52) u116 116),(R u24 Z1156 24),(R u24 Z1156 24)⟩,Z2388,Z3642⟩,⟨⟨(R u1 Z424 1),(R (R Z6880 u52 52) u116 116),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u91 Z1428 91),(R u56 Z2807 56),Z4942⟩,⟨⟨Z643,(R (R Z7091 u52 52) u116 116),Z643,Z643⟩,(R u80 Z1648 80),(R u121 Z3132 121),(R Z5432 u22 22)⟩,⟨⟨(R u65 Z866 65),(R Z7330 u85 85),(R u65 Z866 65),(R u65 Z866 65)⟩,Z2011,Z3319,(R (R Z6086 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6738,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7762,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R (R Z2458 u16 16) u44 44),Z3713⟩,⟨⟨Z491,(R (R Z6928 u52 52) u116 116),Z491,Z491⟩,Z1500,(R u57 Z2929 57),(R Z5090 u22 22)⟩,⟨⟨Z689,Z7151,Z689,Z689⟩,Z1787,Z3196,(R (R Z5493 u22 22) u112 112)⟩,⟨⟨Z924,Z7386,Z924,Z924⟩,(R Z2140 u44 44),Z3378,Z6229⟩⟩,⟨⟨⟨(R Z166 u8 8),Z6798,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1352,(R (R Z7791 u52 52) u116 116),Z1352,Z1352⟩,Z2585,Z3762⟩,⟨⟨(R u27 Z528 27),Z7010,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1539,(R u57 Z2952 57),(R Z5150 u112 112)⟩,⟨⟨Z742,(R Z7219 u85 85),Z742,Z742⟩,Z1848,Z3247,Z5708⟩,⟨⟨(R u91 Z977 91),(R (R Z7553 u52 52) u116 116),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2222,Z3446,(R Z6418 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6615 u52 52) u116 116),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1067 u22 22),(R (R (R Z7627 u52 52) u85 85) u116 116),(R Z1067 u22 22),(R Z1067 u22 22)⟩,Z2330,Z3602⟩,⟨⟨(R u72 Z334 72),Z6860,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1397 27),Z7840,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u37 Z2719 37),Z3840⟩,⟨⟨(R u80 Z602 80),(R (R Z7049 u52 52) u116 116),(R u80 Z602 80),(R u80 Z602 80)⟩,(R u91 Z1596 91),(R u121 (R u91 Z3040 91) 121),(R Z5313 u22 22)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z7283 u52 52) u116 116),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,(R u102 (R u101 Z1940 101) 102),(R u56 Z3281 56),(R (R Z5939 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6691 u52 52) u116 116),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1194,Z7742,Z1194,Z1194⟩,Z2401,Z3661⟩,⟨⟨(R u65 Z441 65),Z6893,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1450,(R (R (R Z2855 u103 103) u117 117) u120 120),Z5010⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R (R Z7103 u52 52) u85 85) u116 116),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,(R u37 (R u1 Z1672 1) 37),Z3158,(R Z5442 u22 22)⟩,⟨⟨Z892,Z7356,Z892,Z892⟩,(R u57 Z2067 57),Z3326,(R (R Z6155 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6750,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1307,Z7766,Z1307,Z1307⟩,(R u57 Z2499 57),Z3721⟩,⟨⟨Z499,(R (R (R Z6967 u52 52) u85 85) u116 116),Z499,Z499⟩,Z1506,(R u121 Z2934 121),Z5115⟩,⟨⟨(R u80 Z700 80),(R (R Z7167 u52 52) u116 116),(R u80 Z700 80),(R u80 Z700 80)⟩,Z1799,Z3200,Z5598⟩,⟨⟨Z931,Z7391,Z931,Z931⟩,(R u108 Z2157 108),Z3385,Z6261⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z6810 u85 85),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1357,Z7795,Z1357,Z1357⟩,(R Z2590 u116 116),Z3776⟩,⟨⟨(R u91 Z546 91),Z7014,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1549,(R u57 Z2956 57),Z5171⟩,⟨⟨(R u80 Z751 80),(R (R Z7244 u52 52) u116 116),(R u80 Z751 80),(R u80 Z751 80)⟩,(R Z1867 u116 116),Z3259,(R Z5735 u112 112)⟩,⟨⟨Z992,(R (R Z7562 u52 52) u116 116),Z992,Z992⟩,(R u108 Z2257 108),Z3467,(R (R (R Z6434 u52 52) u85 85) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6554 u52 52) u116 116),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1018,(R Z7594 u85 85),Z1018,Z1018⟩,(R (R u108 Z2272 108) u112 112),Z3519⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z6816 u85 85),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1379 91),Z7809,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2633,Z3787⟩,⟨⟨(R u91 Z558 91),Z7026,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u27 Z1559 27),(R u121 Z2979 121),Z5181⟩,⟨⟨(R u80 Z757 80),Z7256,(R u80 Z757 80),(R u80 Z757 80)⟩,(R u37 Z1883 37),Z3267,Z5752⟩⟩,⟨⟨⟨Z35,Z6621,Z35,Z35⟩,⟨(R (R Z1142 u85 85) u88 88),Z7699,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,(R Z2350 u38 38),Z3620⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z6872,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u27 Z1404 27),(R (R Z7850 u52 52) u116 116),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2758,Z3866⟩,⟨⟨(R u80 Z608 80),Z7057,(R u80 Z608 80),(R u80 Z608 80)⟩,(R u24 Z1621 24),(R u108 Z3090 108),Z5363⟩,⟨⟨Z830,(R (R Z7289 u52 52) u116 116),Z830,Z830⟩,(R u37 Z1962 37),Z3297,(R (R Z6013 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6727 u52 52) u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z7754,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,(R (R (R Z2430 u103 103) u109 109) u112 112),Z3689⟩,⟨⟨Z459,Z6911,Z459,Z459⟩,Z1477,(R u56 (R u24 Z2863 24) 56),Z5072⟩,⟨⟨Z676,Z7136,Z676,Z676⟩,(R Z1734 u38 38),Z3178,(R (R Z5457 u22 22) u112 112)⟩,⟨⟨Z911,(R (R Z7366 u52 52) u116 116),Z911,Z911⟩,(R (R Z2112 u97 97) u109 109),Z3352,Z6201⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1344,Z7773,Z1344,Z1344⟩,Z2541,Z3749⟩,⟨⟨Z509,(R (R Z6997 u52 52) u116 116),Z509,Z509⟩,Z1519,(R u121 Z2941 121),Z5127⟩,⟨⟨(R u80 Z710 80),Z7180,(R u80 Z710 80),(R u80 Z710 80)⟩,Z1818,Z3209,Z5615⟩,⟨⟨(R u27 Z941 27),(R (R (R Z7497 u52 52) u85 85) u116 116),(R u27 Z941 27),(R u27 Z941 27)⟩,(R Z2193 u44 44),Z3417,Z6289⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6588 u52 52) u116 116),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1038 u88 88) u116 116),(R (R (R Z7608 u52 52) u85 85) u116 116),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,(R u37 Z2281 37),Z3564⟩,⟨⟨Z300,Z6843,Z300,Z300⟩,⟨(R u91 Z1384 91),(R (R Z7814 u52 52) u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2645 u116 116),Z3816⟩,⟨⟨Z579,(R (R Z7032 u52 52) u116 116),Z579,Z579⟩,(R u27 Z1572 27),Z2998,(R Z5211 u22 22)⟩,⟨⟨Z765,Z7267,Z765,Z765⟩,(R u102 (R u101 Z1933 101) 102),(R u56 Z3273 56),Z5786⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6659 u52 52) u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1151 24),Z7720,(R u24 Z1151 24),(R u24 Z1151 24)⟩,(R Z2355 u38 38),Z3637⟩,⟨⟨Z406,Z6876,Z406,Z406⟩,(R u91 Z1424 91),(R u102 Z2799 102),Z3880⟩,⟨⟨Z621,(R Z7082 u85 85),Z621,Z621⟩,(R u80 Z1642 80),(R u57 Z3106 57),Z5380⟩,⟨⟨(R u1 Z842 1),(R Z7324 u85 85),(R u1 Z842 1),(R u1 Z842 1)⟩,(R u37 Z1972 37),(R (R Z3315 u112 112) u120 120),Z6070⟩⟩,⟨⟨⟨Z88,Z6734,Z88,Z88⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7758,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2438,Z3696⟩,⟨⟨Z481,Z6923,Z481,Z481⟩,(R Z1495 u85 85),(R u56 (R u24 Z2875 24) 56),(R Z5081 u112 112)⟩,⟨⟨Z680,(R (R Z7148 u52 52) u116 116),Z680,Z680⟩,(R Z1762 u97 97),Z3188,(R Z5479 u22 22)⟩,⟨⟨Z920,Z7376,Z920,Z920⟩,Z2134,Z3373,(R (R Z6217 u52 52) u116 116)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z6775 u52 52) u116 116),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1349,Z7785,Z1349,Z1349⟩,(R Z2563 u52 52),Z3758⟩,⟨⟨(R u27 Z518 27),Z7004,(R u27 Z518 27),(R u27 Z518 27)⟩,(R Z1526 u22 22),(R u57 Z2947 57),Z5145⟩,⟨⟨Z722,(R Z7202 u85 85),Z722,Z722⟩,Z1831,Z3240,(R Z5656 u112 112)⟩,⟨⟨(R u91 Z964 91),Z7536,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u108 Z2203 108),Z3439,(R (R Z6386 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6610,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1063 u22 22),(R (R (R Z7619 u52 52) u85 85) u116 116),(R Z1063 u22 22),(R Z1063 u22 22)⟩,(R u37 Z2291 37),Z3577⟩,⟨⟨(R Z323 u8 8),(R (R Z6852 u52 52) u116 116),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1390 91),(R (R Z7837 u52 52) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u37 Z2712 37),Z3835⟩,⟨⟨(R u108 Z595 108),Z7042,(R u108 Z595 108),(R u108 Z595 108)⟩,(R u91 Z1590 91),(R u57 (R u27 Z3015 27) 57),Z5258⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z7279 u52 52) u116 116),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,(R u102 (R u101 Z1937 101) 102),(R u56 Z3278 56),(R Z5841 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6675 u52 52) u116 116),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1158 24),(R (R Z7729 u52 52) u116 116),(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2389,Z3644⟩,⟨⟨Z429,Z6881,Z429,Z429⟩,(R u91 Z1429 91),(R u56 Z2813 56),(R (R Z4959 u22 22) u112 112)⟩,⟨⟨Z644,Z7093,Z644,Z644⟩,(R u80 Z1651 80),(R u121 Z3138 121),(R Z5434 u22 22)⟩,⟨⟨(R Z878 u85 85),Z7350,(R Z878 u85 85),(R Z878 u85 85)⟩,(R u56 Z2028 56),Z3321,(R (R Z6087 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6742,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7763 u52 52) u116 116),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R (R Z2460 u16 16) u44 44),Z3716⟩,⟨⟨Z492,Z6931,Z492,Z492⟩,Z1501,(R u121 Z2931 121),(R Z5091 u22 22)⟩,⟨⟨Z690,(R (R Z7159 u52 52) u116 116),Z690,Z690⟩,Z1788,Z3197,(R Z5507 u22 22)⟩,⟨⟨Z926,Z7387,Z926,Z926⟩,(R u108 Z2145 108),Z3380,Z6237⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z6802 u52 52) u116 116),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1353,(R (R Z7792 u52 52) u116 116),Z1353,Z1353⟩,Z2586,Z3763⟩,⟨⟨(R u27 Z531 27),Z7011,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1544,(R u57 Z2953 57),Z5155⟩,⟨⟨Z744,(R (R (R Z7223 u52 52) u85 85) u116 116),Z744,Z744⟩,(R u108 Z1849 108),Z3251,(R Z5710 u112 112)⟩,⟨⟨(R u91 Z980 91),Z7554,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u108 Z2251 108),Z3447,(R Z6425 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6616 u52 52) u116 116),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1138,(R (R (R Z7628 u52 52) u85 85) u116 116),Z1138,Z1138⟩,Z2341,Z3603⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z6861,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u27 Z1398 27),(R (R Z7843 u52 52) u116 116),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u37 Z2720 37),Z3841⟩,⟨⟨(R u80 Z603 80),Z7051,(R u80 Z603 80),(R u80 Z603 80)⟩,(R u91 Z1597 91),(R u121 (R u91 Z3041 91) 121),(R Z5317 u22 22)⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z7284,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,(R u102 (R u101 Z1941 101) 102),(R u56 Z3282 56),Z5963⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6692 u52 52) u116 116),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z7743,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,Z2403,Z3663⟩,⟨⟨(R u65 Z443 65),(R (R Z6897 u52 52) u116 116),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1455,(R (R (R Z2856 u103 103) u117 117) u120 120),(R Z5040 u112 112)⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z7124 u52 52) u116 116),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,(R u37 (R u1 Z1677 1) 37),Z3166,(R Z5443 u22 22)⟩,⟨⟨(R Z904 u22 22),(R (R Z7358 u52 52) u116 116),(R Z904 u22 22),(R Z904 u22 22)⟩,Z2086,Z3327,(R (R Z6156 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6751 u85 85),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1324,Z7767,Z1324,Z1324⟩,(R u57 Z2506 57),Z3724⟩,⟨⟨Z504,Z6983,Z504,Z504⟩,Z1507,(R u121 Z2935 121),Z5116⟩,⟨⟨(R u80 Z701 80),(R (R Z7168 u52 52) u116 116),(R u80 Z701 80),(R u80 Z701 80)⟩,(R (R Z1812 u97 97) u103 103),Z3201,(R Z5601 u112 112)⟩,⟨⟨Z932,(R (R Z7392 u52 52) u116 116),Z932,Z932⟩,(R u108 Z2158 108),Z3388,Z6262⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z6812 u85 85),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1363 27),(R (R Z7804 u52 52) u116 116),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R Z2593 u116 116),Z3780⟩,⟨⟨(R u91 Z550 91),Z7015,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1550,(R u121 Z2973 121),(R Z5172 u112 112)⟩,⟨⟨(R u80 Z752 80),Z7249,(R u80 Z752 80),(R u80 Z752 80)⟩,(R u37 Z1879 37),Z3260,(R Z5736 u112 112)⟩,⟨⟨(R u24 Z995 24),(R (R Z7563 u52 52) u116 116),(R u24 Z995 24),(R u24 Z995 24)⟩,(R u108 Z2259 108),Z3483,Z6509⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19373 ok19373)
