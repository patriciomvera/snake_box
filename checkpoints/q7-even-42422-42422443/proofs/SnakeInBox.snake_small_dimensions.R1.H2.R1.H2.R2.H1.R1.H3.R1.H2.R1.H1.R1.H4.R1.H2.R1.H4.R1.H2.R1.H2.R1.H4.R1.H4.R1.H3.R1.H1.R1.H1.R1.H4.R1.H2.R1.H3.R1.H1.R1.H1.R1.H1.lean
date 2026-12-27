import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s39305 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277083) (lf 57349) (lf 57349)) (node (lf 52228882882575) (lf 6862900447727854010392) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115557138605) (lf 12013699092) (lf 106115557138605) (lf 106115557138605)) (node (lf 1099008066820014244) (lf 7231862348601457147924) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1122313) (lf 3244381) (lf 1122313) (lf 1122313)) (node (lf 88255274378863047984037892) (lf 9371810766343270563868) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1859779) (lf 17180917811) (lf 1859779) (lf 1859779)) (node (lf 69826438291503) (lf 120957017227296) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516071190675) (lf 1116999920173121560) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218149) (lf 1134999473396383784) (lf 15906218149) (lf 15906218149)) (node (lf 14295916693) (lf 8707854069482969071624) (lf 14295916693) (lf 14295916693)) (node (lf 2023639) (lf 140752387571806) (lf 2023639) (lf 2023639))) (node (node (lf 120409073885339) (lf 107214464090164) (lf 120409073885339) (lf 120409073885339)) (node (lf 2023575) (lf 1144030862041055304) (lf 2023575) (lf 2023575)) (node (lf 139103053766813) (lf 5903624714399380570126) (lf 139103053766813) (lf 139103053766813)) (lf 9445881521099734106302))) (node (node (node (lf 1597573) (lf 3391797) (lf 1597573) (lf 1597573)) (node (lf 8191210140627843104910) (lf 83569326751768) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592315) (lf 891797393312735258) (lf 4362592315) (lf 4362592315)) (node (lf 8121016393) (lf 8707754996888236507156) (lf 8121016393) (lf 8121016393))) (node (node (lf 122891) (lf 3244397) (lf 122891) (lf 122891)) (node (lf 8412526040113757855906) (lf 8486529180390187106332) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98530627489893313900199942) (lf 8190984947447971807240) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17181819116) (lf 8707863089876363362336) (lf 17181819116) (lf 17181819116))) (node (node (lf 2080579607) (lf 1135014318951071772) (lf 2080579607) (lf 2080579607)) (node (lf 16040583343) (lf 1026915279752134700) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 8781316788803793485836) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980598971) (lf 8781650087062056714310) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237069845) (lf 107215269396544) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526441) (lf 9298185950421209350228) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664186910) (lf 7231844330904412749838) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 14167680482238421270592))) (node (node (node (lf 2483200005) (lf 3375425) (lf 2483200005) (lf 2483200005)) (node (lf 10625756967207516225564) (lf 6862945485923151052828) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325179) (lf 882795694904606756) (lf 17114325179) (lf 17114325179)) (node (lf 7449960547) (lf 103364428267546) (lf 7449960547) (lf 7449960547))) (node (node (lf 11745353871) (lf 3408249) (lf 11745353871) (lf 11745353871)) (node (lf 15503515811) (lf 9297996769550045495326) (lf 15503515811) (lf 15503515811)) (node (lf 745539) (lf 6936669400828223897608) (lf 745539) (lf 745539)) (node (lf 2056403) (lf 8117459195324550135844) (lf 2056403) (lf 2056403))) (node (node (lf 18143619751945) (lf 878307491728326696) (lf 18143619751945) (lf 18143619751945)) (node (lf 33538661720085) (lf 9297996781644673400884) (lf 33538661720085) (lf 33538661720085)) (node (lf 16644751512) (lf 8191075021639542636556) (lf 16644751512) (lf 16644751512)) (lf 114852675792889672658288700)) (node (node (lf 103914654638235) (lf 1035944475614822484) (lf 103914654638235) (lf 103914654638235)) (node (lf 16845856923) (lf 666607515064238088) (lf 16845856923) (lf 16845856923)) (node (lf 1585320401457348640) (lf 122055320911886) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3252619))) (node (node (node (lf 1543577607) (lf 3162443) (lf 1543577607) (lf 1543577607)) (node (lf 10699552943005363372067) (lf 6862999529118679597084) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 106115557171361) (lf 16577511494) (lf 106115557171361) (lf 106115557171361)) (node (lf 1639370194860933164) (lf 8781541976481743814682) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10403111059) (lf 3441023) (lf 10403111059) (lf 10403111059)) (node (lf 12550791341) (lf 7896044225443127574568) (lf 12550791341) (lf 12550791341)) (node (lf 14698586323) (lf 107761266884616) (lf 14698586323) (lf 14698586323)) (node (lf 16712114405) (lf 120959433146436) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805780617) (lf 107213927219244) (lf 10805780617) (lf 10805780617)) (node (lf 516153) (lf 9150620990736868098106) (lf 516153) (lf 516153)) (node (lf 16846119067) (lf 140746884644876) (lf 16846119067) (lf 16846119067)) (lf 9445872513900345000124)) (node (node (lf 6936696433977169445004) (lf 139651063988320) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570810925) (lf 12013633548) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315693637) (lf 84672327663636) (lf 7315693637) (lf 7315693637)) (lf 3162383)))) (node (node (node (node (lf 548869) (lf 3178785) (lf 548869) (lf 548869)) (node (lf 105014166282395) (lf 756688306724732952) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472877) (lf 891794094777851924) (lf 139101174472877) (lf 139101174472877)) (node (lf 131407143526599) (lf 103364025614356) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9740205143286557491204) (lf 3162463) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 95119098552483) (lf 1116978477548503068) (lf 95119098552483) (lf 95119098552483)) (node (lf 11953868501719538221060) (lf 891816085010481203) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13503584176538181550126) (lf 140748226822176) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 99516339658901) (lf 878296495806578716) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915460010125) (lf 9150620980841263448104) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832804037) (lf 9445795890026731372552) (lf 14832804037) (lf 14832804037)) (node (lf 16712114361) (lf 7305793462074738245692) (lf 16712114361) (lf 16712114361))) (node (node (lf 837756402579759250) (lf 1135014320561684532) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825639449) (lf 136347495694408) (lf 3825639449) (lf 3825639449)) (node (lf 138553297944732) (lf 7231790287708884205582) (lf 138553297944732) (lf 138553297944732)) (lf 2105473))) (node (node (node (lf 1335443) (lf 3408183) (lf 1335443) (lf 1335443)) (node (lf 18144022470681) (lf 9298275989428408090648) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228341807) (lf 12013797408) (lf 4228341807) (lf 4228341807)) (node (lf 8120999977) (lf 9445723839029763080212) (lf 8120999977) (lf 8120999977))) (node (node (lf 1206988890263601156) (lf 3211631) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8412526040113757855876) (lf 9298275991627431346204) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023044231) (lf 7305550239107557474312) (lf 127008023044231) (lf 127008023044231)) (node (lf 1007699) (lf 108862657576996) (lf 1007699) (lf 1007699))) (node (node (lf 10671562903) (lf 954870333990141982) (lf 10671562903) (lf 10671562903)) (node (lf 1071961176664227982) (lf 837765194645454894) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134471) (lf 6936669403027247153164) (lf 14430134471) (lf 14430134471)) (node (lf 16846250171) (lf 8781713150650979549278) (lf 16846250171) (lf 16846250171))) (node (node (lf 18143888187405) (lf 1135014321366990912) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622825) (lf 1144050653250650208) (lf 16711622825) (lf 16711622825)) (node (lf 122610245099679) (lf 8707583856803861233678) (lf 122610245099679) (lf 122610245099679)) (lf 141304359002305))) (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (node (lf 10805829789) (lf 7895963154052764991516) (lf 10805829789) (lf 10805829789)) (node (lf 9371810785588751483038) (lf 1062947929356861476) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1941739) (lf 122056126218266) (lf 1941739) (lf 1941739))) (node (node (lf 1319055) (lf 3506553) (lf 1319055) (lf 1319055)) (node (lf 8486285992611741450374) (lf 8412580075608140677150) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794243) (lf 8191047997842755108872) (lf 1794243) (lf 1794243)) (node (lf 9224480056518695862450) (lf 8707854084876131860516) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10330428896601853558792) (lf 107213658783784) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916265447589) (lf 1135006070466150452) (lf 103916265447589) (lf 103916265447589)) (node (lf 8255152219) (lf 7231862344203410636812) (lf 8255152219) (lf 8255152219)) (lf 139105067180221)) (node (node (lf 121506572230805) (lf 117660831187030) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738222026797) (lf 9127223304) (lf 35738222026797) (lf 35738222026797)) (node (lf 7181475939) (lf 7231970431693979353102) (lf 7181475939) (lf 7181475939)) (lf 3547567))) (node (node (node (lf 2617368583) (lf 3293515) (lf 2617368583) (lf 2617368583)) (node (lf 1368227) (lf 7084387479601361141788) (lf 1368227) (lf 1368227)) (node (lf 869299194305118368) (lf 14898937907) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906726117) (lf 9445723842328297963546) (lf 15906726117) (lf 15906726117))) (node (node (lf 15944596496403) (lf 3309953) (lf 15944596496403) (lf 15944596496403)) (node (lf 102266259734690) (lf 864783492264230952) (lf 102266259734690) (lf 102266259734690)) (node (lf 14698569875) (lf 129751499767816) (lf 14698569875) (lf 14698569875)) (node (lf 16980549845) (lf 140750642741316) (lf 16980549845) (lf 16980549845))) (node (node (lf 1269787) (lf 1135014320024813612) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 1135012667535720512) (lf 1564857) (lf 1564857)) (node (lf 68725718605909) (lf 8191246158425383026700) (lf 68725718605909) (lf 68725718605909)) (lf 2089087)) (node (node (lf 8117414155484147122316) (lf 1144039662764933220) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 95509714830349899919687708) (lf 1112510063635562508) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 130307497681093) (lf 8117261028144852451348) (lf 130307497681093) (lf 130307497681093)) (lf 3293455)))) (node (node (node (node (lf 155659) (lf 3457315) (lf 155659) (lf 155659)) (node (lf 105014032031887) (lf 837753098406936600) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905971869) (lf 720660606197432346) (lf 139100905971869) (lf 139100905971869)) (node (lf 1108016365720846534) (lf 122055723565076) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 10268778631) (lf 3318163) (lf 10268778631) (lf 10268778631)) (node (lf 99517413531813) (lf 9298113862040845713436) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377182341) (lf 1062971569863491678) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911023) (lf 8117450185926272122912) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136348821) (lf 107212853280796) (lf 117110136348821) (lf 117110136348821)) (node (lf 1062952877763625100) (lf 837764095133827116) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295802005) (lf 6051198665889813790732) (lf 14295802005) (lf 14295802005)) (node (lf 8523849851) (lf 8781541995173441486908) (lf 8523849851) (lf 8523849851))) (node (node (lf 981886983952621714) (lf 107214866743354) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120705081) (lf 1117018059967332424) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701915) (lf 8781316789903305113614) (lf 69825498701915) (lf 69825498701915)) (lf 70927023808609))) (node (node (node (lf 1089541) (lf 3522871) (lf 1089541) (lf 1089541)) (node (lf 53328528793625) (lf 7895918118056491204636) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341871) (lf 891800691847618592) (lf 8523341871) (lf 8523341871)) (node (lf 1621361843396968488) (lf 87971265249306) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 94568470126724) (lf 3342703) (lf 94568470126724) (lf 94568470126724)) (node (lf 6912548903) (lf 8412471989217083588638) (lf 6912548903) (lf 6912548903)) (node (lf 1035945575395639430) (lf 81372987424776) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2007267) (lf 130852890460196) (lf 2007267) (lf 2007267))) (node (node (lf 14429642899) (lf 1026927928028200990) (lf 14429642899) (lf 14429642899)) (node (lf 417827) (lf 95663954657326) (lf 417827) (lf 417827)) (node (lf 9076798001593970114710) (lf 8707556834106585333772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926889607261)) (node (node (lf 51129505521677) (lf 13087014984) (lf 51129505521677) (lf 51129505521677)) (node (lf 11585104751533025091634) (lf 9372063007504822370404) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 122610177982622) (lf 7231862345302922264590) (lf 122610177982622) (lf 122610177982622)) (lf 17249050873))) (node (node (node (lf 11074117765) (lf 3260741) (lf 11074117765) (lf 11074117765)) (node (lf 12953329823) (lf 9150341751067296202780) (lf 12953329823) (lf 12953329823)) (node (lf 11806492703664705601592) (lf 12617441340) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925347) (lf 7231970438291049119770) (lf 1925347) (lf 1925347))) (node (node (lf 87970460827784) (lf 3375485) (lf 87970460827784) (lf 87970460827784)) (node (lf 3825541129) (lf 1144001175227203614) (lf 3825541129) (lf 3825541129)) (node (lf 6375989319) (lf 6936696422425988169736) (lf 6375989319) (lf 6375989319)) (node (lf 8121131093) (lf 107764756545596) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805780631) (lf 1135014319756378152) (lf 10805780631) (lf 10805780631)) (node (lf 134702859460773) (lf 1144016568389795898) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967087323) (lf 8781388846397831544844) (lf 14967087323) (lf 14967087323)) (lf 141304224653533)) (node (node (lf 103914654638229) (lf 1135024766928781398) (lf 103914654638229) (lf 103914654638229)) (node (lf 33539064504349) (lf 846751500763291656) (lf 33539064504349) (lf 33539064504349)) (node (lf 15772459235) (lf 8707754993589701623822) (lf 15772459235) (lf 15772459235)) (lf 3227913))) (node (node (node (lf 11208302727) (lf 3490133) (lf 11208302727) (lf 11208302727)) (node (lf 29139809902627) (lf 8486340029205837201436) (lf 29139809902627) (lf 29139809902627)) (node (lf 1153027620096901280) (lf 15838576691) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 16980484325) (lf 90170691190816) (lf 16980484325) (lf 16980484325))) (node (node (lf 46732801155093) (lf 878300893584719896) (lf 46732801155093) (lf 46732801155093)) (node (lf 128655344124066) (lf 1026913080728682536) (lf 128655344124066) (lf 128655344124066)) (node (lf 46734814781461) (lf 8781496930589865377800) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443416757) (lf 130855172161606) (lf 16443416757) (lf 16443416757))) (node (node (lf 85232590831888008332066826) (lf 95663954616366) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564851) (lf 1116998268757999680) (lf 1564851) (lf 1564851)) (node (lf 68725718556701) (lf 8191345237617185357836) (lf 68725718556701) (lf 68725718556701)) (lf 115457138711704186634747966)) (node (node (lf 52229017165851) (lf 1135043458626453624) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187741) (lf 1112477078420455438) (lf 106115557187741) (lf 106115557187741)) (node (lf 134706081079461) (lf 87970862596116) (lf 134706081079461) (lf 134706081079461)) (lf 3227925)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 122608365592719) (lf 9150422813661565763608) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401697948) (lf 10335739930) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9076870067985174806694) (lf 7231970434992514236436) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 92919001325701) (lf 3514795) (lf 92919001325701) (lf 92919001325701)) (node (lf 99517413499013) (lf 1035913683048071196) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276495052932) (lf 76974940848136) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17248936173) (lf 8707755003485306273824) (lf 17248936173) (lf 17248936173))) (node (node (lf 7822230220957885309074) (lf 1026927927893983260) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1360147564766552102) (lf 1135001672419442732) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 134705007206549) (lf 7305577262904345001996) (lf 134705007206549) (lf 134705007206549)) (node (lf 8255266875) (lf 8781641078763290329156) (lf 8255266875) (lf 8255266875))) (node (node (lf 33537319477275) (lf 1144021520219095098) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526453) (lf 1135043453861691464) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451415) (lf 8707556835206096961550) (lf 69825364451415) (lf 69825364451415)) (lf 70926889590849))) (node (node (node (lf 4630585349) (lf 3506491) (lf 4630585349) (lf 4630585349)) (node (lf 53330676293661) (lf 9371657643955939688476) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575583) (lf 11006271524) (lf 12953575583) (lf 12953575583)) (node (lf 1925227) (lf 8707583863400931000346) (lf 1925227) (lf 1925227))) (node (node (lf 9961593097067773902854) (lf 3424627) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11745435815) (lf 7822257243650597011486) (lf 11745435815) (lf 11745435815)) (node (lf 4899512329) (lf 8191020976244990836744) (lf 4899512329) (lf 4899512329)) (node (lf 2023651) (lf 8781496945983028166692) (lf 2023651) (lf 2023651))) (node (node (lf 7895918115861830975622) (lf 1144021518340046878) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466531) (lf 837768493180338228) (lf 1466531) (lf 1466531)) (node (lf 16711852185) (lf 6936696424625011425292) (lf 16711852185) (lf 16711852185)) (lf 70926889361469)) (node (node (lf 51131384569877) (lf 138551552344136) (lf 51131384569877) (lf 51131384569877)) (node (lf 12685107355) (lf 2023475) (lf 12685107355) (lf 12685107355)) (node (lf 70925010329693) (lf 103363622961166) (lf 70925010329693) (lf 70925010329693)) (lf 1157564759124410560))) (node (node (node (lf 13221798021) (lf 3211591) (lf 13221798021) (lf 13221798021)) (node (lf 12953329817) (lf 774704904257503260) (lf 12953329817) (lf 12953329817)) (node (lf 11806492703664571351072) (lf 13154312260) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 59930565189677) (lf 8191237158922709663770) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 5570256915) (lf 3539325) (lf 5570256915) (lf 5570256915)) (node (lf 101166412513444) (lf 8412490009113151242280) (lf 101166412513444) (lf 101166412513444)) (node (lf 6375989263) (lf 90169080578056) (lf 6375989263) (lf 6375989263)) (node (lf 8389566517) (lf 129754989428796) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805780629) (lf 878304193461829676) (lf 10805780629) (lf 10805780629)) (node (lf 9002857885867424759972) (lf 9150548933142830039098) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070931) (lf 120955675049996) (lf 14967070931) (lf 14967070931)) (lf 139104664395965)) (node (node (lf 103914386137229) (lf 136352529055840) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311925) (lf 999873890375589896) (lf 68723839311925) (lf 68723839311925)) (node (lf 8634112179769926238370) (lf 8707863079980758712334) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244301))) (node (node (node (lf 13355835527) (lf 3490135) (lf 13355835527) (lf 13355835527)) (node (lf 55528894308389) (lf 864776896805077020) (lf 55528894308389) (lf 55528894308389)) (node (lf 811075) (lf 15972810803) (lf 811075) (lf 811075)) (node (lf 1957999) (lf 8781388857392947822624) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840616371656237074) (lf 954870333587488792) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 59926403915789) (lf 1144006672785145896) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262509879316) (lf 8117459179931387346952) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 974935) (lf 130856648556636) (lf 974935) (lf 974935))) (node (node (lf 102815008792731) (lf 878307492533633076) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564823) (lf 9298276011418640646208) (lf 1564823) (lf 1564823)) (node (lf 12839492372788973043740) (lf 8707863078881247084556) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304358756543)) (node (node (lf 52231030448159) (lf 6198808653873847435288) (lf 52231030448159) (lf 52231030448159)) (node (lf 139100906021045) (lf 1112518859862933518) (lf 139100906021045) (lf 139100906021045)) (node (lf 1099008066820260004) (lf 8191075026037589147668) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3490073))))) (node (node (node (node (node (lf 90117) (lf 3326235) (lf 90117) (lf 90117)) (node (lf 52231030431759) (lf 711652310450946072) (lf 52231030431759) (lf 52231030431759)) (node (lf 106115557138589) (lf 9933086740) (lf 106115557138589) (lf 106115557138589)) (node (lf 1892455) (lf 7305649324896429572116) (lf 1892455) (lf 1892455))) (node (node (lf 40134925950983) (lf 3277149) (lf 40134925950983) (lf 40134925950983)) (node (lf 88255274414891845003001860) (lf 85768350007324) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 17181335680) (lf 1613893) (lf 1613893)) (node (lf 13503584176538450182222) (lf 122056528871456) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 99516339626131) (lf 1135014318682636312) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992653) (lf 1144006672785342504) (lf 12684992653) (lf 12684992653)) (node (lf 121510330785989) (lf 8707863076682223829000) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 130857722298476) (lf 2039929) (lf 2039929))) (node (node (lf 120407194820755) (lf 1026927929504596020) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076653869361316282518) (lf 1144031961552699464) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053717661) (lf 6051198666989325418510) (lf 139103053717661) (lf 139103053717661)) (lf 9445881521099733975230))) (node (node (node (lf 1204359) (lf 3506485) (lf 1204359) (lf 1204359)) (node (lf 8191210140627843072142) (lf 1143997876692123672) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592303) (lf 999883785980239898) (lf 4362592303) (lf 4362592303)) (node (lf 8121016361) (lf 8781541973183208931348) (lf 8121016361) (lf 8121016361))) (node (node (lf 221195) (lf 3309933) (lf 221195) (lf 221195)) (node (lf 8412490009117514285188) (lf 9150611967044938924060) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217785703672605851654) (lf 8707493781512778776584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007733) (lf 9445804910420125663264) (lf 1007733) (lf 1007733))) (node (node (lf 5838675991) (lf 1144021518205829148) (lf 5838675991) (lf 5838675991)) (node (lf 16040452239) (lf 1135001672419639340) (lf 16040452239) (lf 16040452239)) (node (lf 12618104422856248672278) (lf 9445399575458545303564) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114816747) (lf 8781713137456840015942) (lf 17114816747) (lf 17114816747))) (node (node (lf 33537051025421) (lf 1026927930309902400) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526425) (lf 1117018059967332448) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664121374) (lf 7305631307199385174030) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 14167680481138641207360))) (node (node (node (lf 4630683653) (lf 3408193) (lf 4630683653) (lf 4630683653)) (node (lf 10625756967207516225560) (lf 7084306414808068325404) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819226783) (lf 1112496871106445348) (lf 12819226783) (lf 12819226783)) (node (lf 16040960235) (lf 107762474844186) (lf 16040960235) (lf 16040960235))) (node (node (lf 95668115988614) (lf 3424633) (lf 95668115988614) (lf 95668115988614)) (node (lf 11745419399) (lf 864777994706092062) (lf 11745419399) (lf 11745419399)) (node (lf 876611) (lf 7231817306008113594376) (lf 876611) (lf 876611)) (node (lf 2056371) (lf 8707755005684329529380) (lf 2056371) (lf 2056371))) (node (node (lf 31337759285257) (lf 107213658587176) (lf 31337759285257) (lf 31337759285257)) (node (lf 93091568025198314593337380) (lf 864790090944610356) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16644735128) (lf 8707583855704349605900) (lf 16644735128) (lf 16644735128)) (lf 141304224768221)) (node (node (lf 121506840682651) (lf 1117009268907638868) (lf 121506840682651) (lf 121506840682651)) (node (lf 9224227824150620029082) (lf 693629112828510216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450695200) (lf 129751902421006) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3318163))) (node (node (node (lf 2617319431) (lf 3195211) (lf 2617319431) (lf 2617319431)) (node (lf 11208532131) (lf 7084360458003596869660) (lf 11208532131) (lf 11208532131)) (node (lf 141300197728441) (lf 14764703795) (lf 141300197728441) (lf 141300197728441)) (node (lf 1639378441399517228) (lf 8191345245313766752282) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 14161240211) (lf 3506559) (lf 14161240211) (lf 14161240211)) (node (lf 12550774947) (lf 837761896110571560) (lf 12550774947) (lf 12550774947)) (node (lf 14295916691) (lf 108860778528776) (lf 14295916691) (lf 14295916691)) (node (lf 16712114389) (lf 122058944790596) (lf 16712114389) (lf 16712114389))) (node (node (lf 12416458905) (lf 1026927928967725100) (lf 12416458905) (lf 12416458905)) (node (lf 466967) (lf 9298276008120105762874) (lf 466967) (lf 466967)) (node (lf 9224371956933029675162) (lf 8117414146134136815628) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872513899808129212)) (node (node (lf 8117288054694580748428) (lf 1035953271707844708) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570810909) (lf 9396215820) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693605) (lf 6936669407425293664276) (lf 7315693605) (lf 7315693605)) (lf 3211535)))) (node (node (node (node (lf 155655) (lf 3211553) (lf 155655) (lf 155655)) (node (lf 122606352326811) (lf 8412471985918548705304) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472861) (lf 1112510064172433428) (lf 139101174472861) (lf 139101174472861)) (node (lf 131407143526567) (lf 107762072190996) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9740205152082650513412) (lf 3211615) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 99517145063587) (lf 1134992876326420508) (lf 99517145063587) (lf 99517145063587)) (node (lf 11953940559313576148996) (lf 990895278289027123) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943847) (lf 7231970441589584003104) (lf 16040943847) (lf 16040943847))) (node (node (lf 117108525703317) (lf 878300893853155356) (lf 117108525703317) (lf 117108525703317)) (node (lf 130304812884133) (lf 9298275998224501112872) (lf 130304812884133) (lf 130304812884133)) (node (lf 16443482325) (lf 78074720927756) (lf 16443482325) (lf 16443482325)) (node (lf 17249018041) (lf 8117450201319434911804) (lf 17249018041) (lf 17249018041))) (node (node (lf 981871590655615122) (lf 1144021519816441908) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120639541) (lf 138546787385416) (lf 8120639541) (lf 8120639541)) (node (lf 1135028616763703452) (lf 7305577264003856629774) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70927023841401))) (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (node (lf 35736342749213) (lf 6862900449926877265948) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228341791) (lf 16577200160) (lf 4228341791) (lf 4228341791)) (node (lf 6778593321) (lf 8707863083279293595668) (lf 6778593321) (lf 6778593321))) (node (node (lf 1206988891270258698) (lf 3260783) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1368103) (lf 9372062967922403770396) (lf 1368103) (lf 1368103)) (node (lf 126458200121538) (lf 8707502788712033533960) (lf 126458200121538) (lf 126458200121538)) (node (lf 111830139851395718072385586) (lf 120957285662756) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893319) (lf 963877533244899358) (lf 10268893319) (lf 10268893319)) (node (lf 1466419) (lf 8412553062806469427246) (lf 1466419) (lf 1466419)) (node (lf 14967038151) (lf 7231817308207136849932) (lf 14967038151) (lf 14967038151)) (node (lf 16846119099) (lf 9445795937305731367006) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537319477269) (lf 1144021520621748288) (lf 33537319477269) (lf 33537319477269)) (node (lf 9150449853405299277976) (lf 1144052852273938528) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699612319) (lf 8781370833098833657870) (lf 140202699612319) (lf 140202699612319)) (lf 17249067257))) (node (node (node (lf 11074084997) (lf 3178821) (lf 11074084997) (lf 11074084997)) (node (lf 106113677910173) (lf 756690505747988508) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 1071946879254511652) (lf 1581121) (lf 1581121)) (node (lf 16040943843) (lf 129752707727386) (lf 16040943843) (lf 16040943843))) (node (node (lf 1155209) (lf 3539321) (lf 1155209) (lf 1155209)) (node (lf 1384489) (lf 86867861635102) (lf 1384489) (lf 1384489)) (node (lf 1925315) (lf 8707556831907562078216) (lf 1925315) (lf 1925315)) (node (lf 2007157) (lf 9445723847825856102436) (lf 2007157) (lf 2007157))) (node (node (lf 10330428900450345598984) (lf 1026927928699289640) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103916265447573) (lf 9371981916323250487348) (lf 103916265447573) (lf 103916265447573)) (node (lf 6241869851) (lf 7305649320498383061004) (lf 6241869851) (lf 6241869851)) (lf 139105067049149)) (node (node (lf 103914386186381) (lf 1026938375871692886) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026781) (lf 12013600776) (lf 35738222026781) (lf 35738222026781)) (node (lf 7181492323) (lf 8191237152325639897102) (lf 7181492323) (lf 7181492323)) (lf 3383707))) (node (node (node (lf 4764852231) (lf 3342667) (lf 4764852231) (lf 4764852231)) (node (lf 1859747) (lf 837755297430192156) (lf 1859747) (lf 1859747)) (node (lf 1153027620231151800) (lf 14899634270) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16980484331) (lf 8707863086577828479002) (lf 16980484331) (lf 16980484331))) (node (node (lf 46730922074131) (lf 878287699444989976) (lf 46730922074131) (lf 46730922074131)) (node (lf 128654538801314) (lf 864783493874843688) (lf 128654538801314) (lf 128654538801314)) (node (lf 8043744303020015894674) (lf 130851011411976) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549813) (lf 120959567364166) (lf 16980549813) (lf 16980549813))) (node (node (lf 32437673631771) (lf 1144021519279570988) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515687) (lf 1144019866924679232) (lf 1515687) (lf 1515687)) (node (lf 68725987057749) (lf 8707754992490189996044) (lf 68725987057749) (lf 68725987057749)) (lf 70927023726687)) (node (node (lf 8117414157133615890572) (lf 1117019164512288870) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 95509714816837451367415836) (lf 1112511163147206668) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 130307497681061) (lf 8707556838504631844884) (lf 130307497681061) (lf 130307497681061)) (lf 3326223)))) (node (node (node (node (lf 286739) (lf 3195173) (lf 286739) (lf 286739)) (node (lf 122606218076303) (lf 7822257240352062128152) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100905906333) (lf 738675004706947098) (lf 139100905906333) (lf 139100905906333)) (node (lf 1108016365720846502) (lf 129752305074196) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 92919001325703) (lf 3342687) (lf 92919001325703) (lf 92919001325703)) (node (lf 95119098552453) (lf 963856088607408156) (lf 95119098552453) (lf 95119098552453)) (node (lf 125358554259650) (lf 1112518865231642718) (lf 125358554259650) (lf 125358554259650)) (node (lf 17114718383) (lf 8191237162221244547104) (lf 17114718383) (lf 17114718383))) (node (node (lf 117110136283269) (lf 954870333855924252) (lf 117110136283269) (lf 117110136283269)) (node (lf 1433647) (lf 864785692898099244) (lf 1433647) (lf 1433647)) (node (lf 16443416725) (lf 81373255860236) (lf 16443416725) (lf 16443416725)) (node (lf 8389615723) (lf 8117459212916736180292) (lf 8389615723) (lf 8389615723))) (node (node (lf 1286173) (lf 1035935129162006586) (lf 1286173) (lf 1286173)) (node (lf 3825541145) (lf 1144039658134208584) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701911) (lf 9445399576558056931342) (lf 69825498701911) (lf 69825498701911)) (lf 70927023808577))) (node (node (node (lf 872488965) (lf 3359035) (lf 872488965) (lf 872488965)) (node (lf 53330676293663) (lf 711654509474201628) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341855) (lf 990879885126164512) (lf 8523341855) (lf 8523341855)) (node (lf 1621351947657871400) (lf 6936696432321592819738) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 6912532515) (lf 8412490003615593103390) (lf 6912532515) (lf 6912532515)) (node (lf 4899528773) (lf 7231790284410349322248) (lf 4899528773) (lf 4899528773)) (node (lf 2007251) (lf 140748495257636) (lf 2007251) (lf 2007251))) (node (node (lf 10671546503) (lf 1035935127282958366) (lf 10671546503) (lf 10671546503)) (node (lf 417811) (lf 1144009971320029230) (lf 417811) (lf 417811)) (node (lf 16711868629) (lf 8781343810401557757964) (lf 16711868629) (lf 16711868629)) (lf 68727732019293)) (node (node (lf 51131384602653) (lf 125357412614216) (lf 51131384602653) (lf 51131384602653)) (node (lf 94905178124558541550665754) (lf 9372081021903331885156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139652943790238) (lf 8117306060842591354894) (lf 139652943790238) (lf 139652943790238)) (lf 141304224751809))) (node (node (node (lf 13221601413) (lf 3293509) (lf 13221601413) (lf 13221601413)) (node (lf 10805813401) (lf 9297915703657241051164) (lf 10805813401) (lf 10805813401)) (node (lf 96718788228421268288241696) (lf 16577429564) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 2056427) (lf 8117414153830718210074) (lf 2056427) (lf 2056427))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 92919941079177) (lf 6641602578033813061672) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731143) (lf 8117288043145546956808) (lf 7449731143) (lf 7449731143)) (node (lf 8121131061) (lf 108864268189756) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893321) (lf 1144006672785104936) (lf 10268893321) (lf 10268893321)) (node (lf 134702859460757) (lf 8412670162993851039802) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832853203) (lf 103363488743436) (lf 14832853203) (lf 14832853203)) (lf 141304224522429)) (node (node (lf 121506840682645) (lf 1144031966183538774) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860085) (lf 891787497708085256) (lf 68723570860085) (lf 68723570860085)) (node (lf 15369789603) (lf 8781541969884674048014) (lf 15369789603) (lf 15369789603)) (lf 3326217))) (node (node (node (lf 13355786375) (lf 3359063) (lf 13355786375) (lf 13355786375)) (node (lf 55528088969251) (lf 9150422815860589019164) (lf 55528088969251) (lf 55528088969251)) (node (lf 565315) (lf 15839158380) (lf 565315) (lf 565315)) (node (lf 15906676909) (lf 7231862355198526914592) (lf 15906676909) (lf 15906676909))) (node (node (lf 46732801187861) (lf 878304192119652376) (lf 46732801187861) (lf 46732801187861)) (node (lf 1417261) (lf 1035920280117641256) (lf 1417261) (lf 1417261)) (node (lf 64327672045637) (lf 8117450172732132589576) (lf 64327672045637) (lf 64327672045637)) (node (lf 991351) (lf 140750776959046) (lf 991351) (lf 991351))) (node (node (lf 85232590957989897477251082) (lf 107214061436974) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1466535) (lf 1135012667535917120) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441861204) (lf 8707854071681992327180) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 115457138711704186634616894)) (node (node (lf 18144022421519) (lf 1144050657881211000) (lf 18144022421519) (lf 18144022421519)) (node (lf 139101174472891) (lf 9529876494) (lf 139101174472891) (lf 139101174472891)) (node (lf 130307497435301) (lf 6936696429023057936404) (lf 130307497435301) (lf 130307497435301)) (lf 3277077)))) (node (node (node (node (lf 1106053) (lf 3440943) (lf 1106053) (lf 1106053)) (node (lf 7010483411371519295630) (lf 9297996766251510611992) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298010295745849426076) (lf 16577151002) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8121016421) (lf 8117414150532183326740) (lf 8121016421) (lf 8121016421))) (node (node (lf 11342651529) (lf 3309929) (lf 11342651529) (lf 11342651529)) (node (lf 125906229502117) (lf 1116978477548699676) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276495052932) (lf 7231754255613330292744) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1958125) (lf 8781541979780278698016) (lf 1958125) (lf 1958125))) (node (node (lf 7822230218758660702340) (lf 1035935127148740636) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11745419407) (lf 1144008871808401452) (lf 11745419407) (lf 11745419407)) (node (lf 134704470204565) (lf 8117234002149041668108) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114833147) (lf 8781650085962545086532) (lf 17114833147) (lf 17114833147))) (node (node (lf 51129505521691) (lf 107215269199936) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416622761) (lf 1144050653250650184) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 6051252710184853962766) (lf 69825364418591) (lf 69825364418591)) (lf 70926889394241))) (node (node (node (lf 1409392645) (lf 3277117) (lf 1409392645) (lf 1409392645)) (node (lf 53330676293657) (lf 6346436651858344083484) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114341567) (lf 12013830180) (lf 17114341567) (lf 17114341567)) (node (lf 7449976939) (lf 90170288537626) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961593105863866925062) (lf 3506547) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11342766215) (lf 837756398552432670) (lf 11342766215) (lf 11342766215)) (node (lf 745551) (lf 8707529810309797806088) (lf 745551) (lf 745551)) (node (lf 2023635) (lf 8117450188125295378468) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 878296496611885096) (lf 1253401) (lf 1253401)) (node (lf 1466515) (lf 8412553066105004310580) (lf 1466515) (lf 1466515)) (node (lf 16644751572) (lf 7231844329804901122060) (lf 16644751572) (lf 16644751572)) (lf 68727329366109)) (node (node (lf 51131384569869) (lf 139651063988296) (lf 51131384569869) (lf 51131384569869)) (node (lf 16845873339) (lf 135802974158899) (lf 16845873339) (lf 16845873339)) (node (lf 53332690051105) (lf 107761669537806) (lf 53332690051105) (lf 53332690051105)) (lf 3162371))) (node (node (node (lf 7231862348606289805445) (lf 3227975) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 864779649745649816) (lf 9297933718055750565916) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115691421857) (lf 16577495108) (lf 106115691421857) (lf 106115691421857)) (node (lf 68726792478765) (lf 8781532969282489057306) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 92919873962120) (lf 6862972514117985091624) (lf 92919873962120) (lf 92919873962120)) (node (lf 7449731087) (lf 7231862342004387381256) (lf 7449731087) (lf 7449731087)) (node (lf 7852564565) (lf 130854501072956) (lf 7852564565) (lf 7852564565))) (node (node (lf 101715094446217) (lf 878307491996762156) (lf 101715094446217) (lf 101715094446217)) (node (lf 9002857885867424759956) (lf 1035930175722487866) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16846151899) (lf 122055186694156) (lf 16846151899) (lf 16846151899)) (lf 139104127525053)) (node (node (lf 121506572181645) (lf 138546787385411) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738221912093) (lf 1112470481216372748) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876069) (lf 9445795893325266255886) (lf 1876069) (lf 1876069)) (lf 3260685))) (node (node (node (lf 13355901063) (lf 3539287) (lf 13355901063) (lf 13355901063)) (node (lf 55528894341157) (lf 8412580074508629049372) (lf 55528894341157) (lf 55528894341157)) (node (lf 1614019) (lf 15973376110) (lf 1614019) (lf 1614019)) (node (lf 69826438324327) (lf 103364830920736) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 83418980840616371454885892) (lf 107212585041944) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 59927477723149) (lf 954855486422417448) (lf 59927477723149) (lf 59927477723149)) (node (lf 12544308434414017740820) (lf 8191246156226359771144) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2040055) (lf 140752253354076) (lf 2040055) (lf 2040055))) (node (node (lf 120407194837147) (lf 107214463893556) (lf 120407194837147) (lf 120407194837147)) (node (lf 2023615) (lf 9372062987713613070400) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441811996) (lf 8781650055176219508748) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 140204578824415)) (node (node (lf 17044242358287) (lf 6862891440528599253016) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916399599773) (lf 720657307662549012) (lf 103916399599773) (lf 103916399599773)) (node (lf 1062975421309026468) (lf 8707583860102396117012) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3162395))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 155653) (lf 155653)) (node (lf 86441664369572614550798358) (lf 6346436649659320827928) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139101174472885) (lf 16577101844) (lf 139101174472885) (lf 139101174472885)) (node (lf 7449927751) (lf 8191093040436098662420) (lf 7449927751) (lf 7449927751))) (node (node (lf 40134926082057) (lf 3293533) (lf 40134926082057) (lf 40134926082057)) (node (lf 88255274414894044026257412) (lf 1026906483658915868) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 55531042054213) (lf 17180917879) (lf 55531042054213) (lf 55531042054213)) (node (lf 13503516619794991923246) (lf 129753110380576) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117110136283283) (lf 878288799225069596) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906349229) (lf 8486529186987256873000) (lf 15906349229) (lf 15906349229)) (node (lf 121510330785941) (lf 8781650052977196253192) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872528070710259515448) (lf 140753327095916) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 120409073901723) (lf 1035935128759353396) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515577) (lf 125351037239368) (lf 1515577) (lf 1515577)) (node (lf 138553297944788) (lf 81373390077966) (lf 138553297944788) (lf 138553297944788)) (lf 9445881518900173848766))) (node (node (node (lf 1335431) (lf 3522869) (lf 1335431) (lf 1335431)) (node (lf 8191210140077751713934) (lf 1143997876692320280) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 738678303241830432) (lf 4362592287) (lf 4362592287)) (node (lf 6912811049) (lf 8191345242015231868948) (lf 6912811049) (lf 6912811049))) (node (node (lf 1155085) (lf 3342701) (lf 1155085) (lf 1155085)) (node (lf 8412526037914533249156) (lf 9298185919634883772444) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821732469624815622) (lf 8781280757807751200776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 958547) (lf 103365099356196) (lf 958547) (lf 958547))) (node (node (lf 5838659591) (lf 878300893987373086) (lf 5838659591) (lf 5838659591)) (node (lf 131403384938639) (lf 8486529189186280128556) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248573974) (lf 5903651734897633214476) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17114816731) (lf 8707863122861712195676) (lf 17114816731) (lf 17114816731))) (node (node (lf 51129237069837) (lf 1035935129564659776) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711688377) (lf 1135032458745249888) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424395685918) (lf 8117288046444081840142) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304359002361))) (node (node (node (lf 4630814725) (lf 3440961) (lf 4630814725) (lf 4630814725)) (node (lf 10625756967207516209176) (lf 756690504137375772) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325167) (lf 891802890870874148) (lf 17114325167) (lf 17114325167)) (node (lf 15906726115) (lf 108861986488346) (lf 15906726115) (lf 15906726115))) (node (node (lf 1171597) (lf 3449251) (lf 1171597) (lf 1171597)) (node (lf 15503581351) (lf 7822284265248361283614) (lf 15503581351) (lf 15503581351)) (node (lf 876635) (lf 7305604282303086018568) (lf 876635) (lf 876635)) (node (lf 1859795) (lf 8781541981979301953572) (lf 1859795) (lf 1859795))) (node (node (lf 31338296188937) (lf 954870334661230632) (lf 31338296188937) (lf 31338296188937)) (node (lf 93091568025198314593337364) (lf 8486367063997741006900) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794139) (lf 8781370831999322030092) (lf 1794139) (lf 1794139)) (lf 141304224768189)) (node (node (lf 86322065875085) (lf 1135023667417153620) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548349) (lf 720650710592782344) (lf 1548349) (lf 1548349)) (node (lf 1859683) (lf 130851414065166) (lf 1859683) (lf 1859683)) (lf 3326211))) (node (node (node (lf 4764803079) (lf 3244363) (lf 4764803079) (lf 4764803079)) (node (lf 1351843) (lf 810733699665920028) (lf 1351843) (lf 1351843)) (node (lf 141300197728417) (lf 14764925020) (lf 141300197728417) (lf 141300197728417)) (node (lf 13429788191944845590572) (lf 8707854079378573721626) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15772115117) (lf 8486340035802906968104) (lf 15772115117) (lf 15772115117)) (node (lf 14698602707) (lf 120955406614536) (lf 14698602707) (lf 14698602707)) (node (lf 16712114357) (lf 129755526299716) (lf 16712114357) (lf 16712114357))) (node (node (lf 12416393353) (lf 1035935128222482476) (lf 12416393353) (lf 12416393353)) (node (lf 93696104730989123072213014) (lf 105559559307328) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1810525) (lf 8117450174931155845132) (lf 1810525) (lf 1810525)) (lf 9335178535360133824700)) (node (node (lf 8117414157133615939732) (lf 1117018065000661092) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570745373) (lf 16577036300) (lf 68723570745373) (lf 68723570745373)) (node (lf 6778560549) (lf 7231817312605183361044) (lf 6778560549) (lf 6778560549)) (lf 3244303)))) (node (node (node (node (lf 286727) (lf 3277089) (lf 286727) (lf 286727)) (node (lf 122608365609119) (lf 9150341748868272947224) (lf 122608365609119) (lf 122608365609119)) (node (lf 103915996946589) (lf 999880487445356564) (lf 103915996946589) (lf 103915996946589)) (node (lf 127008828350631) (lf 108861583835156) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9740205152083657170950) (lf 3277151) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 99517413499043) (lf 1144000075715379228) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681115941660810297348) (lf 999902477677985843) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114718443) (lf 8117414157129253093408) (lf 17114718443) (lf 17114718443))) (node (node (lf 99516071190661) (lf 878304192388087836) (lf 99516071190661) (lf 99516071190661)) (node (lf 130303739076749) (lf 9372080988917983051816) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832803989) (lf 5682263784414951669772) (lf 14832803989) (lf 14832803989)) (node (lf 1153058410315284664) (lf 8781532987974186729532) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 981886983952629915) (lf 878307492936286266) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362543145) (lf 139646433230920) (lf 4362543145) (lf 4362543145)) (node (lf 138553297895580) (lf 8117234003248553295886) (lf 138553297895580) (lf 138553297895580)) (lf 70927023841377))) (node (node (node (lf 1597603) (lf 3473719) (lf 1597603) (lf 1597603)) (node (lf 53328528793629) (lf 7084261378811794538524) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523341883) (lf 846764694902824992) (lf 8523341883) (lf 8523341883)) (node (lf 8120770601) (lf 8781650059574266019860) (lf 8120770601) (lf 8120770601))) (node (node (lf 9887652997285959254020) (lf 3285391) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 2751782947) (lf 9372080982320913285148) (lf 2751782947) (lf 2751782947)) (node (lf 117661100425350) (lf 5903624711100845686792) (lf 117661100425350) (lf 117661100425350)) (node (lf 2023669) (lf 122056797306916) (lf 2023669) (lf 2023669))) (node (node (lf 14429659287) (lf 86867861594142) (lf 14429659287) (lf 14429659287)) (node (lf 434227) (lf 8486340039101441851438) (lf 434227) (lf 434227)) (node (lf 14967038103) (lf 8117261023746805940236) (lf 14967038103) (lf 14967038103)) (lf 9372081034554964132026)) (node (node (lf 51129505521685) (lf 116561319460936) (lf 51129505521685) (lf 51129505521685)) (node (lf 1531963) (lf 9150621013826612281444) (lf 1531963) (lf 1531963)) (node (lf 140202699579551) (lf 9445453619753585475598) (lf 140202699579551) (lf 140202699579551)) (lf 141304358969537))) (node (node (node (lf 13221568645) (lf 3195205) (lf 13221568645) (lf 13221568645)) (node (lf 10805829785) (lf 8412471988117571960860) (lf 10805829785) (lf 10805829785)) (node (lf 35738222010401) (lf 12616958003) (lf 35738222010401) (lf 35738222010401)) (node (lf 16846282987) (lf 130852219371546) (lf 16846282987) (lf 16846282987))) (node (node (lf 1319053) (lf 3187075) (lf 1319053) (lf 1319053)) (node (lf 2751782921) (lf 1144001175227007006) (lf 2751782921) (lf 2751782921)) (node (lf 1925339) (lf 9445426594857286320136) (lf 1925339) (lf 1925339)) (node (lf 8389599349) (lf 8707863092075386617892) (lf 8389599349) (lf 8389599349))) (node (node (lf 88520954929301) (lf 1035935127954047016) (lf 88520954929301) (lf 88520954929301)) (node (lf 101716973625493) (lf 864793389479493690) (lf 101716973625493) (lf 101716973625493)) (node (lf 8255168603) (lf 8117306059743079727116) (lf 8255168603) (lf 8255168603)) (lf 141304224719069)) (node (node (lf 121506572230797) (lf 1035945575126450262) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311931) (lf 9127780360) (lf 68723839311931) (lf 68723839311931)) (node (lf 6913024035) (lf 8707745986390446866446) (lf 6913024035) (lf 6913024035)) (lf 3178761))) (node (node (node (lf 9597689991) (lf 3375445) (lf 9597689991) (lf 9597689991)) (node (lf 1351717) (lf 7822257242551085383708) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151776) (lf 14899142750) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906726061) (lf 8781650062872800903194) (lf 15906726061) (lf 15906726061))) (node (node (lf 29139004497941) (lf 878288798956634136) (lf 29139004497941) (lf 29139004497941)) (node (lf 128655344124076) (lf 8486367057400671240232) (lf 128655344124076) (lf 128655344124076)) (node (lf 1744981) (lf 140746616209416) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 122059079008326) (lf 16443547861) (lf 16443547861))) (node (node (lf 32437673615379) (lf 107214061240366) (lf 32437673615379) (lf 32437673615379)) (node (lf 1515671) (lf 1026926274868412480) (lf 1515671) (lf 1515671)) (node (lf 53332555767837) (lf 8781541968785162420236) (lf 53332555767837) (lf 53332555767837)) (lf 70927023595583)) (node (node (lf 1302559) (lf 1135033563021803622) (lf 1302559) (lf 1302559)) (node (lf 106115557187765) (lf 1153057303689166860) (lf 106115557187765) (lf 106115557187765)) (node (lf 125909316706469) (lf 8781343814799604269076) (lf 125909316706469) (lf 125909316706469)) (lf 3178773)))) (node (node (node (node (lf 548883) (lf 3227941) (lf 548883) (lf 548883)) (node (lf 122608365592731) (lf 837753100017549336) (lf 122608365592731) (lf 122608365592731)) (node (lf 7084401006900703232156) (lf 10335182874) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1108012517094375590) (lf 130851816718356) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10268778629) (lf 3440993) (lf 10268778629) (lf 10268778629)) (node (lf 125905692598437) (lf 9371909845535072895004) (lf 125905692598437) (lf 125905692598437)) (node (lf 116561454579844) (lf 5460866824533992112136) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407411994799) (lf 8707745996286051516448) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 6641530511650192507012) (lf 963877533110681628) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 61026049777679) (lf 8412580083304722071596) (lf 61026049777679) (lf 61026049777679)) (node (lf 134705007206597) (lf 6936642381429482881036) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389615675) (lf 8781541999571487998020) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143888236565) (lf 1116999922454822970) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120639529) (lf 1117019159478976584) (lf 8120639529) (lf 8120639529)) (node (lf 53332690001951) (lf 84671925010446) (lf 53332690001951) (lf 53332690001951)) (lf 70927023611969))) (node (node (node (lf 1409359877) (lf 3391803) (lf 1409359877) (lf 1409359877)) (node (lf 35736342732825) (lf 8412426952121298173980) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575611) (lf 1112510064977739808) (lf 12953575611) (lf 12953575611)) (node (lf 1621361843396739112) (lf 7231844337501482516506) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 25840603750407) (lf 3359091) (lf 25840603750407) (lf 25840603750407)) (node (lf 6912598055) (lf 6862999530218191224862) (lf 6912598055) (lf 6912598055)) (node (lf 40136939708425) (lf 7305577260705321746440) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007219) (lf 7231970443788607258660) (lf 2007219) (lf 2007219))) (node (node (lf 14429708439) (lf 1116999920575774750) (lf 14429708439) (lf 14429708439)) (node (lf 1482931) (lf 837768491569725492) (lf 1482931) (lf 1482931)) (node (lf 14430150809) (lf 9445426597056309575692) (lf 14430150809) (lf 14430150809)) (lf 70926889492573)) (node (node (lf 33537050976269) (lf 126456924258376) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819341499) (lf 9372081032898448162936) (lf 12819341499) (lf 12819341499)) (node (lf 139652943757470) (lf 8707601871202370748430) (lf 139652943757470) (lf 139652943757470)) (lf 17249050817))) (node (node (node (lf 11074183301) (lf 3342661) (lf 11074183301) (lf 11074183301)) (node (lf 106113677893785) (lf 9371702679952213475356) (lf 106113677893785) (lf 106113677893785)) (node (lf 11806492703664705601568) (lf 13153894451) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1941613) (lf 8781496940485470027802) (lf 1941613) (lf 1941613))) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 101716168319113) (lf 7084324435803647606824) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302181903) (lf 8707583853505326350344) (lf 5302181903) (lf 5302181903)) (node (lf 8389566565) (lf 120958896275516) (lf 8389566565) (lf 8389566565))) (node (node (lf 88520954912905) (lf 1144021519011135528) (lf 88520954912905) (lf 88520954912905)) (node (lf 134702322458773) (lf 8486457139288823463994) (lf 134702322458773) (lf 134702322458773)) (node (lf 16846135515) (lf 107761535320076) (lf 16846135515) (lf 16846135515)) (lf 139104664527069)) (node (node (lf 121506840682637) (lf 125357412614240) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221977645) (lf 990866690986631176) (lf 35738221977645) (lf 35738221977645)) (node (lf 15772475619) (lf 8707854072781503954958) (lf 15772475619) (lf 15772475619)) (lf 3178765))) (node (node (node (lf 10134610055) (lf 3408215) (lf 10134610055) (lf 10134610055)) (node (lf 29140078370853) (lf 9297996768450533867548) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 15838666860) (lf 581699) (lf 581699)) (node (lf 16980484269) (lf 8117306070738196004896) (lf 16980484269) (lf 16980484269))) (node (node (lf 83417800140907063963435012) (lf 878307490654584856) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538124849165) (lf 1116985074618269736) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132995510293) (lf 8191237149027105013768) (lf 51132995510293) (lf 51132995510293)) (node (lf 1040503) (lf 122060555403356) (lf 1040503) (lf 1040503))) (node (node (lf 85232590957988797898440714) (lf 1026927929101942830) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1466519) (lf 1144019866924875840) (lf 1466519) (lf 1466519)) (node (lf 12839366271999406669852) (lf 8781641047976964751372) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304358985951)) (node (node (lf 52229017165847) (lf 1144052856904466556) (lf 52229017165847) (lf 52229017165847)) (node (lf 103916399665325) (lf 12013649934) (lf 103916399665325) (lf 103916399665325)) (node (lf 134705543946405) (lf 7231844334202947633172) (lf 134705543946405) (lf 134705543946405)) (lf 3375385)))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 1204357) (lf 1204357)) (node (lf 8191075032088930599054) (lf 864774696171208728) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9298023808193998979228) (lf 846775146571595802) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6913040457) (lf 8117450179329202356244) (lf 6913040457) (lf 6913040457))) (node (node (lf 756688309476966532) (lf 3178861) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 125906229436549) (lf 1134992876326617116) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 7305541231908302716936) (lf 1630279) (lf 1630279)) (node (lf 2105583) (lf 8191345248612301635616) (lf 2105583) (lf 2105583))) (node (node (lf 7822230220957683957892) (lf 1116999920441557020) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 954857685445673004) (lf 16040452263) (lf 16040452263)) (node (lf 9003002017000365523092) (lf 8191020978444014092300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599019) (lf 8707854103567829532742) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944730714125) (lf 954870336271843392) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622745) (lf 1144052852273938504) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424664186958) (lf 87970459942926) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926620958785))) (node (node (node (lf 2483134469) (lf 3309885) (lf 2483134469) (lf 2483134469)) (node (lf 10625612834976808796184) (lf 6420223628153316507676) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819325103) (lf 11006828580) (lf 12819325103) (lf 12819325103)) (node (lf 7315742819) (lf 7231862351899992031258) (lf 7315742819) (lf 7315742819))) (node (node (lf 9961593105864873598986) (lf 3252619) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 15503532199) (lf 8486340030305348829214) (lf 15503532199) (lf 15503532199)) (node (lf 876623) (lf 9445399573259522048008) (lf 876623) (lf 876623)) (node (lf 2023603) (lf 8191237164420267802660) (lf 2023603) (lf 2023603))) (node (node (lf 13745439023113) (lf 878300894658461736) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 8486340042399976734772) (lf 1482805) (lf 1482805)) (node (lf 14363033752) (lf 7305631306099873546252) (lf 14363033752) (lf 14363033752)) (lf 68726792364093)) (node (node (lf 88521223397525) (lf 116561319559252) (lf 88521223397525) (lf 88521223397525)) (node (lf 138001394393243) (lf 806221308240166920) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010329633) (lf 108861181181966) (lf 70925010329633) (lf 70925010329633)) (lf 3195139))) (node (node (node (lf 1105927) (lf 3293511) (lf 1105927) (lf 1105927)) (node (lf 1335331) (lf 9371720694350722990108) (lf 1335331) (lf 1335331)) (node (lf 141300197744829) (lf 13288128563) (lf 141300197744829) (lf 141300197744829)) (node (lf 68726792429613) (lf 8117459189826991996954) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 101166412513416) (lf 6862999535715749363752) (lf 101166412513416) (lf 101166412513416)) (node (lf 5839167571) (lf 8707601867903835865096) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 140750105870396) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268876937) (lf 107213927022636) (lf 10268876937) (lf 10268876937)) (node (lf 9002839869819446395028) (lf 1116994970223116346) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967070875) (lf 129751768203276) (lf 14967070875) (lf 14967070875)) (lf 9445872513900345131228)) (node (node (lf 121508719730837) (lf 138551552344160) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311917) (lf 1112477078286237708) (lf 68723839311917) (lf 68723839311917)) (node (lf 6778806341) (lf 5903651739295679725588) (lf 6778806341) (lf 6778806341)) (lf 3293453))) (node (node (node (lf 13356032135) (lf 3178845) (lf 13356032135) (lf 13356032135)) (node (lf 88253503491431971867082756) (lf 9150449837458353291292) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630403) (lf 15972884590) (lf 1630403) (lf 1630403)) (node (lf 61030076833839) (lf 107762877497376) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 83418980840616371656237060) (lf 1026927927625547800) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12684992677) (lf 9298113868637915480104) (lf 12684992677) (lf 12684992677)) (node (lf 14832804051) (lf 8781541966586139164680) (lf 14832804051) (lf 14832804051)) (node (lf 2089207) (lf 129757271130206) (lf 2089207) (lf 2089207))) (node (node (lf 102814874558611) (lf 954870335466537012) (lf 102814874558611) (lf 102814874558611)) (node (lf 1368215) (lf 9372081002112122585152) (lf 1368215) (lf 1368215)) (node (lf 139103053766869) (lf 9445732841830971326476) (lf 139103053766869) (lf 139103053766869)) (lf 140203773386943)) (node (node (lf 34636696870927) (lf 7084252369413516525592) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100906021037) (lf 1112477078823108628) (lf 139100906021037) (lf 139100906021037)) (node (lf 1099004218327990436) (lf 9445453623052120358932) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3195163))))) (node (node (node (node (node (lf 286725) (lf 3490079) (lf 286725) (lf 286725)) (node (lf 88521357615247) (lf 6862945483724127797272) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557073053) (lf 1112492471986126868) (lf 106115557073053) (lf 106115557073053)) (node (lf 61029808136231) (lf 8707601874500905631764) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9740061028098481635332) (lf 3342685) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 88255274414894044227608580) (lf 1035913683047874588) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11953940565910847266882) (lf 17181892736) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 13503584176538449985582) (lf 130852622024736) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 86321931657349) (lf 878294296783290396) (lf 86321931657349) (lf 86321931657349)) (node (lf 15906218125) (lf 9150611973642008690728) (lf 15906218125) (lf 15906218125)) (node (lf 117112149942421) (lf 9445732839631948070920) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018101) (lf 140753461313646) (lf 17249018101) (lf 17249018101))) (node (node (lf 120409073868947) (lf 1116999922052169780) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362543157) (lf 126450683084872) (lf 4362543157) (lf 4362543157)) (node (lf 121510666338460) (lf 6936642382528994508814) (lf 121510666338460) (lf 121510666338460)) (lf 9408965512754617893054))) (node (node (node (lf 1597575) (lf 3359031) (lf 1597575) (lf 1597575)) (node (lf 1318945) (lf 9150611964845915668504) (lf 1318945) (lf 1318945)) (node (lf 8523358271) (lf 10737836064) (lf 8523358271) (lf 8523358271)) (node (lf 8121000009) (lf 8707854076080038838292) (lf 8121000009) (lf 8121000009))) (node (node (lf 1206980094170578948) (lf 3162479) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8412526040113556504708) (lf 9150620974244193681436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 78074452492296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 958515) (lf 107763145932836) (lf 958515) (lf 958515))) (node (node (lf 10268893331) (lf 107212987498526) (lf 10268893331) (lf 10268893331)) (node (lf 131404458745999) (lf 9150611975841031946284) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967038163) (lf 84671790792716) (lf 14967038163) (lf 14967038163)) (node (lf 17114816699) (lf 8781650099156684619868) (lf 17114816699) (lf 17114816699))) (node (node (lf 51131384569883) (lf 1116999922857476160) (lf 51131384569883) (lf 51131384569883)) (node (lf 12416524441) (lf 1135043453861691488) (lf 12416524441) (lf 12416524441)) (node (lf 140202699612375) (lf 8191075022739054264334) (lf 140202699612375) (lf 140202699612375)) (lf 17249067261))) (node (node (node (lf 9463472261) (lf 3522881) (lf 9463472261) (lf 9463472261)) (node (lf 88521357631641) (lf 7822176177757792567324) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325151) (lf 999889283538378788) (lf 17114325151) (lf 17114325151)) (node (lf 16846266603) (lf 120956614574106) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171593) (lf 3473785) (lf 1171593) (lf 1171593)) (node (lf 15503515783) (lf 864777996316704798) (lf 15503515783) (lf 15503515783)) (node (lf 12175328519692063621130) (lf 8117261021547782684680) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1859763) (lf 8191345250811324891172) (lf 1859763) (lf 1859763))) (node (node (lf 10330428900450345598996) (lf 92365419733032) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93091568007182266614972436) (lf 1144013269854912564) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6376104027) (lf 90169349013516) (lf 6376104027) (lf 6376104027)) (lf 139105067180253)) (node (node (lf 103914386186389) (lf 1144030866671910996) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738222026805) (lf 738665109102297096) (lf 35738222026805) (lf 35738222026805)) (node (lf 6913040483) (lf 140747018862606) (lf 6913040483) (lf 6913040483)) (lf 3514795))) (node (node (node (lf 1543626759) (lf 3260747) (lf 1543626759) (lf 1543626759)) (node (lf 15235063971) (lf 9297969746852769595420) (lf 15235063971) (lf 15235063971)) (node (lf 141300197695649) (lf 16577691740) (lf 141300197695649) (lf 141300197695649)) (node (lf 1639378441399468076) (lf 8781641055673546145818) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1220629) (lf 3277185) (lf 1220629) (lf 1220629)) (node (lf 15772115107) (lf 9297996775047603634216) (lf 15772115107) (lf 15772115107)) (node (lf 14430134419) (lf 122054918258696) (lf 14430134419) (lf 14430134419)) (node (lf 16980549861) (lf 130855037943876) (lf 16980549861) (lf 16980549861))) (node (node (lf 6789122479188201341064) (lf 1116999921515298860) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515699) (lf 1035933474257174592) (lf 1515699) (lf 1515699)) (node (lf 68725987057755) (lf 8117459182130410602508) (lf 68725987057755) (lf 68725987057755)) (lf 9445872510601273245884)) (node (node (lf 8117414157133615939724) (lf 1135032463510175844) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 95507501207548606221221916) (lf 1112496869495832588) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 59930162274341) (lf 7305604288900155785236) (lf 59930162274341) (lf 59930162274341)) (lf 3260687)))) (node (node (node (node (lf 548871) (lf 3326241) (lf 548871) (lf 548871)) (node (lf 87421577519247) (lf 6862999526919656341528) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905971885) (lf 1062930883168067604) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407143297191) (lf 120956211920916) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9740205152083657170948) (lf 3293535) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 125906229436579) (lf 8412670146501176623132) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940565910645915652) (lf 1112518865097424988) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 17114718439) (lf 8781496943784004911136) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136316053) (lf 878307490923020316) (lf 117110136316053) (lf 117110136316053)) (node (lf 130304812884109) (lf 810742497369554988) (lf 130304812884109) (lf 130304812884109)) (node (lf 16443416773) (lf 5903624713299868942348) (lf 16443416773) (lf 16443416773)) (node (lf 2056315) (lf 9445615774628938547260) (lf 2056315) (lf 2056315))) (node (node (lf 981886983818403986) (lf 107214866546746) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362543129) (lf 1035953265466703944) (lf 4362543129) (lf 4362543129)) (node (lf 1826911) (lf 8707529813608332689422) (lf 1826911) (lf 1826911)) (lf 70927023841345))) (node (node (node (lf 873787397950718084) (lf 3506487) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 35736342749209) (lf 711654507863588892) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228243487) (lf 1112496870838009888) (lf 4228243487) (lf 4228243487)) (node (lf 1621361843396968520) (lf 6051252716781923729434) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 11611119757) (lf 3309935) (lf 11611119757) (lf 11611119757)) (node (lf 3154452519) (lf 6862945487022662680606) (lf 3154452519) (lf 3154452519)) (node (lf 126457193447558) (lf 6051198663690790535176) (lf 126457193447558) (lf 126457193447558)) (node (lf 2056437) (lf 129753378816036) (lf 2056437) (lf 2056437))) (node (node (lf 10671546515) (lf 107212987695134) (lf 10671546515) (lf 10671546515)) (node (lf 483379) (lf 9150422825756193669166) (lf 483379) (lf 483379)) (node (lf 14430036119) (lf 8191048000041778364428) (lf 14430036119) (lf 14430036119)) (lf 2072701)) (node (node (lf 33537319477261) (lf 117660831105096) (lf 33537319477261) (lf 33537319477261)) (node (lf 67624193450011) (lf 9298276031209849946212) (lf 67624193450011) (lf 67624193450011)) (node (lf 139652943790294) (lf 90169483231246) (lf 139652943790294) (lf 139652943790294)) (lf 17249067201))) (node (node (node (lf 10000375941) (lf 3227973) (lf 10000375941) (lf 10000375941)) (node (lf 106113677910169) (lf 8486258964412544385052) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862567457) (lf 12617932860) (lf 70922862567457) (lf 70922862567457)) (node (lf 1958123) (lf 140747824168986) (lf 1958123) (lf 1958123))) (node (node (lf 1319049) (lf 3219847) (lf 1319049) (lf 1319049)) (node (lf 2751766537) (lf 1026907583170740254) (lf 2751766537) (lf 2751766537)) (node (lf 15705260226) (lf 87970057289736) (lf 15705260226) (lf 15705260226)) (node (lf 8121131109) (lf 8781713118765142343716) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893333) (lf 1116999921246863400) (lf 10268893333) (lf 10268893333)) (node (lf 103915996881045) (lf 1026922976333332538) (lf 103915996881045) (lf 103915996881045)) (node (lf 6376087579) (lf 8707601870102859120652) (lf 6376087579) (lf 6376087579)) (lf 141304224719037)) (node (node (lf 121508719730843) (lf 1117010368419266646) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064504365) (lf 16577003528) (lf 33539064504365) (lf 33539064504365)) (node (lf 15504023779) (lf 9445615749340171108366) (lf 15504023779) (lf 15504023779)) (lf 3211529))) (node (node (node (lf 10134560903) (lf 3391829) (lf 10134560903) (lf 10134560903)) (node (lf 24741763391523) (lf 837755299040804892) (lf 24741763391523) (lf 24741763391523)) (node (lf 1153027620231119008) (lf 16577708126) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 139104127639781) (lf 8781713113267584204826) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 46731190542357) (lf 878294296514854936) (lf 46731190542357) (lf 46731190542357)) (node (lf 128655344107682) (lf 9298023796645367906344) (lf 128655344107682) (lf 128655344107682)) (node (lf 51132995625029) (lf 8117414143935113560072) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443547829) (lf 129755660517446) (lf 16443547829) (lf 16443547829))) (node (node (lf 85231410240267290920763402) (lf 954870335063883822) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 2023609) (lf 1035933474257371200) (lf 2023609) (lf 2023609)) (node (lf 68725987057693) (lf 9445624755439914237964) (lf 68725987057693) (lf 68725987057693)) (lf 115457138711704186634747998)) (node (node (lf 18144022454287) (lf 1144040762276560998) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557187757) (lf 1112470481350590478) (lf 106115557187757) (lf 106115557187757)) (node (lf 134706081079493) (lf 6051252713483388846100) (lf 134706081079493) (lf 134706081079493)) (lf 3195157)))) (node (node (node (node (lf 548899) (lf 3309861) (lf 548899) (lf 548899)) (node (lf 122606218043535) (lf 8486340027006813945880) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401697964) (lf 12013748250) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1108016365720617126) (lf 140747421515796) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11342520453) (lf 3490145) (lf 11342520453) (lf 11342520453)) (node (lf 125906229469349) (lf 1026906483659112476) (lf 125906229469349) (lf 125906229469349)) (node (lf 125357547602052) (lf 5682227753418909384712) (lf 125357547602052) (lf 125357547602052)) (node (lf 1144045712696983726) (lf 8117459193125526880288) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7822122132367603810436) (lf 107212853477404) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1360121175480778766) (lf 8486367059599694495788) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 121510330671253) (lf 7231790286609372577804) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523833403) (lf 8707854102468317904964) (lf 8523833403) (lf 8523833403))) (node (node (lf 18143888236557) (lf 1135014320964337722) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639513) (lf 1144040757645852744) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701855) (lf 7231817309306648477710) (lf 69825498701855) (lf 69825498701855)) (lf 70926889590881))) (node (node (node (lf 2483101701) (lf 3440955) (lf 2483101701) (lf 2483101701)) (node (lf 53328528777241) (lf 9150296715071022415900) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575599) (lf 999887084515123232) (lf 12953575599) (lf 12953575599)) (node (lf 1621361843262521384) (lf 8117288053041151606810) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 9961448981879698046982) (lf 3391859) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11342766243) (lf 837756396941819934) (lf 11342766243) (lf 11342766243)) (node (lf 4899528713) (lf 8117233999950018412552) (lf 4899528713) (lf 4899528713)) (node (lf 2056439) (lf 7305757420083579682852) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 1135014319085289502) (lf 14429642887) (lf 14429642887)) (node (lf 1532083) (lf 7896044232040197341236) (lf 1532083) (lf 1532083)) (node (lf 16711868569) (lf 87970325725196) (lf 16711868569) (lf 16711868569)) (lf 70926889492541)) (node (node (lf 51129237020685) (lf 136352529055816) (lf 51129237020685) (lf 51129237020685)) (node (lf 105016045559963) (lf 135798813253640) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144036915530088606) (lf 8781388847497343172622) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 17249018049))) (node (node (node (lf 13221666949) (lf 3162439) (lf 13221666949) (lf 13221666949)) (node (lf 12953329821) (lf 7822194192156302082076) (lf 12953329821) (lf 12953329821)) (node (lf 11806492703664705568800) (lf 13154803780) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68726792478821) (lf 8117450182627737239578) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1812127763) (lf 3441021) (lf 1812127763) (lf 1812127763)) (node (lf 828755251310133384) (lf 7822194198753371848744) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449862223) (lf 9445453616455050592264) (lf 7449862223) (lf 7449862223)) (node (lf 8389566549) (lf 122058407919676) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715631349909) (lf 878300894926897196) (lf 101715631349909) (lf 101715631349909)) (node (lf 6936804533563976614036) (lf 8486466146488078221370) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832853147) (lf 108861046964236) (lf 14832853147) (lf 14832853147)) (lf 139104664527037)) (node (node (lf 121508719763613) (lf 126456924258400) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738221977629) (lf 1112510063367127048) (lf 35738221977629) (lf 35738221977629)) (node (lf 15504007331) (lf 8781641049076476379150) (lf 15504007331) (lf 15504007331)) (lf 3195149))) (node (node (node (lf 11208351879) (lf 3424599) (lf 11208351879) (lf 11208351879)) (node (lf 55528357437477) (lf 864776895194464284) (lf 55528357437477) (lf 55528357437477)) (node (lf 680003) (lf 16577822828) (lf 680003) (lf 680003)) (node (lf 1135037413930598572) (lf 8707601881097975398432) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 83418980732527781374738436) (lf 107212584845336) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 59927477723173) (lf 1134999473396187176) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327135043605) (lf 8707745983091911983112) (lf 64327135043605) (lf 64327135043605)) (node (lf 974951) (lf 129757136912476) (lf 974951) (lf 974951))) (node (node (lf 85232590957989897410068490) (lf 878304193998700596) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564839) (lf 8486529200181396406336) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441861148) (lf 9445723834631716569100) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304358887647)) (node (node (lf 52229017165839) (lf 5829873772398985314328) (lf 52229017165839) (lf 52229017165839)) (node (lf 103916399665309) (lf 16577052686) (lf 103916399665309) (lf 103916399665309)) (node (lf 1099008066820260036) (lf 8117288049742616723476) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3408153)))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 1335429) (lf 1335429)) (node (lf 8191210140627843104918) (lf 864774697781821464) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564735) (lf 1112492472388780058) (lf 1564735) (lf 1564735)) (node (lf 6913040425) (lf 8117459186528457113620) (lf 6913040425) (lf 6913040425))) (node (node (lf 106507) (lf 3195245) (lf 106507) (lf 106507)) (node (lf 6641602578041397330052) (lf 1144000075715575836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821735768226848834) (lf 8117197971152999383048) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 2105581) (lf 8707854082677108604960) (lf 2105581) (lf 2105581))) (node (node (lf 7822230220957885309060) (lf 1134992876326379548) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226767) (lf 9298113870836938735660) (lf 12819226767) (lf 12819226767)) (node (lf 1761367) (lf 8707529812508821061644) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 8781641079862801956934) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537051025429) (lf 963877535526600768) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711622837) (lf 1026937269984690260) (lf 16711622837) (lf 16711622837)) (node (lf 105784551419033653416149022) (lf 6936696425724523053070) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 14167680482238421467232))) (node (node (node (lf 4630618117) (lf 3350935) (lf 4630618117) (lf 4630618117)) (node (lf 10625756950164884652056) (lf 6641584557038233780252) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819325087) (lf 882803944261713956) (lf 12819325087) (lf 12819325087)) (node (lf 8255283307) (lf 8781388854094412939290) (lf 8255283307) (lf 8255283307))) (node (node (lf 81605370723245044522893318) (lf 3375481) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11745419427) (lf 9150422816960100646942) (lf 11745419427) (lf 11745419427)) (node (lf 647179) (lf 84671522357256) (lf 647179) (lf 647179)) (node (lf 2056419) (lf 8707745998485074772004) (lf 2056419) (lf 2056419))) (node (node (lf 18143619768329) (lf 878304193193394216) (lf 18143619768329) (lf 18143619768329)) (node (lf 33538930286629) (lf 9150422829054728552500) (lf 33538930286629) (lf 33538930286629)) (node (lf 136353804877976) (lf 8117288045344570212364) (lf 136353804877976) (lf 136353804877976)) (lf 114852675792889672658419772)) (node (node (lf 88521223397517) (lf 1026937276360065108) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325083) (lf 1112466082901360648) (lf 12819325083) (lf 12819325083)) (node (lf 70925010313249) (lf 120955809267726) (lf 70925010313249) (lf 70925010313249)) (lf 3227907))) (node (node (node (lf 1006706695) (lf 3342663) (lf 1006706695) (lf 1006706695)) (node (lf 2617548835) (lf 6862972507520915324956) (lf 2617548835) (lf 2617548835)) (node (lf 141300197744801) (lf 13289021510) (lf 141300197744801) (lf 141300197744801)) (node (lf 1639378441399517284) (lf 8707755000186771390490) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 14161191059) (lf 3408255) (lf 14161191059) (lf 14161191059)) (node (lf 101166412497032) (lf 9371756729744811786280) (lf 101166412497032) (lf 101166412497032)) (node (lf 14430150867) (lf 103363220307976) (lf 14430150867) (lf 14430150867)) (node (lf 16980582645) (lf 108864805060676) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416393365) (lf 954870334929666092) (lf 12416393365) (lf 12416393365)) (node (lf 9002857884217955877012) (lf 1135009369001033786) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569883) (lf 130851279847436) (lf 14698569883) (lf 14698569883)) (lf 9445872513900345131196)) (node (node (lf 121508719730829) (lf 139646433230915) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311901) (lf 9395658764) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 6051225691885624573972) (lf 7852630117) (lf 7852630117)) (lf 3326221))) (node (node (node (lf 7305658333200028598407) (lf 3195229) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88255274414894044227608610) (lf 9298023790048298139676) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1728707) (lf 16577839214) (lf 1728707) (lf 1728707)) (node (lf 69826438324271) (lf 108862389141536) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 86321931657363) (lf 1035935126880305176) (lf 86321931657363) (lf 86321931657363)) (node (lf 11611185293) (lf 1116985074618466344) (lf 11611185293) (lf 11611185293)) (node (lf 14295916741) (lf 8191345235418162102280) (lf 14295916741) (lf 14295916741)) (node (lf 2023655) (lf 130856782774366) (lf 2023655) (lf 2023655))) (node (node (lf 120407060603027) (lf 98962489499700) (lf 120407060603027) (lf 120407060603027)) (node (lf 2023591) (lf 1026937269984591944) (lf 2023591) (lf 2023591)) (node (lf 121510733455517) (lf 9445795892225754628108) (lf 121510733455517) (lf 121510733455517)) (lf 9445881521099734106334)) (node (node (lf 52228882915343) (lf 702645111196188696) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021021) (lf 9932529684) (lf 139100906021021) (lf 139100906021021)) (node (lf 9003074083391570215076) (lf 90169885884436) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244315))))))
set_option maxRecDepth 524288 in
private def p39305 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x193c3a748b7916e1aaa85ac023032142ce01282a2a12b0c8c3279094900f226440350b1a1461b22857c03f0bc21f0282bc027099d1fbe1099056811f233c3f7408d811e000404650ab88f642ac2c250ad8fb6203412250ab8a2a140c84c50a981f61fc645e87f0912b230c44a50a78ff623344254877918a21da852c2650549428e2408651099d428632986510d91427e3fd88cd1011427601282e8a13715442c4480f907e203a84cc4cf212f193432586c8a12b0bc401280c2914700fc45180a8a1270eb4178506788f6013424b48b5862607b406148a38fba22444518f7690df22d4437451b8aa2419c7e485b28a0f125424b85070a3617b436490918ab61934267508f8056133a846c13b022d422e2ae818ca11309ac17850878d621afc3b24905920a0944487507180a241c2842c4cf21071204364507f8c9e41fa840c55120d541fe17f8f98a0fb0994174507b874611a283cc5b90aed401e1a6811a897f12fc25d9006a0ef00740c7507589da15e2834c05104ca41a241dc8ad10751f7e41f87dea0e714242c3507185fe02c2406c8ad101940f632782f1207a0bb243fc8cf10fd41be2868586a0db193c178802d099d41ae32784cea0d30bfc14f50678aa241963bb85b2a0c70c8c830c64f1f31417e0d98576a0bb03743b3505b875a416632782f0a0af037482ac55d0315414e01980a88b6f1c0437e85b6a0a31c0437e85aea09f086422280c2a09b0994017504b8bc21794767504986e61b1c30950478dfa1c2c7d8489b80721794167889b0915411605387d50fae233446787fb0f9e05c4005808aa08700cc04550418772063281fc197205603547ff4801915a200281ec26506211d3e13282f08e8b1d143a786c8a0771c2c2a0503985fa40de13282a2a06b40bc05450338e7a0bec0dd86631e8602aa233d0271109117e22f8467070540c619d8339005d40be7a18662a05b1a4c3dc4ffb807e3fea28bc0570a2e1252815c09f007606a40535029807602b47a18660a04f22444515025899a16c2811c68d099d3ebe37e84411f5d1e0e37e8782a043013424c501f87520b7280ec33502120e741ad47e181121f8446687cca03734dc0d28e80a0330db41b4822490d721ac26347d1917a1f4244fc8cf113d405e2e78f8aa02b1eac2a050138dc61c32808c43b0f5e11ba807c1b11c8d0ece197816b0765403619783b291bb0db41b4821a91b7237446d470d8df60ea4386500b8a9e07fc0b8500984ae11b2803c0d502e140167fc80a8a0071f8c426c8cf109940063ad85889fff05c47fecf470fa93fee05384891ff31f7c41f88549fef0df410d4ff590b622f43f24847908e212446c4ff381e20d12419c8dd10653fc61b482d89bcb06946f24fef857a18527f6cdf51a2e065c6f24ded9a42065c6f64feb81da3fa67db83449fcf1bec3864fa98df63ea27f2c52b0b613f8e27e86c89fc31b9c338875c9fbf10e42374fdd82b204527edc6fb07523ea27e3c6e71f8d3f661d08fd7887611aa7bec20506ca3df44024825837234b23e4c7c910490d1619683449fab1bf438d877e9fa723544374fd181e615b40b58de89f9f2114461c8c511853f3637387609f971f1c464435f866a0d7a7e4c71b0ebd3f1e338875e9f8b20844604fc3888e086a110c50d0239087610e837904413f060d08d249f7f1f5c467880a9bc7378c0d28e1a9f7b1f244234fbb8b9e17da7dcc6fb0dca0e7c3864fb79f66051a45ac8d50fed1f2e3e588b50d553ed63af81d70b0d3ece41087f69f630dac1b487810d7e184a410c8d510413ebe3938782904f1f2c41383649f5b051c7a9c3651ea61fd27d5c2c50d22185a7d4c6df0e1937760d88ddc9f4f1bbc1ae47f9834a065c6fb47c78f8e1fe27d2c3370dfa1c9c3644359866a0d621aec33506b93e8e77287351dc13e860ae809c9f3f1c541d8c32f076121ce46e88729f3b1c6c3c04f9b8c923e6613282ea9f2f03dc7cac8510fe722b43f947678aae062a1abc33506ad1d8e3b386af0ec53e4e35f85f89f231ba43b246018846115c1b28f53108117ee37f82c10bae184a238c5fb0d621802236c47106d211b27c7c20b1f1b03740c54f8b8dda17da7c4c3a705b93e1e29584ac9f0b3de42f0889b90a618cc3e1c7c311353e0e450884f917a213a7c0c37708d5149637c85249eff014c24b4f7d918a20aa257c47d095d2076459881c85bf0af430b42db85b60dac16f4f7b858a173c3094f5b896e3d6a7bcc4730bc200e424547c181521f643e0884f09153dde2f086609eeb1f6c7b9c8ad11053dc623985e7008a122a7b7c4e10d913db601b82cf01153dae32484ce9ed300b47b3c643099d3d9613586c8902f224440b4f63876e08240c44f6186aa1d827afc55d099d3d0601e8f4101513d7639e86648153027c0544f5b80ca022a05dc0a101753d661d1846e9eaf148c35588751eab235445b4857919a215a7a9c8dd104d3d460a0823e9e9f00b400f84969e9b01ac05d4f4b8faa3d2646687e09e8f23343fd4f458ffa233c3f14f43914622443ee4f4185023cfe3ec8815917a205279ec5e30cc13cee2b586d70e81225e44c88969e73108419783c90761041e26e852281ff03fc083802e9e6f110439383c29e6b109411984569e670b1430c4f31857a184a797c531025a150a796c0af06210a4e1c383c708a10a261448293005d) (ReplayFast.packedGroup 6 0x21343e8917920a546b60ff80b8a35711ec8cfc49721d2467c26751a989ea03da8d3c4b3234b179424551a389ea12228d0c7e30fae02aa8cfc55b0bd2462a8cec01b092d466e3ea80aca3333d2c056519788821c9c3c3510589a644128cac5cf0c25205640a87d90159464e40084c6a32311cc03284b50f8a2154244518f81a605d28c6c54f10d6200c0b8518b89fe143c36451898a9605d28c3c5470ae9461642a91838fbe029a8c0c7d5014d45de2f284b322ed45fe42b884aa2fb14bc09c517b8bca12e42455179807e12d47aa8277091545de24586051096215c251517586263e6a8b9c43d21953d960c0855f0ac23d9417751718bde19dc3748498a2df21648b6c7d7014d45ae3748760a2d313b407b514da29a45828b3c04f0239459602185e12249458e3bb85aea2c303540d08170a2bf1cac1e1515d870604be0978133826600ba8adcf490171456640087e70171455e06a8170a2ab1f8c8a9c84d1ef1454632b8578a29f13d4021865b0cb215e44419124a29b429c892514b9096152c415514984ba41628a3d0cb2111451628890e8a2871bb42fc51418a5612aa89fc2eb05da09741d687bf0ffe05d289ec25d212544ee25a8488a27321f42ba5137837a3e3289ac835108544ce34b85b50c06147c25351318a8e21aa897c263005d44b62a58172a25706dc01d80aca25313142bb4fb1837a3ec2893c5ed0bea1b22892c4f5091d448e37085cf0bf1445e02a9116a23f3d1c2a5911f02e1448640888e0a23f0054415511d8a96442606a8174a20b181425150af915e217284ac6030ed21a0a826c033014d40fe80180bea053153c45c500b80be02e20abc14d02ae0e0a7ffc05f01753fee03c80c29f63037408b4f8584c220a2797c1ff113223a600580b891cf017c3ea8f4901752356039847d2099234e1d69094919f15447f248cd813e3fea462c0a3207d226e25c889a917b027c81447c1807e1f0245dc7011e5d22e601d8ffe916f11cc85748b389723e12456c47322112266051900a8ff306743fc48638dfa3ec2244c47309111236239848c891f11cc247448788e6121a245c4730915148e37c8522820f1be408347058de61c123b9c6f50ee51dbe37a876e8ee31bd43b844a788ea129a0bbc0a302ed05be051816e82eb028c0ba4173814605ca24fc475093d129623a84a4894711d42514171814605c205ec0a101790d0e1968342868f0cb41a340b7814202da05fc0a1017d02e605080b8894311d4250429388420a4a053c09f014d02ae04f80aa815b027c056483f918a218a408c8c510211f1641f87c4903320fc40c4803907e200a3f5c83f0fd520be467882e8033233c00c4813919e204a43cc89910f121c644c887084c322cc13048a791aa22da448c8d511a520d646a883491132244474483d912220f2434c8ad11cd1efe45e87be90b722f442d482b919a20aa3ddc8cd0f75219e46688a690cb233444446ab91761aaa431c8b90d55131e43384c690c32194263482f90c6131a416c869098d20ae43084c686cb20bc1b24829905a0d92408c82b06c91ef6414836484c3204413040198f7a00623e2c7c500311efe3df80188f771eec00c504988e612e42f0803922093d3626a80a11e99408623d90209fdf1bfc7f74f9d8dfa3e727d5c6ff1f553f663d78fd89ef71bfc7bd42df8dfe0b7a7bcc4b91ef112c623e84b0895711f4255477f8dfa1dfa3c3c6fd0f0d1e0637e878089d711fc27547858dfa1e12072c33b01c90d6e19a835a8c2b1bfc30a4f338dfe3cca30cc6ff0c31184637f86109e631bfc79846138dfe184a30bc6ff0c2d12b623e84ac8bb312042ec449388f6124a24cc47b0931125e23d84968a631c04298449b88f6126a35ec6bd2091145e23d8516a2371ec47ed4f9b86023e6a7bfc47b1efd44662768586915722ac446c8ad11193ffe04f819d01aa3ffc05642e380520b8c0c751178706055c1a681148a2b21343e7449b80b214542fa849aa1e7155487951158596176c151511388fa145a826c04b209944462e9802e915f2244457510f84e203d2886c04d092b11ec2848494a21701541515109807e0be42f387c0903701bc038838286330d9441588c510360c62883c72f0a8a1612882c48b22073e0c330510189da44023e9c83f0fa5440628f813b0a7943fe0e18766a1fb1b9c3af50fb88f6142402c8494a1f312ec87bc73d0aed3d56032904285530d943558f5510510a86154801f054143d62708562841f083c1c150f38aa61b22424c4670cc920c61b2884910611ff646787fca1e30bfc83150ef8052046a876c3a108d142263289088a1d71b7c3af50e988f61252873ce331a7234a40cd8d629c6738cc0cb81b11ca538ce74681a51c6543963e787d7919e1f5a871c29505b5438623d8059092d3c3e78587351e1d437e2ab84cea1bb0bc479bc3371e6d436e4d089ab0f22269a441c883115a214286cd0230b5d41b6349906ca1af1c943c150d58e7a198a822c03320892c2e5858b010f222c32869c31f070543462ab906a87870cdc21f83c29a4b34940d78199036634b2867c3230185349686781bb034e3492867cd3f034638da866c5bf0aed432e19b83c2a1930c8c32782eaa18f16fc5b950c5867a046a3fdc7fb01ee23343f650c38ca61b22860c55120dd42fe17f90bd84ca0bba85dc64f05d942e626f86c8a16f)) (q (ReplayFast.packedGroup 6 0x16c29acc0791f0d4d5e0e8846504b54d564748170a6a706dc9968f750ae94d4642691a2a69f14cc256534d80d6128a935c19524d54d2e266818505e14d2639083c2a68f00fc97753459ee615ea9a1c76b0b454d0681780aca67f01ac250533d8aba082c2d8533b8e7a15e28b0c54b22c14ce618393378c920bba99ac8830af14cce401888682b7056c998c34b02294cbe01482eea65b00ec0db80a6a65701942505329834a49b601f80a6a2a311cc01f84f5036e029c3ea87d90fb620ac4278f7322a2123a3f6c141032a035407b87ed1e923d1c93653278036008c2ab81cd099e063c17280b0a64b0374991c3b9031d4c8604e853709590d1e1a38fb302914c7e7dc829ea63b1a44439c2c50c251fde15c82d88d4b048c1c481470fea1fdc43988210a461a941a2414b824208c40a5471f8e3a1c7c267514580ae45123b8c4310ee14c6e00d8025054d4c660ea8586a5c300f42f192e0a62f1c443b853158f4e11143498f9ca6271bac39090cb06d210f47cd8358a6231e3c2138452972b1a3c3c24425884a114a5c8d0230f012e3e208901c95eb03c40a343c382f20f0a579cb8f15ea2bcc30d8af0971f2e443148623171d2e465ca861f17214c3e212930d8f320e443828fcf08a541e62a39078a59f02840ff854f259e02e2985c551099d4c2687987470b094c1e01e930585f202a2981c001014d4ade23a92b68c6718cc3e1885ca603161c2c685450e5e20ac44e8662a5ff40942d784470f014a1e9438f8ca5fb070c97dc5570b0d4be61898f4ca5ef13342c352f5809e076c058520f806a483a979c55d038a3e32978c03325df06c405352ed82c605441c152eba2b61f327c7c1bd1f1d4ba63df87d8a5cf07bc05c48199032229295bd1050c764ada3bbc7770b694b96032924580664912971c03325c3198496fcf4301514b762a5882ea31b03548c652db807602a296cc4d903ee02f284cc47d21314b5e7a492b8a5ab008c04e52d38aba088a968c84b25654b3e3f5886aa59b00e426a84b52016400e801848aa55b1bbc95651d18c9e4742965c15f022d473e8e7859ea5931cbc33b52c78e42432a962c7d301154b0e8bf848aa583008c08d52bf8016021a937c55b24dd4af62ad855924f520b6813882ca57701142f3848ea57301ac26a80b8a56f216c43052b58a5e12b2959c03909120224276908ca56315440ed906ea55f0df411152ad85360d62955c59f0a3e12b2951d2a309114aa603992a788fa3e1a952c4f523464a8e4419186a5431cd42df857aa53f02fc18982eca53b1754258529b90a221543f987d3252f4a5c07b52898086019425a9288a53316242c386e90e3a1b2294bc00b01114a563e2885509154a4e06a9246a5231c9c947c4410f014a3625c928b80be010c944d20f0a2a468a943c43f031d468e02191a2a50b194c8c552838f7a1cec453528180fa184c255527f83ee16ec919527d8ac2157c93dc5e90bde1b2293bc065006a12dc93b52799ee6131a93bd20f24eb1f34939c857220949c68c392290fd6221a937c653099d49b602f84bea4d700d402f920f0f9e1f343fe8f49097d49a60f7900aa4cf021c19e82cb053d494e3ef80ac82cb013423d906721d217a48eb92532315054e0b28153070542163a391e5210946ae32491aaa4cb1f7c81552638dce17e2930c5511ed5497e26b882aa4bb0e741ad51e9a3d202b292dc4851345496601480d3054a0cf407a4325864a0c9c1c152578a0a47928dfc265237d49562a88586a1a70c6c8694219842e08641c151878b76461a929c561099d49460e480dd031d493e3e787d72099443e8878086a49b1f644278f78a4970a3c017524982ce0da410f524783e2153c0b8510fa21e1eea922c1a92362483a803c15f200d490e03a80770705083e108820ea48311f47b5487190e21aaa7e9d1e5099d21d626e852309f23f4c43a523f8a9607bc8ac8170a47b0094152523ba12e3d7a91cc15f029e0e0a91bc05506b148d623e8f66a46748a4918c23f245f20343f34fa180923e82916c07d070548a626c9228897f07bc25f80b8a457035407b522983ee02e2913c0dd244b0124911c50d02ba045a910c52709d5487e0d4921d8966484a90dc06b09aa07bc0cb921981723d2c0535217859e3d6a90ac05f0111484e01f85e1242347a4053520f828202227fac4a31fea02e2906c64f1ebd482e17582ef0572482621e8328a40f16e42b95205861a01440585203860e02c2900cff9224947fe3f987daa3fb09ac2ec51fb83fe22e28fcc4d903fe02f28fbc0dd022a0a2c01751f5822a1bc408b51f38a1a04628f8c39b06b147be2698605093d47b606e88d4a3d702a48f4cff90915479e3f187d70151479632386450d91478e08a81170de20d628f0c6ef06bd477e06a819d1131477614f82a30be20d6a8edc5571ed547663ef886aa3af191c322918aa3ab43cc3648647099d474e3138a50a3a30c8c17851cf905e222a8e6c47b099d45de2699176a39715841e0818ea39313647ff51c7897246e28d6c4d92359471601482a2a38745d405d51c18be64382885c5090925047e885835a8233047c00e8118a37f0c0415151bd8aaa155c86551bb801a3d028dcc033059e45ec28a9042a36f157c3644207840e44da8dac055054600a408b51b3833a455a8d8d0e5014d46be0db84f5119945e63f187e50fae) (q (ReplayFast.packedGroup 6 0x535e02f9228a9ab151c2bb48d18f9623443a054d3899e420e23f9082a9a349349a354cf8b6a4e0410d54cd8c3e128aa65c05f0972483a949c19525254b262bb8639259148ae0ca922aa993021c0068280a98f176c87050958a56450484a85b4a50b11ec26790a32509531623a854709a220aa95bc4b7256d530e2ed84929f1f15747c754c18aae070c83954bf8a8e15e2a5ec64905d552ee26c92aaa2bf06148af533f896a4cfaa5cc053092950d60fb84d90b76151ca1a54b78a5614f2a5ac4d9017152ce02780b0a58b4b1442a54b18a8e497aa57c4b7220952b631d8660a46707dc91954ab81ba0622897c47d00fa44ba423c711108e4c42a54c7150e81529e36e8344a1cf3494873525d8de2043c92e54a58a1a0d6aa51c50d0b09528609a8224a93f048c0a3549d9bc20694689549b8db20d12423c8470e7d52663698342a92f0e64a4ac6eb06b1524e08481e0a923075ca4553ed8da64fb28adc4450f0941363c788d98e221dca421d15b20991f263888427103e20843e488db108623643b984530b761d02a47c7050e82523644888c08d0f136c3435305807e4c147fc92ba9e7f3cfc142530d8d9a4c32a45c7530b11493e019805f249e022aa44c39b0dde0a5c1ae5487896e5022a40d48102e152161cf835aa9070e7c3728358907720ec3ed5481897602e2a3fc7d1010d40060eb9000a8fb1bc42c2547b874a1eb47eb5479800a05c2a3bc50d0a7951d63b4851f0b5d51ce1628328a8e31de410685b2a8df1b8438648ab8d1222ac2ce5435a86a167aa36c7eb11250d26025834905aa0a7aa35c1df28a151a60e680b0a8cf0bcc83154658aae4c8aa31c7590d9151862a885b2a083155c0e79040a8bf02141188b64a8bb0ee40c44063838e4c92030c06100c5516e03c802ea8b30bcc05850d988fa157429590d8a85f50bc82c53bd89b24ef2a28c05128a1515e0279455860602c2a29c4cb0d2d463e1d6918ea8a30c240584f51835a3d42a27c1cb13f151361ce8356a897193c34b46878d0e02eaa24c52b27cd511e9768540a88b01ac8825443875a42fa9f2cfff055e017c05c80330112048421793e4a6b3132c01741f388fa4d62033c06703e602e2a15c6e520394bae9758088a167136c0fb876b285648a23f4c01b21651a1e3f488af0d0d510601285fb095d485e01b9216a87f134c251543d8b7a07dc3b58ad0a877184430b86bf2112428c1bb855d219550e603984aea86f173c308543591261fac05c543389b64eaaa18c029031d50be7d78696a85b152c0f78172a8571fa43f388af111a168c2d284c50a3e1a0c30184aaa4eb019425b92751eb550a61a7829ea84f0bf47cc5425838e1fbaa11c2d304c60a7aa10cf750155507e1858649280950762f885eb0d9118d63818fb90c6a18bc16585db0541506e39e863b268150660fb93aaa82f01e430484aea82b0ee417653c78ac20ef49e3540989aa5022a09c75b03ae19dc2c485f10bd643caa08c3012179503e2a5819b02e150360d985bb0a8e43daa05c03f09114aae2a388651e9216ec91481f700ba4aaaa04c8571e9201ac99f80b90a3e4d6aa03c4b900be46e2a02c26528070ee41775401899a19ac2c544a380ca128a9ffc6710bd217bc8798584a7fb12f417c8660a7f7064c88c4b918e462e429fcc193014d15ce24488830ae54fde42990270cbd4fd60d8921ca30715dc8c18886a7e71b1435885cf092e14729f8c84f090d4fbe7fe80a695eb0e2457a476f8e221dba9f6c38b0e0948b603d922ca46f046406e86e5073e48dc08b52fb839a4bea9f5c37d05b90e9e04d83a702cd4fa679787d4a7cf15442d753e587263eb29f1c1a31e5d4f860298498a7bf05742a153dd917614ea9edc065096a0222031c063104d4f6626984a0a7af00a400f811aa1df015487782a6a7ab099415350a5a14a0c429e9c52b0a754f462368a76a79f137427c53cd88fa133a9e5c19724d94f2603c84aca78f423c0c7523d803648f28bdc04522f54f1602a811b278700a415253c1828208f29dfc4d5267d4ef60ff900aa77706d405353b98eaa1d3478253b785ea02b29dac1dd02314ece3688704a763111c3c24db1a76236c42f08db4a76317942f18dcca75f1bcc1cb812110214e1603884c9056e4e129d6d12700b212629d5c05f25d6022a110c335067608829c8c0d500764e440ba53a9a70e35729c5c10f271504ae79b8696824f04ac093802ea74f00fc05447e180be1f8405d5167866a0cec8b353a5863a0c841c153a383ae4e863a9858ca73f17dc18085fca73b0c44177539b90961222797cf471e92136479753998e021bec29f4c9d80be01ac64e5211807e48429cbc131005d4e5619c826b21e54e4e132804b0549226e239889aa72320049c7c7db01594e3637f86fd0d2d4e2e378835ca6db4db46a9538985f60be475253879db20bd47575385812e00ba9c1d0f30e9a142c2c640b780be02da9c0c443087e41629bfc50b21e5041e2c98106a6fb0abc300537b8b261a9205fc06b09aa02fa9bcc03f200a12229bbc06b00be338a9bac05f01154dce26680b126e3007c177536f834602aa9b6c2f71a8d4dae03d84aea6d3015408a536781b604523e0c4730f814d9672188b71a4d4d8e68588b71b754d860668310a6bf47e444ccf4511314d7623e92a91f0e01e4068515b80be456c3ea535b83da) (ReplayFast.packedGroup 6 0x4f52645c021005a0a7a1acc6ef06b1231e38081350705207640e88c687d3113c1f44bfb835e06c46454815807e0bd440a8bfaa6430d3c15048478f1e211a3e4c78d0f914c6e117945ea6270beca0d530f871a4df21a3c389068d4b3e26c92ce897f065425f51918072464291fc19b247d3d962668f64a29b010c8a6511f8146447a970c4d928314b460399320a3f7153c8fd5295833a4e42913c6cd261d488e17c92e0a2ef01148bb514f898a453a819c09f2065488626a933ea3fb066ca1651f780864eea3f6c0350fd947b617d936e82b701240ad51a7808a469a8d7c473235d09861988260a24b010c89251db860a539288ec38b293144560259422a09b109c826510389aa4d32860c2fd280942a61fc9312a0bb15649104ffd83424472646d10309153176202949698671924a084c2380a643a2609c65123f92e3e1ce938a8fff1bac5c741558ffe055401f8649060a304c631875b0cee176c23980a106660cc45e4805f09724a52609cc130ffe0c143ad8c230c9219dc62e869b28723dec2fd82ea9847304c32487ff060a1d6c33b85db007e11cc0508333066201aca814bd38966122a3ffcbd318261ffc62e847d23b6305208fc11f05412f4e5e98c1382aa318a5ecc55727992f56259910497a731343ff803f08e60284199833100d613543dd87bf25d21f543f28193036a02a47a680b917fe0bd418981ed20ba3e6c6094bd18aae4902400c1c9244d1ffe0aa803f08e60284199832f06622f4c0c9819d03462ffc6458bd5191a13640ff854f02ee1ffc40087bf0fb61f9c263805f0c722f4402480a923f20bcc18982eb0052488a5eac15517a6068c645819d17fe064c8604bd3984611cc05092e924da017c3ea8f2f17a62f540678bd897ab055485492a917a92f4e050847317a530c6324832f065a49842d98f37121a50444bb81d306be1d54a3e4c2386660cbc88a8c2303de49b47fe816e984711cc0508c232a0a30c2611c47d02aa30cc93687d51e5e308a88ac197034630b2854c47d24c13e1e2ab81c30b11322601f8333065a42a49364c4790021f6c9364c4583ee30de2de8c258ed61692611d261186d308621b832898231924604c75b0ced2eee2a3859e82ab055463c84db08e602845dd8547182254346044bbb98d2302423980a125522eec0d88bd3a5d201ac62e4bbb98124aa40aa8c7909b600fc23980a106660cc45dd87bf0fca02e40f68bd2977701ac5dd4bd398425424604847301424ba40c981bb019e2f4a610d4f517fd30469a385bb03ee1f547a48865105602f4607c67f0b4530361dc932f031130260aa8c7909b600fc23980a106660cc45e4805f0f7e53d4a8492e90fca064c0dd80b903da2ffc60a94fb18992f4e60894fb18592f1e2dc9342978b0154a7c4bc385f253da5e0c1a52a0d2eee0678c30976f057c9984155977649b43ee88170faa028423992e900be01ac02e950929ea05545fd8bb71782311406792a9184a52ec6234bc197fe31748f68c14976f0cac5e98bb717862f045e3847d095a03747c3852f00aa44bc5ec84d925562f140de81590412445a5fdc03f06620cb42f282f5050908260de8209295610d412d4155977649b43ea80a108e64ba402f806b00ba5424a7a8bfb17a62f0c5e88bc108fa071c7c3815529762f625fdcbbb24da1f54050847325d2017c035805d2a1253d40678bfb181e0574024809d18123032607d50902aa30440e38c2c981b01246108c8901ba071c0ad8115069e4c949c282d89813012404e847d28724aa430794bb0092308c64680dd038e056c8fb4bfb98122fec95494bb18192eeea7a80a1032606ec0d88c0f096612e40aa92d117f50556a84832b02aa2eec5e98bb717862f445e284ad095e03747b181590a5e183c1c1911708c20d2c08c853305b60eaa5ddc049019e30446168c3101ba056c23e943902ba3e8430791f682ab542401f847306660cc4011801b00ba1eec4258bbb091e13b408e8117073a44540aa950aa22b008c1958bd3176e2f0c5e88bc51ec648b25ddc03f08e60ccc198805d0f761f5405482f30bb617945dd8bd1178e0d3c98d4bbb80465424195807300e201bca858bbb184232246228f63222d303e0d894f5007e445423980a106660cc45fd8c0f0916212c3dd805f25a3033c5e051b98dde17da607c5e10d36303a88ac1b10326542401f847301420ccc198950d2a22543c5e1805f23724b443dd8c1300521f543e6884b0152022c24582f32229544602a8bc900be46e461c550f81ba064c01f8bc925a311cc05083330662017c3dd87cd25a154360678c26aa1711cc02e807325d206c461851f7a3ee0b62a84c1a526523ff4a83c333065e4622a82c06b25d30ccc198803f25d249b2a81c4b325295406024847d01ba510401754ff8076029aa7ec5cf1e61055e0ab9330a9f70374a2e54f5807e0ccc196932d09ea53d2a14c0552851480601f9201265953e61a7912f02ae4da2a7bc331065a00f414254f5836e42a685487d8a7f7502c9fd926c919b11cc46654f389ea4aeaa78c053016153be0a080f4a9db072482e54eb8aa21612a74c557039e162a952c1ad25493d8e0e08f62a9cf082c2ae81c10315539632483b505d9538e2dd854726a5538644387df2659537e2599210a9bb3fe4895415382a60272849c25d0626424aa6dc4d906263ffaa6cc101005d)))) (q (q (ReplayFast.packedGroup 6 0x197aad5c19324254bae02f92eaaa570d3ca9555a987f2063aad3c4cd0ca24d3427e9298ab4b00a400f811caa6705640e9850d2a6655e288bc0dd222d54aea959428ab471544a0455a18c761cdc0da9340ab3f06d4056559d8d7217da451c63b1145566e10581c10772422a96fc03f25bd566691692a6ab2f18ec824559599120642989c1bb2625564e0f68fe4ab230974178558f8fae21349fd558d82be144c2a1558b8b0a3f8e2858fe2ab1306c4866c7352199561e01f85850b1213b40c98e2e9863155c6185391869e4e42861c2f12112430aac2c4d726e553562dd94d4ab07176c99250b58aba42d2ac0c1dd0b1955fe0e487eeaafb0b2c19e82a0a74307749d04f778c763ddaabdc03f17a717845e9538583864e1299dc4f50a8e4ceaabcc50d0b1955de0e9858c98bb05640e9858d04b6317408c553f82b21434a9f5575836e1cd49a05573896a3d52075c0eb0111401e02a9006aae313445fd53ef832e4fbcab1556f8bc212cc3e0556d8902099c017556b866a046aab4c3b90621559e1628616aacb155c0c85563832e491aab0c6e70bfd557e0ae945eaabb0574aadc50d0a8555668318cd8aaaf075c2c655558ca60baaaa9c399070545362a5914caaa3135c5fd554f909e45eaaa6c84b1ef1552e86083b92a930704266818caa8f144c1aa811aa667551c9999160aa1f119c3334f719ee2179c17b950eaa8f152c27a81a10ae9551665f907719bd550e38086fd0b69543e39e950eaa831cbc276858c82570c8c132812b20c554fe0e98116aa7b05640e8834f0231413e82787250f0154ee22f825aa0b7099482d5539a4ba0d6c375858caa6f10dc23555358df61502a99d495023154c67c18664aa5f18eca58552d8e5e16328a9d1530f9d545ea8b848aa88718e4a2153d583b20d3c9ea952b80524da2a11c63b09a620aa7abc63b09a620ba279c4f309de3d5a469c1ed11a54a6e01c8141234613d40d6929a9f2b468c7ca9422aa530b2ca72552788761e12a92c089011604ec16593c4aa3b1404a8e545f8a1a517a095c2fd02564162a91ce3120ee39ea9a2d34510a154860f8854f0b45547e60986c8aa3b037c82e5513aa261f3aa8dc2670bb142360e280dd21194e0e9c18586a79f1d342c2487189ba21c49e755198c76198aa8bc5db206f014417f9036aa2b047401482a681d703ac3dd5513909a45eaa25c6fd0dfe0c8ca255511881a0a92a87c8532a1b409c333518d81464632a85c439080e11a2a84c0e1005d541e19a83390549429e8539292aa0b0014a07435785220e6c2068356aa0718e433151a5808a4692a7dc33506721ad436385f7054953e61bb821ea9ef0b541698382a9eb071c0c754e584ca5392a74c02f01b6434aa72c2fd285153760ee8586a9930bf4831549984ca3e6414f82a30ca246e2a4bc5ad0f7151f6014829ea64b0bf4992545f869e4ed2a16c3271ff5508e0cd8039028203548d45157832a455a8a4c3ad2291506e40b87d1299150660ed9070a823004c07d5405839a41c29ddc265277544e62a385bb035a13d489c53d5861250a29ddc3b905fa0ba23fdc1412526065406a87faa6e707c42a7859ea327028c2a79193252541de18183b903964dcc83b80b0a71706b49c5539181ba071c9b4538b89ea461a9c2c5570319473e2a385bb239d2fee0518bfaa6ff4a64267536f8bee1bbc14f534da662161c3ac90f2a66316249bf858ca4a3155c9284e378b7e377622782408ff31fe46ee81a9036e38da6eec7f91bba37a2925c29d2495471600e91c49c670cd419c82a69a4b02946928e32a2e73dd405650b5842642d406151198dfe1c0403c84b09ceb500433b4df39cea06ec0db8df29ceb3a340da8df69c5f02b47fc848898c7468c8539160985b53748d1421780ea085c29680db029e04e2613c6ff096130560d891869823134c9954bfb8a9e20aa5dcc141241e002c07a48158fb21f443ea885709a253347aa43e98a9e07c40b9416f86760cdc0c741559cea0694717408382aa020c40a8c268107020c1f4830502dd20560418305189a06bc40a43e981922ee463183e9102b31340418815060230e25dcc305010505560aa8bf2810705540418bf29077155c03143e7815a20ec1f3432b84ca081a041c0c9010600fc6268c27035e029c3ee883d0c920cac2ed917287d306ec5fd8c2c86570cbc19686770d3e1cbc1f48c808107304488c875b0bb60cac5dc8c27010630e42f885eb21e64cc460a819722e745cc90853318eb630c60e785888107309c198832d007e11cc04f8c31182a065c05392e924221f7406388171792020c14151199822176c198832d007e11cc04f8c2718c64d349b781b1268e03740e392e924221f743ec8817109e123c27693310506446461c533180ba0b2c0418fa11791497e06e81c7223301541a7811c9823309c6089118a2e712e40638bc8a23311cc04f8c63269a4dbc9a381b1038e1fbc3ea87db18d23dcc2a385bb0aee1cbc33b869b0c72497c63c4c898ac246da618d4e909da1434998420785de45cc175416f86660cbc01f8c4d040e30540d180a70faa3d1c0b7817503da15142a78c3118d1081e0b481c30aae081c0da9119191130363248c0ca6fb00a40c4536f97fe53d4631534d982a5424631533f8c9219da998cbff184e06a4644532f899a19da103cc15040e2ffa992c055069e) (q (ReplayFast.packedGroup 6 0x1d9eaec876681c301ec07084ad026a1d9ab0bc5e10c7611cc44f884d105e585cad656df8e6a1cf476e50bd85fa42f2b6ec2fb1e095b6e20383f105dd54467218ee303fe36ea9c4d5110545111634984450f014e1e9c49386adb35b3477256d7887a0bbab6ac4430651231e22188c6ada71e2c3c88b72ada30e84a9b56cf8bc63a9ab08c03f2c2202b2b66c2f91d4d461601f9185091d352677285e31a915b2e2f085e51a9d5b260d6927ead8f11f40e68557281e133c99396c5a532175425756c380be5b0604596bf9f5a4852b5ec07d2c995aee2ab958ead731434b5bc5570392161a34ac695058a5932b5acc15036249c444380012d671f7c97754f58ac253d2b58c1b9267503ae01a80eaad5f0bec0da88bcad5b173c25756ab8b9e462a8cfc47b0036467ab54c55d27995a9e0279202ad4b00fc239809f0a9620ac3ea9682ad474a9c8a096a1803601f48ca8496ad3f1924b4ec6510bf15a6e953801b09295a660ac94b6ad2f15443ad81dd0b115a5601980acad27072ca2845d78582175c30a569183de4ae2894c0ab0fba1f6c8138f7322521992a74c26529d15a3e3db8fe6ad1b3b4417a8ea6ad1717cc833568980aa0d3c1534d299ac634540d08d28ad0f19142ec51c380be470ab42d27b20cd1c5e38b83b0ad070694053413189ce04c407254b580be52d2b40c079095d59fe0e9815923e559f63fe8170a0af415c0614fdd866a0cec7ee567b8eb6555ab3cc2cf179559ae185966aa8b70ce419d847d28b559560e19654acdb0dcc1b8966cacef179461d5675a04a0bc2b39c337186559c619c83350be60a92b37c6492b8559b632483292b8559ae19b83350eb6075c20d566986720cdc8e85667866e0cd45348a62accb0c1499bc339066e4cdab31c2ff143f0dcc1b88339066e0ba4177864f065108a650f8231045229e250fca1f045a27f299cc339066e4ce2b30c4c50af1586e2888c22aacb0cdc19d9564a5a70104b0d416f86e20dd419b833b03124b4c0b752d7a5ae1f52b2fc7d326e959761899058acb73d0c332556b839a59528b3c50d2ad529fe0ed916680db01b4b124a6994fe0f4c534556b80920574ab55659861e02c2b2bc0d5247d59562ab816eaca70cdc19a96532caa2d7c1e38b48acab0cdc19a83cd07b22ce2b29c337066a2d0c5a683d316e559468af8ffaa48f065c923564f807e02b43ee90271eed491e7a39551002a491aa7ac0dd077a53d2b15c1b32c5559362ea8612ac9708fc5dd88651011503e294940eac931ce422787a0a4e732347bb800124e6227216fc2df286e17ec1515647832e395ab06d60d10b94f5e13593d6a10b154482885510a1a5474a758755210959162768c22a81f038ca075539873a54e2b21c52725fd5846b0887d8a4cb1cd42df857b24ca221ab20c0330112439496d563f8aba084c2d8505d81c64172a57c065295d58560f892930a9e5852b1ec6492399427684e80c2ac770be4aea87d90fe206a401e83412c3a03f400984ed29863cfab1cc4b525c958de06e94f4ac6b152c0cd90cca56f019426992b6ac6700dc1679274a4a7494c452517f80ca2f548bf8f78ac631cd4ad6562f80ca45daa1fc605096e0b3c2f186338c6650fab16c0a90fb21f4490b562b8e7a15eab14c6eb06bd589e8f28c08889b113489055d58076575240cc8190cc14dce9b99292ac4b11ec02690309d83178c760562383464ede01e93b6a6e74dcc4018892964b178c592562192ae09e44b1561f8bc6581ab0ec04103560d0407a561b86820a12b0cc03d0076380279fc1b506823cfc05656178ad2121ab0ac7fd1116168ab09c4d723255846427848e964b2c9456c8623164d394e0ce8e52abc706c4af14155836205526f1cde3034606ec6f4522583ba4892b07cfa7082d58364578682ac1719dc390960aa7af17f437786ed27ad582e85490cb07fe0452b04c75b1861581e17c863b1179518e3a98c308e971d2ca315515869e0154a8a560580e63e82b01c05f241d5806969818eabff103408d55a9ab461f5442593faa81f13f427551c5a38a174486051c585424714ad448e983de23a4a075515891612242ed84ed2a2957f60ac945eabf714349d05189875a4622afcc073095957de071818eabeb07b482055f381de1222af8c1a51e5d57be039809d0e1a150a532c3d914c93eb61c9805f1ffe02e41578facabdb15440e98586a2e700fc0dd91732bd71ce483c55cbab9614faaf4d4830a853eb6090842f1f59579e13482f0abcb136497555e3832e3992af0c0dd037a045271cce9f034a38e2aefc1ef281d57762ae8062a687136c2a781ff268539d63ad8e74abb707dc95c55d9887e088a6c3c1a9035e361aaebd483023555ae19d956aabab06a40565465839e5192ae9c4ed29d522e60f788b8aba306c40d48cb6ab9f06bc0d88ceea8630ee4a0a82e9099a50c2ae6c4810baa133aaa9c3352aa555f60a0957c841f44bc107557d811a55f45dc55cb8a3e1292ae4c8db0ee5571e0948166ab8b06a490855c3866e0ce41784c8d8c7617846465117837a445a7fcd12b1ff24492ae0c20b1fc94b7e96f8666ab7f136441555bd8e6a5462addcfb905495436a8687dca46f48dc2a155b9898e56de7b98578ab6b1d2c3ac90f30d9213f429495b389d6008c25655b187f20bba8a5d14b234556be3978588aaf3074cabc55ad8c76) (ReplayFast.packedGroup 6 0x461c07b922b1e02034c727855d2476084c26785b303221c8c947510b9d1219b48dd8ced02823bec0748ee91906321c6e380d100be308cb6484ed1e021fb488551bb9df603a47748c83190e013483380cb018e43a46b08dc709da4cb4b5a87d51e023d24b818ef32d22442eb838e4e8cdb03a47748e890cda442c0748ee91906321c2ed958721d2308c02680591ac233b4759814123763c1ca3f93ff1e0951fe31d947ea3771a6c78282cf248a0be48dd558781d21424774547f81d23ba401d81a905f258ecaea93411dba22f43ec872f0bb61fc461884931c9e13b4915466d9d1203a477490fb0a1252e48868eb30926358467680d10082176c0a0866d1e0e1a6c78282cf05f23d04a3f902a8cdb03a4774910d19da320c64386790cda12dc779466d8a12124c23d968127921a842e785290bde4752074d58719da12e40748d612b0e33b4b9f8dc70cda393c93591c5819a3a22336c0e91ac2561c0df8cec81d3561c676973f1b8e017cb978efb01d2393c06a819d24da1f547a48f471e5e520478081ed0aa23f9477984b52b5103a6052866d2e5e3bec07484ed25f903a6052866d2e5e3becac38ced2e8e070c2ab973f1b8e017c050804308e6320c643858925fa13f425c940b119a4de4ac7884b036a03a417987cf0f763b749ba826f0e960b2c8e28eb2ae8f5cbc77d85572b0e33b4b9f8dc700be010c25c9742ae8b19443a557438112563c3e7573fae7e0324744574188fa48d429584cf0c8e4bfab9fc227018a19b2ac3c0cb2b0d5cf6abd8f04ae5f5cbc06680cb1d1233b4b9ac4b925355cce83b8edcae5f5cbcac38cecae5f5c2c6b05151813e151c26c9150ab0f033c336557d85f25842336c66d1df63584b9991ae8cdb358474481a900865cbc676963902825ccc77980a7242249143ec85db0016017c3e887f129de371c04682791d6655f433681f31e0119b6179847d27de393c2ab9587099e19b4397863926823c12b97ce891ac25cd478081a90086029c3ea8f491e8e4a4c72780c71b8e5cbc914806b1de55cd66b0973325523bcc2a880c72b52371ab99d7352e563c049549732ae6b3a246b097351df65cee27a94e2ae7316ec9a957359d12358402197351c9e5cde06a93eeae6b5cacb97973389663bcab98c50b29d55cbe2ab847d2872133c345972d8c921a82b95c4b919d95b7676e82f305ea5b7475987472e4f192419557238d1e176299dd2a91de52c667828efb0a8e00ec0528edd0ec65b7439e912b0fba1f643ed9027102e1fc47b9933b0af23ba427690e90926598402c85db19da3acc1888f3f06822c640098287010a03d2193c327018552ce18794b2ae275a0c0d293e8a7ab020425c803901a20294a898b250596122c2ed9722964b06fc727803909724f54592965f8d363c1aa89c2cf007212e40628dc72867544c9ba41bf837e3acc1679432837f12e483881c5039a06fc70b8efb25363a22a19c03909724f54a1988550fa64dd40628dc6a86746942448eb3240a07140e68e1709ea3bea9eac03909723c140628f791b8e597c42a4b25819a03147448dc703de50ca31bcf0527aa18dc1678eb32e52358417f8b24a7ab3c147bc88550fbe212c7a486a105e64f546b096dd05f23b74759864f20c63e648608dc706261a4c72780b723f24ca40f68f0128c23bea9eac2f3164b3c147bc88550fa600e425c80c5019a371c744805f242a5c4c9ba8f6d0276385c1658eb3009e4bd49ea80b10ec63bec76e90090e7a2da411d8b8a8c6f12e478285e11ef2214c3e186370e0621543e988b30c061a8401c848301025ca46b09727164a43c49ba8dc6964b3c1416d8471164a3acab94c4b9116d5c9e17f82db08e22bcab92c5b10b6a156c22257239d6640dc6b057218dda14743628f8aae3f0e6ca4a48c78572231aa52c39f2949116619a839b07051156148948286c311641b08454ae3b1eac222571b8782430ab8cc0cb2e2f4e1c6a9571588f617a48ea571382824852b88c04d00e60272b69c1b10352386aac6c7932da549ce25992728e131c24ac6557188ea55c2aa3c0552a8d31762868c5caa17092ca8547fb806a1fea606c30518194c9e0139326ad1f0e94b47528781ba4a1ab38c0592ce11c5e2168716a81f157ca075619807e586289fc0a3227d2f160e88bc4a08b028c82248ab89ae22aaa09c30b28254a5e01a9296a4b3007492c5299899a4a62b87d14503c241cab86c723099d5c2e25c91aeae131f5493650b38b7a42cab83c55d25095c1606a81a126bd5c0e27f850f254e450403e85cf232a462c2ad9098a8ff1f64006947eae031cac364530389b23b5a7dfcfbf24d94aae95594350faa4c0ab55c55b21d25aac24b53198aa24c62b7fc5951dad5bf626c80a11e9220ac0079228adf711d4a11511f834a136c0f7911f0faa4bbc0008005247d5be623d906aadef07bc519554faa9e1f627bec42f07260abc09e8f7cadeb1b142fc5661a0ce01342ed90e90cca13b4b3056f3a1c25bc687496ef8bda462ab76c4ff21d15bae2768492add35b8442556e780ae43a2b72c4b924d55b8e3488f7aad3b155c284858509261b9c87d91cd0ce25a72b70c85717a95b1633892628ecf155cb628767031d5b1623e8557099e008c07196c48ecf038423e8557099e5b843b384af0baa161c26f92988ecf008c03c8766adc303849e484ad0046))) (q (ReplayFast.packedGroup 6 0x4cc77d847d01d2385c6418c8709b20724676804900e6033c2568e890a3e16ec0fb8bbb1116224c3eb87fd0fd623a472780dd005e51047b485610abe032cb428d61268e3ba20e4c4d902663bec2a381c91ac2033474485bb03ee402c3f187e710fe1ff4406888d0afa393c0cd866f29a915f60748e17037e14820e4c03309b207d477981331df603a470b8c851902320c64382a91d1215f47a493bd296a393c0f691370ac2157c0e487d90fa2181c77484b92d85181e02b927b092d07260748e17037a00cc05381bb039115f601980e91c2e320c64387d510965a0c0538e4f0376037476e8f63178a3acc8bd8521a28a3ba2154d4bb0faa4bc20e4cc0d1db904ce0998e8903ea3bcc0748e17019e444c6768ee90c6e03a470b81331d1207d477980cf19da444c77484b903923584019847d1906321c29084ed0a0a1464a0591d523ca215435f84cf0fbe155c2be8e4f0c0e3b74a098eb3280e0aa2303cc83190e068cb1180ad1d660bcca0e86768a4319540748e1702663a240fa8ef3019e33b48898ee9097207246b0803303a611f46418c8725fa55dc2c38e4f27721d6c38f84cd21e63b74b6e81a3015a1f6442791a51d66099c180820683934714099c1331e0e07d4779847d0392434472741c9839233b429080e91c2e07d477991131dd2181c0628d61032e484c34d8f048c0f07c41138dc709b2402c3f1884d27a9072629081f50c0e3bca070d4ed24a2072407095d88c0f03a470b91131dd2032c4008d610d36393c0cb92131e0914860748e1703ea3bcc8898ee9097233b406380cb1002371c6b08e4f09df065c3034133844e07d477980e91c2e444c774847309de358402781db018a032c6e38ced2406017ca6b87eb026513be6438c8301d2385c2c781f51de6089c2778e4f22263ba40cb852119da031c6e386079e5e1f549e54521990e320c0748e170b1e07d4779822709de393c0cb91131dd200fc0f8854f08e64f2c9f787d500163d1caa881730c760eb47828c33238e3aca277c1c90ecd04ce782863b1b8e02840fa8ef309ae11f42c780e91c2e21ac96785451c9e4a1c7c684cf01ba494411182e7026507d60fa8d610a421f8c0668e8909de576c6e345cb81d2451470b452183ea35840748e170a42586c774452189de21340fa8d61019a032c9ea8cec89df07d40628d6083f33ee42a141f581d2385c8a28ee90cda3bec0fa8e8902b207e43ea884b24da4ca40dd8e4f1dba4e448d38eb283f307d474480e91c2e05643368efb228a3ba404f8f4910ae53140fc82a98192371a0fcc63909a2163c0748e1725723d340f681ff0626393c104913721ae033c67684b50946180c33e86971e0d07d63368efb01d2385c8a28ee9007e027c2688c85190206c49a387d50fb21f6c42b8865298a1f444068f7329aa305436b871309de14840fb81f903ea371c0638ced00ca12d42519573011205142e582b10551148638985bb0a8e13440748c8519022eec2d1823f04821484213838f0c821aac41f88a70f8e23843de8149262e12d430384a28c8318f4320965f1e0919be0f883e90b4608fc120842d079a0e3c228884110661c5a336c0e91c2e4514774803f190a32042b2850d2d6e393c2a784bb19da12d43368e89032e4f2c0f893ef119a48443ea80d90db613e47a3957110da05cc2e487190f9519b625d8ced01d2385c28696b71c9e4514774803f02b255e40648dc7277a1f8c8bc87d71d6602a4a2f96dc897703a470b850d2d6e393c8a28ee9007e031c6e3921b019e3a22074c0e9019e19b2074c4bb1df603a477485090cda03a477484bb1df603246e38ced08f6308c24992fd1ac2393c58c8f010aa253ac8e6866f0dce1c7c7da4b19a3be3d149de44bb8aca33b433680e91dd203246e3805f251e3bcc0668d61036e4cb43ea8f491e8e12ecac38b19236652d4727855d1e012c6633680c91b8e33b40f691bb1c9e521c78094db0cda03a477480c91b8e46ec72795870ac207b4a438f0116321dfc2668ced28821a848e08eb305b60bc416781811496165c52a4b198cda03a477480c91b8e46ec727856103da521c78084cd019a35846418c870d362c64ac8918b0c1212bc34b80231ec6435aac8c66d038203a477490e9003a5172ac3c47b1906321c267972d0c9a192c345918b221e12baa43c55d1fc912ee25d85450a8e02e4ac98f00a51f33b433680c91b8e4a3c6b0932d0faa561c2a28547290e3c02ac3cced01d23ba49478d61265a1f643e8958709da43a402c92171d65561e3368ced01d23ba40648dc700be11d49478d61265a1f5426a80a1105618e401a8f491ffe0c4cac38e4f0172215c23d9353096e12842ca8f5f1e01561e7a3854b01aa3ff441587bb075a51fe31c9590a51f0334336522b8aba57028ddc0e91dd2320c64381ed03fe3c049538fe52282006cb55510f803643a2885c04d21d119b6744866d237633b40a080351df606b40748ee9221603146b0809f265a1f543ec87db1e8e1f443f88f73245643a402c8eb3251e393c06a92931e0207cc779847500ca443a947c0e91dd23a243368efb237633b401a8141221603146b0932d0fb21fc43ed8f73245643a400d8493101a11ec9478f010b763d440f680c327fe3bccb719680a7ff12dc972528f8aba084c26785b301861c8c222522b835a03a4774847b1906321c27684ff0a1e) (q (ReplayFast.packedGroup 6 0x39040cb81f10a9e4f2c9f788cd242241143ea87d90016036406b86db1e8e1f4404484f907d2051443685dd059a1f2c1d78826977300e494d9245035205048158ed500ba002c46692110faa1f6495384ed0bb63d1c3e887f11dae02345dc956305960cf413c8e411d4a155c15093cd0b0a490417986390e5e40d476c4f019da2393c769822718a6313c0f98ef3ad8e1aaa727c4b51de63b447278ef31da2089c0528efb8aa25a74b874ef39df63b647798e091e02354c7598db92afe39040cb921c9e033bcc9588e089df73bec7798e089df7313c8424ef380ca49dc9078edb0f9e1a6c4268f791db120469098ed8900b12dc76b8e7b0c6e382401a85510fd64ae40f685b10a4e51847a68313085e1f4c3ef847500be02846298c51189e313490a808b027a050c1578811100a08140b480d51e6e1f1412e8ef30a16430a779c5512632161c9fc8d5290bb01ac269869f1dba511430291770ed6217475288af1dd345d43444eb38aa256a274ad1b51d491c4e38994b91da11c4e66f8e950e263b6274ac3071d124bd4704885f0fa612dc032920f019a39ea744d4af1ceb1a6c76d471399be45fc7bc8edb109621543e992171d4a014417f907121e20334a3481931b721c4c73d4e4fa972354a070c03f1dae393c76a80cf1cf6178407087dd0faa1f648138f491e8e213c24784ed018e36e4914800b1cea558c31c8bd91c8139d6b7e91070cbd038676b8e4f1daa033c73d902b1c12031c07093cb1c81393e0678e7b007e4bbc3ea87d9109e55ec76980c71c2f52ec6dc4dc7a5e206c48564ced85225c7a643c6cf0e090ade15b802e990b3ce489a845099071c8c3bf4c8183ba39d25e2d2a7233e01f4b26914096d3179cabe4b4989ea4d4a592c5b926a5229e3c78240907f00fc0dd91e88ecf0ae4194474784ca0bfc7bf9555224d1c5e3a8858c8e273d2479794d719811aae2a8852b254e3f949f3807b1f850a1e32482ec84ff00dc0434007850e001c13f467d8e56081a337ceab059e3392336c6af1f25172e5a483c716e5148636286bf0ac512ee24184bb1cee179474a44bb8bc2178c739442983b252ca0dfc30725e903a623d92bd1fa502de0748e170a4202dc214972a816f03a470b80b70a4104ce0e29070816f172c0748e170976033474481331e0202dc2148ced2a3a06fc727866f1b8e544c9ea8eb310963d24b488ef3228219b4902466f818a12ea214c0cb097502de25d80b7019633b205bc4bb018a371c2e580e91c2e12ec06680b7038a393c0c98f0503b23b7423687630d563de425d80cd1d12172c77d873d109621447a48f7324d243e411d8b68816f3c142e58efb01d2385c25d80cd1d12013c0998f01190a32046418c87019603146768dc70072017ca8e867d0cde15142ae855b1c9e07bc0cd86ab027604fc0a2811723ea13b436484890b8a212c42888551e923d1c7b987d3290202dc8fe857926ea0364157871508524a0a355c0390d5519be25d80e91c2e013c0628dc7019633b402f867d00723c14337811702761aae8a992148cfb172c77d80e91c2e12ec0668e8902663c0401180d301ba393c91f84d5254e3bca337c1331e0212ec0658ced01d2385c0628dc72a3a00e46418c8709da144c244884b28123bcc84c86a08cdb03a470b84bb03b2013c0998f011906321c05795131d662c94165866d099a156ca0e86771ec20a82336c47d246a133c2fd91e506aa0a7a2e5c4bb02663c0407492b11c2d12ee25d85cb0cd9181e3a3866b0eaa534a2e5c5cb1dd219bc77984b50c0e3bec0998f0101d2385c2a88d611906143484285872b563c12337c1331e0207cc25dc66f01a204cc780933b0c0e3bec25d8d608cdf03a470b86071df604cc78086378a1a57b2303c1331e02172c7748d6101d2385c30386371de64aa4676935d02b252dc27686438972233231bc6371b8e358430385cb1dd200fc0748e17014e1f543ec88570fa2213c25991a70916122475984ed0c8619b60638cec8c87176c03290430112549430f813b1f72572a320c55d0966502231bc5cb1dd2358431b87d9109e1f54b9e885700d62f54b2f46379ac2181c2e5926d1dd1181e0998f0101d2385c0d88e89034a3e3c7274507a49e1f543ec8f490fa23eb4044420f859e493a0fac03322de440a02bc05708f6141a0e4c643239904ce0748e17228a3ba40fa8e89019e33b401c80cd1ac205640e48f0502663bec926968320a6393c17d82f91dba4e4475941f583ea3bcc0998efb041e33b403980c7019612b46e38d610a3e15f626c832583624aaa107c0e91c2e451477481c91e0a04cc77d820f1b8e0314a688d60841f03a470b91451dd207d477981c91e0a04cc77d94bb2a9907261078e4f03ea3bcc0748e170392371c0638ced02663bec8a280c51dd2358401c80c91d124bc49f787d901a6213c0748e17018e33b48a28ee9097201e4b4091a51d660154ab6912f0d36184a107c1f51de603a470b81c91b8e031c676807902663bec06e80c91d1203146b092f10fb21f6c4278f73182a13b410780c3190e320c0748e17018e33b403c9145095a5a04774852f058a12e48d28eb300aa55b480383250c25083e0fa8ef30392371c0648e8902663bec0628d61190e320c0748e17018e33b497887db1ee6305427687d9109e03748a28ee9097246947598055200e083a0e4c1f51de6) (ReplayFast.packedGroup 6 0x215c7a381b700be00cc927921509420abc09d8393027a147c41887bd06ca14f443d8835100e13b415682050a46152c88486a907610ab62a3859526a5035e66f81451aa6036476a8c53189e035c73d80c91b72169472085a1265a49b48298e0903260bcc06e8159055a3b4c25a83252e2e0154aa391cb022e13b4280940b0d92212c3288f4909f34be47cc42ad9f1e03740ac820909720ab206bc1451aa6035c66f414599be145c76880c51b72033473d803901b23b5425c929b1c1203840278ed309f2135476b814510b2217c3fe884d0fa61fac4748489242a3904276908c8a2f03140668e7b0a2e337c25b8cdf018a36e402f80cd1cf6308c27680d91daa586c704920f035a1fb40a087cd24fe390476b826f8aba502206cc26f1aa6033406580c51cf6337ca5c8ed101b212d428bc0e11da509be137910d0ef109be0528cdf04de3b4442e8db901a2089c2e28ed3298239040528c53189e145c7048b191dae20142a888a50a1243a4a75849300b21cbc30385db2e2e199c76c45c5814a21740688db904de3b4423d8cdf18a6313c8898e0910da3b5c58c8e410aae070c97e84cf0a061712436c26f2d363b4242ec26f1da20294064885d1df63b5a42ec0c91cf609bc76880a518a6313c28490fb228a5a742498e091c825c3c0f885550aa640a493d971684df337c052826f1cf6035e25c80d684df032413747799da2033c0638e7b1b7200fc0708ed3243601ac72088011c1240ac3ea8f4924523b5c25995a28b8b428c94c4325864a033c66f43259f1e3b5c73a84b510b90ab676b82ad0d361a7c76d8edd0f0a1dac2dc8b8c855b11f46298c4f064909be6a9826f0b421de4720426f9aa612e401c80a905e649b40c98db910da3b5c13787cd109648549ba8489091604ec16584ed01de176c13b8e951c1109be9368193007202a4239805f0142314c6288c4f189a3d249de94b51c8207b4100820325fa155c87f938529da1624ac7974301a6038c3908e090dd21f3c3dd86c902864dd413782ad0b8a3e12436cdb91d6621b23bccdb90faa3d249de8ed70ef221b61548ed28ef312d4ad145a5806636e46288c4d2d0606943ea87d91e5e3d243e88ed705523b4c25a84d52ae646bcb5f45a18fb2213c6dc85a11daa12e43ec87d10faa3d24113803318a231348d7921526ea38247d68f8f2605168697e84ed0972502a192d71704ca4da402a834d245a00ba154c0e11cf614ac99e8e412552337c6dc8c53189e03346a983251db21a7c34d9741178a15447688ed5265212e40d287d90fa20aa2192d2a919be00cc295933d1c82450495382c718a6313c32a832527ce16d42d78ed5041a09342a29683034a48b4a5b85410fb613b43858f730af21cd476e43258d1e1a843bc87ab288d0aa601988cd242a13b409d94b681c303841548ed481c3089c6298c4f01c23bcc9ae40e19b720c9466f80cb221a354c76880e11db21a7c34d8edd0b4a3b6a192c22701020344a5c8ed109720362154cdb910da3b5c0fb85bb064a147c25682a900e6337ca5d869b1012212c76c8f511ef238248a28ed0864b136445a8cdf01960c946a942a99dae12ac2568073058e337c1548d53232a3dfc2d0486da2824a9c163886d2d524364b26486da54e01ec0128227228214ac6dc8e4110da136c76d868f299d21b6953805d2552337c113935d24d248fc3f180d5109a38248a28ed1097221b22d2c4db08fa01cca1c92a90196033c25686031dae354c73d851f03ee1dac2de90b30b4a0004005888b111e1f5c3fe88af25de558c3418ed51c8218e486f45a19da212e42d04e17ad0207b43488ffa977322d46dc96810c06151c2dd84d71772354c97887dd0faa22bc432859f0b3a07b43b58ffb1dba0c4c34f8ed90c761a125dcc8b5018a36e245ac05f286922ae0508f49105602e42a2935a90db450495382c7004a006c301852b0072020424584890bb613b429e8f8911363de47528ed9061a0a8a27cc0d709f2354a408c1f72bc91c4e7a59228875f00fc8f3922881b3035c6a9848301023c0476b80d90e263b4a06cc0d71aa6120c7808ed7007211f40628db909b207dc975813b0282382428681db25ea16342a186750e3e1ec487540d781ae3b4c4088ed71c9e3b540d883af01b1204606b8ed3102238244368e41116a064c0d888ab1daa5aec42c48b5a4da20549084811ac722042455c0d71da601948e38ea500aa1344251886d1c82037401c88ab0f9e3d54044861f0276484408b81b10a1a3b52455c0d71da621347bc8e891db121b60cb93cb24222054408c0d71da5168676b84f9807203146dc94d725c21f8c16582cf109a545c7524145a20605147a494092d221574720414580721f344258f5b0c3e122a06cc22708da3b7406c8ed3036223349a387d90fa21f5442b84ed235e3824908803f0b7e1594052814519be01947aa808909f2205476b44f9844e2a0c98d80d103ce084c5654145818e05746dc93bf0a3e14f206cd3470faa035c66f92a9018e385c76b40d7814a089c06b8ed503620ebc9ae8edd25e21f6c7b9880d0faa21947a481b11dae535c2dd854729aa36e403c96812792180c28f8145116a03621d7c69f102105160d894d50a8e16ec1138edd08da56245b28ed90d361e3c4558eda81b309043c785a081af2ee470480a50072089c6288c4d0aca14349ae96b71dae))))) (q (q (q (ReplayFast.packedGroup 6 0x24244b1895f090a170a547c093151e0964052840107da034454b8439086e427254bc39d0f6e11ba547c6e501260e740ae835d0096026c81c4a4f820222ea523cef705f240e47554365954e0d9245dca4f04d20b0c17442d785ae0aec52745238a46291c45d8b22948f15c42b78b1c92332a3c48c856f0ad6291a547cafd160215b45294a51ac6e53d48db4a4f84d24d64177491995f6292a45dc56d163d2256264802e90db155c2a980e485a7024c20184050b1a2e3c201840507da162426690bc84c70b4c1314047808e02c2271c13101ca138c29d45c581261014200933e8b87591c74845a59932117e1678d46876706dc99691ff01f90d965528a8f0ad62a5a049c39d01260ddc2d2435988560eca145c5970866236204cc8950b85024e5d685c508be22ec436836506b20e7416c8f890132024c14b828b12222464313891d005d246648c802e9223244401743598b8a117c45d836506b2223a418ca4f10622a8a527ca51149a186c5274a518c4618a45504359873a1bbc1ad8359053a171422f88bb06ca49748748a451f76465434c815908d928e636886d7155122ee12a949288bf117c12a901d02121bbc5dc944c88bf096422f925d08da1ed42c6471d872a4eca22fc45f0ffe1c7222fc45f04b211b2254c7970f1a2aaa22fca390b8a0cd45d1837b08be22ec1b28bb31f121edc25485db111d12a61ce925d09522e841aa9205148a3eec447cba5111d29165228a50974349741ce8359151e2a945268ba10cdd2ece0ae8a38974b2e9431591d2974b2a8c3168a4c9473171419a8ba306f6117c45d886d073a059c1ad86ef0dca1ac4a268051074e02c41468091176611f45d248bb821207922e2cba30872171492e88bb099a063412a87ff203a0424377944d0b0a28e45dcc3a7206d2e7e01482f091772ee42e28b9f021222ea5d2c61510f52a162ab8584911f223c5424ba18ad62a6c54b862914952e7e5dc85c5174610e4a5588bb8e9e51321b2c193174610e45dc85c524ba0e7412c88bb29560d94873858d25ee3132553caa70ada15bc5d04aa7973e15c45d244a9a7c24ab4a784365832622ec086825908da0e7406580b1255a0d9434e846d0f6e0b7430b887a86cb11b492e839d08fa1edc34e853b05ba510443d84a906c91c761ce9495240a1bac2e287650e3a42fa45dc25908da2e8c21c8aa70b8a0e741ad86e5289a059c02586b10d664974048853b190a22ec34e86132871337e74e81ab1c4932160c99539289a422c436882501620a340178c53899216ca628c0570376069c6934afb95f615c45804c4d8e9e52525d1c39d17452ee61ce8437174711a4aa986ad17452ece1ce8365005e51340258166976310e410f486d873a04044364a87849e2a1a556c79115592a7654d8a9d0f162a7a5d7c1af034638d2131c263054520964128baf1bc606dc7294baf904a34a25d6c7b71f712e8e0ac835a96132c247878ed896131ce439b8f16950f10e454445a18b6a168476b4a45948a18843168a4e948b29143118a86960f29ac3108a70960b11ec579c6710bed2a9e37e843b2aa52a563c8879717652a4e21b86ff058a554a544c7bd043529465448a510c4a2a9a52dc10902cd295e8108166947304240f548259472209468681a71a3520960cf8824947306d46f14a318f162c0a447ca450c522a2243dc83515e521b61ad86b301c920d641a885d8c3a18ac3138b08906b20d43108625160d20d6582862d175920c6553861f14a120165d88baf0f1a2e8a3ded60103111aa616086a88ef315c42b789bc8d530b1c1b245c5873a10d42d2c25908d116862d085a51526166c54f45a58b2e165454a45a1946628c42c98a388a47296452d856b14ad0d9608694d8856f0aec15b42a985720304b6a413d88463212070c03909b2493c8d780a70fb21f443ea8f4927c90366a0487cc81af5acc443405781ae015c0658d5280af035c02b8ed3019e031c0708e7a80af035c02b80c71b71015e02b8ed1007e036476a80d700d6033c73d934724361f547208f492452190476b405781ae032c0678e7b1aa6036476a813d1b72035c02690e909da5ad476b80571db60aa4b458ed90c76447c720855d18a6313c942405781b23b5409e8db901ae013487484ed2d6a3b5c154968b1db206c46298c4f00ae1a7470492651db90ab60d6927085533a9409e8db901ae013406c8ed518a6313c0d8803d25de419c3ee87db0bb643a48138f7309da1bb4b5a8ed7055213fc07442a981ae036476a8ed92e324a8476e869d295a3b6a09ec0c701af035c76882a91da6051409e822701a24f2428f8cdf1aa600cc06c8ed525de1f6c40681b1228a07cc7048ed7028216ec5dc823f1c2e3b6a154ccdf028a354c09e80d71da201948a28e09096e491209eccdf1cf603246dc805f01ae3b4406c8ed5028a354c8a28e09036e4cb43ea87db1e923dcc09e8ed305523b5c26c8b190176390418982ad1db2145c76e869d06ca3b6a28bc73520f10d968a28e0918a6313c33c961f28823a94192c05921c243a42f685f509fe5c6c8c542ad81b23b542a381451aa6035c76891451c124cb43ec87d10faa219466f869f23821a6c76e8ea51db616e43b582cf26a61674880827e827b036476a81451aa6035c76891451c1239ec66f80c91b72314462684b7265a1f547a492b91e9a10bc26a87d90fa2) (ReplayFast.packedGroup 6 0x48c0a442bb87fe4b1a144c2bb05111c7626996a48d7712d42514633859e4b822ccc63b09b621aa271cf4b296911767a493bc880b07b484a44038ed6585219cd6450fd905161b9836705ba53ea036c14505e64cdc201814505e61b1c35a837306ce31cc17c8c3b06720b740258e33143e01b42fb4403828a0bcc5f080c5143d0ce636386b506720cd414f82a100b217da1d9c8e720a50b1e2dd8bba851f07c40c8c76b0b7a2b420a2c14503220b1c14780c517c10b1e63d86c30d6a0dcc1b88367066e18ec639869f18664cdcb3286bd0f0202dc7f382d90ce619d4627846b2ca60ecc54a8804851f06440638bcb051e05140c8837306ce1af416e82c7187659e4b408c7b18be101425b8632858f31ec1638c732092198462b889d00b2215ca2d94af18bd0b1e019967118ae12e48f5428f8322051435a837306ce0a3c639869f0d7a3f9c16382dd0767176c43d42c780da59ccb3b8c56851f176c1b983670bc6178461d8c5720ce0b741634191828a1b0c1b9837106720cdc19d8329080631ec5fa84db08ba31cc31d83b31796017c2cc85db051e2f8482980330fba1f543ec88af1e921f4405c81ed05e213340c88c17277a31ac2d987690f021a0c3d58603106a187c9ba428f8bb60a3c271459988ba31cc0a28c7b0c760ecc5e592e317c2598c271cbcb18e61b1c35a904918ae17e47bf43b3828a31ec22e8c730c762fd405084db06e60dc41948339066e0bc426686bd2872317c20283b308ea01ac83385db0cc2227442b88672846129c341851f0b321da42d78c6a88bb0514b36440598f6181462f440386ce0dcc16c833718660d9c1b982d908060a5450f4403828a0d9c1b982dd0d7a50e483383b398f6315c639927318bd0556b7d87d4828b055499c8c730766055434e80c5019a0d9c1b8846f0d6a3f9c1b982dd0d860ce41ba8337066a0cec05b8c290806014414f80af06121ef40a2875f182e0664227966688072f2c1b3837305ba1b1c35a85f9187621ec7bf96790c0622cc62b43b381960556b348339066e1a6c1d98bf517c20554a1c869120b105566398c5f080602a43ec884f0faa3d243ee902700d655ec0aa8c570cc2176c8334403807600fc600914518ad0ece1b3837305ba1a6cb348bf518e62f845e5805f20a61f743ea87d9204e3d244278f7918ae055491186611876176c163c0592a0d055619c8337097a055214ec62113c90a3e028950682ab597405d410d8fba2bec81384ed2a5a199a080c5ad088e04d43c186c10a6103a62178121104d024e2f780e8808f0e74049815512be011c12c8167021a043c080834f09c61bbc20083ed1176554c21b8aa282c3339464c8091836e32c2023c16112be0554049840307da10145438047152e02441478297069e1e2437783c500561324a458aa7031e17145528913123a2484486890714721c742b582c6851f02440498a97069e055414e828f052e011c4af8403080a04ec19e802f08ba1bfc35d80e509c613b46188afd0766302c61a81a914892bf637f8bdb17d22f740d68a4487671bfc1d98bfd03622912271c7010a75117654b8155051e0a74048802f01262a1c1f68403080205544af8a97069e0a7414786ef066a11742e882ee88bb138c071845d0d9215840c68b1d15fa088c34f85af0bee14d48744b1d8d9215840c680c120f92bf607186c90ac21dd4111818c808f024c2008403008d2bee01f9005091d2a9e23f847b0b121472552c91724952a1e1ce8093152e10045434aa3ad3e0bb2550c72d21052a5e1ce815502ba3e9a549c37708dd2a3e2ae9636950f0fb483e8a57886e11ba523c43b0f05258e05880d092bf0554377968e921301ac5ea47f989ea3bd22e2c7f9121234b468d81951a7d0d966958d650342345a16bcd610e6a3572131c04b04c505560aa810f171e024c1ce8259074e059c04a903885a7066cb7b415592be0b4c0498403080a0d9416b810d01260d3c24c81550b8a35242e2815501260b5c1a796ca85a70b5c0ae815505a6258c0628d5892c70964068895f81260b5c0868401080602c2484c9091f82343a484c1ad033634322e1c1a11a4d0b5e1ce825902ce02541d3809308020fb481c835d0dca0b5c549887a85af0ba485d85fb10f50b1ea4694a882ab0b4c2e280930802100c1ce8a8f04b2055416383a714ae170c44782d70d531aa470e81a91d211aa60d881b71be9170e2008403080a223c2918e2703523a7a163ca8f05a61714049840108060fb4080834f0b860b1c12c888f150e578c71c45c381360b6a163c39d012610141f6840308022a3c0aa810d09320964447852305a6319c43d82c708de10e4a5585c305af22dc2f08b270c5a2b62163c10d093204040aa825905a6024c200840307da101422e869d2aa617ec16388952c6e24243544155951e024c200840307da0e740aa895f021a04041a7888f01360b5a4afca8f02aa0964049840312bd0ece01d83b292bf0e9c447415584b20b4c2e28093073a05544af82f912c609641d38167012a291a0aac259152e096416985c50126100420183ed02020d3c0aa8a87a95658dc54384cd01820bb254bc1b1149f06dc6f841558362055417c8e3892c70d3c755495f85a61714049840307da3a7c4af8197035210e473294ab1c4d257e16985c5012610041f68c8f1d3e554c0d48e27021a293a484c52312ba)) (q (ReplayFast.packedGroup 6 0x89c418840707de0a2246bc389065a1bdc5a98b2b1fe60ad452f4289878a187414448978dc61b2c55a8abb14562b0455c83890ade3fcc2e0c823112e1702464c7af14710a261c48a6b169e03b47db94a6845b1ebc21d8a390d961abc37187810d1e2d6c59e8abd16aa0e247f98fb31009052e0a3843b0f5e1d0441883ef1432052c50b868f17c21abc51c414b8f5e20c41f7843b0e82051c50c8a110296163c52386af0e1a1894503414b90620fbc21d87af0e8239540a38a19080e10241d286fd0296284450d89fb142a15bc4798a0f00da163408c8a1301e6389429e908b0a5a04c41c18625140e0adc144809705b5052e371968e828f10ec3d787411062102420383ef1caa051c3c187810b1e1a3c0a58227045a285c3108a10845b0f14583809902422af43108ab681330e5c7448b4116721b343cb856f01321c120a5c43b0f5e1d040a387810d1e1114418840707de0f1472a846f070a0e84464822d02961b4c19686f301da0d1440f88d715ca2abc56d80e9856a03a246bc6d301da0d1440f832d0de6188c55e8b2d055e03a2464c68f05811d0612c8f58828f20c41f7843b0f5e39540a3838b072e283a160ca070c46285a116cadd0c462cf20a5ca4114e1051e39187250e1e1afc4188409080e0fbc1e2843b0f5e39540a5846f06d60e8430c82c1028e27ec5388a2b04622b9a0a3c7411402285c11681468e8308dc54342c188761ebc41883ef0e461afc392814b08de0dac30c83a11cea2d6a0a5c831078a0fbc203840908761ebc72a82270582052c59c8a6f15763a4450a414b844e0f143a08a6114ea27ec515879727da230446488210f8e44740a5826d01020b6a3a0c70f150e283c50d86d30f2e15bc3a088d71653230c9f642c1844e1c8c39286bf0de620c4204840707de0f1421d87af1caa2b9c1608b5b167229bc55d8a150c320cb436980ed05560b141a28b2914bf03a440f42c1844e1c8c392870f0d7e1abc36083c50dfa01b452f8a87142e186416282c121852a1e5438ac116823a460908e898da63faa52fc7230e4a1afc3798a6114ea27ec5388a2b065a1e5c30c93ed05560b1452f88be95cf1c3c38188310812101c1f783c508761ebc72a8ae71cea051c520c6231481051e0a38623140d051e090814716822a1e3cb856f150d39d641883ef0c462b8a573ce75155d051e0a387970c462b9a102c121040920c621d87af1caa20c439287230e361abc804846d04b251ec73dc4cf0056008408a8aa70a85186634793cd0c31297e0748a5e9ceb188c55f483188761ebc72a8fd9201211b412c825128f639ec3c18e75088a1e0433a909b0d1a422c178801f0ce61a3c0148115060e20944184e7b8f5e10ec804846d088a1e041288e75019a40f273ac7271f5e3cdc3c0864f20aa15748474e55873210042354d15835a06cc68a4e53807a0bd40544e4fa4de42c2720d46d0b4538e634d85f88a4b048c2924e358b6614c2719c53d2026150270bc7012a691aae0f986aa9c130c2cb134de38aaa1c7c2c54d538c1250e224ac1a9033a38c424a80cf197d12560d4819d1c6212546a94db98c0a5834a574d53819236526a4c4b926f112560da849500ad2eae998934d09fa1d2a27cc2fd20c112560c9819d007606a47188bab092a43ec03684f90972390a60ed5b5266113e602f80a509f211f46948d491c86392c9b28f7905e6212c42a8f490fa6485409d8c1d09b6136472690811c91307605c80bb03da0c4c12d8f9908ca193c35044f9814a390c60d8e451a92392c9b2957b22fe0bcc4258e4d1e92193c27c4495975606a40ce8e31036a064c71d8d53092a30746dc8e5517fa3b626dcc50927461a8260ecc1d1acb1d6c60fc5092aad307660f8c1d20e614242a985551ac349ec24944958d36354c0ce8e3b175606740da81931c960be424a8afd1c89354e0ce8e43033a501c71d449580da34a402b8509092a124c9a6801b2d5935263ad9413099a1622281c50321e64dfa694c7010dfe12aa5d5c1b7033a391a5d4cba917561e645ba4d1786da0da41114a5b873a296a642d5ff022d072695e81c898f70764a284c7387ee0bba635c30b2d11317e3a487572105315e262865e989f151c39a9206863709a418d94bc90730ddc1b482dc900f16f49a142058856403410288071071313621c82229877108c9864c358aa25242614c547152d305e39a950f0a2d302e31d9612980313b4a614bfd8c76488a5fac1c52d4d2f863d6878086b31c541ac4bdd91324ef25edc2b9164e0b725e5d3bd03fe153c06a8bbbacfa1f8a5dcc2eb05da09ac1dd918a81b7539406d94f69767194c1dd90bc81bf037c02a81dd069e141408e45598ab2133a5d6cf2f10f92e967bd94bc95570ee4177826b14a12a6e5d28aab0f2a2a6a5d2c7930f3a2a7a15fc2bf06512e8e7bf96ef18452e862819714964f0da41944b2380fa183c2574b1f860e52f258ec57f0b0642aa57ec03d2c592a9617c905295471cf48c14a97814256fa54ac05529d1051e07681471f964fb2543c3970d9a523a212c22b084928e61d28fe6943f10ec86b495f90d60154a41487988864572292c593209a21e429248e78db20f641a148e3873e1b9408f94829177156c2d7487b8476109c3ca81470ee6236c3fa487990f2238a435c6e52909219e372839f06b904de09b9396900b04841188af48fdb) (q (ReplayFast.packedGroup 6 0xa6616784b928650a361468299005d208653483c707b229d2402c1b5276d1fb6105908a8f8f06ccaf547b3a8de4c7a3bcd2c11f411cfe0f794808e270cec071941c8de7151c2dc8572873712546f28e1c868b0e6c1a281af036606ac68d46d389ea4d1489246cfa9c215e2365d33522491a9e00d852909591a962dc91828d471bec29d468d8f4a3ea41b48f9c8c33072424b45c38bf6465415245c1890244422d6c6a30ee516ae08d8c85290513ee5cf818e89bb308c7bf84ed0bb6543c2bc44258642193c17882eb076a0c42211c7132055107e33a87b10ec50fe638d86df0f4a1d7a1edc4950b8635621cec25920f50d2613282fd06910e6e6f983451a1e06e469f43898dc217da1abcd13035a35621a2c3452da634546b143459be634e2037c06f2a110ade9f88860853713743f6886f09f50a5e36687970e0904f61c480ed0db20f8c7f441138f6628e2084c5e30e7d04165cd8b6b068a2d1c089839d027a2c6c08283c5255a2e4c14d8b9d07be2a340848357052d0a6e1ce83c5255a2e4c34682978c522be2082c13d16360d145a38113073a2e6c082868d081e186457c4105827a2c6c5cd8345168e0414460889116d62e343ce8b9d0f721b3476e83f5081a2d44546856f295104f60898b9b068a2d1c08288cb1f7a22fc4198b6b171a1e7409e829b173a1ee476e8297151a0fdc5a884211f3d0a6e09e87ff151a0a5e11c8360827b0f741ed8b9d0ffe2a32089cb9b068a2d1c08288cb1f7a2dac5c6879d0722044c09e8b1b0d4a3cd4566413d971a2dac511823b17360d145a3810511963ef43ce839108ae108c21085aa82272e345b58a2304762e6c1a28b47020a232c7de879d06c104165b58b8d0f3a0e444dd93b3170204f4511823b0e0a1b3c5c9829b15f252241cd8297020a044c15b82d885370e4438286cf17261b345ce86a70d461bc419a86f30c462e5c37f96e30b9e2cccb628423261e0a6c22b8123163621045c1883309be3ce436586c8827b2dac1c88b8d0f3a4ecc5c0925d083e2be43bc8b1b0c522e4c1e283910e0a1a8c3668623173a2e5c1fc96e316a204f4599441f96d60e443ce93b31702043ca448c8717250d165cd8b8d16d61e749f68b9b16d62e344028a230f8e1b4c3ce83911182232c4108fbd06860d14073841f151a08e42128453159a108c2108b3316a204a412683a715f209d42d6441f91963ef45cd880514461f1c3ce83910b823cd41b0845105262ccc5668227083e2d4409481790182086a402c7c70f3a4fb411d88cb1f7a0d823e3c79d07220f141eb83d9078e2a345ce8b5126922b349f688cb1f7a3cd23bcd3b30c522e045c9829b171d1a961ee86a517391b2e3908b508d4b0f241ed8b51151a0aee0bc843f05751a362078cec8c334ab43148b928b83108c22845ad85c22c6a2d5cb5105c22cca2d3c6e12d1d12c6284858c858348b4258428988761ebc04c8a1f0b4e1d042a0853d02971b8c51c40e9a486030a04cc43b0f5e395441883c507de101c204809901d2051c0a590230f5e10ec72a8831080e051c1e283ef08120264074814b2e1a1e020b5c3892935052e0c6843b0f5e1d04225802b004204542c4906d2a4e1e04357870f154e052c47d892f122e27744de80ef02d61de46f4414b8b1e1624010802b022a0634113814b051215b4160893711da249407783890b82526a160c56d1fa205ac47880ef1bd10a2649488f9040b05ac102414b91d62414485892112260e2440280f11f66526a0a3c831060610ec3d7846f074203a43a08147143e291ca9387230d26408c82b802700420274068414788761ebc72a8831080e10243a080e908de0e841d281470b4e15020a3c14709962e420a3c4cf004e008473d809d0d5e0344222905681d320c420383ef0f5e10ec128846f06da03a434681471512313401585ab099d051e074869304a210ec3d7846f07420db43a088310812101c1f78e55028e1e0c2d590b50512052a116cfed092a08b469d42898d1e408c2c4802b00420454144891b0c46241a144c0c50b89052e21d87af1caa20c41f784070e820944237836d01d2051c3c185ad0b56163c1d283c52046261c480891d13b2273c076814a845b065469541478d261c943bd82c081d3094421d87af08de0e943a088310812101c72a95270f020a242d585ad0d5e00ac0108115154e14fa04cc14701d2094421d87af08de0e841c287411062102420383ef078a395411680988583087c0c7802920b108b621d87af01d20944237836b0d7e1c943918619028e0e8441883ef051224fc311899281331e0c3c085ab0b5a1a3c160858f045a298459c8b37046e048c04c422d8d1e08b4352823715c6188c5ad46a58d1a1a92116c68d0d1e08b4352c90d099d08b636980ed068a208c3e3949f15c2188c5ab414788761ebc074825108de0e943a08831080e0fbc1e28e55167e286453980ed028e1e0c2c785ad16ba2d640a5c2370d49051e418843b0f5e03a4128846f074a0fbc4ca828881d320c4204840707de0f1421d87af1caa051c0a5822d167e265455f8a7316c60cb41c480ed2936207c07482898e4a5c32074c4450f022cbc3478b610dee03a2116c14b08761ebc4188409080e0fbc1e28e55074a4044113822d11921b2c35786e30dc21e0c222858f112e0a2459d861d16690a26090883107de0f1446b83a52022) (ReplayFast.packedGroup 6 0x120423d840d2ac217fe4ea879d13c91036240847f0df617fc4ea8795157627a21ffc291016e0ffc4f3879b13a90ffe2d3847b08e10a462d3847b052211c4116848108fa268c1ff89a9081a25047f7911b142e2692206c22d13460ffc4d485a708f63b940368291048e2af4240847f1192104c206874b04ea310a464c22d119211ec148822d07fe26a455e89a113a225e413c8eb50b4e1b7c3af8721131a3cb41e449d1845a169c05b86eb29061d7c4d3871b0fef1e444d543ff845a02dc1ff8a13134d0ffe11685a708f63b9432e895b016e1cdc1488abd07fe25043fb83fb1e590ffe1ff847b1d6a520c13c897887ff11ec77289d11d4d0a4655e802d07fe00841489389045a268c12385a7099211ec772840d054e104c50889a714df1c343718584881b104420689a90cba256a148c22d07fe268c2d3847b14de26a4772865d12b62afc4d38a11052218a44a04a1193461204016802108fa0a947f78a10957f29bc1ff8247099200b401085850dc6529438682a494df0ffc11689a1045a268c016802114de269c7ed95ba94df08b405b879113561004508c61b13490ffe12385a7090211ec41885a708f613242408f8b0b09091e55e8247099608b448283ff1351274632e827912b610344bc4951881a31ca123c247120b11ec05b85a71f451fde26583a905b21fdcaf342478996091c55e83ff8b4e1d8c209802d07fd091e12385aa8f674dbc15145ab94de02da1a3c44f00ad091e55e8abf0f662b34123840d2905091e56682470b4e17fc56042479312169c2ff89e70dba11ec4a882791d760d1c05b84c908f6277429b85b90b7e3af473982470b610d1e23d847f120616ac29986e30a3a27440738123120a0d1a2d5c90308f6008401589c50b5628422ffc48108f617fa566c5a7090211ec1c4802d00423ee41528ac1890211f47f78a73927e27b23d9c02d004229cc3d98fb9054d29ce55e85a7090211ec5608a730bff1b842ff4ac1899600b4639948294e72afc4f38969045a02dc265847b005a26241ea827b1d6a105c17583bb2e3a29ca55fcabd0b4e132c01687630dbe1d74390841305dd2af611685a7016e243c55e8abf123a245c3cd87951242248c36f871b0eb92afe116890f157e02da55ec22d121e02dc55e891d157f1e7448b4abd845a243c52f85a7016e120423f86fb122e1e544918abb80da1d2c1fc4a5f8992162252bc4c90dc62a9a523ce7d1c8606547054a15924224743cb8916886f5b646aa4401890211f452f422d845a10042d3848108fa291c30a846d016e11ec016802105121a84a2980cd142a10dca9b83111caa0e941528ab70dce4e7a200c22d0b4e120423d847d08023b942368a47019a185455d8a571aa92aee49d895d0c4a259252bc2fb1da1100611684cb005a5b44175422d899600b4b6d822c873725444dc862b13cd08b61cd822d0b4e1a841f9c0b7099600b417582ef14ae1a4c1f983a5156d08b605b840915760e6c01584c907de063c2048401016e00841168115023a14e43a0843b156d08b623d830304590e6e05b84c908f60084015825704a209640c5839b0802102408a8589157603341b24abb8992245c49080990f1a248a1cdc5a7016e2af41cd89170d42132c01682eb05de1a4c1f989230f1a24821cdc021016200ac264818b08f62aec1b2c39b06c92af601084cb005a00ac55a811495771324265802d0b122ae61f982ee956f2adc55c89e10f16277255cc7910f2e27d255bc9f113e61e344ec4ab587da0bba102c92f122e264410288fa955f1ba428e4a87890211f43488f3284eb588413a82771305241648289b894eb29c4539c9f50f2a2772538c79b0f1e2782507ca0f14df27c43ce89dc881f103cad84a698f2a4c544aa4a2b9da2113c73e4993a8de264a509c7971341283e3cc879b13b1169e240847d141e169c50986750ce229a451586290c4e29ae4da8fef128529a6240847b005a008423e89eb13ca259c7f7894f054609dc7534a5f8d1e1842523c36b1f01235e240847d11ae2692515c67100da02dc240847d13c61bfc30886150d1e317c1b5837713d211ac3c989a29427169c507848108fa284c5154a418c5618b44f24a2b816e27ac4f6879713ad287e240847d13c63fbc4a545a7890211f42d38a138d3618422d3cfb90df601b4507847b005a00844c285a70cea19c47ed86df18be0a8c4b2894d022609d450989a48b4f283c05b89ed0b4e27bc3c689d68b4f283c4f684cb143e26942d382890ced287e05b879b13ad286e37e871b2105285e4d3861b1345239e1c388e6942b5b447ec9452927f279c30e89b8853b24fc14e89b2927f187449f49bf935a18744df4a1387aa3ad2508c0f11c01188e3118625136d2496492895c941f1a6c5004a07ad1a3552500c47b08fa3b9c3028ede93f711ec23e8f090c0a3c324c9c48108f600b4010931f0dc217f249fc61b136d1ece01680210f651ad6a37829e86cf0d9c35a8fe6924b259c3108964923727b43128950922707b490c490793021e544c54905810a240a479c1a51ca123c60fb921891db01ac1d747e180661f82475d0e51ea9235e7f78940919318a44d343ff87fe0bba460d25b13390f261e4895b079e25e21e4c3c9078e255a44bd24f03ea187c908427d802609f2437cf750af120c637385f6904713242c3473f802600347a38f490e7d)))) (q (q (ReplayFast.packedGroup 6 0xecaba43f3896e20521f6c47325d10f8e01a94ee87330becad0425588ea3d5a0a3c1b31c6d03b60a380b705222adc12a80ed099600b423683f325220bba0a3c255016e0a4455b80ed028d0d66310894c856b27a4315895484eb09d44a5893d04f624ea116c22d13790a561d2901085230954076827914720ffc1d280f30dc64044227425584f210544d5825507fe10044d189a50c3a10544cd4255882a269c50980b6827b07fc71840ed882a03b409e83ff134603cc12a899d090a266a12ac3ff13461b8c386899b040b18ac4a0413d81da09e4264847f08fa04f41bc8371087610e421a839b08b627844cc89390b661b94298898b13a60f4cb7f413d81da0e942358021005604f42038e550522101c0768a5707fe09e40798289089d04f609e80ec82d711ec23f86e30a3904f61ff82790996132401682ef02020fc409e86b50b12248c4f0896b131627a42b7827b1d5503b605b80ed0f2e10544d080b701da1e5c11384c9005609540c98ab708760a24128874112c224bc0c588fb07ca05ac4c8832f0e2a10ac1ac8205106e163c9d79527172a1a4c4eb82b512e5095612b8916849f19cc14a847082d704f479b4101886a0e641f640ed84f21054265802d134e27cc21d80ed0732395455a846a81db261c20a89a701da0f8c12a40ed882a269c4c38101049e24040b580ed04ab095c48e424f882a09644d3413d899600b409e4101882a269c13c89f30876132c016881f1066040448083a3049e09542358935123a0d644ca813d8e4e0fbc22282ea820309e44f9847d027a048409189350202273a09ec415134e261c1138257027a247213cc0b70ed209e455b43ed87da11aa1cdc4cb09920dec21a8aa084f30ffc1cd83ff016e1e344ea80b70f1a09e4206814b1379103605b878d081a03ca13cc76904f202da2d3c9c5090a279a20ac9d107fe10541cdc9b913ce03cc24289c50dc61c341cd458b929615c631289e2889f26ec4f48485138d10564e880b70f3629d420a844f13aa0ffe1ff8992889f2524200861f13ad105605b879b01e651bc38689d50dc626f4206c48513610ffe339838887a325d4242896e866b24c42428928848f120423e8a6a845b12144ea40f3816e08b4079824704f329d44d589a90f1a2682123c3ff01e60cd437d8247032608b42d380b70996132401680210dbe10542c3844f0a7214cc03690830e42446c1c482a505e208dc206827914d108de4d5898d12f223d44cf83d1046e03b49bd444f882a113c1ff83350df6091c0c9822d0992120423d847f0b0e26844c0853907ae23ec03680ed0b55105619a86df089e0ffc1238193045a169c265847b0ec61d749e38721082a0c0c1b2444f87fe0cd41238193004200ac14840f3866a3ee419a82470326008401580f30523047429c811481e708b422780f312f226a419a82470326169c05b848108f611fc52f8b0908323e94371899d0ae20a42227c3350dbe0d9e1b38a1a81e70cd412381930992113c29c858b120a091c0c9802107fe00ac19a844f0a720474264858b08f626244e280f31c3a15b44ee444f889e091c0c98a5f1209113e123819307fe00840158115045a11ec4818989046a03b41eb8e191bea10647d794e7213625421ffcfb9066b02dc38d8a0f0e36091c19a83ff016d0cd638d844f066a208a227c71b089e02da38dc22d016e269c508822d134e241c0368a1b0dce268c314861b11ad0cd61238193004200ac19a871a920f08b405b890721b5284650989a891930bc43fbc3031e6d0cd611680b7066a1bac50d87f7066a1bac50d89068e370474286824703260084015811d0dd208b42d380b70eba1c6c48387f78fee2682411c0b7090211ec23f88230dd2147448386fd0e3601b47f148239046169c3b18247032611ec01088c90b4e1d8c1238193099200ac991495188f6064c01088c9a8aa0d92411c2470326208a2d5c74b1c310ffe0c984c908f60084015890713b21bf438d806d21061ba43758587023a270c4c3856d052303cc70e424791920a442d380b7090211ec12385f70dce283a123c95107fe00b401082a711920a441238abd016e132c23d85ab0b06104c483871b088a28ac97e90dc8b5723242d549d1941e02da4b3c48108f646e24a8c0b71192169c55e829112a2283a464c3ff0b4e00b401088c92b760e26240847b0711232612384c9223629ba35ac02d00421ad415343ff848e2af41ff88c9290607744334951816e10444a848c987fe0a4455e85a7016e23242d589518dd63f2448348c9899600b44a845ab816e283c14843ff852202dc46483ff141d113e3cc85aa87ff02dc14888c9157a091c48386fd0b060ffc2d3848108f611fc036874b13a21e744c3844f04f6259c18881d51455113e483847b1d6a113c1e38e73132a4bf479b49d193b22744314894893a3120423e8fef0c36275a483c90713c21e4c4ec49078f3a1e544f948c98522169c05b88c90dbe241c4e883f90e1a25243ca895493a31bec123848108fe0d9c3a5490791921b7c55e824707fe176c14885a7016e11ec13c86c3187e1d7c209827484f31b7c37d848108f611fc3a5908307f21c8448382791d6a0f1c4c88795133123261ff85db13a20e6c464824693a30ffc14880b713a229c430f862b080226d24e8c291016e1e6c12389491193132453743ff8522091c2d380b707fe) (q (ReplayFast.packedGroup 6 0x9d43b183f906c2132488d83ff066a091c1b380c5019a04b42c385390a661324015818f0b5e08741458ed7055208dc487412d8b0604b21b3c02d0042132c85282ee848f09d43b184c9005a0084015886b11c654fc123906e866b011c1ff911b129218ac4ea42979276275a13ac69f052e00b4010847d0df60d84023806d0cea19c488d81131f72317c98f8275066a12cc75b4361866e1c841b0436386de0dec23543618df61b7c8414335879226344ac897685530aa448583cb12ed0aa61eb83c712190a4e36f87a506cd042e116810b1181091e083829307fe091a149c4130b06107a123c1070dbe01b450d812d84f202dc023844f045a1e544b088c0825304a44d4824712f104a6094898907aa25a2094c3dd120d042e3ca844e820f120423d8293128201b414b8293020e1324240847b005a008423f8027005611f4154869d0d3e1ee42fb84711f1618444b386ad1916150c29d8129074604b471a84392a160e741c1811d07de0b24060810a8577072cb2c410b88fe00ac23e893d0216314c9ee4129804200ac3dc825904ae04a2154c2970d3e11ec149824f0902132c0168f8b0a86026c7c482b905d50a761b8839a852f0a4c08382790dce25f2149c047090211f4520829d106e287c7f78627129d0a2e14589e10b2a24e2145c28b125e164c495428b8b2e166c4e44289930223e2123c33d07c2241a094c1150a86042e264810a820f011c03681070f5e03b40948401051627b431089f08253041c3d780ed008e04a44f8862713cd05e614487af099600b408082ee8253091c083410b8dda2a9a083c047020e269c20086211349041e0238293008e01b414b80b70f4e041c1198179126a208c085848108f61a7c7c5853a821705e40238107046624d411d8901025208e448e82270552279408583a70c56253a0bcc04700da0a5c05b82bb090211ec0bc869f1f1505e6023862d02f10aee023806d052e041c11980b70f4e100429d88230c4224ca154c04700da0a5c05b87a7020e08cc1cb8334852f283c50d89510dce17fc24289bd0f3a270a149c9d9080218844eb428b8dce286a083c107008d05e62008836820f11f425984b91cfe033c67140479362011c4cd8107136e1e741c880b7026a0aa43d389b902f20a2c42288c3052d0a2e0168021004e00ac22883611e6a263c1e283df124e1c9c1e1891082f326e44cd89b707221e74265802d0042009c0158227047208cc4888927088e04a414b88cb1f7a11444c7872702f20f0c10d83fb01820baa09ac99b1362041c4db879d016e0e440168021004e00ac3dc8135047208cc11d8911124e23dc3ff82bb12f61b444c78fcf052504d64dd8427136226dc3ce80b7072201b4240847f08ae211446193b3135a04d414587010e8a015a145c84111b6211446189b7135e164c2d68704826b0e541b1410793360e844dd8795084e0a2c05b83c50f6226e409a83dd07b223944ae897b1f7a11540838943071a115a1d0c06d0f5625ac20a4397904614ea154c543133626c44db879d016e1e9c4dc848108fe0aa41ec83cd12f6263c3788fa4855326c44db899b0f3a02dc3d389b90d9a23dc1cb88cb1f7a08ec1c8848108fe489c61d8453124e25b4210902d131e0aa47d286ed130d0e561e2802d0042009c015895724ba24441eb897a86c71204016802108fe009c01585430dd2385c3648721131e0f1c1e5897b12962442145c795016e1ec44dc813511ca3ef446f88910e223cec4d68363262208ec1454363871e0a2e29c88f6826b4134145858f0b26249c09a89ae820f00b40108027005608e411d8911285623da023c047020e091e21d87a90e8201b450d86e90dbe150a083c047136226ec3da80b70f22044c4db4047937203b43d789b901da011c4a18247020e26d2123c247137203b43db89bb136226bc2c989b90e2203b43c489b7072a2a1c14b896d117e10c4ae44247937226ec38880ed0f1226c412389b50f6e26dc1ca8a87052e25b445f843111b61dcc145858f026a249a123c9b901da041e3db8622808f26e44dd871101da1e244d882cb074201b43db8247136e1b340838047117e236c38a828b12da231c4934047a7da0e5c4bd88f7025a011a083c9b70d9a03b43c489af0b2610cc47088c310ee0a5c9f6839706c60a744bd88f7020e522408789ac88671c4407687890e2a10cc3b7896d124e19e415444338866166c46c4987936e250c31489b2930323dc24288fc92fb120458249758bce39c24acc3d512b125be4d1879513d11b464ab93ed0e0a1b444be494b8222252a4b5c6df14352586205846c92af042c4ab495b8f6a11b24abc6e9129525463748a1a929711ec23f85830a3925063738af2927b10e40948a889277163c2c98135139924c67eb8278925300fc8f44917a23a3f149d9490792b60f644ab490586da4faa09ac47f08fa04d42984397872e1c1247ac43d186520de14e8a1f136a189c4f547158d021dc21d8c71508420f341d8483385725b52411c41508fe11f409a94970a61105620a80ed135109e6076827913e916562ca89d288a310841e68450886b154c21a442b808210aa40ac4cd25fd0e6e21d839a8e7f065c39f471b80724f6a2acc47f0ab11ad62a894dc873300ec1cc45ab807e122a145c78d0515044e36f811281db1cbc07644458b76592a21ac6c12c8510ae17a8f3e881b) (ReplayFast.packedGroup 6 0x86010828c80df008403743c9804242421e1c0211bc50e9e0108e4e825f008409743a5804221e209bc021026d049e0108126874700847b343a180422a521cec02123a90e6e0109260872f00848354395804248321c8c02120610e36010871e871700849854389804249ba1c3c02124750d9e0108f5e86c300847b543598042408a19ac021099d03fe01080fe805f00840174333834a38c2197c3b506420bf483e42e3913246b200bc0170986206414042bf89ea15d215cc4431fee0ca215ac67d05dd0ac68ac912c85530bbc22182be853b008424d849721d217b458e85028533067c5e54297806e0a6214ac1bb21ed0a4e2a182590a810a460de94aa85171924178428986620ccc3dd42798fe2504213ac1ff09b2069490c423395862b242428ac4845308a4119822f045627fa12cc6ed21710946afc943920ce442ca7e85352e21093e2a588c4848f076c97a855701fb008406e804f03164a1c11182e3025d03e607e800501f108de03584d5247e001490d422d86ee2c8c3c342058042435cb86878282f300ec24a80ac81d3087c074416b8bb65bac2bc4129832e04a20a4c5452df104d6010855d1c9d04b601084cf2146414494c4129a3425a42089c113032e403a089d01b1c61042e1dc81c126fa0bc2083c4ad2d4212aa079c2cf05fa0bcc18180810b4a0c1475780f32e523a9c61e8c3905a20b3401980a90fba1f543ec90271e92215c3e880c91b5e041c758810b1d5212dc9df92b91e9a4854091842f0631042e25684ab003618248749143092d041ea5794ad1d52176c8ce84ac81e70b3c04085a5006602a43ec884f1ef23a9c04085a5059e39c48a28dff27fe3aa49e480d081db0b3c756409985e20fd4175404785ee015a010c02101e61a74500847b004203cc34f8047090211f434e861101320b2c41b847104da093c4928f8b12ce044c3c489ed13d626144e0838b07c2245a023c48108fa0084079869d0c221a7c3db83a1071204d4023862b0ae1011e01080f30d3a280401080f30f62132c26487b7074201b437d804702161b94841872d02521a7c1c4848108fa1a74308847b1dca25344f1865d12ca0fd422a4047804203cc3db869f07120e8409a810702521bec03683d901da011a094c02101e61a7c1c487b1090211f434e861114e5042e01080f30f6e0e8409a869f0712120423e869d0c22260c30e898481db008407987b70d3e0e241d08135020e0e1c076410791ae18744d140ed804203cc3db83a10d3a1ec426584c90e5a03b41dd89fa81db1b6401080f30f6e0e84240847d0d3a184409a869f0712052423d8ee513ae235c4f187c90bc6239a04cc09901da18b431189ea81db0d644a74099804203cc3c4847d128626dc3118629136a26cc5438401286e25b44dd86790d3210c40898967137225ec98b8b2911c1011e3839082805b2324175402b836223c2013c7010d450086085802b082a120423e816b008e1a74308891b0042252431289d68043009c116810b099613240158107074201b437d81790dc6420c396816b082a120423e80470d3a1844016812d00420fdc435402d82f2041c0238027045a05ac01583a10132044415a802182d60264240847d021600ac20a869d0c22011c2c58205005a05ac0108099054a178436a810b0056105434f80ed071e08ec42384bb078a4d84094422d80da041c37d81790dc6420c38780ed021600ac1d08a57121e248c29980e7071e2454091859310f5009e0b580ed0276042c2648021004e11f40c9856f0b12011c04e84b9096633e20bcc10b00561054264858501da0264240847d0d3a011c308817882d703b4085802b01321324240847d1fde05ac2c2804702f32304116823b02f2026408580470b4e11f425c84b3137e15ac67c80cf1d2d05e604c89c1090a278a0b5c48108fa3fbc076810b0056041c1d080990a66011c259814902d627b44d289d70a4a27320b5c047096603b4085802b013224fc30e89d5134614944e5414993d218744f740ed821600ac20a81070132120423e869d008e1844076853911fa187447f40ed829203b4240847d021600ac20a869d0c22011c08383a10132132422782890136407c29b82b90b5e0f442598cfd19f61a0414b828a829312e402340ed890211f4085802b082a1a743088047020e03b429c88ef0c4a23fa076c48108fa042c01584150d3a184402380990b16121431589448133042c0158415090211ec08387070d3e17da015c02b029203b2015c10b02d627c4085802b0dc60a741d286fb099201b43db908304f211bc49887270132095c0bc841a82d71c0c083402b82d608dc08584c9004200ac12c82570b0a045c123846501da2714481892113ba03bc2b68e0e848f095c264802b04a2062c0108259022e042c2c2816b048e03344128a150f5e02da123c257099200ac128818b1e6e008412c81170f5a21ac14884c90056062c2c289c51242265c4ee89371fa2262211bc295020d05ae085827902931edc083410b8216041a089c48108f620c2085c1130526042a096c9550c4a27ba085c237016e04b41b086fb090211fc036911b07fe1d2c023810b0a7214cc0b580e7056a1bd412389911342272447d8949065e10b4042838f024605243fa8827055e0ac44b98a8713ad091e4b787950409042e0858046846f04b437d848108fe01b43a2412d8f62))) (q (ReplayFast.packedGroup 6 0x178449443cb89aa0f2a478c35311e123ce4798f0b0346395a479c1bb11e5257649191be824b12cc5ea91ef11ee0494279495ba5ae02aa4acc1cb00ad255e84f8f5092ab3cbc718444d835601a683b805680cf13642dd8547281a019c43e863b2df9019e0fb8547281a06cc43e88871e922194b7e880f2452019c05e85a30c7e09040348771086211324a8c87d1829253e25b932a821b04349d3459794b2165c52e494d815625340cb8baf1ca1054ea7b8152844b4e04112494d9a762ebc7454391a7c61f548f640b9827a02e21b9c37506e601fc1c8494b82b24e4476c490d8a8624342a04949ad62220c8d1490d89be24324a2c4d910f1250e3ea87db152e3dcc32b94be90f300cc43c494186d60ca249fce2301ba398215ec2bd203d0a560dd9421052924f635996f484f306d413c493badf61f5489544e78052139a172c5e30bc23af2170c2e505c2594419a4939880258723b2d0772c563b5a24cc7651f2217d424c47f58fea5a1249bc4db24d124d60fb94d7245e1eb2499cc830efe1c9419a4931ab2a00a435b492f918206bc7df44e389c6414a488c739122124ae8cb915b050d249e7298f750b1524960e095f692473e6c3b3c8f50ecd15de3c2877f06d21abc7f345498a9215da490c5bf2c91133e1ca84ce825b154409644d389a636e2089c0a502251ade36086b6922b028c48a44e9866e13a2273c01d09cd0cae266832a923b01ec8be43a58aaa0e9212cc70104b10ad626682b487db027c1f643d18ca60f42204c40912b5188e2f5862290e31434ac046f98df221c248dd5c31771186630c8bc48c0f01b430344f38df213ca48bd5672875225e25b88968d6f1adcb8d491588e6452a2ccc0a10b3121ae0978224820719c4081886a922306ec8c148958d621afc3b0479386de0dfc16e410597122d943c9810489d72254275490f8ce24da2274c72b09d21b22273c4e712191e2e5c68b8b0f162e22486c1370a61242e4858dcb1d2607bc72c490b827a36840f88d9682a701cc4728b2302a5241e59189039a5223fa480cfb90e1a0a8247fd22d256a0e0a195c72b065523f600e947c878f2c4458783c7162523ee098802e90432a2c5328a76879b20845308a67079a298a47ccb0b14622bfa102c447040923de01f8e2e89532a742548aad155123c62898118864f015406e912f222d0846108832691df2ea4ac68ba70f1e2dc2472c701184d172e02a91be87b30f642e58b5e87b323941ec83d31699239659c83cd1685238e1328301054d2386280941c91b712e48d148d9835a0afa46bc14100be5b22469c2490b691df6106877d0b69232e3cd83cd1db9232602b83411b09231e6098c8882af07440ab48c39c764ef46d748c183ee06bc3d64899837257aa30cd2a70036186243dc1a71e5d21e602f802a90ef034c017480b901620243fe8f4926a921269f4926c908f012439348458b7e07bc9994841807a584414284ed218920de1829402857f449444182be8d9713d43654827a942096a411c1a527d24ca240cc7ff1b5d20463ff8eaa84fb0d040da827c8fff0bd402b47f5809a5bb20a6c055069e07440a6936684f30d04402842b04f21f621e8c30507a10e8e2ab83a284fb09f407d47b5a2e602da3d7c313207d1eb62de8ddc8f533e6c3f592f8827b07dc09e47318076567a2bbc5bf0e6215da3d2c61f09491e7eabc967f02b214343a881f88ef700ec0d4919924511dce25991ae8e5b018c55594f50aba144c396476f86160d3c8774743861611b23a0c0f114091cee2df93528e5b1acc1a9856301ba071c08e472781ba00ba38fd27d06691c561678eae8e1f13d4259933523451bde25a86f180724b1424546ef85f6015a372c1a5197d1b660ac93908dab54ac02b46d1869e07449b4410f821e0a9228cc1bb00ad0e963a185848693099401741398a32495a093c30b1811036e1a7805504ca193c17e90bd0692509c88a83b5274a0e9440d80db024e04dc09c46a387121b222efc73b0bbe197a34cd18b0ef622ea340cd0d03fe3472095c64f025506360e083bd031919f61808f9b1866098c9044671803a4f0a312d35110b1127e323849e8c471914a8d422b8e6a1e7c3d0861b0456108432f46218c920c14a0a461d9ab244346aa44cb8a1a5adc26545ff803e43a22e6ce431c1633844008ee08b6f2eec95c45ad83ae2eaa2d3c341036a03e22cdd60900ad165672181a51dc1164e2a7929511a640a22c1c3ad0b05162e0dd95ea8b070d041f543cb80d63d2442b80bb07964ae22b8c2f91d5515beb198dfe8adb17347c2417d82fa00ba20fd077083d14963258fe28a07192c5d544cf872e193c15a435f86be143c37793e085c701ac17144cb8c6e132662e90192a6512ee2a28334893f156c19a449b8a8a44da242c30b2641120632790c088ff0e041bd821b0b6d11f625394750d0511ee69394ed1a25115e2ab836088ab19241828c0888a7155c1cb444f8c9e0e2a21dc4fd0a16428221cc46d16ca0d1e1a380b688670e041bd821b2a8510b63aa973088431314866441f872a3b5a20dc4c50cc510561cb83891edd100600992d287ff1cf40298c23092e13b42ed88492c550fee39e905e87eb1bdc37c849e87c30ee476b43df828220421eec01d25a90f5e0d9819b19810f5605192dc833f067c71843d187760bba1e5c1ed062644ca146c15d2721) (q (ReplayFast.packedGroup 6 0xdc01a8d10963b3acc77f4b1b916e12043774b118066486a14fcc331f36099414f8940961f012c03988fa961301cca804b079bc213bc7084b05832e06a46f04af38aca06c41ab4ae781963392572c3050c9250e42fd8ae3a97a2b86b6b947294a3071c154c649060a0ee431082a91819211e72384ef1de9206e40d88468f7b127c32489170ab22aeca8f437b81ba071c1dc816f14a20e041bd87bc95bb017c26d80bb06263e6c7b68e7095b70e24741477b85f21dea566c05512b914160ee8504943734a46448a1a959302ac562cf4329592b0664493cc81c7038cba24139981204e46404a119e8e284255fc2ef0d2a0ba255ed23120152aee2ac809287ab0f543f192e684f706b431d87352542221444090270fe256f432f827b01f12ade01f80b31f36257418985db2006472255ac6490602099490594e507ad2506324830118663e6c132920b087a2502559c9950ddd2ab605b83991c212aae03596e89553179c95d82f72a611b0e324838906ce1b0a05ad6a5197d010602080b4845716fc11547018e0226ca389d41f0e25126602c849884fb0bd413e40fd838a03f205cc4d90171270eab589c292f359544bc4aa78ffe3ab2550d56b2d8d1b0e18097268d6f1b0c35b49258abe2492149ce17052509f601d827c8e5b20ec39642b788e60ada0b2d66f02c90a7602c829c953b1bbc8294a95871a1d72547cfd50efe1c942c24a8b8c760bec86a418d8ac206322bcc73d037215e443e888110561fc400a80f69513333ca038e7c950f501c6734a6f94de3aaa53ac30503d129cea038cbe94e3566c65f4a6f9dc2501c6724a6b97160e347f0875d0dd2124a534ceab105b2ff477b446788ce58c2332d053225632ba00bc63b006e136c05085e3059e199400b882c94cf39c4b198e7e94cb563c42c4a63a80e2ff477247c5ac662ff477745a783da53b409e44018b4e300420087c494c30e6c1b08ead0aae230a52fc193286212523e2c03d0f89297617d80ac8983130400c4a5983de392252bc55d06c10df61be861326d5121e2f0889f109a121cad64439844e10e2520c1f714811ece13287b2890f121c39795d2948307bc6974a318736356a49cc08f102624e2037c8d518660efc0374a2b92662e3250fc4b719e5285e2f08a16943742849e64a1788e618ec50b8f788a0b4954282812c942f214c4259027105656b42a295ae942b1a7c341876b016d284e0678d3e9247248ca724a1185de463c017429f87ee1d9c14f4a0f83de4862502ce2d24023c9a4c6c057131a02da4fac55713e9280670882471c9127fe0cc80ae846313d411849fb8aa241445d549f5839a16224f9c65f2a82123a4f8c50b279d27be4748e4493db443477544cf84ca0bfc26749eb8bc63aa24b9c1cf12e5105e1e883bb123609a4610841693d35a24a7e942893cf1bb41d349e58e5e540a4f1c31313c3193ca17411f84ca0c0432484550cee1d5408f4941928247724eed46b0c9e0e5c13282ff17b20ad21a4c05d06912766183845893af065c65f48ff860a1162471c649060a507c396871288b31924012807d05de4824a5e43d798663e6c1b0843d23790c6e1808c331f3646fc471831b087a11621dbd2a700fa006c0118d29151e071c1db8bb711fd069e0d38cef19a6066466341a7834e0f5c66849d5ab061bba4e9cbf718de4ef460d472d8e5a0ee49b849d1822649b21d0c0551f36238c1a683a0939f069446649cd83561eb24e5c8f10d91272643f854b25920f524e3c52b11551c9e02a8726938b0be4756447f83ae4952160c47f05811cc617d873093870e2c1c4864b1fc64bea23fc1cd0aae503c29596a9264e414494e9298858314ac2a8847f119e512419a88dd088e0b0410d837d2c99270619e9068937f09ac20749bd86fa53e24dcc1d7137126ee58c8e649373009cb568baa936f17a42f78509004e4c2493d49b5827a52d24d9c059224e125a4d8c42900ad26be39e805687b715941ed949c834f06cc0d38e30935b0b3c73849ab8c8e475c6b049a98fae1ff4a8292ee8d331a64b5149a78bde17a400f86a707a21b22127c1ef049d1d5e694899e8e531ca43ab499f8bde267a4d2c6bf228d268e13582ea9343322489b499fa3ca1c7a4c8c2fb1321186669486188d3334a434c429585f60a5234ccb230a5645043be860925da1a64a5b499da54e3dfc8a0899b80fa46524ccc1b3126a019a351c5f50bda13fc35149978a8e5bf24cad0c11327133403147578e560cd2389d665060a192431083b905de00a4134826b065230841bd8369088656543ab960f0ced08c606a80430a96066c15f9125229a08c47cb40af8bc211c438980af14691c4e23885e1156501be1328c3300960f04037871329ee46fa4c8d033098a0a5213cc03b04f1263e46a83bf0261263639b87391ded043617c810c8f8b0d040da80f4816b035405180fb02e209c405a87c493172c8c16c49898bb646124c3c5db12b926162f29200865f0cbc4834983a74a13e24c0d3f7224925f60db8735225610343ed84c52b6d25ee0f6933292f3075c2ab83b9124a4304328929892e7155c4b99040821b179c0864977892a311c8ef497383da0ee405e831309f525be2a38b2492db4cb4770496b9f3625a647a947288b74aa4777438388c2116c1c148fb895a510447d46cb8bc21b2a4b3d40927352596857868892c3) (ReplayFast.packedGroup 6 0x4341188285057e033c6f842bf9c1a00fc90d806b09aa0afc6f584531c4e4d1c01587d50c8238aa15fc2bf27ea383a15fc06d089e00fc90d806b180a3784708842b0dde0eba142c231021a0a1415f80cf1cfd0afe15f80cf1d090afe15f80cf089e1dcc74042bf857e033c340c4731d023a0c0db835989ea4804996854712850afe90e845309290a160868231057e3bbc1ac844f0d3a40ac3ed8f7303523bac14280b686b30d64281ceeb1dda13d4b5a4359a0561f547a3845309c90afe118921f20561f547a492b903da00fc90d82bf06b21dcc3208e6486b315441ac9460857f00fc90d806b084639ac22987731e490a1627a92a0846304340658d1300860a1406782311ad6350c6b984d500d613d415696571af234c42ae84b312cd08c627d8043050a18fc27a81ad057e1a741188b5f1add08c60d684f50bc212cc1189125109621447b992a104de34d215fc4f5057e01ac156869d1afa17842df8502857f0afc2dd8d688c7f359c03585e10966122c4258f4910ae5a4491492b9277e34b46b881ed0a3e15742d84503835a13d489288d910a2151c7b992a11af90afe6b38d69035a151c2f082be850b0a1428180cb019e343a281c0cb044e0a140598d190d3a348c259864f08a60e2c340821d1a3a13de2de8aca850b13dc0658285019e350a142c0430c9e114c1c580cf1a7a350409e8285257113ee0678d3689ef032c3278453072e0e2c2a28d570166089c10e8a4125721f8c3fe91571a5e1a7469a85bd09662b2a215c81b039e140a142c7e3109a2f4a0a9c1cf077213ea086c28519c20434142898f02a610ac65d8cdd130a3402215c98f021a0a140a98cb10bc2336417c8ff919c904361428153131e043467b8cb319b62d6c17c8cf523f62cea086c285131e043465d8b5b12ee340a086c285131e054c2388cb10166029406885e10d3a336417c810d260e4b7c0c981d70386095c3ea88bd062221247a384c516422c544659108850b263c0a982851dca50e4afc851f2d9a4aa40678b5c850b263c5b18153131e57e428f94392c324aa40678285085613c66f88e110afa383a215c68b17b210ac086930703261f5458389551bf110ae6f78ddf09de3812142c0cf255217845b08b8305f23fe474081a9260e1f7440b8bc30fb62034813930509e213dc17c8ff91dea31940fb8423001a10ac14280f125be198411f863d0c7e16f44684b838bc248047554b61819e4aa4a1c868b17b2125493687d51e8e2d8471891df1d052d86a1c868b17b2125493687d510ca1f7481385e1279a151434e92a92bf2147c5b082f927fa22e405b8e490b3f07dc2de859e96c350e43458bd925522d6675684ef1c75263e0a9898f19c2054c4c78ce902a6263c5ac8b83019a1a745b08ce4970702cc066869d16b634a4550821d199e17842388ce703ee25ec5674b5982a632644c7c0cb1aaa032cafc851f28722d6468f92a9019e35e46a184d9131e35cc34e8d7f0d1616f45ec93731a612d66065847117064aa40678b591ab12e0ea1c80b3019e1a74954868b17b208746ad85e1027a2b3c69b897b8b7a02da0cfc1ab033d196e0fb91ce82a725ec0a98ce10cb633a24bbc97708a634042a38b490b721a74684497792ee332a424cccd0e6e330232dccb10cb617845ad920119c9196e65880a519ce212467281610a8e11cc2f086cb1ff2449432d8c29109521262298495109232fa5c0c0a516d702cc0684b5d9cfa3b8c705857d23f63b845ae8e4296c7033c95495f90a3e50e47428efd0afa13bc77b8e4b16bb1a2c5ec49dd8bc246124bdc15313ba25ec6598c9b16ba193c83f90bf20e20e5c67a831303025c14661497b9932033434e8b6319aa32ec68485bf131e340c29591410d161a3c1b385b512f6332a5b1c69d019a2dac6568cd720e20e5c39a819316c52dae34e8b5d16d632e465e94bb20e21cd443e819329a92dae0d6898f1a0e1cd41cb8b638a8a1b2a5b0cccf196202dc0d684f516bf4a84440884f22c927760a989dd19312d768a0869120fd27764ee8ce496b715441ac944896b315946ad8d371a260d5c2f085470b760afa0a9d5f90a5e01cc472804b00da054a441c8832541263ea5d913882a7054c3278321131e1d3a5abc5e124012d56154805696a70e6c6bd4b518f4e16ba5a7c45d1095043e7c4810e969b31446ac4b478bca351a19bca6f1ab10626644833703112d0e39a86f282af006c011815724592d060198b3fad06390a59ec03b01aa4a548a487ba9677114c66144eb8072017c3ef87d320a62a74936921501160bcc0c9813b059654ac707848107b513967228e0d23be3bb21fbc3031d190cae327805306e60bfc83f8265217e41c418e872b03020cac1fb9069054e24143c985ed0bea449c03f84e909c213942754b3598f62cd259cc2971ce120fe377883f00ad2cde39a865e945b4f8c8cd49f788e64b3a40dc557066917f6733921b1e3d0dd659b8dec84771b9c2e785fc845308a44fb823b14590dc61ba837104465592173d2b91e3d05f6173817c86f747d40adc0dd038e056c0b783b906f652ac35c826b2112110c40d423b827608ec5014b37835206546994b3585fe09948388397038a0ad2599c1d928ad2cbe32790bd066e036a596c11d25965252501ca03158e08d45194b2b8d1650e2594ce4906723842267cc7b099d12661c68498964b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5740e3815b91e2056a06dcd5d1ab60d641978a410166087406d8d5886cb2cbc99286ad2b39036e2dd804100da2f9406d8d470bce11c4567432f9aba356c020832f06b335640fb84d900ae503443e8f4910ca0b1c28f95f92572355a197c0dd02ba012405981c706f508e61ac80cb199e010428681db0b1a4bd4204869d019602cc229821d197e07bc674832f06ca2b2c517823915850cbe0f7804103b614341e18a7f008214342c68ce7016e16f42f08acf140611c487e815f065d0d9606584b319c50d66059804108a61a7406880b3043a1434024815d27be3ee49da811b08da0f74a3784fb14820d1c11942af8b763902144c0390a4908ae95c87e510b612cc88140418d360102086d1af19c902e667d8f2f198901060208ee50172010470540b98456089c08682af014a02e4020844f12da1f6c7b982891dbe14ac9158d2916461a743be8365245601b477080b71c864bb439a854b20ea52da144c03512da1f643e887d51e8e3d242c7805f014211d47a68289062612dc90b8c591dc20d64753905b1ff90abe157822b821a02e40208081016607f473e83951dbe12dc9358e4281b30364b0140b98082382c0208ee301720434020863d163208ac770932d036e1f6c7b986e38a2e192e34e80b68457390cb2a8c5b045518f605c82af808202fe0668d5481730104771810d008202fc15780b91dc10abe0868041055e26d43f187fd06e339f49498e42855f00d404080b306e2206c11889f50c961bfc37d8c2f0f2620c441a83de817f02045b540b99cfa235c77140418082384c05c8041021a02fc25c81fb235e3bdc0fd84b916b63acc77741fb819a357205fc0b90082043405f805f03f612e48d792451d3d07ee02f8b5b097249147598e98817f02e4020810d010202cc05f81fd097207ec130ceef1d0a4a2477b41fb8aa241444e18e8524d6392a05fcd430972580c94587cd1ae6568c5ad8d6a817301047098041021a02e405f8d5d1dfa2c6425c91af1dee01b463b822b1c9502fe06680b980be07ec05c8261017e3a82130c05f1632108c71884b9235e114c74041fb83f63a846488c93097249ac9458e6b04623c920fdc4b900720f7c74240b9807235e42928d42808302e40fd8041021a23641308e0d16b6250a130c4b51d66250a0fdc0b90082043404080b303fa383425c8df11ef2178442592cd281207bc2ae8de0833b220c2444041821a01042f084b92426480424a819d08a61eea020c0b9021a01040fd82610a5645045918d290efa180c7bc85e1097201b442992ed0f861504381862e84c303347bc884b10ae12e46ab92210a3e4cf469383db0a96318c38781ed0eee0b5a0fdc0cd089e3562020c0b9021a020405981fb008207f6953807b22821824694852b071201b4347868b0b6a5aa42ac88dd0d92059c29e86e30a81010625c928b008239fa0fdc4b903f62d6c7bc88550fa6580c74041fb89723de442588550fa6580c74095a31cfd010625a91a31096215c910851f09aa0fd442a87d310a21fcc01c805f014211cc1448f471e9213d42c7940925723d3438d937506b222ac2a281fd03f60abc0a180d5034218f4020882904c246421acd2b91e9a48547be937481730d6470883590172043448a8943814a3de4a0384b910aa13ac6ff491591a223660668d1291a337c4465d15529ad0d6605c835911962d5c77a48cb86b202e40868ef5119603346ad48cba51a3a0a1acc0b9021a0d6458c91510f7702045378e4709722c6a1acc0b9021a1eec46580cd11ae12e44a483592a45232e06688498072149474047bb817204346ac869d09ea1bce01c80b705ae12e4379435983fe318a05cc10d01721eec040806d17023014708822b06b11eee08680b908a61254354c4b92425117602f80bf8972491205cc10d017e02e46028d131c22383455084d9019a37846f8915524d102e605c8eed18de356c0668aa11d065b9472440b988ba033402f864d1a522a848aa80b88c9b00e42928e7e88bb01b404080b317ca03447bc822b10961174693452589720f7a05fc06d021a02fc6028d131c2208c41accf79169e378205fc4b500da02fc6378d5b046239249358285819a3a0a05fc285019a00e425a83df00da11cc02f80a1185608c47bc8e31027a212c06a854f2ae23d247a380be850b00e425a83df00da11cc02f80a117ca34dc7bc884b1e923d1c1158d2701aa153c0ff9571017f1eec0bb80bf0c72424a115cf8725fa206c1c68524821b08ac670810d045633a2118c81b25f61934292410d845604346718285046208ac2278cb109aa029490f8ccf19ca058425985e1185a20fc8a7891514e10a16118822b021a01b467180a508e632c4673828519ca05841ac4285979e55ec42588551e8e1f7c8ef8731197e10ac02b423184560434671822b196208c4115828519ca12cc2f0869d234602dc4298735204e26043338639229e0d9c0d08cbe850b113c118c22b021a338c1158cb1046208ac14245b781aa06540f785b6850b010c0358ce709661784245884b1e9248a40668cce84633264115c2311dca0434118822b019e39f2115c2851dbe232c424806b09aa089c3548e0b1dc24cb401d82370fba1f543ed92191c86409c44488571ee607b42ae869d0b6216cc05b851f0ed208ac25348cb9dbe113c424c06b0c83382c15fc4231dc50a160658d548463) (ReplayFast.packedGroup 6 0x2d040d2850687f7015405b8f8f037a037410490c12bc2472c3c1876300ae3ee40dd84a886cb5b3457e8ea683eb1a7434d833b1dca01141b283fb1dbe39f467080b71dc212dc97881b10b7e00cc39a87dd03ea493c8c190270c3e315a1fdc33b1dbe114c022833b06ca39f46708b111c850d96022833b0d363b9434e80b30082139c76f8365016639f405b83310b7e2644197805686cb0cec34d869d016601042738ee086771a6c022804101660cec1b280cf03b23bbc07383fa86cb0114020833b17021a6c77780b30d361a741b284e789ce133a204d0cd098a2cda19dc33b0082011434d80cf0d3a10240ac84b32af622dc90e884b0dde064c7a4885711e24ae49df81ed0a3e096c51c854086770cec2b6cb81008913e605280d089d7392c74284ef1df90cee0228041067602cc020869b0d3a139c022803f016e056c7428ef70966486c0d885bf1506392c0e3843889cf143440094eb0d6a55747d486df11ba146a19dc69d099e1a6c03584d5007e056c7428ef700563bf20adc4b302ba02cc19d92130326056c08944cf82ba0124286955d28ee3ee4273811a823b489408e442f99c6501c7544225835e210a0ecc50d0c6e0894b5b81d9099110266749407112e3abc1128ef7034a06ec4a58e4a844b0564a2f822487f7029467184b91ef2501c42a84eb1d510fd677e8ef719d221e4742437b9dd639fc67189451dd90d962f08e7f02ba0124775934703621f548c28f4709da150c7dc811b01a60374aef8e4486771bbcab7433389aa01ac7fa43319cfa390c11b8ee085bb06c419942b385f23aa2146ceeb1c8a57c47764221807e4c1c71d8eab04ea3ab20a6c1dd10e208843a5411d82ba012428695d72ab90116020804502b20474a8e814d03f334a4a5b91410c12144c0fc855b00da1b220fcd2a70036008c0ac852b0a823f948b182491f7204520a6c69b008a053406780cd1932355406785a5193a5b2c0fc414d823a011402081590d361a740a6852b296e450495385411c66144c7dd8fb92479053634e869b0082011408e86371f1e033c066814d193235546ac8d5704ca3574b6f84b504721784429884b204e502433382f30569053634e869b00da0104022811d0c6e033c066815903a223c41a7814d05ba0acc5f3828c8567056436880d32a7a13b464e826d014200e46ab84d5096a4644244884b10aa215c3e986bb0566135442b83f51e920cc47a692b901124dd42178121072615b216ec041029a0d3c0e88bbf051b2ecc4c182fd0eba118420e411d823a011434d81fa823b01140668d55023a195402280cf019a0a34188936d08e20b6cb6585a515b10a3608e8655008a01040668159044a091c6ad8041019a19546ac8055047221447b9869d0de602dc27685171f622d32123c0cd019e3262112c1d32cfe1434abc835507861a743af411d808a03346aa80450caa033c066811d08e20b6cb6585a515e212e464c41f98dee355a0ecc1592cfe1434afd81f8823b011402081d1019e05640599391029a1b44014833b09f25394112831d0f260e0c12d40db82b21b4419d8023029a0d3c9c881d111e2033c69484af16463eec1c1890f04b6406416e40458d36011473e80451dca011408e80db07f60104958805703b23b8208ec04501b639f4772811d07f6390c7718057048e3b84a06887b10f9091e02b81990082013c28681db0b1a032c6708bdd01a62cd4596411d9cfa3b9402080b30196091c1fd8c5918aa3b8c6708ee11332015a06dc0451aa902be28686b4808b1a6c06d8041008a02bc146805f023a3abc2f282cf06a712e4378411da562047459c80570562076639e869d043504762f08389072a013c0ec811d16720b940f792cd052e3aa2172c2971c750ac614b8eaa851b133c020421b8ec611b405b8347218d02be0658ce900824ac406580b3072a133c1fd81a7009e333c6728cbf19b2015c0f780470436338c29584ad004a04bc057421b89663dc208ed51d0a5612b48a08d2900da008c30486c90a260d4c08e40638562510c1ea40458166011404080d0808b357406d806308e25b2c2278c9925521a7469b80451aae02dc2df84b3170901166a680450c7d018e06d8063008202cc02a844f1932057414681e721ce1a742368265025e08a469b412fa70204bc10d428d86ca0102031c0db0082157422980631946350c6b992a91ad612cca04869d109635fc8d285bf1a9e0a3421c40639a6e010406d855d05ca5b2c238806326da0c4434e846d068e2c52172c0db00823264036855d20a20374a8e815d2a8e0e1a06dc69b01b60dec1728041166a2ce2172c37b01b601040598409043a1bfc3568041166a11c417246ff8082232c59a863da9ae1f943e8805f09723db4757440986f6036c02081c501ba18f420486ad852e2cd476644098812036c1bd80410166091c0e280dd0c7a3b5c0408ef5036641c423882db0bc203b4526463d8082013c02f94d70fc61f9442687d109724aca204c37b07f72ccc02042e581da020416d82e514b22ac21bdcd371ab6036ca6b87e3109a08e21acc473226108e67bc8d5c81b71a6c11c80db0196333c0658ce906b2032c0208ce519ce32fc0cd8b3300ae2eb4a064359819633a402080b301960714027896301fa15145738ce717922f342dd81f720ee015c1fd8067110e203c0a340db8472326406d84fa865f)) (q (ReplayFast.packedGroup 6 0x308c28784ff00da07d42198069008201b405980d1184613fc28781f507123dfc029914503fa1a748c590970ba60c0c09782eb00ff5c9418e852d026201fc2e041f58aba41441c34149808201a4036914522164aa4065910d09fe143c6b38d1b17d20e1c69681490b6d00162a581b10b7e1cd4ac4918310fa00147a395de829b07b442140db896e0362034c041228a01a406d81f5149e05340fac069014a01048a280db016605bc0d481b11c1d036e06d8e8300d202cc05281f501a1088639a80b683eb07d406d804100d21a748a2910b09da37c42a393530b7202da0fac0db029b02cc0208069014a05bc74040db829a036c03480a501660344020869d228a442c34d84ed09fe143c0fa8e2b1e56324c64885bf212e12ec9a941f5808245140fa932d1c2107d6020910b09da1a740d0c7db1ee64a8405b414d81b601a40598041014a05bc77a40db80d2010426c80db2d6a13b488590e9006200ac97783270fa9036e059804100d202940b7914501b6383c01d842300164fbc72340db80d20104b4e80db0d363bda06dc1f709b2010425488430156256c3ea8f49245201747758ce51a52442cb1284ff0a1e354c644909880d301048a280db03ea064c0a694b9019653c40348e31044206846f842219d3a37dc669829907ed01a67408df1037201a20fac0db029a3a0c020914503ea032c718869d0442335c5e58dfc844301048a281f51c6252e40658221027a090c43e8c2309da313c122869b179637ea122c69b19a9090e7a48f4722c24ef465642219d3a37dc5e58cd283eb3a0c34e80b703ea1a6c74241f5808252e461184ff0a1e3a042a381f503961cd40368c2b212e0cd42b089b31ce2011c26e41f5808252e47408f7f0bb653c41798c16829b34dc06dc041228a02cc0a680db02ae52e406581f5035a066c6f041f583ea064ca7882211bd206641818e1a84430ce472341f5996e06546634157a28a05bc2e240db829a01048a280db02ae032c0fa8b2919cd07d602080cb0695055e06d8b6b1ab6010488584ed02ad036e0a680410d3a451406d94b9019607d467f8e63067238920facce503f238a419c8e6882df443406840db8166036c068414d80824514b4e814d02de07d40d681b3083e34720facd7119be107a0b7c0b3029a064c0b780412d3a1a748a281f5035a06cc1ab80cb18463dfc27684ff044241dc76c8c07133d088665894d70fc621fc627973283eb0534020969d1ab2010406581f70d3a451467294d70fce203483b834703ea38a40d58edc83eb16f40fa8242829b0534110839f1ab6010434e9145048a1a6c77e42458082308c27680b70b7e4a84443880f19ce41dc1a38245028238421cfc04116d60d2e61184ed230e49c443e8327a9764dda110c2210196356a110c041221613b40a680cb02af16ec2a392710aea01ac43e94bb1aad0536020969d029a3bd4020869d228a055c83b834719ca07dca6b81f90fce38a440693c083f307dc26c85bd157a07d60a08e0e82af07dc26c8d1b1aee327c2de814115790536065804101b7120c30e4045a5721f8c3fe921b032e51e2020c04103ea05340ac815701b60fec06d8ee3044201140fc803300be02cc020814d0d36076406d8ee104ea390a110c1f9008205340fa869b008a036c6948159014a06f41a5820900da2a7491b89070faa1404289836d1e92425c19383111dc64724a5a831303da268c4d041f9829a033c67080db808205340ac81f501b6055ea8e81f8828b4aa402a81450a560564b4c9141254e1504acc85131f76055c80f870b073e429448040db808a05340fa80410d36118428380db0442017c01f8e4b04ea3bf2110c0b30d36076477b40db8442010402281f5029a02cc34d84610a0e12e42f09213107e069406d82e48443010402281f5029a02cc34d81d908c2141c02f8e471dea4ef41c887e300ae1f5c06d82208a0f1a6c6948159037a08241a5806d120e0db41939387246e13b46a44461808201140fa814d08c202cc34d81d9019e139e6738cbf10463392230c69b019e139c674434b82b208240de806d1a52241c1b683271646033c0ab84610696046416d934f0755139e0ac8209037a34a4067806d120e0db41938cd9260a13b47d881190a860d2c4af429ba9aa0e3c36b829a89530be437784811d5505360a6856c85b31c1c9e9414d829a0b641fdc69b1dc90b660a681f52bf2147c02092a9008a029405984a912160b64377894d0faa3d1c27383fb1d2638c41c88e8a89cf58140ae80490a1a1a749ef8fb9223647cc08d94a30326034c2a281711c850b660a68e7d008207d46a98d292bf214a416c851f25520fec02244a9a552200473e83fb9dc20d962be8ee2867702cc10e846d04510b668b3874b10e105360fa8045029a1a6c5b1414d808201140fa814d2872180cb0282cb164634a46a9815d00da1a2c16c89d102261f742f087c3230a18c4276870327bd0b6606e833519121c24aa382d88467211c740414d816657e429496051a5250e46a9815d00924aa4286880122ce1a749ef86910d1e08740a68fb928de446c1d4846d0dde47cc08d94a3120e4e9c0c980d30a8a11243ea83ad1e8e05d471883470466169c72441f586763b7c022833b03ea033c05980410d3607640ac806b09aa089c34e869b1dca01040738c5918aa338477084b70066193c1b283fb1c86) (q (ReplayFast.packedGroup 6 0x25e424a433f955655ea195c0cf090601046754327892a13b44c442af807a091a12fc1bb1545091e17c85e3158a02b2121c7f305e64e3a0fdc7d10fe24a5a03ac055074201d418d416badf2090c1b182208293178c1678281000e021c12f833f1ea62bd203fc4d903ee0abca6b4069adf201643279663217e0cac3958d2921d213844d94005808200148a2869b019a01b4034807f03f605240b58699072a091c190ceaf1dde0f6c25b820e848f001434d8069048b033c674416b8d361a748a2815109da05aa110c64f069507ee03f806900820014036869b0d3a451402c90e121d217d42f684ed029205ac0a5841482d73bf405b896f1c250526002869b00d207ea03fc0690082001434d807f02923bda0abc9b927b90526284824502a101fe0348041000a01b4066869b019e451402c90fb21c243a46b98e271a02323c2fa85ed09fe1b24b7c8389191226ec79240698082001403680cd228a052434c81570c9e5be41ca854500d201fc0b5805f0066088417982f9056638ec1ed8dff08ea0354b41913f0faa1a4c1e5422180fe01a4020800502ae033c34e9145073e1f743ea9027048e0884333424780820524327800502ae052c03686990bb63d3c249850f082a176434783cb13d505ae03f806900825be42a28149072a055c00280cf228a1b94325873507760e7c3ee87db204e3dcc0b5866680ff010400280cd0292055c06782db048a01a42d2807f00da1a6434d869d0642143c54a82468643010400280cd0292055c06782db048a01a42d2807f00da1a641c4869b0d3a124c7f0824785ae355c25b8af680d30104b7c854502920e54002824502ae03348a28e0f1ab200ec24a80a70faa091c1938e470ae2017c050832100d24b8a193c041228a0014066806d02921a640ab82451ab2383c01d8395092a029c3ea864f0296176c7608f4f09260f2c28797230829091e0208005019e052467282458d361424a75925508fe124c37382490a35055e00280410292052c036805921c21a8c874414b9c2e0934aa14149800a010434d814902ae193cb7c815109fe14241b1814b05e61bbc12282ee8297001402091450d3a033c0a481572df20544276814b048e1a6c1b185090a1e2a5416d80cd073e1f6c7b98326848f091c1ddc2f919b10d8e7a7826b22850c9e21290d7064e02da1a5c2eb20b20c441dd83b921e90c9e2768c4f01da0c9a123c39f0fb63dcc1b180b682970104002815702a214240a4857107ee0104002815702a214240a4869b0d3a45140a585db0922450c19093f30ba6278a0a5c14907ee414c3ea8005019e01040ab81510a1219bc34e869b0a1e2a5427f96f90a8a0b6c0668f4f084a435c0a583210626091a0a5c14b0bc63b2a0a5c14b0cae0d2c4a3878d12a50fde00280cf0082055c0a8850919c90546327806d019a1a6c34e90e9004e07a400f816302a2094c9d2824305d641642c683fd06210e7e983866486c725f46278cb886972a5c9118ec683d343a424985430a7a006c49e86e11fce448c1b684af0a61055e0a48041000a01b4067869d228a016487d90e121d2176c2fa85ed09da13fcb7c81570dde0c74189832103d232c44be80b686434b8c25e83b2863b193c9c697010e9d07a65eb8cb719fe32248fd8cc68293010434e80050d36052406681e9019e0b6c2d2864f2df20c74190850f152a45141b1849122864fcc2e989e10d260d2a1b1c0410d3a001434d8149019a07a406782db0b4a193cb7c831d0642143c54a8f4f084a435c1a5c0b7064f1cd40a5cb0b161a2c040a5879515dd0c868748493003e19b449e8fe10ac624640e0818127390c7600280cd02923562123d6f91e9e2b6482c8311048b0eec1dc856284875be432790e90926007c336893d05d64164ab4856283d30524020800500da033434d80cf0d3a4514059805921c243a42fa85ed09fe3264b7c826502ae126412181e90df61bf45f58bed06c616e447741e980da1a6c8c58c890e5620940f482b5207a438c190831d0d2221ac976825b02962912121cbe91ae2346c6b18c89053234b20abcbb30902158a0a4c041000a0334067869d228a02cc28490fb21d20b6c2d2801f1a261a6c28484930cda01b40a4936d1f8e0c448f0858d15ae2b4c129874082931424249802729821a6c60f81d70eb22eac2e7842513c20c7497685430a7a28e4413407f848e0012034c31309862cf2022c1b70e6a1a92002c041016601a403f80a5228a1a740b780d10d36442c03684ed09fe143c0fa8157000a3a147188e810a9637c405b932d0e6a21ba002c04100d201b403f80a501660344885850f09fe07d4219909702de4514276869b26ba1a7402280051cbe38841278f1c800b39144f68005016d011605b83350a8a01146f0873b1c8d01160f7804480ff01a402080b3029215948a2869d00da090c06881fd00a6308c7bf838909fe143c0fa8433212e462c9f9807e825f384c67483391c9501fe2e9812f00fe0bac34b87f72111090e0658d3700d2032c0a48041228a442c27f806d0a1e07d49548d57034f01ac26a8d272cae344a0a4c041016605240d380d129723a020d3c0cb221a284a0a4c04100d201b434e91450166052406881fd2972308c1c484ff0a1e07d42198ba305b619bc122824308da0d1c0f28a4315d212dc0d342459c3e397419c8cf88487010403480b301a2) (ReplayFast.packedGroup 6 0x9f40368699029600141648093ac7a156c95e84931e9e462cb438fab01250b26002827d095201b434c814b082a03ac05c80e7014a028416485450ab61244534932d0faa0c84b7d87c51d510b2613e80050d4212a403686990296105426d80eb0172020407380a50b6651c43b487ab0eea124453482db265a1f743ea88af1e923ffc19083130c761a0c301928521d2150c00d801f05924bb2254c06d0d32052c99e855d0a4e14b471a86a10f56101400e905504a64a142a14405892e279c87443bd84fa01b40a5841501d6064c0db8495036a1fb499e836700ae0ef42938701135629a213ec27d08090d2e06a8ffd227a1efa049c06d0696024a248c0592de5105607580051df2001413e80b9082a124428f933d265a1f547a487d900be3bc47268f4d062612a2248c00504fa02e499687d5082a215c2488ef08953135423a8f470076028406a854b1ffa0eb43df947f1055124626a894e882b01b434c8ee684fb124425484db090603ac05c8081014a12e48d7827d06261052254c0eb0172126626d803b097246bc13e8ef70626323490982f314be1bba248c0eb000a02e4b858ef8880b00142028ee701d602e426d8fff0fc61f5c4b64405800a02e418984050d3e19248ba8367092a118426d8ea72c66210c76f81ed0a5651042da9291051511860028ee6880b001418980eb01723b944b687dd0faa22bc7a38ee1036e118491592a70a5600942028e5b1ffa45841d681ed2ce9101626d863b080a210a230c00501d602e44b687d510ae3b9c124d4af1dbd03ae075855120a201b400282490a1613f41d34249a4aa53ac124825328c21a342a143f78aa2142487d849329d61b9c1e8d69f066903ae1fb80051dfe03ac87d83d107ee02e477696331d5903ae07583f71dc50f461e880051a5211fc07583f71dc63bfc87d8bfd1d590f460028d2908fe01b407583f71dc63bf42848493084a26da075c00501d634a423f846107ee02e40408eff1dfa136c54384b907a23ab223fc06d119e4504a24847f041a218cacc40eb88c20fdc05c80eb1dde0e6c77640eb88e6017c05084d5096a120413e8efd22ea0e7c756926d249e23340759210890312d475944618caa0fdc00280b901421184350847f09723bfc90984db0326285a23fc8cf289214ac126901488c3195400284610aa2493454e94910d41118677f917f1dd90fde23f846125fa13f42858f870e5e5304b2a8005017200ec7738c5b090247945ec8edf096e0fda240cc5b1dca298c31d8ea7206a25e4377447f88c24bf427680b908fe518c02b81b50c8511fe2308f87000a1a84335881a88c302e458c849508c213b428486431c85118624a80b9163211fc93687d508c23d248e48313010202cc7258f9b14e62982230c0b9092a11fc93687df08e6001458c8e4d08c2441c2cc447f800a02e458c8e4d014a120432a847f1c861cbc87d90e90b0a555c188801f056912060368e4b1c86470424990e91c7626dcb1986a71c8911fe00280b91632393423f8e4321f6124c71d8e4b0bb60be4552863b2cb511fe05c8b191c96118605c849524da1f7c23980051632393401d863b0b3215142c381d7085f1bbc81a44258a52154cad9441f8aa253ac4f28334882f42845ec410b8772552408544159f360cda139c081073e225c7cd842e81d71f543ec82730fa203aa1fbc4db01723b7ca22963310be3a9c3f591c287a345d413ec03b1ffe1f843f187d7109a57cc93640b9819e02e4195424584fa300400340b981720914086c69f016d02e61e88679021a02e412280e70f120fdc189966f1f362f3c02b8ce319b20d04302809319ce249c3b58ce50a12124c547943723c22d2a049c64901250fde05c805707a219e41228649021a02e40368bcf19c618141fb8ce7012715643de80930a1e124a1fbc245021a470466c84db124e1dac6728689298222a465f87fd23bd0f46122869f016e09140868679020e14ac8e080b900ae043401d81b519b2339c17a8a2d124e32fca608ce4821b043467040b9821a33841228d6507a22f3c6728493000a039c05981b7265a1f547a486492cca1c4c1a5839515760c4c7a680b887a3091400291c1179e039c059826886bb06dc3674269acca0c1432484ff069609a48c5927b182609ac5704269860a1924287874907a2105c1348b2706b90e5687489a709250d2e1828649297a246c2ff4245800a09140678cea848b0914067834b072a33921e5cbb313650d2e086803b19d23384a6090fb092a0d2a1cac10d19c20e5437782f900da2f3c0b08cd8872b18ec0db803b117a176c870834b848e3362195c00519d50586870805917665bc2086c0cf072a33941a5810d0656029407381610796120c02080b30966338c38988ff254e139a086c0cf072a04321e5c4f50906010405983cb11ee58442f284b319b20d8c67143cb8906010407380b30ffe33644a08f9b003625a42578ce326ee0e865ea84b30c490e561a58395073f12540da859a872b49b43ea8f470696033c324839b19ce477c40d8cbe8697033c1958ce906961bbc02b81b52c9d0d2e0678ce9179e0e543ea9307265a49b41a58cd8872b033c674832b0c762f3c03684db08e602847a4882b0a8a0e54673915117f6339465f81d72b4e25ca1cacce90c7601b426d8a712d4a33940eb90a313f50d8e7cd830112d21164257434b99ca)))) (q (q (ReplayFast.packedGroup 6 0x9e433e8e7084f301ac0a980b922ee39f2127c24f02a6176c13c834b051a02e41bd8e81073e537a1bdc0b91cf90d2e05c92011cf90a3605c8279051a39f417dc33f1d0909e605c910b221a1bb413c8e81221613fc0358475017200ec050932d0faa1f647a48f471e9a0c4c146806d18563a1431d90a1069652c471883671d050a36002827d81723a1a13cc5db238213b400280b901ce02cc7388c2b04f209a402b424f8172054c73f41b590ca3d2426d81b4848b18ec17d8f5c82cb13f482e415382a6059476f8165051a093c122815300d6136c0d4803b01ce3b8497792190faa07b442b86410aba16c428f8605094d059614684db049e06a405c803b014a02cc1bd806b02ca244c1e0416586f601ac14684db049e09140d4803b04fa1004977802b24321f743ea87db03da409c7a48f731e9a01b4637831302ca03ac77e83e109222712200c06b08463bd213ec37b00d60914200806d1dea33949148f4b04f910061bd806b051a136c01d92ef00561f5442b840119cd0dee12782450172105424c842d06f512661228eea885b442c276824f082a5ad4776441581720294059814d0aba4144068806d20ce279c885428d800a3bc41468005049e054c773803b25de1f547a492b903da1354035802b0172029405983c11dfd0f86885966123161cf41f0908887830d9c2ae954301a201b42d9906722161c8c1dec5d123150a3600282451df1093e002824500760a342fe828d000a093c726428d82a606a405c803b014a02cc26d828d049e01b47228e43183601ac0158e49071203443fa849120ce392c71d85db2c0d0a361228e47048a00ec90d8eea848b0014122815301720294059828d02de3b7a146c0b9014a02cc035842302de3b8a122c551066a414412280b700da054c05c803b014a02cc0b784351dbe3b9c173921b1dca390c1cc8057039e04b2122c06d02a602e401d80a50166091490d828d0aa241440b789f11c860e2485183a71fc64172146c24500d6054c05c80e7014a02cc0b78640848b054c76f910d21f60fdc9bb869f1d523bb43bd8eee82a7120c020902b0fba409c0368245051a3bc463081530aa2080434f8eef0bc256b41c490a30e5e3f8ca7542e7885a4792100c39b0d41054e81587d51e92120c020828d1de209147a387dd102e409c0d480e71dda139421192d90aae00341898201016e24bc2de876b00ae054c0e78c83153d08061898ef128c6015c1008ea91f363bbc3778f76851b091481587d510ae120c020806b084601ac5ea84b31639091681587d5048a215c035848300820a345ea8ef8851b1dcc122c2451dd62d5c7774245848a40ac3ea885712120a34775824f1dda295c722428da0561f547a4858f03ee4ae42814245a0561f6c7b987d51e92120c020824503ee4e2c17342458906010477f86490906010401d824506ce486c72642458c920e6c1b38e61049e3c7a101c0b9092a4d7c718420185ea179496941b58b76151c0fb8997181e4b620c6c1a90076283a0a6c4ff20b905263ec87f10fba205c16782f5068209120a1d141254e5af41c5410ba882490419294bd030229d2075c6af0d7e0f0449840b9817205340a180051dfe13640758ef9265a1f547a48fff06261f6c7b987d90fa21f7440b81b71086080c10081ed1632393463e8c7900be089c01d810b00ae226405b869f1e06454439e82fb1dce52fc276814921d201647584143828606d405c84db265a1f547a48fff06261f6c7b988570fba20f40db884303da05340758005077a10040c694af05191006a578eec85630ac405b43bd816e510435082b1a97a0c1402b889905610c96a20828b0d410ac605b81b701ce0f1455687391dfa3e6c1458ead154e160a0a1c1b50172136c99687d51e923ffc18981b7108607b4036814d01d600ec0a182b102163b5c98983218d3e3bf2158c4db265a1f547a48fff0626215c7a381b7108639247fe83ad05610b262398598856331bc00280b3295e3bb434f944109323bf4178951117fa194c2488eac828706d405c932d0faa3d2426d81b7108601b40a680eb007602cc58c814313a61a7c725849926262ff4a88805702c2230a0a1c1b50172136c99687d51e923ffc18981b7108607b401d810b00ae4c4c34f80b9036a136c0db884304024cb43ea8857028652bc77741438f120ac40da8c7118ee31d405c84db265a1f547a48fff062606dc42181ed0216015c18a87d90fe21f7440b822700da03ac0028081014a510424c8ee5020e095c29482c913664ea4757831105b6100416781430c022b52164c6af0d6d0ac60da8c770172136c99687d51e923ffc18981b7108607b4085806d01d60014052944109323b94192808127523abc18882db059e28ea0c6c0b7113216e43b58057038206343bf8a9e836b136c05c82c9201607b47ff8313029a03ac77a8b191c8e042c1588ef7153a1bbc3ee9027036a3ddc77041b58172136c1648fff062603ac80581ed029a3bd458c8e470216015c1588ef70dde06d477b8a69298e2b22158c05701023e6c7558811100a0d043ee87d9102e1fc41588ee10cde0912164c0b3017203ac3f187d705923b848fb805724da125400280e70e261262164c7e30fae01b40a680eb017209f677a8c671632391ca7f81b500ae09f477b8aa502c23aaa13ecc67000a02cc471414d8172105426d83bd029a) (q (ReplayFast.packedGroup 6 0x25e0a982511dce054c07d809d029206a4a1c80730172039c05280b3012e042c34f86b10baa173c5ec821d11f602542a18a39045211540f040fb82a609440108ee501eb2ff4753409d813a0084755809d1df20274416809d02a64aa4afc851f0d3e0f0204ec14902a657e428f857d25520084756814902a64aa4128898502a657e428f836480df136c77a83a5016d008600281490352054ca1c86bd288201bc025807311ca57e405c80e7014a02cc47d802f0042175434a964d1e620dac1bb809d2b3204ec29b82790d4203d42fb88310d5e08b49dd84690f7103d601d826304864962010c1532bf251040258073005e039c47d8149035201bc0109439279a0d9c5ec817f030e060c07a80fb1e620b54358818d026e3f9c29b87b7045106360a98251029257e428f8f1b0afa3c6209bc1490042039c09b8a050bc23ca209bc1a903ee28d45178627146d03ee968888e81eb054ca1c8f7b0e9d01be0a980b328724704020896a8043054ca1c80b30cf225ac0a992a902a657e446a80e704ca012c09b8679004221b4851818c8043054c33c81492bf2147c037857d11aa094407381311dc240ac3ea8f4925b23bdc18993bb0dde0082037c1530cf2094477181492056054c0d484db0fba22bca1c860300e62394afc80e700da2354098806f1dfa18ec34283132776026e377964e8043054ca1c86bd029240ac3ec87f10faa012c03988e52bf202cc2978097021600842e7813b013a093ca7b8223297613d44ae8153287217540a481a9017200ec05280b32882012c03980e711aa482c47d80d305fa0efc07d908703d63b5c53683d3152100860258153021650e42e78073288205240d4803b00420bcc153833d10ee03d2010c03b02a605240d4810b2872173c30680210d8e51041cf8d29015a1f5404d824f0466100477042338096054c03982330445093e025815302161ac436280972bde1a7c1f0423390ee093a111c1a902a602e4119806f2c9e3bda101c7f91dc5008602580732882170c15192590041042e0a4815328820afc101943910e60634085902b0fb63dcc3ee883d0a3e088c34f82b10783052481587d510ca136c05b8c451de90e960fb8c24844740ac3ea81531dee52ec77e410b831a054c10194390c2621cc798810b029218ec0a9807320561f643f881a90076039c111804b013a04ec89788fb2776496437785db1179088e32a85e117064804416418d82a6080ca1c86bd0292042c81587df08e60afc29480971a52063432a85990d4215141b8418d82a6080ca1c86bd057e14a404b839f1a52063411183f10d42155c1b8c3a513e21b22111c149073a1d542c28a850a8a39240f788c4831b080c0a994390c06052481587d510ca1f7445782bf0a3e136c0c6869f142a02dc262859e831b080c0a994390d7a0afc294839f07e21a842ab89f11435042e1cf810b0446054c0a4818d095e40ac05c83c10d7a1f547a382bf0a52025c3508ee306e2286c3a68a84878305241cf902b0faa054c1e08401a9763b8a1e0c39f1dc106360a9805d00e6063215fd2810959088e0a9869f057e0174257861306ee1e141be80b30172088c1cf81491dc650f405b42bf873e0afc0a4418d884633d2085c39f0292039c02f845d0c81025e0a4839f012e13b402f80e70c8206a4321409782a6136c0a480e7012e57e425684ab0036017403e818d0c2659349f98bd90846332204bc1530a5214bc29a85330782054c05c80b3014a0344a1c806d0d3e0e7c69481490352039c04b88730c260dac1bb822308de08a4085850b0739025ea1c80730d6217542e7851d17b24f3447d857f012e223a1e0c1530a520f0428583e182a601b41cf8d290172029405980d1082e0f841f8c0b909d63b921f0c1530292039c31d9223161e2d6475343c182a614bc29985350a5213b41cf81490352039cb908aaf0a3a1abc35883c119c2277467443c18d42054ca208149035202e407380a5016650e43098f3110e60dac1bb822d07ba088c3dc84690782078c44743c1a8ba101c1f882e8873f054c05c80a5016609e21bdc37b144e18ac506437b8c4e18b4505427d8b7a100a13cc25101a105260a4820381722e020a4c149017239c40a9827928721af4afc852f0a5201cc9548d2904fa02e4073804b1d06080c1898f9b11aa23ec350886d17b227c485042038c06136c0a9803b04062f6431c85d525321a140c9916d1151080e05c8e3101aa080a13cc15304a20dec0a480b91ce2054c95480b9073e1a0413c439f8096054c03980e711f509e60a994390d7a34a405c806f1d09093e01d81b7235105260a9824f04a2052413c424f82a602e412792a91511093e12780b91d0e2ff4742424f82921a7c3248153017202cc6678e7d1d0602dc57280570ffe45cc8fd8e8117b238c20a4c0b9280e39f405c8153020e05247188b190a563a0a0a4c15304fa2ff41278149265a2f4405c8e80829309f45fe824f01ce02cc0a4834b8e26015a127c0b91d09054e05c8153049e0bee0028e8684e7001474d424f8172054c73f834b09b6093c0a980b9295e58cc42f8e711d021fac87d8fff1cfa0c4c13982fa8697093c0a980b9265a1f5442b94af1cfd093e0a9824f04f302e4667424f82a6093c13c80b920ce0a360208e8684f3093c8338153017209e473e82fb1cfd09e612790670082054c05c80b31cfe) (ReplayFast.packedGroup 6 0xa9c70782b10382552c9dd83b905fa43044198925099a42840c7835111f90ac601982a9a626015a153cc0500da530497e89791c1613b428584fd0dde4de485084b517b2383213cc02b01c200845fe8e1281c3054c01586790042029405980e1228a47046f08e111bfe0a9c707871300ae249c08642639c86382cb5c8ee081c300ac33c80b304f2038415896b9170206f41318ef505aa06ec1548ed685ab31b45c08227010602e401584db24da1f5c25c822484c709e407082b101ba5ae4015867901660b541318a6e85ab2e0407082b1037a00ac33c80b316aa06ec93687db1ee60b0eaf5810c8563038405c802b016613e425c82270042300c041803309b619e405982250fae2134053940b09da4bf470781bb06950896019805f00421f3c3f196c081c30ac40a980b90056136c33c80571c920384718813d0449038660c80211bc2020c0598227097203847238ab5099503860528c5101c10ac60a980b9005619e401080b31bc2248c172427982a6390c05c80330056136c010827901520ecc3ed83131ee6188470596b900ae3b8c770858b021909e605c80330056136c13c80a70faa3d247ff83130c4245d4b46427984f2064c015867901660aa213cc0a5140e0084705802b0cf202cc13c42a7a98205ba151c9930e5909e606e826380aa08b67cd826511ea00bc161832882a7054c1168ed7034602e401584db004238448a28ee324da1f547a48fff04c63bf48ba8275950e3ab2131c22d0172054c76b81a3004238448a286a91dc508b60a980b900424ef43f187d7153a098c1168e1304cf4514772422d8172054c13193bd0fc61ff43eb854f03fe008402b81a3045a05cc1d68c331bfe45147534263a77a1f8c3eb814924d9093e0f7884282a7098c05c802b02a61f547a48937277a1f7c33c80210166099c7088e8318da31a42a591451dc611cc09b85991dda093c77e42638056136c05c81530faa3d2480581ed126e4ef40108e111d0657f462e4153817200ccb41802102a6383c5c0815903a245140a980b900665a0c02f802b0cf202cc7708ef508e6414c13192cf05e654ac36886390052482a133d3bd1de9098e8a28a6e8467385c3644153814a02cc068802103ae054c87d95fd0466384c3ad967b061659ac2c484fd0aaa4cbc602941c846702e402f802b004218ec70889f71c15054e0eb80b90466054c837423380be00846ff8aa51c2635948e38e0a845b0bd40d196948447151c5e340b999ce08b466780b919c608cc67481830f3e1a7c111802b0cf202cc127826308b20bcc02b80b722e63392131c0b3005619e40c1824f248251043cf869f02b2088c01f84af095a14a41318f9b064a52f439582f30ac64e9c0de87d9246e213c276848f0bca3362131d47310e60824290424fa48251043cf81d111fe0aa418284af0a4221cca5e4243a8e612ba119c0211962339c01582230466143412181592cfe55e42a187b11f71090e1168cce846708b431d803f09b602846678ce506b25c4c3ef93a7260e32fc37786d919b108b61138b80817302e4111c183031b451467040b9805602e40c4c33f19d102e605c8ce1030601ac015917717aa12cc42c884d0b56176c33c80b3159a33620c1c021196102e60109145196100ae002802b1df2001405c850d01665ae40c18b8102b2074cb3f95790992150c1e186eb156a1ec43af4183800a02e405281dd20de2dac0a9c8710eb214340ee92f702b259fc9cc9395081d05260d1805682031d6c438402b800a008470a800502923934195800502160404773802b02a63c0c9838eb082a71f644278f791e0500ae19580050216054c773805f09b200cc0158e8702ff01540de86d91fba05fc28c926c82ff03740de815926d20d34aa386d9041201543ea8f49296a07b47c6825b1c2e0624235956d04ce1edc916890c8203042c0028ee702920014726817f0d3e0cac02f815309b200cc0158005016603740808055225e060c0ac81bd04124da4036834d1205060e02a85471d4616e44888e8f038e0c2c4b1410180be1364019802b0202471c73c410188e6151c26c85650142510408081ed2016138c3f182f3105e18e49e6818505dd04060de806d02b20374694869f1f1a2474a55825b099a158408095e10232006c2768513095e2b0430685cf070645ac33b82f31a9105fe195805f02a61364019802b0292042c002802102fe3c54730893f04e6060c8e38ec4830f07b4271418382b202cc02a86d11f623c4427681bb130e46120bfc32b02a60524085800502fe3b9c25a8055156d05fe773805f02fe471c71f417f896a017c26c8033005631e405994071cf2312c0de80e103760aa475c4153800a3bfa0a4c32b000a00cc02f82751dfd04de01996830fb21f443ea8f490042135438d82371f5a55ca085c005228a02e670a8021814a02cc05c802101a103ee97781b50fa90276953801b228214ac69486bd057e56649f9904727a500860028020812f136c0fb8c37016d00860a992a90042042c758810b01f63c0c085809d0292025c81587dd204e06a42f082f90cce4c1445e872f09da131454288b91c99042e0a9809d01f6052404b8251004250e408585d517b20fc45fe8b5881f7054c0a48097013a06a4a1c80730172039c05280b30d3e03ec08585d517b223ec572809503c20cea07dceff016e13bc497859b1c99))) (q (ReplayFast.packedGroup 6 0x14ac0ac8541232a5a642768d290906029435e901f009601eca038ece80f74c14758404b8a5605642a09699254e01ec03e8145247a0834088953b1f7101060008b808053008470a80291de23a1c000802b1f1e31e477c8c7d026e3932014c0010056120431b8272800f00fc50740018002012c014800700d6120c02080211c2a45dc6ff40078052033c00380010906010401080b31be23834954869f1c2202dc4978ae500ad00a601480070c92033c000803f0906010407180dd1de239fc77584db268e03ec3ea8eed1e923d1c1b389ee81c70574024850d0d3e038caf7960528721ac479840dda5525814a1c9241161214847984029800e127407180dd0c92033c000805700520d9c0858117837606bc740410b80d6135401f8483008249b490c87d52dc201c2071c39b0d3e133a014c0dd000e0574024804b019e00040528d2503ce49b43ea8f491e9a0c4c071802907ba0a2c08583771fe1042e02b90ed21961abc39091f109662082071cd2524da1f6442780a503ce127401f84830082045c08a91f523c613b4a4191f106d6123c466861710b90376003864902ba012402580cf0002120c059830502020cbc089926d0faa3d247a68313297a476c176802927ae582a038ceff03ee3a1a025c0070002120c02080b300961924116895d1f3630cc2f885eb11ea0ca41bf84e90669003624f8232800f00042418041016601c40ae800d05e601b400386ef01ba539413293251766482c32885f70dc20a4a06ec0b300e20034003805d05f2033c000803f1c7639c490d8b5925520aca02ec6ef019e0cba003c0cf00e20004742805d10023bdc003934680bb033c7428001007e392c275921b08b500360068001274e001e3ea8857000e000402e89091ddd017606780710002120c02092a9161213aa006c00711460002003c0cf0002120c020800700e2057478182f90dde3ac4992945f02fe056c77840078002120c0208e87000201c40248007001a038c9d387d9109e120c02080dd00b9038e2418041004213bc47683af127e0d2476240dd801a00049d387d5007e120c02080dd1e46486c259826f1cdd03769d387d9109e120c020957b1de10176790957b1e5100360008483008201c49548b091dfe120c02084ef1c99001e0008483008209b4825807102ba012400084830082008402e80e3274e2bec7a087dd0faa1f64276800d0e7e205c42783af000e0cf408d80dd1cda4aa48d3893e81c70004241828c80bb0004241804105963a1c038960504da05740248001090601049d38afb0fba1f543ec84ed102e213c7d083dd00ba045c08d83af0326210439f91a71e423984aee95e880e3033c03895f90a3e4aa401084f10002033c03892a92bf214a4694806d004237c47088b070aae2f6485190a1253227c40e780b7125e015a038c001007e0084038806d180a37c47098e0d243601ac6f0810b05f21bbc6ff94651862038c860410b8aae008460293a7075e1f74708902702ca107c28583a680e3000401f8483008211cc01080a11c2a383c6f88e131c1a136c0d8921b0c7649b46f087d51e9220ac7a683132626015c9dd8dff260a179c17c856925bd00060108001019e01c48869145221601b470881531c1e30149548e0d046e5c1c6f040718042382c06780b302ba061cb0283dd1dbe01c4912832f066101c608580cf00e23b9431d81872c0a3b7c010815301021bbc02b812920661732038c0011dc6061cb028edf0042033c0a98fa100e2042c002869f016e185c302811d031e11b41a38b6715da2c5c315867316ed063eb4b8ee1066206c42df81c7153104760c380011dc6127ca8e96051dbe316c0368fa102ba0f740678005014a02cc179818f023a281c4718330831f50743f441878002061c286955d223653ac7714187830e3b9406780011dc64aa476f8a570661061e0008ee3030e1434aae911b29d5061e08580011dc64aa476f80cf0c7602cc7708331065e40cc02b410b800a03860858ee68173248c3614001800a020401080cf02a607dc07091451dce02e40d896b50b7603ec0da8001101221f4a1a927f0536090205cc58f01724514772802102a607dc26c82631dc2153c0cb880b02021a7c02b88c1016d02e605c802a82ff5814a7e94388173008405c81539be2451473e40b9800a0204070914501723b9c2a783910c765bf402b911f0faa3b84983955f1d4d03860108e0b2216443427696b51c1d02e60028021228a17347218ee70a8e03ecb5a85bb007a13b414a8ea724be015a015cb81030e02e4015817f031e45140a984db0042028413180e11c8e074c50b40e18042054c0c79145030e098c239817f037a02e4015863b01c208243778a9d09c61f540f6849b152d0826b5c86d914d106f672496b91de9061e0c3818f02a639248a28ee3037a1b6413a41bd817200ac158817e830f063c0bf80e102a602e40158033055205648a281871c8626545318ea6830f07442a3863b09b602842398359098e1fac434900b03da4d5c12d80b708961dac39a85b90f4105fe0c7914501c2054c05c802b09b619e40368efd1dca31dc72596b901ba3bdc1fa817f02b206f410491cb0f0e09e415183b905e6061c1484279814a015c9c383110376165c271418f81c200840c78e128383380c8608de6831f02e40158b8100da09e40a98679004202cc6f08c051bfe) (q (ReplayFast.packedGroup 6 0x1ea105c87d113a58c46008c4e836b277c7ea89da81e300046ad9145000a0004050854701e2325445a92b70a3e041c68c40f1836a21f440481f70b7618ec26d9145014206b48c3823f09da04ec07890e90a8614f402c88670a3e25fc8e7411d8a9649e4b1a40fb800a047407d81e78002356a07dc02901f602cc068806d255219241c4836708661fd40f382098002355a0f3c605000234dc6938d5503de08aa0decabb20cd047608e858f01f6000406781bd238232646aa84b9021a1e243b585b9145506f608e80cf0b1e03ec000869f016e1dac2dc82db0b4a2c0c2bb8fd52a4e2bfc580879915d5047607d84db031e07dc08e810d0446222c43f87c700ad047634f80b72cca0c140c781f70c92151c07d84db0aca0004059876b044601fc44588930ffa1fac5f28c9911c62b946938d570336577c0b9806b0239063e0008d36831309a41ca4187896e0cca0c1c5e12b5905960c1800f09b605940c1c54b0c76136c1ea85990016200caef416da81a265c43e4165802a48fa0add195206d052e85089a30d91051601a814124ce0f8a031c473033607bc0314137896a122a094c429061a4814028829e8243181423e411d875a05b494f4029819a00a205fce3b22ee3912014c10b005202fc0028565000212e40908d570a56450495382bf0b9e006c0948d1327e613d45bf811d168d04a605f80290072042c25c8001000a04846ab91410c0614ac0ac96990a8213b4381848910a60a5c3e18d47023a18ba090c05f000202cc8bf9177074235746a380b91a25047601485e1000202fc01c810b0972357400280b3023a12244258857288a355c4b59140823b00a42f080011aba176c27a8d13000a02cc566410b800a03ee0008d5e81c712cc48480e1ac2e216205fc0cf00f7000464c40298002033c0668c9900520334036869900f600046ab8005000258cc6af409d892602fc2a1407b805203340368699029601ec04e824d016a43a4249854300b202fe37083d0816b01b4942407b80da451400280010ab601ea04ec06d0d32052c0668005000216ccb1e806d228a1a843ba807b8922354422f8b2524ea352a020c06d02961574105814d066a26ac254402b8d7e038404e4029800202fa010c0011aa9001e05092b68003001c020914500f602d4000802b0052136c33c80b30c920d9c071869f01f612dc42180211dbd03ee0598001005600a433c80b50082029407180d100da056432483670736001c8a2951d00f600cc26d819311e623c4182800d04d60bbca5e83b5062651cc7ff91410fc61f5c59f8a1f1e25038e000802b016a19241b3839b000e01048a28595000200ac05a864906ce001c020914500f6038c107924f1c7a0b2ca7286c281c702d40038041228a01ec019802909b6038c07d9683041e1f543eb8f491e8e3ffc5e08313044a3e6c62040fb816a0004015839b000e010407ad1451dc1038e03d802909b6093a010c52b254e07b415f85b511fe5c9484484411349001e071807b0972017c8e380b5010600cc000802b0052136c010864906ce03d43ea87d91e921f447ff808906263e6c61e82e5000e3eb207ad26d000200ac05a864906ce0e6c020914500f600a433c80a5016602e417281a5066d038e03d84b90082017c05a802909b600040159043249e1f3c3e681930fae21347a490530b56502c7ff82f30bb613b41898649297a0a1c1b3867721525692020c0f5016a038c041800100560104113807b0052136c33c8021014a02cc60184b9044a0e6c36187130fae383c1ed926c81eb038c03d805f0042471c6ff40e3816a0004015807b00520084705806d0c3247042b78e0c80f700840008cb1016a000401580290cf2029405980e30a561a7c06892a722825a640ac80230036144c03d854081c7038c05a8001005600a433c80b301720004671806b005200048bb8cd881c745140008ce0816b02d40598021000200ac07184f90c6e384a071c0b501c60004015855120de064ca51872f01ea02bc37740f5805218ec81780aa800f065c00340e3816a000401580290cf200841fb80e31c1612040a18e0c81c700040c140b581c602d402f8029228a03ec08580f5005202d402f80e3228a03ec085863b000229a426d802b014a02ccb5282e51f1e0342085cee5238e3aba07dc0e3228a02d401480fb02163bdc770863b0dde4122085c0fb00ae038c8a28001005602d4019802909b606ec42181ed2a86042c989811189723b92085c029016a136c01981bb014e1f547a48fff062a0c4c3ec87d10fba20f4813884304ca038c02a806d000200aca8e805f249e0224165812107265264179810b0bb60a9419e835521860eb41f383eb045e1cf439c8c7518e21802085c1bb048a484477240fb84ca038c8a28001005219e405280b329ca4c9417e920b0ca23e2ca9e80d081c702d4019802909b60084050806d1c2630146018e0f17fe4c4c5fe80571bfe2ecc2488e0b0972484cb0b81b1044902d6000802119624514000802b0052136c670806d19d2339401f863b03124c4c6718057076e02d2014c0050052089c02040e1a54e01f4694852b1fca16bc22387812b3248e481d404b85ce0cd2014c029000233aa014c0e1005201040108e15000200ac953801b0046450429581592d321504289804b0d3e01ee7dc8fe7022a218c469404b800200ac953807d2282) (ReplayFast.packedGroup 6 0x1c0658071002e089c2b28ce90966098414b86050666384c75781ef0266392a03ec07f000e01f4065802d00da01c426d8005002e159434f8ce91dde017c14b802b1d5e018c725407f800e01f4016800500fe1a7c05dcee5133a3bba03fc007019600b403880170d3e33a47729277228a384a03ec067064200b6036806700e2136c00b80070c7601f43f5802d18de01fc72480cb19ce402c7ff81ed062641dc07580570e7a02ec0148ee2817731bc036849107fe0bdc756402d80fa1fac3e98071002e0594036807109b6001400b80070aca02e48058fff03da0c4caa180f1005a0d9c2ae802b25e616cc70680bb026a532c76f402d9c8a14aca2085b5204a00b2078c06d01e250fc8bf83891c762e8c72140f18aba16cc3b480bd8c76134a05cc007019601b403884db000a15940508bcf197e1574015937719c6008405e8ce080fb01c431d806d09b60014003856510aa22c442f807d019601fc05c855d00564ddc078812119c503c62ae905100e2001400394af0aca01b4015855d1ef23b7c05ec053029a101205cccbf295e3de472296a31c8501fe0388165002d01f60338071002e089c059807d043a39242a581ef125a166203ec88700ce005c003807d1c2201fc7718c2309da1d9203fc88710aa13d4a79962b1d5a5a4c76b407d80ce01c400b8227000e02cc8a2804f038a3b8c058847301fa15142cc406780e2136c0028017044e02cc2c785470b7607dc03380bd0fd601f42cc8971017224b203ec07f00e2136c00b81f700ce02f43f3888d058e147c2a385bb0b461f9442d87eb000e032c2c780050aca028467488d71c26451477283590c7219ec35d8b331dde015c25684ab279a06cc03e8613022214840e28a8280ff03c4086406781e202dc00380cb002e051c02b807f17922f34033869f19d101fe00b814700ae06cc07880b703ee16ec2a3807109b6089c0038565014202cc46b807f29ae19fc3f5835902da056c0da914517ea3b920dac0f1016e1a7c709415b8b1e087451981e50d3e099a0a3c0070196005c0fb85bb0a8e163c0388227016641dc10e892d028e16640b287eb29ae32fa0a3c0f1016e1a7c0038b330196005c67488d71c2503c600380cb002e07dc2a3807109b61dac111807f1116224c3fe880f0fd6051c47495448173110c957832880e3001400381b501e2001400b80070aca017c03880b9028200d404387cf0f9a1ff47a484bf18fe01b4726836702b604d4773928900563bc20adc071000a005c07880b9006a017c0a080870f9e1ff43e68f49097e39342ae80bb117616cc29581ed25723bc205cc071000a02cc70a91451dce056c75881e70172178478141e780be03c41a941b9931a086a0adc005228a0a5c773407180e206e2078c01703ce056c00280071dce31fc03691451c2a235c19c8eff1c9a0d9c09a80bb117614ac77884b701e1079e00281b5000d056e002800702b606d60658cea82b706d40ad81b9802e00140038eff11ae535c70a87e30fce21fc4068b3300ae50340a3810d1e05056e00381b5059600141678eb103723bc4953914100fa056a0dcc4b9259a187c19941b5800a005c00381ed03de12e494580711c2a4bcc7264071802e00141138070826b014c24b83bd184503c600b855d01b1038e256801b2cb1038640a85af0177156c3918334804312cc0708bd4802f005c0668006802f03c40028007026a008402990e900da125c2ed899d0a1e13fc24194411a520bec071805f02a63a0c2a380bb06261d1c8508e7105d60bcc18189af002d02ee26d800701765c143f18e31113e52b4ad682f30e7a2564a7840218042333c73e805f026a0bec078863b09b602842398f79109652c44e38e82834f333c73e917f1cfd04d609a8021199e12dc73f41358166001c01082fb01e204d40298373014230ac6678e7f287e4adc738854715b6124209ace7d09b60284b0b8859121239fa078ce85000a001c05980f101f751041838649163e2764b6b824281e339fc07182fb295e12dc42f87d30fd62b72071c021199d02763b585b9160501ee02991aa8043032c003c0050002357c003800109f601ec31d84db01c6008423980070002028404e92a92bf2147c32d8d5a813b027410440e3813a001c002800104a2355a04ec001013a355408584d500f60284071409d80d6001c06780050002451488584ed01e23514690809d055a35ea078c07b000e01ac00080a101e2151c12a87e3245213ea078c0011ab6027603680072216143c27f9145000213ec0d38be5026900ae2ae852b290e0afc2d78215005500a60c18f831ef1001e0008c99005201ec003802101f600140008d5b09b2151c6af84730002028431d8861109e08e2014c0b30051001e003807b800203ec6ae4007821602cc003802980520342003c0011932001c69481e70a8e03c431d84db228a03ec00280010142017c0368d371a2601eca2081070a52027410581b509da14cc3dc825708ca015c39e81b9123e56e2105c52900da34a42b280010416351c1c6849084171cbc036801705e6011c3a286512146500c29041b5a1d2124c00d8059095e169416d9123036a150a04ec00500021da48cb87a70d0e0c4c86182f10d5e143c2668491013a169416d81b584a6246203dc63b01f6001400080a1016e0b5c3b585b9041606d4a5840078002355c0f38547000e))))) (q (q (q (ReplayFast.packedGroup 6 0xc1c74192f51be2018c01b8071019a01bc26d82cf097258cc9d5864d01d604f208ec071000a04460668e8681c7001c672406f80de001c672807b819601c2037c0050252044409094d70fce223440681f70b1e047403d80bf00e2001c7078133016e04bc2de81f9139a01bc0c980570a3e038a097c007025d04ce34f80be825f3b840168eea8253044409094d70fce223408e80bf00e2001c5fa8e47100e0432090c11d00f60204031826d000e048433782db1dc2047c2f284b9254e45044cd8af08243001c77a411fac663baa03dc11f00e202fc003806d18ce01ec77a411f80c609b400380810cde044402f94d70fca1f4413f8141228a383a08ec0071df1044603880fd800e03660668e80817f001c77b80bf00e2033407586ab29723b94065806304da33a4742863d1df902fe03880bf019633a205fceef00e252e477280051e0658bc0314071800201c46ae40bb87020dbc0b38e1680e3000405d8d5b00c601c40678c99006e017c0028d5f09b6001c6ac806d17ca02fc2d68d652cf6582436286b10d7e35542768d270bca12e40ff848d060a1ebc0a540bf800201c4067806304da0b6c2d280bb1ab632640038d59000a357c05984cb00ae344c1a082991a4e3e1c3a88fd52c5202dc3b58ade81770004003839b1ab101c60028007000201c45f2806d1ab2154419a869f017501c60008d37021601c400280011ab607dc34f846d068e02dc2de876b158e4ec45ba4071800a001c00080711aea351408096091a4234cc1ba80d5017e35b41718b52817f001405980be80e300040388d36817f2b940684071800e00046ac81012c12344c6938a3109b609f4086406380c602cc0388051017e0c3434d80d928d64bd44a040f7886a156206cc69f000e2b9c0668e810d3648140c980b3016e036477a81290d8503660038935136207e205fc0d9017e01c400380b3000a01b477b8ce91dde0334a3582c101d63b6477e8e4b0532506470940f184ca03c43d98bdb10720ba4aaa90ca81e31afc328820681d734a455040d9819601c205fc0710196001c77b8071019a33a400280b3096e3c0c7428605066649dc0f781f71c264ac4500407180023574003800100e2356205dc43505cd02e636286b10bd63822038c005016619241808f9918664cdc21e896b0ece0ca4311837f06d6047c2f890f306c1018e003800100c601c46a7839b1a9901c60318007016601c46248ec9000a032c958855107ee33747038ebf019a39dc1608ec3016b12d406c4071800e0e6c755406380c600046a340639d5e018ca5c806680c7018c033c0071d55018e03180cd1ce1018e0658ead00c606fc6ff40639d4e010c2928cd8805b010c25a83de8043013c0e280fd0161005e1c48ba2800f00b400380050d41001e0038021002e00b405b85bf000a089c2b2849f00c610a402b834708da1ce45b9916b0ec23f3444a86df16da4f4c5b886110c362dba031c0630042005c113856500ce295c0f2406780c60084003849f00da005c11380b3039610cc0338f7f026a2aea033c00700c6072c06580050166019c7058cb1052e04a46ff4067800e032c01680b700e2136c00b8067108a595c02f8ce080cf001c06580171c864a3465f4063805a005c0038067061e53c40314067816e16fc1138057068e11b40d98a7880c7001c90280210196005c01680b70b7e01c400282270166192490183670036007c9538b1f26ee0ae416980bf1c850086010806700c63b8c2398017005a02dc03884db044e001c2b280a11dfa18ec08e8e49016a072c0dc40b580ce018c01680b700e2005c00385650196339c05a80b1009e01447088ead0406050413d40b580ce018c77180070196339c01c80a108e601c431d84db002e00b405b811d1c92089c2b280b305e656f444e88a11e9220ac3f8900b0a8a07b407e818b1c22034c0d6820300ff050407b402180ce018c7718005000e02cc01080fb1dd9018e0338c6f005a02dc0368071000a005c00391451efe308c70885db0dda13b40d680631dfa47048eb807f00ce005c0039145165201f203fcead0bd238440298c6f00da089c15d835f1582015c1a3846d06823bb4a1b86051689018e23392a0805b01b4033807109b6001400b8007014200b40318c6f01723bb4065869f19ce3bf431d816500fe392477191451efe308c0838e110dda13b429a81ad028200d405a8545191215e42f68ed705b603b4a2740b580ce018c00380cb19ce028403884db005a1a7c77e807f1dc6308c63780b48173018c03380b91dc60086035806700e2136c0508021121245dc77e885f0f523ab205cc07100c6019c00391451c22005c93b807d8196339a031c0070196018c03e869f0176451405c914500e2005c003816902ca04ba05cc007019603ac05c8ce881d701c43028017000e49dc0c38e13180a07b407840bb80d611d400380cb00e2136c00b8ee519c218eca1f927707aa3a9c70581331c8501f6031800700da01c400280170aca1a7c05d816500fa00ac4ce8e4280fb01b40038c611dbe39147bf8c230aba05344f34063805a01f434f8007019603ac03884db002e001c0b28ce900be0a5c0318eae81d701c426d80050aca0284075807f017103ae0368eef0056392a03fc4b90c7600a42f0856b0ace0ada03ec07109b60284035869f004203aa016c02d00fe01f434f80eb893a) (ReplayFast.packedGroup 6 0x33406594b9000a4ac47058e7d01b63382016c0e1066900160368001000e4ac400280b32972032c06682c11cfe383476f8ce30057012c7bc8515299500060038021000a00045f28d5b0056355c23f935c8057000400380211ab60fdc6aa804b003201ac013c4b3220a121c42c4019800a00046af800700420014059806d1dfe52e49588551019603347738e1519d60b0474380b51de1001e00280071df2001c0008d5900e600840038ef500320204036804b0c76001432a8007016600b47558051004e120c8bf90491dd60bcc01580f0804f001c07e8005004e3b8470796a324ee3baa016c019000e012c002863b008e047c824899d1dc1006600380d9019641dc0038e47000e00640338ce5126e1f8c3f287d10ffa023c02f830900a207bc00380a1016231ec707819301aa00d40a2915704ba130200cc00719ca24dc3f187e50fa22ccc00c4027800e03d200cc0070032009c19c8e0e804f001c7704019806e017c050847300de0504043808f006e03540ca801904e20f8a010c021004e017c016804b000a001c0008d591abe4514b5c863b1aaa27dc6934021804e00b402580cd228a00840ed92f50a1a169c179858d296a1cbc3f1889f00f6199c17f96ce80f700b406680210b4e009ca5a87e3109a3de40254021805a4514066802700be13642c7804b000a001c05080b31df23b84740863b08e6535c3f192cf105e391c2a28020804f009c01684d900960014050914500f6076c97a850d01960bcc6758ce10c7611cc980407b804e01ce0038ae6804f001c0008d5900023264016850d2d7200048a2806d01ce13642c7804b000a028405980cf02ba4f7c2d3821d004e51dc23d851f1aaa357c27d854f08e618ec2cc882f259e1fac401888b001601ac8fc809702ee355c1898707075a1094a2090c280c714341799300805b01cc03d80cb005a52e4670807300f6018ca5c802d012a073402580eb1dbe50fc8388ea680c70474016c07b012a01cc0658063000a03ac0718ceb1de200b408840e38216012c039807b012a038ca3180570c7603ec4fa872f019600a466c410b80f601cca02809580e6032c03980cd012a38c404a807300f652e40318e43051232fa04ac07300f652e403184d90096001408580cd19d63384667863b0129042e03180d50a9e07fc039807b297252d45ee87e30fd6213408580cd148e0b24025410ba972012c0028f791dcd038e03181210086012c23980e300f601cc26c812f0c7604a4098813d1c62042c8c6955100ae064c44e884b28d625d44f94131825e01ec094804b0242120c0718073019603ac0d3412980e604a406580b70b7a04bc3b581f701c601ec2c78005016604c44fa8fd503222a7c68b8fdf2b8e2dd411a8a24826301cc06580b70096048426c8063025e18ec239919303ee038c2c780050166087465f8191005a1dfc6418725279a3912094c12f01c601ec03981df08da04a2097c12100e604bc05b85bd0196001403d807300c633ac02f8141005a48cc778819501d63932097c0e305f504a62c7804b000a0d1c05b80570ed61cdc2de8b751faa2dca090c11d00e6032c03d94b901c6018c26c80b71cfa338413e85bd00be0504721844d2465047603d807329721182071c0cd00e501ee03d80fd00e501ee03d822700e6018c0038ee110922b9a03dc073019604740398c2309da3dfc2ed806301c6017c01a814129ae01ec3f187e5011e1f4404382cb20e2064c4e080f880f7001c755807b00ad04760398063000e047419c90771c8d047607180cb00e5042e718819f231903ee97d89f509da1cbc55440bf8bc24bf47c384ed0e5e123c7c18182812b11cc8c9407b80960bdc0a094d712721f8a039c0b301f602fc0b7806300e6042c02580011aae3554035804300f501ce05980fb01a257e4039813111aa018c05f80fb016605bc068810b00e657e4098811d009618ec000818f012a06547978d47113a3cf208ec04b0c76136432a800111aa10dc2398095232634da04ac0011a4d01ce05980bf01a257e4294943900e601b4694800517b2175494c8f31039e155c05980d100da012c32a80012142194c28589f10b0a402487e86eb0dbe4e4c2a1831126da02540be80b71a6e015c2de83c681f7018c00280011abe012c0028655017e1a840678001193203ec6aa850929824e8c693829900ad03ee06780011932017c025863b017e13640508473142e4b3c0e18d26817f001c0008d5880f72f542f084b32585018e0008d1300de018c06690fb00f6382a031c06f009600146ff8e150c7652e470584730bce018a03dc04b11a2032c6584063819a032c6f88cb103ee018a038c5bd16d901be0038e0e80c7017c96692cf1c1a03ac6f0404b817e01bc22b806d0242047403d822700c602cc34f8129006e012c0388ee71dfe12e43194071816601c405f806f00f6089c08e806d08ae1a7c02580fb025d04ce26686450c8e19acac5404b8aa210cc07b804a825f04a405f869f016e01bc22b8121023a01ec1138063016624cc097821d287904be771962f1dd904a605f869f0242047403880cb00f601bc6758ce10252338c259860506660e6c0fb8ce6825301c4065811d19d602dc036807b044e01bc05980eb0582087465f893319ce07bc0c8412180e252e4037411d8d3602fa03dc071019a01bc08e94b900f602fc6678e7d0736)) (q (ReplayFast.packedGroup 6 0x8e0648183017e010405981550262075417c812104ca1bbc17981a5019e05b401c854b02d201b40ac951d2d1207441a780552a7a1bb4a8a80232142284442541d5834a25840c14155817e03240c1804101663e3c0668147021613d4021815522561f6442780cf245605b489d807e82ab0324066810b2b361bba020c0c9042a055406480412d4601fa020c0c90082055407380cf03fe02fca5788590fae00ccb199275014e4cb409082cb0376051c2f9848500ad055634d8041819e02fc064804102aa01b434c869d02da067e241856500fe02dc25b873503be29aa0aac0c9030501060648183041e03dc0208033017e027c064806d0d3204c403f854b02aa5a0a07bc0cf03fd038603283a0817f038410680c9017e042c2a881d50b120cd403687a70ca203dc2d740bf841a0384064819f186a088c05980bf0436039a05fc03f00ae02fc04d81a30261088e1fb820c833f03240cf81828437113c106419f8d3e0382096c03f0066338207bc55120a2495426f929881c30834111821b0aa20e5c016851f066a18e41c4905121460e6c06480f700da18dc06785ad1fc60fdc295812d0b0a064c39780e1033e061c0c58065096a29949ec40e1816e089407d839901c1089601f86ef2681088e0648214843715441cb820e842b0334085420f8192039a106c0c902ed082e1258bb0841302dc073876b014106564eb8c97032a3252103d1190bd23dec1be86130d7a3fec1bb871f043d080e303858483ff03240b641f989fa42820fbc509136e124a0f7c09f036249b43ef835883cf05046e341df83be033c03680b702d202cc0b685b9228a02840a38699265a01fc1c487d900ca12443e88f6d0241077e06781df00da05a4059816d228a1a74019814701ce06dcb0f93130242058402b41df915a46bc2f09213028e048441f81a50db204c2094c0cf0251076e25a91ae831347040c441c3818a0146028869b01cd014e324944115c612ba028c053024201448e080b280a301440bb80cd022a032c0b684b92536051c214869f016e11b41a385bf16c901460298121240a0144183867925ea0a7a029c053016619e41368307019605b416d82cf0386179425c807f13b251042578ba515e1014e33c864902d201b4183805329e245c40e1807f248227648748f650a2223ea0e1c0cb2c6605b2023c5db1efe070a00bc141257e008200ac01704da077c0e680cb0caa19e40b6804702820b6c2f1943f059e01fc00a805321d2041cb518535014216ec5044015816611c400a4047828e011c078d1450165011e0a38017019605b459980472b2d005e09081e7019605b400b81df039a02cc09880f118f6076c0a340f1802e079c06580f102d9079e09081cd002e02ccb4980570e7a032c014816c802f077c0e680cb002e19e40b681212d2631ec0988147039649dc050899d00fd005e09081df039a18ec02b873d002e0284a068885204e197c2ed8f7e802f05a4036801683bf033408a41cd82ee07dc0ef81cd03de52e40f380f1819618ec32a867901660484824805105e603c20fbc1ef2972079c31d80b302424124028945883cf079c0bb41ef819605b20f3c0cb02da09b432a94b908e2032c16d85e3059e02cc00ac4b915e1004600a80112a5d035e06b8c1482731bb45d040df817204e406f85f107390796aa7926c83b712e47ca41cb8b764a4c0f889568003000446441c5800220620e1c0011b6106fe0009362836b00045fc419f800232aa0c8c0011ba9063e0008316831700046e84187800237320c1c0011b8505f60008da882ef00046df416d8002329a0b4c00117ed059e0008d9282cb00046c7415b800236320a6c0011b01051e0008d84828b00045f7413d8002374a09ac0011b2d04c60008d94825f00046c54129800232a2090c0011b5d047e0008d82823b00046d6411580023672088c0011b41042e0008d0a81fb00046cc40fb8002362207ac0011b21039e0008dc481cb00046d540e38002375a070c0011b91036e0008d9e81b300046d240b58002373a059c0011b7502860008dc0812f00046d340958002372a047c0011bb101fe0008dbc80fb00046d1407b800236da039c0011b6901be0008d9a80d700046d940678002376a031c00117e5017e0008bf080971acc338835501c900de3b584d70b7a5852015c3b1226a1142013d54f25e1008e011801b0229008601a807e8033001c0638679003200840008551066a2fdc03681330d41008600080cf1b3a032c68586790d3e370c5fe8daf0042518c3a98d952136065c0ee8b0f1b7a443490e8dba804300045fe8daf00ae1bbc0d78ac92c9e176c8708dba8033006405b80011b8200846ca8001221a36ec23980cf1b3a135c34f8dc30c76464caa88d85113a57ec7bb80cb0dde342a010c0010196518c68580cf221a5ae46ce8dbb1b0e1a7c04d8dc2803300046e084d70cf21e243b580cf1b3a16f400c821d1b2a07c413e8ad11b0a143454740198002033c6ce96b90196361468581a900323f543c291970efe549c61883690d5e015c1ad83d880332a7c0e7846d068e2dd2003cce50002031c6df400588da0d1c0f58a808003012c00280210002001c00c94b91dc611cc31d84db0142009c70881db00c64bd2013c021000a000403e8021000a000400394b91dc600ac1424005800e012c002806b0032009c00385510002) (q (ReplayFast.packedGroup 6 0x418c9b6414b838232640028483025a026c0e080c9199e573c05687d9109e0c8c81e85e12af61a7496f83972dbe457c7fd8cf88137032404d410f800a1bbc674409b829e052c087815f004a161c0c98ce1038232640028ceb013633a20afcccf029e052c08785450aae32fc0af80a319c211cc00281c1193233a402b8ceb025a065c31d84d723b229720afcce1031a00140e08ca11a0634140cb809a829f052c012818d000a07043278323072e114c81e85530d3a3cdc8de915f0d2e0de41bb8369285a185429886b11fce14ea0a5c14b021e338401281c1179e057c2c692f70b0e1d6440d9395001205e467580c9199e32fc0ca814e82f343241fe91d082bf063467381cf03ae333c65f81c1029632642a781f1118a32c20a7cccf08e600140e0814f1946302c64a414f8a9e333c0f88005029e18ec4628cba829f11ccaa897088297032401281c103022efc5de81dd078641bc4388bab25ee154c3ac826b081e4ed40af814f21a605e41fe814a830300240ee80252742333c41d8cbf0b1a01b43ac858725ee065c0c681f1179e02dc9ca85bd081e28cc9da815f029e06040bc410fa28a043a0bcc553272a434c861410f9962043c0e0820d19320be487d8cd8821f5a7401b8cbf01aa05e43ea8f470012558c0e14009831a339a001c003001254ba048c091000d009601284ed031a00140e08ce702da32646748ceb021e001c1108ce103fe08a60d881c2844306346738547038232640b6914519620324b9c8cce83ff151c26b863b013e11cc01f83592a5e56e43ef884b015a1974247410f831a339c0128ceb09ae0014674863b03823264276850919c204b423981ff199e043c4eb8cbf16d2584c5fd8cd919621f5442580ad13aa123a087c06d179e10ec40d40258d3a009203bc00519d20bcc17c955902d900960b6806d006e0634a258323004a1424286850b09fa114c1cb8ce10aaa43cc9ca814b2112278417983ad0c1203242a281c1199e065465f9295041a487465a4025806e13b40c68005038208946708077021e009406490cf0646193c0c68005072e081434b85d7279214bc0c082ed05e62bec2f085e519b9060621f8185043d043e191864f04420cd203bc1c1000a0634112832300da53248318265216e27841cb82e122be043c06186b100ee1852087c005031a0c8c13289e1202e42dca64803709c2457c395831d0a3a43d430580c900aa06040878ccf08da573c1144225864601b427f850f2df2088c87085ed0639088e191816a831b07040c68c9884373decb40418d841a06345e78023199e0be466c806d0dde2ecc2488ce102da07cc671821b243e32c210dc20d031a1bbc036850519ca05b4a128cbf05f23364179906319d618ec5d98bcf03e61244671871d19c1083e39a841b21990636107818d041e08340118ccf02da07cc67185e1096624a40c987ef13ad083e107820d0046333c0b68cb103e606a4aea8ce30fb21f6c4278f732af633841fb869d19ca02dc210840c841f08340118ccf19d605b40f98ce324e633841fb91452ba22ff456494c719b108360028ce883bf0e242a889f121460e9cac5852716a107562de876b16e90746323833480e316f43b58b8c806f070464c4005800a07fc6674005838232640028ce108e607446738649066a075465f89d7006e01c434d869f265e33ac05b81df0eb6135c3b585bd19ca2724445952080e30c0466c8305006e001467081d119ce089c34f80b7068e11b42f28070806f19cc0e88ce703aa32fc0f881c11932192419a869f016e16f40ef869b19d6135c01b876b19625484080888b135233920efc0b70b7a089c0e08c99056a0d1c236826519b21ffc58941d5800a33840e88ce70c920cd40368bcf0382326440d85610abe33940ea8cb1041a507466c820f03bd08360ea8cb103a2339c324816d103633940e08c99000a33840368bcf00ea3364106820f85e60c1402b91730219083603681df85461a7c02b87ff0f6907560e88ce70c92206c67285bb0382326419a800519c215145a4400583a2339c113864900da2f3c0e08c990d3633ac8a2869f196202dc49981a9006e1dac65f881b0e3e00147a7883683a319240b68367044e070464c839b022633945e781f319c6024c0e88ce081271a6c04941d180da2f3c0b681c1193212cc3b992111962176c2f2807519b1070e0648cce838303140b641558366070c0d8845f15e6015ca0e8c6a804f02fc0f9802723823b7c01380bf03e6077c0638793120a07440e18155093e01b425c81c125363464a8e81d4838300e425c8793059609b405f81b125e25cd490887d50fb2176c7a387d10116002c32486c3186601d40e041df804e47040e881c302aa02fc0f98edf0972355c0d89735242238342ed85ca83ab0154a0e831a838346240e04027817e07cc75480bf03e6055406381d1038607546ab80271dbd075601191450176024e036809283a302fc0f980231cfd06961678ea882ab02fc06381f319c502fe05f92a900fd02fe028804181a2008e064802300a2042c02080bf0166033c0b684b902aa46bc0a341558192008c028810b017e3e3c09881a5008202cc067816d09721a6c073926d119a1f5427688572d3252bc03f40238192010405980cf02da03340858155028e12e401141558192033408580cf02da05540988041016602fc25c84f5139d) (ReplayFast.packedGroup 6 0x5f2000c0010165013602f80070002051c05992010bc20134047405f819a033c0858003008a1a740038001028e06dc99687d90fb6213c7b988db012a0fec28b80b480a71cd405a4045808605dc00280a10002011402980fb01ea059426b80cf002a18ec0a681ef0215014e0598005019e00f427a81b7009a07fcb9d80e4809b5cec0be4045814200040a380b3000a033c028810b007613d406d40018142010c0bb8045000201340028251027a014c0858051002a062a029c07d025e001488584ed29c50136022804d0006442c27680cb00be042a026c045009a014c04084f880a7042c02881830d3a010c085805118463dfc3768a950102014c16d91430c1212ac29a811502420b3c2dd8b0114121cd40a0816680a70204034404d800201fa022c001000e013407b85470d3a0334085869b0066060c05b8045028d0136002808104a204a2003c04302ed00060218177000e1a7402984ed093a013402f810b00a204540c180b7028e00f40d692a1000622040a087fb0fe204c407c806920ee0004090405f822a538c0a3404d8d3a033c066869b0006060c0cf810a807b032c085400780a601b40218007021600f40658004807b014407181cd0321001e0218007019e000c00280e70122027c24e91c121c20644a1b8605096e4adc05e8591170d001e2768043009a00f4136805f00d6056c003927701c501ae23a85470b7601ac9a980f480d7305443e85bb0a8e027ca97935302c9017e02180d9029a03940be803b2626017a01ec09f08ea010c035803d01b20534072817d0a8e0be449d403d8086026c021847500d600f406b406b813e01ac03d807300de54bc4a8404d809a125c27680430be6026c070811f29c601ba070c4ed007a036e2a380d7029a4d4c2dc869f0239026e04d8006809b010c02680590006001404dc09101cd014e03680432216014c001800501c643a402c8091ac6601aa029c14701221ae436286bf275a054402940918926127434d90e900b238e449e86e127b9014e88580430d3a124c61190e900b2042c2ed80030d364ffc06c811d02fa01bc0db82f9182d010e0298043012201b487d869d2972142424990e90d3607a4336893d003605bc129816309623ea40ab90fc8123039c04880432972042c28490fb00da048403f8bfd084a07dc0c140918086039c87d910d000658cc09040438166024408a82150136060c0488115008603dc05284b9037d010e239805302d204540a3818301420334021810b0dde0be40908979092a04c48c0854f1e8e44241d690bd0c72193caa880e68137024402980510216051c06d8003022a028404d82f301c2014408583d70389026e028810b25b603ac3ec807f109e45ec04d812081d712d403292db2c824de407783f312510386800875b2cf65824193932e81b7033c048811481371a6c1b14091828e026c059822700a6159406d800301220344075810701c2039a083c69d044e08740508131016e12e40f884f68123000c0368053020e02440858169030602841188f79214e04c2083c00301ce041c048810a820f1594070c1cd0305036e04d80b301b6060c03f80cb09661784ae2810a81b7010c02985650196042c0d480a70faa3d1c050801925262cac5ec81308137159434d809b0033020400c80e68137014411380d0812358e403f407780460452029c551072e01b42a8905103be0802020d247230100de49980708013008c00280e7000600240858051039a05f40c881432562062c93b8164801302940204005800a002402080a08013000c07380050216002401b803300a5017e06d806f00be0582029c547013e01b40b480b3228a051c0db80530faa5bec03f81072c3e4c4c29481210796015a029d145028e05a403687312256015c17c8161024100de04f84732a5e5532012c05302610026004800301ce060c0128077006e248c03f80b301c2051a03bc037024201fcb1780b2806f0c1401b40098006039c0c18009004a01b48e0914505b601dc694818880ef163c34f8305125602dc3b5812100fe0b3c25b8af880a72944389403791fe014a012c025004f1a7c0c14025816e000c002810b0012015c2dc854700662442004c1830012009c05040098142000c002810b01ce008ca5788590fae4bc408a400581ce014400a8182800705b401b800301363392001c091041a00140968003077602b43ea8ce108e6027c0c68ce72a5e06346738003000a33841068ceb19b2032403b85e7199e16ec89487350c95000e0028ce1041a000c04d80252992001c004925f197e33ac0c68ce70c76135cb5240098122026c003800519c20834004810f09ea32c2087c18d03fe339a004c003299233aa002c20d0006026c00280088123026c11480068063086c2494009804a33ac0048cd9055e5b9c048400980da2f3c0b04005838200140c6809b000653241114003813600940c68005038200c4672814b19c200dc08780031a063b640dd9145197644ac3ed80c91ee6333c0f590e929aa016439783110a45000e02b810f19ca002439e863b2626198c001889c8297070464c809b0062339404f810f007e08340a582290159052e239818d0faa54bc6734031800a33a404d8025031a00140e0814b19c2053c0038d0519e232942a390e90062097c2dd81c2829f0c8cb7c903d22be443c867414b838233ac0a582f300ee)))) (q (q (ReplayFast.packedGroup 6 0x1a8403387b70a6614e4433934f0f561ec4029806b0e52430c1e6841901821682035c6c90ac6304c2c789170c2e107415580f314aa109c37a8a4913f2294c51f8123071e4134196912080cf0004870906705b603242498509228a3dfc02e81e300c6223a02ec0010926419c8a280c9017601b4942850f09fe42840318509092e006c7a790e11efe01741b3856100ce0b1418f806b0f0e14d429982db0d42185c481806f08c607ac447406f8f720eac207962880d700049e48faa80d323bc03487970f221e745be406980d21e543cd8bb480d32de43c68b7a80cf00049a580c280c700042498509228a03247bf83450b8a064c83380bb09fe143c24b801b003a3d3c036805d0002017c06190c30e520614ae686c880bf0004060945c80bb143c463928480a7124c8709067000629dc0298a7d0a7227f404282db1485014e53b862714f501460638000809f0c0406f83d6809b065c8d8402d8aa200b2024c60512c901060cb8040808f03a400040458066035a021c8eb25e100fe7dc93c4807b15840e840278be60b6a012c4b9096e3b7a00cc39b002b001c00080c50002031c001803900da0e2c31c855120a2008c32986512b161cbc00a8d37085e3a1200ac55120a201b41c586530ca2562c3a587530869001e003844f1d0600260648000800f3bd40118e80800b0314000c0090032000432a86a08003000400a810a8003060c01382f3000e0064002800102ba01240678009228a02cc0738115007e06c401e80a1004a011403f84b30c0a4a8c24584ed0085011600380050002159406e402590a6212c44480248087045400085db0bca04843b782df08da0d1c5b3403d800e006400280cf022a06c400480b70b7e039c00091450166009c1798049017e4aa42598605170e484416f85e50241009e0038019000a033c0048001228a02cc03180b701ce045401f81b1015a1f743ea87d90fb6222442b884f1ee61524012858f017e049425985dd0915009643280b70b7e039c10480a11242135c02b95210049006634d8183007a0064013810b007e001c39a85e10086015c37781bb2a1a2972021c1690bc2001c39a803f008a04540d886a90006010c9298666808700045978042808b17840038735007e000401180cf0142000c2a385b909723de42b9885309da409ca9e80430ccd00f600480b6804f006434d8009016e060c000804f019a001c39a85e10196000c7bc885310a2409c7b9866705e602c40c98409022900260048026803303c400040098032042c00380cb00110066000914501660064000815d007e178401e8043015222dc57d87dd096613b481385431eee1c2c000807f01ce262cb02404385f2048201ec0010032057470b80cf000e00f402e86ef05ba4c94597921d02fe01fa01ec03f01521f748138f770d3a039a00cc00700131a740024007800205dc00380cf019a59fcabc800302161cbc00480190caa3ee40ec95fb01ce1bbc54e8f432a31006600481770002001cb3f81d30a1a3ee438b8182801305dc000800702b2556a003c177000e006407380012d72143400481830d3e00f2004c0010a1a0024a75804902ba55743d88fb91fb61de200cc69b0305001e0bb8019008a039c00380012d721434036869d008e01240ae955d00863ee423681190236064c06983dd0156446c38683a90faa528ca7586b11e8e151410e84cf2872241c98e868f08920eb40ba8130808f13e40034045800e0294377804301a100660bb80012d72143433c801927421ad401eca8f0079010e00088710eb2143435a93a100920574af784ce803319e40bb800700025ae428691450dde010c39794eb0b1a064c00c863b000604b4acb80950222010409a4043800e029400096b9228a546445287df274e253201ec21d02620454050828f016d001e0858007002b01440c140078002042cb5c92b1043a4bd41798051228a005407380a1022a02cc09881f116662cd44ff80568003010c0bb81470002008c08a8001007a001c00483890d3a02dc34d818302d206b40018141006a01b4022807f00ca12dc9ff808902161f3c5d1887f113e011c20440458002002401181fc807b051c0038003006a0004004869b0d3a00f40d680b3030602dc27a84b9033900f603b8000800f00040118115000e0144085869b00da000401e8045009a051405f8649037a537c07d404d80da001c34d804500020134833866902d22aea026c051021648040594045808a176c00080510216419c05f8773016501162ed906701f6179433e811e800f051c022804d03060004065810b0076001c34e806d02d2039c1c4824709220482026c0010166032c954810b16ae01a2022c045028e0004026805300ce017c39a80cb2552042c034c7730315014e029818680cf001c89288550fbe032c936810a809b001c011804d02fa044436585e1098a2602026c04d00be02cc2df800709ea15ec44387df01964cb4085405f80ce178405a404d800e01342df8067016a260426286ca809b001c36980b2807b06c401e4045828e011488584ed0002008c00380cb02164cb40d08114808b00040b28067004605f42df81b52216419c37684ed00da032c27f810b0d420e1c9a9854b01f9001e0db803c8003000434d80448003017c0038045009a042c065869d0006000401c84b9028e01a494d809680d313d4952811d1686) (q (ReplayFast.packedGroup 6 0x3e40e8704801b17444184001800a00040288003001e355c25b8065001a356c03191451a26005c34e869b016e357490787cf10fe1ff49498d272d3a35641ab8516802f018c028800300024514689800f1aae49dc6af400d801e00040318051000600340028d571abe019425b94af10be1f4c8a2920f1a2500360028389001e01b40008051000600345f28d57096e07241fb869d092235647f082db0b4a0b5c57b400f8122003c006808f0b9e00140428d2900da000403180510006356c00b8d5900421bb426f90991912451469381cb1a250086007809b00e61a6c002801721d201640b540178136000400680051ab6018c007869d016e16f4028806d1a520a742d282db011e173c102869b2246498c47c400f810a147c006808f0b9e0014694806d0002018c11380510006357c1be86131ef60dac1bb807d03da02446ad9145008e135c68981412d3a35641ab8444800345140288003001e3014036800100b2018c87d849121d2383c276804507123842007c0510006003c036800d0002016403190e909da005c0378d29011e02149a784910a6a1ca41c696e300fa07b40a081a905a200cc05387d90fb607ec406862d047a08fc5148a190f3600aa00bc00100b20144001801721d213b4031806d18c2124487d8eeb008a0e24776401780a2000c9ff806280030004007805100060b3c6ff80510006003c03193ff00620692000c00f00a2000c0368063001a1c5433680690faa3d1c1678dff27fe069404780850b9e0964931800129d603b4949969d1c750006006800f00a2000c0318715059e37fc9ff81a5011e173c2fc866d00da021412c81a900d21f6c7b9880d0fba409c2ed866f081202dc00082d901d90006037806300a2000c0a081a90b7608fc0f6869d000201e2007c06300a2000c01980170fb21f447ad800f004e4514113800d0bb643ec28483f72d3a00847068eef1d520504159806a8043023c042852f22465b8c2a1924900f9005e0319145004e003c00b902b1c25005e8a2806321f601a2007c027228a018c0288003006600342ed809303624bbc3ec87d10fe23d6c007805921d213b40228017003f38340488e10801f018c0288003006600342ed9145004e024c97787d90fa23d6c052800f1bfe3834709809117fa028470a400f80c60144001803325de1f643e88f5b0fb63dcc3f887dd204e1f540d88027013e00342ed8141010e002c007802109da007c7578ea90812024405b8ead0d3a54bc758401fa1d2007c013806300a2000c0198227001a176c03582f30ffe0be4777805f011e02440009195157e01f41dc89bc812700cc77b8e0f0352050481587d90fa21fc4043800b004213b487480591d560be40354027a28a01b40318051000600cc01392ef013a024c93a869b1df1009e01387d90fa245140368051000600cc04e8f5b0125027600685ef0bd2018c1138051017643cc09c8202812700c477540278fb21f44028800d004e000c019869f016e3d6c0188c610d36024c4998ef1013a3bb204dc00d011e5b8c03e4031810a023c694800d0bde018c113806d012214a48f2869b0135000601880008143088c000409b840e000203ac075000102661088000812f04ac0004095ac7e0002048c1f30001023eb408000810b4f24000407f842e000203ecffb000101eea0b800080f3030c000407784260002039c0c1000101be03c800080d71f74a0d87d880d34c1c8158dfe80c700040648001018a01440018d37000202048a280c900c602ec1fb81f300da120c0a98e7f1d024cb43ec87d10712124490b8e7080c7000403180c90066029400685db090601a40a98e711d0a3a0c17c80a90fba409c330863b1d0e164c191816b2d3a38c2034c00100b243a4276806d0102451406480bb09221b0487d80630906054c7428e831d02151c1ae83cb135d018e00080c9238200344d68081004e1a7c8a2806d014a02dc03193c903e614a40fb87571d063a0408981e30b72292a031c69b00c5019e01982cb1d023a1c73f94af00ca216442f87d70fa6029c0548089032606ec179813b0da9018e5338e8680bb519c000401d9ab2015c0d98d3680370dac549400d8002419c001806d019245147bf90e1092e124c7a7801b0a1e13fc284800d0cf21a7400e8a9500ba4a9c0fa83c901760b6c0f185c5212e462c19a85d91f561a3c30580c3043216a41c2805f06220f14178809901e60fbc5298a4b147e295451e8a4d14861e3436e87110ee21f2446f83431122042202fd0c90001017600084930a12003400e8f7f0449007634d800d8002125c00d8493228a0324036906700ba1a7c05d91d7066a00348278932801b0004064805d0d3e003423683050039014e00181550cdd007600080c900ba1a7c036849320ce451405d91d7001a11b47a78ab90ced0036000806d092601748339145019202ec8eb83350d3e1424287849700363d3c7bf800d03c605ec64480c32d0e3eac9a780b703c601a433a8f64801b0004036849300ba419c8a280c90176475c19a869f0a1213fc2878497003600747a790e11efe018c02f8053153614cc29c8867269e3f9c1b6836b06d2185cb43918b19120034394838d043e0f3420c85a080bf17141a2805f0c41018e086805d800203242498509228a3dfc02e81e320ce02ec036928500c613fc287849700363d3c870800305b6) (ReplayFast.packedGroup 6 0x1574aee8077012a295c0dc90650a3e30446af4007800a001c0068d570016383400096b91c8a065c9e587d90fb6213c40680131dde0e6c0808eed00ae07c43d6810c80273de4000400d800e0014005800100720204241806d096a019400987cf10b20224045813b027e0b2c00c801517ca5ae428680231ab615441c586b5210a547403f94eb004a147c6088d5f212e00342d2804b2a8d00962d783f90a7d008e00296b900ca000425a808109a2128c30185a517aa025c6af401585960064b5c8001096a0b2c00c850d013e01942b28473004a0cd42c38639032623341f6926d24221b6c3ea8015004500961658019000212d49cc802b0bb600949bc88cd05e609dc0c98197236a38ea015c553099a00040369211032606bc08c858d00ae26fc3a54025800212d401284d12999009636d8065000212d42b2802390ea1e9200cc065000212d42b280051a262ffc00c8de1160a4f2c46692110faa13b42ed86db1e8e008c2a88e1109a255c41f484a10b921c6437c4023800a344c00480010b0e16140f0841308221d6c1508e13115a37fa00ccc05000201b42ab881b003221543ef926d032616242c386e903f1006640d86390aae000404f8bff096a1594239940b0b564fec36d87d5002a21d42298c111c29005636d806509a2128c250882b0b8e153437c4013800212d4003800500161f5c0098d1327965aec6f04013909a1f5c00084b5000e00e4b5c8013279649b49d3940b0b56064c0d782f309da176c02b8c812a2a392c4568e3a8027001c00280131ab601b4842801480275ae40028d2717ca204c3fe800100720204036854f03e200540808057033205c40b9804f0026351c2d285e505020f3c1414015909a004611c8000800f00240058e7f1be2001cb5c8e30800f002400084b500ca001c74184d1000a34dc01c854f00221f3c42c80890116128c09d89ad0c3e517c0a492108023000400280091a6e027c23987d7109a20bc93693a7281616ac0d182f309da176c32c805719023a12003c005001234dc2b280010b1e1544ac78007002a2164743869f27b2147c016400b801600440128023000a002401580191d0500ae0328001096a58e49078d5b0f9e21340009639073608e2011c0011dea008c7409639000a356200cc019000100960058eeb00223bb40118e7f000200146ab902b0fb20e6c4278f791ddd0046005800100223bac00280091aae39fc0d4902b0faa3d1c9498e450aae12e490983611ddd00460048011016e00140058025000212d40058081090601b4b1c8c2b1d021a7c74281a7242622dc0158e868023001426880650016000400480252c72471c73880331d0e1dac8bf801122ea3a12019c00b0002001401296391d0230ac25a806d0d363a1490988b70057125421586ee804b019400084b51a6e356490792770f9e357c3fe884d252608e41d18d26802301245ea400b8012000400597351cfd002e00081db2512001469b40018002002c0288003004a002c76f8051000601940028d55025a002473e80111dc24b940198e0b04c604ec0cb80a70faa215c0158ee309a2128428f9476805700ac772800500a2355409680091cfa004413181971dc2382c286838b015e53ac31c86ef0e5e4d02019c00b1dbe0044028800300ca3554096924501120134131402b8d3e002473e802b00160144001802500663b8c05b846d068e16f45b2403380220e6c770402b80223b84015839b1dc500ae34d80111dc258240808e0b1c860144001800b1dbe3b9ca5788590ffa4a4c0048e7c80170044770800b0056040401580091cfa002c0488ee300223b84286869f0d3602dc547834708da0754773402b801239f40088ee1001600146aa8051000600cc0488ee318b601b4772802b1c8607c40cb80a70fb6203401880570f5a02dc34e8ee70c760102018c1dd175657ec03d86a08057004477096b9001700447708031103618e401580051aaa002473e855700ae382c0378c5b00da01440018141006a002c04284af281e1a2c2ea81331e623b9c7728399248a5abc05b85db06e214d4299837a806b382c0088ee10062002473e80510006050401580051aaa00ec02b81ab1036155c0378c5b00da12bca07868b0baa04cc7738ee5153a0e643ec80b70fe245a41b840319c1602440188ee28057382c0488ee3005600c672180d5000a00240288d551cfa000c01993ee80570044770802b0ea602dc70580911dc6002473e85bd000a01446aa8003006606a405381410fb62034afa823e8057382c0488ee300223b840288003000a002401a8d551cfa30c4b9b8e42802300ac62c8c55000a00240288d551cfa000c04f81b125e21f743ec87db204e1fc47b98031008e18ec5fe8a8b1d4e177c02b80451dc616ec60a94d50022491ca5884ed0e66390c23c847724be1f2c705881f03ce239c1f140458056215c0238051008a000a023cee7006200146aa80091cfa014400192f10fb63dcc3ec87d10fba409c0d880471dbe485c753805d041e192a023cee7006200146aa80091cfa014400192f10fb63dcc0d880910dc63b8a018cee500a2000c015885707f63b9c0188ee3008b02441244031801239f434f80b70b7e0144001802b10ca215c2a384d70ed6167428f8085049100ae3ea80091cfa00140288d5525e2000a013c227022635640cd8d268043484400bc5db00e9))) (q (ReplayFast.packedGroup 6 0x1bc040848300da0244042808f0a52004c34f85fb126602dc00a8027002e00f4393805305b6004457c85e515e2465411d801b15ee1e3c5744015800e023c0098193000a34a403780810002120c036813317b2006402b8101002a23ec05c805a803306640d78d26801f0034003800f011e1a84009c007010a14a40c980051a5201bc03686090c1e004c00a80270132005ca7a92391395005e1ab8af30352383a00acd2900da3072009c007010a14a40c98009000a34a40368057001606640d7929917b2349a007c69d000e00140068091011e000425c849d0bf6004c0078efd1ab622dc45681a905e61bbc75689e9003d004e2fd800500023c0c6af88b7115a06a417986ef1d6227a470a400f89ae1e24006800700de000430185fb0026065c0d4889b001e3abc72587271c25003e00084b90bc23de4014863b1166214c16882cd115e1f0c34286830c5e10c40c786cd001d004e2fd8603000212e40028039010211cc6ae8239191a00a431d88b310960bcc1f295510b4a015c69389e928c60d5a006c005002600546af80070122356c00084b9002e1a7c0064017800a004c00380911ab600546af84d7011e17ec3018bdf17c6000425c806f010211cc6ae82390d42178445980290c76214c42588550f120b442d29551115e1f0c3e98d270d0a1a0c317872708621b343828d13117e01849074015800e023c30180050122356c5ef8be3000212e433c869d0d361a4434780b71aba08e403e85bd116621440f68b8d16620b44166880d047e1db409f83188027000425c926d24261f6c4068013002a005c000926d0fb63dcc25c9213000e0244042808f0a5e1a6c77b8efd253653542dd8e13000e1a74348868f171a10e405b807d0f1e071c1058b64802f001c048808f0d361a7434586910d1e3bf405b93cd00fa16f42c081ed171a229c5c540158026000425c88cd09da484c00a92550d361a74541897b1df9005600980010972484c00380910d363bdc77e85bb1505004e0038091002a004c00b800109721a7c05b893300323bfc2de8a82803301c477a85bf1505005e00a80130002079425c92130022233427692110bb6002434f80b712662a34a008a83024e1e549e84015802600040f284b92426004493687d510ca233427692110bb6001c694808100da3c0c0488085011e3bf428f85fb002a3bdc350858d27061ec430685431f12223a009c00103ca12e4909801124da1f544328f47119a13b490885db000e34a4037808100da004c7818091010a023c2948efd0a3e17ec00a8ef70d42005c70992931c962f642ab85d506e1005e02a80ff2ab6077401782bd02050056003806f00024a6c2dd8e132b0a1c9c72540138002079425c92130022000493687d90fa21f743e184b9119a13b490880070122023c34f86031266004c34f80b71dfe16f4499800124da1f743e18439061618d43c5840b0209004e00084b9000e1a7c05b8071010a14bc04785db00120204009808d059618a400a853714b62e245cd82a10f1a19d45cc40158c0600245108a230a861e5431a87431439004e003808f093a020409d81410a86007c15e803e8023000425c80071d5e3ac4048869f1d5a003601b80b68017007408b8056800f00040048007001a004c00580111dd639fca688eee8023000425a80111dee178400088ad1d5648443e08ab3022500460328001096a004474288ad1ce200543789529107d005600085e11d09004600092f10fb21f4438d813f2ae606c43ed8f73109e1f5442b806507da55ec5ea8011002e3c0a005c013001a001c0048005001600047068df11c1e384c25a8af32425004e00680070016004c7068e0f002a00246f8800125e21f643e8871b027e1f6c7b987d510ae0014579806501062f540088e15002f15243254015800212d400680430029004e34f800700260b2c00c8eeb0d36005a00cc01305960054000800d010201b497881b10fb21f44ab98c6105b612e40104015800200340048e7f096a3d543e6869b10ae52bc74340138002003400380090072004c00a84b51eaa1f3c34d87d7002e4bc493a8e86802f000401c92751df1005600680071dd6002473f81b118c2000403684b903ca484400b8ea8802702dc0068007001200040098eeb1cfe4bc40d885bf097206943ee92111112176c314848500ae0d1c39c87a28027003400380090102000425a8013003206c400a4019822600f40368c671d0219bc0d78057090a238492f401380ca000425a80b7001a002c93688cd24221f543ec86db10ae1f4438d8019027e004c30f83f310ea129200cc001001a12d40038009002b26b434d80668027000493687d90fa21c6c3ed8f730106152409f8011a4da1f5442b84b52422233403285dd0c3e0fcc27984a4801b00340028d5700ca000425a80390022022c0058d1301020b2ca7285a4801b00146ab80010016344c0048007002608e46ae80571a6e3564425885110ae3dcca068d5b001a06e469380a30a965bec34e8d5e802700140038009003a015c6ab80010022019425a8039011635640058d130102004c2ed813710a23dcc00a82c31ab500565f2806d2a3a127ca0e85a4802700146ab8065000212d401c80110116002c6898be5010201b403a85a4802300146ab80110f9a215c000806517aa1a6c6af40118f9e21340028010801b000425a8d371ab2) (q (ReplayFast.packedGroup 2 0x1a6c34f8e87016e1dac26b8ee88017001c004800d011e180c00080051a6e021425c800f0016044c74091af1be2004444d8e708023497c29a9390801f064c00380850a52023c00480051a6e34a4036800f17b238c424a81a31be2015c0808030801f175494c400d801e195400680010972002400280071a52) (ReplayFast.packedGroup 1 0x80510005000600084b900120014003800d1a6e02440478e830c06002c93681e524261f747388e85115e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39305 : (runProg 6 (evenMask 217) (s39305,get4 s39305 0) p39305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h24 h38 h52 h85 h88 h100 h102 h103 h104 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u120 := (R (R u104 (R (R (R Z2058 u100 100) u102 102) u103 103) 104) u112 112)
  have u72 := (R (R u104 (R (R (R Z2059 u100 100) u102 102) u103 103) 104) u112 112)
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s39305 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3446,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z742,Z4925,Z742,Z742⟩,⟨Z1537,(R (R Z6186 u24 24) u88 88),Z1537,Z1537⟩,⟨(R Z2593 u116 116),Z7205,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z141,Z3745,Z141,Z141⟩,⟨Z906,Z5147,Z906,Z906⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6489 u24 24) u88 88),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2824,(R (R Z7428 u24 24) u88 88),Z2824,Z2824⟩⟩,⟨⟨Z488,Z4112,Z488,Z488⟩,⟨(R u85 Z1128 85),(R Z5401 u112 112),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u108 Z2147 108),Z6871,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7681 u24 24) u88 88),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z654,(R Z4444 u112 112),Z654,Z654⟩,⟨(R u91 Z1392 91),(R Z5760 u100 100),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2365,Z7038,Z2365,Z2365⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3564,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z774,(R (R Z5014 u100 100) u112 112),Z774,Z774⟩,⟨(R u27 Z1554 27),Z6257,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2655 52),Z7262,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3813,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z931,Z5178,Z931,Z931⟩,⟨Z1787,Z6726,Z1787,Z1787⟩,⟨(R u120 (R (R Z2907 u88 88) u116 116) 120),Z7480,(R u120 (R (R Z2907 u88 88) u116 116) 120),(R u120 (R (R Z2907 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u27 Z518 27),Z4184,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1189 85),(R Z5488 u112 112),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2188,Z6915,Z2188,Z2188⟩,⟨(R u121 Z3138 121),Z7789,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z678,(R Z4528 u112 112),Z678,Z678⟩,⟨(R u91 Z1425 91),Z5805,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2405,Z7072,Z2405,Z2405⟩,(R Z3288 u56 56)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z801 u8 8),Z5076,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1592 91),Z6363,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 Z2712 37),(R (R Z7332 u24 24) u88 88),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u72 Z334 72),Z3859,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z977 91),Z5256,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1882 37),Z6768,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2940 121),Z7533,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z576,Z4272,Z576,Z576⟩,⟨Z1324,Z5596,Z1324,Z1324⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u112 112),Z6941,(R (R u108 (R Z2274 u100 100) 108) u112 112),(R (R u108 (R Z2274 u100 100) 108) u112 112)⟩,Z3181⟩,⟨⟨Z700,Z4604,Z700,Z700⟩,⟨(R u85 Z1493 85),Z5961,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R (R Z2457 u40 40) u44 44),(R (R Z7113 u24 24) u88 88),(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3661,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z852 u21 21),Z5115,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1644,(R (R Z6460 u24 24) u88 88),Z1644,Z1644⟩,⟨(R (R Z2776 u38 38) u56 56),Z7368,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3883,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1070 85),Z5355,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u121 Z2096 121),(R (R Z6819 u24 24) u88 88),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2974 121),(R (R Z7646 u24 24) u88 88),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4344 u112 112),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1363 27),Z5699,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2322 101),(R (R Z6981 u24 24) u88 88),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3207⟩,⟨⟨Z718,(R Z4672 u112 112),Z718,Z718⟩,⟨Z1518,(R (R Z6054 u24 24) u88 88),Z1518,Z1518⟩,⟨(R u52 Z2553 52),(R (R Z7176 u24 24) u88 88),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3469,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z753,(R Z4945 u112 112),Z753,Z753⟩,⟨Z1541,Z6197,Z1541,Z1541⟩,⟨Z2632,(R (R Z7227 u24 24) u88 88),Z2632,Z2632⟩⟩,⟨⟨(R Z163 u8 8),Z3750,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z910,(R Z5154 u100 100),Z910,Z910⟩,⟨(R Z1734 u38 38),Z6497,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2831 u56 56),(R (R Z7433 u24 24) u88 88),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z497,Z4132,Z497,Z497⟩,⟨Z1138,Z5409,Z1138,Z1138⟩,⟨(R u108 Z2154 108),Z6882,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u108 Z3094 108),Z7688,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z665 u69 69),Z4464,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1397 27),(R (R Z5771 u100 100) u112 112),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2379 u102 102) u112 112),Z7043,(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z778,Z5054,Z778,Z778⟩,⟨(R u27 Z1564 27),(R (R Z6302 u24 24) u88 88),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2662 52),Z7282,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3820,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z935,Z5190,Z935,Z935⟩,⟨Z1811,Z6739,Z1811,Z1811⟩,⟨(R u57 Z2924 57),(R (R Z7503 u24 24) u88 88),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4220,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1199 u88 88),(R Z5525 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2198 108),Z6921,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3149 121),Z7846,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z682,Z4548,Z682,Z682⟩,⟨(R u91 Z1429 91),(R Z5851 u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2421,Z7079,Z2421,Z2421⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u72 Z805 72),Z5080,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1603,Z6390,Z1603,Z1603⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7338 u24 24) u88 88),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u104 (R u72 Z388 72) 104),Z3863,(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨Z985,Z5262,Z985,Z985⟩,⟨(R u101 Z1898 101),Z6774,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2945 121),Z7554,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4288 u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1344,(R Z5636 u112 112),Z1344,Z1344⟩,⟨(R u37 Z2284 37),Z6949,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3193⟩,⟨⟨Z704,(R Z4624 u112 112),Z704,Z704⟩,⟨Z1502,(R (R Z5981 u24 24) u88 88),Z1502,Z1502⟩,⟨(R u57 Z2493 57),Z7118,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3668,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5127,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1653 u88 88),(R (R Z6473 u24 24) u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u120 Z2780 120),Z7387,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z460,Z3891,Z460,Z460⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5363 u100 100),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u121 Z2109 121),(R (R Z6826 u24 24) u88 88),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2978 121),(R (R Z7651 u24 24) u88 88),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z618,Z4364,Z618,Z618⟩,⟨(R u91 Z1379 91),(R Z5715 u100 100),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2335,Z7004,Z2335,Z2335⟩,Z3211⟩,⟨⟨Z722,Z4692,Z722,Z722⟩,⟨Z1523,Z6080,Z1523,Z1523⟩,⟨Z2573,Z7182,Z2573,Z2573⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3483,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z764,(R Z4992 u100 100),Z764,Z764⟩,⟨Z1545,Z6233,Z1545,Z1545⟩,⟨(R Z2641 u116 116),(R (R Z7233 u24 24) u88 88),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R u72 Z172 72),Z3756,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z920,Z5163,Z920,Z920⟩,⟨Z1758,Z6678,Z1758,Z1758⟩,⟨(R u120 Z2839 120),Z7447,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z504,(R Z4152 u100 100),Z504,Z504⟩,⟨(R Z1147 u88 88),(R Z5447 u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u108 Z2158 108),Z6903,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z3106 57),Z7703,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4488 u112 112),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1401 27),(R Z5776 u100 100),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2385,Z7051,Z2385,Z2385⟩,Z3270⟩⟩,⟨⟨⟨Z35,Z3579,Z35,Z35⟩,⟨Z784,Z5065,Z784,Z784⟩,⟨(R u27 Z1571 27),Z6313,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R u52 Z2669 52) u56 56),(R (R Z7295 u24 24) u88 88),(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3825,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u27 Z945 27),Z5202,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1817 u103 103),(R (R Z6752 u24 24) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z2932 121),(R (R Z7510 u24 24) u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4232,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5544 u100 100) u112 112),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2222,Z6929,Z2222,Z2222⟩,Z3161⟩,⟨⟨Z686,(R (R Z4564 u100 100) u112 112),Z686,Z686⟩,⟨(R Z1469 u21 21),Z5861,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R (R Z2430 u103 103) u112 112),Z7085,(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u72 Z811 72),Z5085,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R Z1628 u24 24),(R (R Z6451 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7343,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z3873,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R u52 Z1009 52),(R Z5297 u112 112),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u37 Z1969 37),Z6782,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2949 57),(R (R Z7633 u24 24) u88 88),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u108 Z598 108),Z4308,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1351,(R Z5671 u100 100),Z1351,Z1351⟩,⟨(R u101 Z2304 101),Z6957,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3198⟩,⟨⟨Z709,Z4644,Z709,Z709⟩,⟨Z1506,Z5985,Z1506,Z1506⟩,⟨(R u121 Z2519 121),Z7142,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3713,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z885,Z5133,Z885,Z885⟩,⟨(R Z1658 u88 88),(R (R Z6481 u24 24) u88 88),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R u120 Z2790 120),(R (R Z7399 u24 24) u88 88),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z475,Z4072,Z475,Z475⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5376 u100 100),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z2126,Z6837,Z2126,Z2126⟩,⟨(R u121 Z2982 121),(R (R Z7658 u24 24) u88 88),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z640,(R Z4395 u112 112),Z640,Z640⟩,⟨(R u91 Z1383 91),(R Z5735 u112 112),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2348,Z7022,Z2348,Z2348⟩,Z3233⟩,⟨⟨Z728,Z4724,Z728,Z728⟩,⟨Z1529,Z6112,Z1529,Z1529⟩,⟨Z2585,(R (R Z7190 u24 24) u88 88),Z2585,Z2585⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z770,Z4999,Z770,Z770⟩,⟨Z1549,(R (R Z6247 u24 24) u88 88),Z1549,Z1549⟩,⟨Z2646,Z7238,Z2646,Z2646⟩⟩,⟨⟨Z181,Z3763,Z181,Z181⟩,⟨Z926,(R Z5173 u112 112),Z926,Z926⟩,⟨(R Z1762 u100 100),(R (R Z6719 u24 24) u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 Z2887 120),Z7458,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z508,Z4168,Z508,Z508⟩,⟨(R (R Z1170 u21 21) u24 24),(R Z5471 u100 100),(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,⟨Z2162,Z6908,Z2162,Z2162⟩,⟨(R u57 Z3123 57),Z7757,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z674,Z4512,Z674,Z674⟩,⟨(R u91 Z1421 91),(R Z5786 u100 100),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2394,Z7065,Z2394,Z2394⟩,Z3277⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z793,Z5072,Z793,Z793⟩,⟨(R u91 Z1585 91),(R (R Z6353 u24 24) u88 88),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2700,Z7304,Z2700,Z2700⟩⟩,⟨⟨(R Z322 u8 8),Z3837,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z967 91),Z5249,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u52 Z1834 52),Z6759,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z2936 121),Z7520,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z560,Z4252,Z560,Z560⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5591 u112 112),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2265 108),Z6935,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3174⟩,⟨⟨Z690,(R Z4584 u100 100),Z690,Z690⟩,⟨(R u85 Z1481 85),(R (R Z5906 u24 24) u88 88),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2438,(R (R Z7107 u24 24) u88 88),Z2438,Z2438⟩,(R Z3313 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u72 Z820 72),(R Z5095 u112 112),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R Z1632 u24 24),(R (R Z6455 u24 24) u88 88),(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨Z2760,Z7357,Z2760,Z2760⟩⟩,⟨⟨(R u1 Z424 1),Z3879,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1037 u88 88) u116 116),Z5321,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u37 Z1973 37),(R (R Z6794 u24 24) u88 88),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2953 57),(R (R Z7640 u24 24) u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u108 Z604 108),Z4324,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1355,Z5684,Z1355,Z1355⟩,⟨(R u101 Z2313 101),(R (R Z6976 u24 24) u88 88),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3203⟩,⟨⟨Z714,(R Z4664 u112 112),Z714,Z714⟩,⟨Z1513,Z6009,Z1513,Z1513⟩,⟨Z2537,Z7164,Z2537,Z2537⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z898,(R Z5141 u112 112),Z898,Z898⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6485 u24 24) u88 88),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2806,Z7409,Z2806,Z2806⟩⟩,⟨⟨Z482,Z4088,Z482,Z482⟩,⟨Z1114,(R Z5381 u100 100),Z1114,Z1114⟩,⟨(R Z2140 u44 44),Z6850,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7676 u24 24) u88 88),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z647,Z4428,Z647,Z647⟩,⟨(R u91 Z1388 91),Z5750,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2354 u38 38),Z7028,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3247⟩,⟨⟨Z734,Z4905,Z734,Z734⟩,⟨Z1533,Z6160,Z1533,Z1533⟩,⟨(R Z2589 u116 116),Z7197,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3449,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z744,(R Z4930 u112 112),Z744,Z744⟩,⟨Z1538,(R (R Z6187 u24 24) u88 88),Z1538,Z1538⟩,⟨Z2594,Z7206,Z2594,Z2594⟩⟩,⟨⟨Z151,Z3746,Z151,Z151⟩,⟨Z907,(R (R Z5150 u100 100) u112 112),Z907,Z907⟩,⟨Z1712,(R (R Z6490 u24 24) u88 88),Z1712,Z1712⟩,⟨(R Z2827 u56 56),(R (R Z7429 u24 24) u88 88),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z491,Z4116,Z491,Z491⟩,⟨(R u85 Z1129 85),(R Z5402 u112 112),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2148,Z6875,Z2148,Z2148⟩,⟨Z3052,(R (R Z7685 u24 24) u88 88),Z3052,Z3052⟩⟩,⟨⟨Z657,Z4448,Z657,Z657⟩,⟨(R u91 Z1393 91),(R Z5767 u100 100),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2374,Z7039,Z2374,Z2374⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3569,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z775,(R Z5020 u100 100),Z775,Z775⟩,⟨(R u27 Z1558 27),Z6273,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2656 52),Z7263,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3816,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z932,Z5180,Z932,Z932⟩,⟨Z1788,Z6728,Z1788,Z1788⟩,⟨(R u57 Z2915 57),Z7488,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4188,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1190 85),(R Z5492 u112 112),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2193 u44 44),Z6916,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3142 121),Z7794,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z679,Z4532,Z679,Z679⟩,⟨(R u91 Z1426 91),(R Z5840 u112 112),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2406,Z7073,Z2406,Z2406⟩,(R Z3290 u56 56)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z802 u8 8),Z5077,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1596 91),Z6364,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2729 101),(R (R Z7333 u24 24) u88 88),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3860,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u91 Z979 91),(R Z5258 u100 100),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1883 37),Z6769,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2941 121),Z7536,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z579,(R Z4276 u100 100),Z579,Z579⟩,⟨Z1329,(R Z5601 u112 112),Z1329,Z1329⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u112 112),Z6943,(R (R u108 (R Z2275 u100 100) 108) u112 112),(R (R u108 (R Z2275 u100 100) 108) u112 112)⟩,Z3187⟩,⟨⟨Z701,Z4612,Z701,Z701⟩,⟨Z1496,Z5965,Z1496,Z1496⟩,⟨(R Z2458 u44 44),(R (R Z7115 u24 24) u88 88),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3663,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u65 Z859 65),Z5116,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1645,(R (R Z6469 u24 24) u88 88),Z1645,Z1645⟩,⟨(R (R Z2777 u38 38) u56 56),Z7383,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3885,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1073 85),(R Z5356 u112 112),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u121 Z2100 121),(R (R Z6820 u24 24) u88 88),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2975 121),(R (R Z7647 u24 24) u88 88),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4348,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1365 27),Z5705,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2325,Z6986,Z2325,Z2325⟩,Z3208⟩,⟨⟨Z719,Z4676,Z719,Z719⟩,⟨Z1519,(R (R Z6055 u24 24) u88 88),Z1519,Z1519⟩,⟨(R u52 Z2554 52),Z7177,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3470,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z754,Z4946,Z754,Z754⟩,⟨Z1542,Z6212,Z1542,Z1542⟩,⟨Z2633,(R (R Z7228 u24 24) u88 88),Z2633,Z2633⟩⟩,⟨⟨(R Z164 u8 8),Z3752,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z911,(R Z5155 u100 100),Z911,Z911⟩,⟨(R Z1735 u38 38),Z6509,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 Z2833 120),Z7434,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z498,Z4140,Z498,Z498⟩,⟨Z1139,Z5415,Z1139,Z1139⟩,⟨(R u108 Z2155 108),(R (R Z6889 u24 24) u88 88),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u108 Z3097 108),Z7691,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z666 u69 69),Z4468,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1398 27),(R (R Z5772 u100 100) u112 112),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2380 u102 102),Z7044,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3265⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z780,Z5061,Z780,Z780⟩,⟨(R u27 Z1565 27),(R (R Z6304 u24 24) u88 88),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2663 52),Z7284,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3822,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z936,Z5191,Z936,Z936⟩,⟨(R (R Z1812 u100 100) u103 103),Z6745,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u57 Z2929 57),(R (R Z7506 u24 24) u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4224,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1254,Z5526,Z1254,Z1254⟩,⟨(R u108 Z2201 108),Z6922,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3150 121),Z7847,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z683,Z4552,Z683,Z683⟩,⟨Z1446,(R Z5852 u112 112),Z1446,Z1446⟩,⟨Z2424,Z7080,Z2424,Z2424⟩,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z806,(R Z5081 u112 112),Z806,Z806⟩,⟨Z1606,Z6395,Z1606,Z1606⟩,⟨(R u101 Z2738 101),(R (R Z7340 u24 24) u88 88),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z3864,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z989,(R (R Z5270 u100 100) u112 112),Z989,Z989⟩,⟨(R u101 Z1899 101),Z6776,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2946,Z7556,Z2946,Z2946⟩⟩,⟨⟨(R Z590 u44 44),Z4292,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1345,Z5646,Z1345,Z1345⟩,⟨(R u37 Z2285 37),Z6950,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3194⟩,⟨⟨Z705,Z4628,Z705,Z705⟩,⟨Z1503,(R (R Z5982 u24 24) u88 88),Z1503,Z1503⟩,⟨(R u57 Z2499 57),Z7132,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3670,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z5128 u100 100),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1654 u88 88),(R (R Z6474 u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u120 Z2781 120),Z7389,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z463,Z4052,Z463,Z463⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5366 u112 112),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z2112,(R (R Z6827 u24 24) u88 88),Z2112,Z2112⟩,⟨(R u121 Z2979 121),(R (R Z7654 u24 24) u88 88),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z621,Z4368,Z621,Z621⟩,⟨(R u91 Z1380 91),(R Z5716 u100 100),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2341,Z7006,Z2341,Z2341⟩,Z3219⟩,⟨⟨Z723,Z4700,Z723,Z723⟩,⟨Z1525,Z6084,Z1525,Z1525⟩,⟨Z2574,Z7185,Z2574,Z2574⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3489,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z765,Z4993,Z765,Z765⟩,⟨Z1546,Z6237,Z1546,Z1546⟩,⟨(R Z2642 u116 116),(R (R Z7235 u24 24) u88 88),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z175,Z3757,Z175,Z175⟩,⟨Z921,(R Z5165 u112 112),Z921,Z921⟩,⟨(R (R Z1759 u100 100) u102 102),Z6680,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u120 Z2841 120),Z7448,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z505,Z4156,Z505,Z505⟩,⟨Z1148,(R Z5457 u112 112),Z1148,Z1148⟩,⟨(R u108 Z2159 108),(R (R Z6905 u24 24) u88 88),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z3110 57),Z7735,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z671,Z4496,Z671,Z671⟩,⟨(R u27 Z1402 27),(R Z5778 u100 100),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2388,Z7052,Z2388,Z2388⟩,Z3271⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z787,(R Z5066 u112 112),Z787,Z787⟩,⟨(R u27 Z1572 27),Z6325,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R u52 Z2670 52) u56 56),Z7296,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨Z300,Z3830,Z300,Z300⟩,⟨(R u27 Z951 27),Z5216,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u52 Z1821 52),Z6754,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u121 Z2933 121),(R (R Z7511 u24 24) u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4236,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5550 u100 100),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2252 108),Z6930,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3166⟩,⟨⟨Z687,(R Z4568 u100 100),Z687,Z687⟩,⟨Z1470,Z5862,Z1470,Z1470⟩,⟨(R (R Z2432 u103 103) u112 112),Z7089,(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u72 Z814 72),Z5086,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1629,(R (R Z6452 u24 24) u88 88),Z1629,Z1629⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7347,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,⟨Z1018,Z5314,Z1018,Z1018⟩,⟨(R u37 Z1970 37),Z6787,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2950 57),(R (R Z7634 u24 24) u88 88),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4311,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1352,Z5674,Z1352,Z1352⟩,⟨(R u101 Z2307 101),(R (R Z6971 u24 24) u88 88),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3200⟩,⟨⟨Z710,Z4648,Z710,Z710⟩,⟨Z1507,Z5993,Z1507,Z1507⟩,⟨(R u121 Z2523 121),Z7143,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z887,Z5135,Z887,Z887⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6482 u24 24) u88 88),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u120 Z2792 120),Z7401,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z478,Z4076,Z478,Z478⟩,⟨Z1095,(R Z5377 u100 100),Z1095,Z1095⟩,⟨Z2134,Z6842,Z2134,Z2134⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7659 u24 24) u88 88),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z642,(R Z4396 u112 112),Z642,Z642⟩,⟨(R u91 Z1384 91),(R Z5736 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2350 u38 38),Z7024,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3234⟩,⟨⟨Z729,Z4728,Z729,Z729⟩,⟨Z1530,(R (R Z6121 u24 24) u88 88),Z1530,Z1530⟩,⟨Z2586,Z7191,Z2586,Z2586⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3539,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z771,Z5000,Z771,Z771⟩,⟨Z1551,(R (R Z6248 u24 24) u88 88),Z1551,Z1551⟩,⟨(R u52 Z2649 52),Z7242,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u72 Z184 72),Z3799,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z927,(R Z5175 u112 112),Z927,Z927⟩,⟨(R Z1763 u102 102),Z6721,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z7459,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨Z509,Z4172,Z509,Z509⟩,⟨(R u85 Z1186 85),(R Z5472 u100 100),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2163,Z6911,Z2163,Z2163⟩,⟨(R u121 Z3132 121),Z7761,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z675,(R Z4516 u100 100),Z675,Z675⟩,⟨(R u91 Z1422 91),(R Z5787 u100 100),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2401,Z7068,Z2401,Z2401⟩,Z3280⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3602,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z796,Z5073,Z796,Z796⟩,⟨(R u91 Z1586 91),(R (R Z6354 u24 24) u88 88),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 Z2703 37),(R (R Z7308 u24 24) u88 88),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z323 u8 8),Z3840,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z970 91),(R Z5251 u112 112),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1879 37),Z6761,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2937 121),Z7525,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z565,Z4256,Z565,Z565⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5592,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u112 112),Z6936,(R (R u108 (R Z2270 u100 100) 108) u112 112),(R (R u108 (R Z2270 u100 100) 108) u112 112)⟩,Z3175⟩,⟨⟨Z691,(R Z4588 u100 100),Z691,Z691⟩,⟨(R u85 Z1482 85),Z5918,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2439,(R (R Z7108 u24 24) u88 88),Z2439,Z2439⟩,Z3317⟩⟩,⟨⟨⟨Z87,Z3645,Z87,Z87⟩,⟨(R Z826 u112 112),Z5100,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1635,(R (R Z6456 u24 24) u88 88),Z1635,Z1635⟩,⟨Z2762,Z7360,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1038 u88 88) u116 116),Z5328,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u37 Z1974 37),Z6796,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2954 57),(R (R Z7641 u24 24) u88 88),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z605,Z4328,Z605,Z605⟩,⟨Z1356,(R Z5688 u112 112),Z1356,Z1356⟩,⟨(R u101 Z2316 101),(R (R Z6977 u24 24) u88 88),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3204⟩,⟨⟨Z715,(R Z4667 u112 112),Z715,Z715⟩,⟨Z1514,Z6036,Z1514,Z1514⟩,⟨Z2541,Z7171,Z2541,Z2541⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3724,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z901,Z5142,Z901,Z901⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6486 u24 24) u88 88),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2817,(R (R Z7423 u24 24) u88 88),Z2817,Z2817⟩⟩,⟨⟨Z484,(R Z4096 u112 112),Z484,Z484⟩,⟨Z1115,(R Z5383 u112 112),Z1115,Z1115⟩,⟨(R Z2141 u44 44),Z6851,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7677 u24 24) u88 88),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z648,(R Z4432 u100 100),Z648,Z648⟩,⟨(R u91 Z1389 91),Z5751,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2355 u38 38),Z7029,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3251⟩,⟨⟨Z735,Z4909,Z735,Z735⟩,⟨Z1534,Z6173,Z1534,Z1534⟩,⟨(R Z2590 u116 116),Z7199,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z747,Z4937,Z747,Z747⟩,⟨Z1539,(R (R Z6188 u24 24) u88 88),Z1539,Z1539⟩,⟨(R u52 Z2600 52),Z7210,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨Z161,Z3747,Z161,Z161⟩,⟨Z908,(R Z5151 u100 100),Z908,Z908⟩,⟨Z1726,(R (R Z6491 u24 24) u88 88),Z1726,Z1726⟩,⟨(R Z2829 u56 56),(R (R Z7431 u24 24) u88 88),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z495,Z4124,Z495,Z495⟩,⟨(R u85 Z1130 85),Z5403,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2150,Z6876,Z2150,Z2150⟩,⟨(R Z3075 u44 44),(R (R Z7686 u24 24) u88 88),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z660,Z4452,Z660,Z660⟩,⟨Z1394,(R (R Z5768 u100 100) u112 112),Z1394,Z1394⟩,⟨(R (R Z2376 u102 102) u112 112),(R (R Z7041 u24 24) u88 88),(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z776,(R Z5041 u112 112),Z776,Z776⟩,⟨(R u27 Z1559 27),Z6293,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2657 52),Z7278,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨Z247,Z3817,Z247,Z247⟩,⟨Z933,Z5181,Z933,Z933⟩,⟨Z1789,Z6729,Z1789,Z1789⟩,⟨(R u57 Z2917 57),(R (R Z7501 u24 24) u88 88),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u27 Z532 27),Z4204,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨Z1193,Z5494,Z1193,Z1193⟩,⟨(R Z2195 u44 44),Z6917,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z3143 121),Z7834,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z680,Z4536,Z680,Z680⟩,⟨(R u91 Z1427 91),(R Z5841 u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2407,Z7076,Z2407,Z2407⟩,Z3291⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z803 u8 8),(R Z5078 u100 100),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1597 91),Z6365,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2732 101),(R (R Z7334 u24 24) u88 88),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z3861,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u91 Z980 91),Z5259,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1885 37),Z6770,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2942 121),Z7537,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z582,Z4280,Z582,Z582⟩,⟨Z1330,Z5603,Z1330,Z1330⟩,⟨Z2276,Z6944,Z2276,Z2276⟩,Z3188⟩,⟨⟨Z702,Z4616,Z702,Z702⟩,⟨Z1500,Z5969,Z1500,Z1500⟩,⟨Z2488,(R (R Z7116 u24 24) u88 88),Z2488,Z2488⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3665,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z5117 u100 100),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1648,(R (R Z6471 u24 24) u88 88),Z1648,Z1648⟩,⟨(R Z2778 u38 38),Z7385,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z455,Z3886,Z455,Z455⟩,⟨(R u85 Z1077 85),Z5358,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u121 Z2102 121),(R (R Z6823 u24 24) u88 88),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2976 121),(R (R Z7649 u24 24) u88 88),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4352,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1377 27),(R (R Z5710 u100 100) u112 112),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2329,Z6995,Z2329,Z2329⟩,Z3209⟩,⟨⟨Z720,Z4684,Z720,Z720⟩,⟨Z1520,(R (R Z6056 u24 24) u88 88),Z1520,Z1520⟩,⟨(R u52 Z2557 52),Z7178,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3472,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z760,Z4949,Z760,Z760⟩,⟨Z1543,Z6213,Z1543,Z1543⟩,⟨Z2636,(R (R Z7229 u24 24) u88 88),Z2636,Z2636⟩⟩,⟨⟨(R Z166 u8 8),Z3754,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z914,(R Z5156 u100 100),Z914,Z914⟩,⟨Z1736,Z6513,Z1736,Z1736⟩,⟨(R u120 Z2834 120),Z7438,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z499,Z4144,Z499,Z499⟩,⟨Z1140,Z5417,Z1140,Z1140⟩,⟨(R u108 Z2156 108),Z6901,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R Z3100 u116 116),Z7695,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z668 u69 69),Z4472,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1399 27),(R (R Z5773 u100 100) u112 112),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2381 u102 102) u112 112),Z7047,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,Z3267⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3577,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z781,Z5062,Z781,Z781⟩,⟨(R u27 Z1566 27),Z6305,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2667 52),Z7285,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R Z272 u38 38),Z3823,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u27 Z938 27),Z5192,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6749,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u121 Z2930 121),(R (R Z7507 u24 24) u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4227 u112 112),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5527,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2203 108),Z6926,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3155⟩,⟨⟨Z684,(R Z4556 u100 100),Z684,Z684⟩,⟨Z1447,Z5854,Z1447,Z1447⟩,⟨Z2427,Z7081,Z2427,Z2427⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u72 Z808 72),Z5082,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1618,(R (R Z6449 u24 24) u88 88),Z1618,Z1618⟩,⟨(R u101 Z2740 101),(R (R Z7341 u24 24) u88 88),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z3866,(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨(R u52 Z999 52),(R Z5276 u100 100),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u101 Z1901 101),Z6778,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2947 57),Z7558,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z592,Z4296,Z592,Z592⟩,⟨Z1347,(R Z5656 u112 112),Z1347,Z1347⟩,⟨(R u37 Z2290 37),Z6953,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3196⟩,⟨⟨Z706,Z4632,Z706,Z706⟩,⟨Z1504,(R (R Z5983 u24 24) u88 88),Z1504,Z1504⟩,⟨(R u57 Z2503 57),Z7134,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z883,Z5129,Z883,Z883⟩,⟨(R Z1656 u88 88),(R (R Z6475 u24 24) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u120 Z2783 120),Z7390,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z471,Z4056,Z471,Z471⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5368,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z2117,(R (R Z6828 u24 24) u88 88),Z2117,Z2117⟩,⟨(R u121 Z2980 121),(R (R Z7655 u24 24) u88 88),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z630,(R Z4384 u100 100),Z630,Z630⟩,⟨(R u91 Z1381 91),(R Z5732 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2342,Z7007,Z2342,Z2342⟩,Z3221⟩,⟨⟨Z724,Z4704,Z724,Z724⟩,⟨Z1527,Z6100,Z1527,Z1527⟩,⟨Z2577,Z7186,Z2577,Z2577⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3491,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z766,(R Z4995 u112 112),Z766,Z766⟩,⟨Z1547,(R (R Z6245 u24 24) u88 88),Z1547,Z1547⟩,⟨(R Z2644 u116 116),(R (R Z7236 u24 24) u88 88),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u72 Z178 72),Z3760,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z922,Z5171,Z922,Z922⟩,⟨(R (R Z1760 u100 100) u102 102),Z6714,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2845,Z7450,Z2845,Z2845⟩⟩,⟨⟨Z506,Z4160,Z506,Z506⟩,⟨Z1167,Z5458,Z1167,Z1167⟩,⟨Z2160,Z6906,Z2160,Z2160⟩,⟨(R u57 Z3112 57),Z7739,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z672,Z4504,Z672,Z672⟩,⟨(R u27 Z1403 27),(R Z5780 u100 100),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2389,(R (R Z7056 u24 24) u88 88),Z2389,Z2389⟩,Z3274⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z789,Z5067,Z789,Z789⟩,⟨(R u91 Z1580 91),Z6328,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R u52 Z2672 52) u56 56),Z7297,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨Z317,Z3833,Z317,Z317⟩,⟨(R u27 Z954 27),Z5235,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1822,Z6755,Z1822,Z1822⟩,⟨(R u121 Z2934 121),Z7512,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4244,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5588 u100 100),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2253 108),Z6931,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3172⟩,⟨⟨Z688,(R Z4572 u100 100),Z688,Z688⟩,⟨(R u85 Z1475 85),Z5872,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R (R Z2433 u103 103) u112 112),Z7092,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z815,Z5087,Z815,Z815⟩,⟨(R Z1630 u24 24),(R (R Z6453 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2753,Z7351,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z411 1),Z3875,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1029,Z5316,Z1029,Z1029⟩,⟨(R u37 Z1971 37),Z6790,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2951 57),(R (R Z7637 u24 24) u88 88),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z602,Z4312,Z602,Z602⟩,⟨Z1353,Z5675,Z1353,Z1353⟩,⟨(R u101 Z2310 101),(R (R Z6972 u24 24) u88 88),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3201⟩,⟨⟨Z712,(R Z4652 u112 112),Z712,Z712⟩,⟨Z1511,Z6005,Z1511,Z1511⟩,⟨(R u121 Z2525 121),Z7160,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3718,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z894,Z5136,Z894,Z894⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6483 u24 24) u88 88),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u120 Z2794 120),Z7405,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z480,Z4080,Z480,Z480⟩,⟨Z1112,(R Z5379 u100 100),Z1112,Z1112⟩,⟨Z2135,Z6843,Z2135,Z2135⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7673 u24 24) u88 88),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z643,Z4400,Z643,Z643⟩,⟨(R u91 Z1385 91),(R Z5737 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2351 u38 38),Z7025,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3240⟩,⟨⟨Z731,Z4732,Z731,Z731⟩,⟨Z1531,(R (R Z6122 u24 24) u88 88),Z1531,Z1531⟩,⟨Z2587,Z7192,Z2587,Z2587⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z772,(R Z5002 u100 100),Z772,Z772⟩,⟨Z1552,Z6250,Z1552,Z1552⟩,⟨(R u52 Z2650 52),Z7251,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R Z191 u100 100),Z3810,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z929,(R Z5176 u112 112),Z929,Z929⟩,⟨Z1765,Z6722,Z1765,Z1765⟩,⟨(R u120 (R u104 Z2893 104) 120),Z7474,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨Z510,Z4180,Z510,Z510⟩,⟨(R u85 Z1187 85),(R Z5474 u112 112),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2168,Z6912,Z2168,Z2168⟩,⟨(R u121 Z3136 121),Z7784,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z676,Z4520,Z676,Z676⟩,⟨(R u91 Z1423 91),(R Z5788 u100 100),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2403,(R (R Z7070 u24 24) u88 88),Z2403,Z2403⟩,Z3283⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3603,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z798 u8 8),Z5074,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1590 91),(R (R Z6355 u24 24) u88 88),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 Z2706 37),Z7310,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z324 u8 8),Z3854,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z971 91),Z5253,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1880 37),Z6763,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2938 121),Z7526,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z567,Z4264,Z567,Z567⟩,⟨Z1307,Z5593,Z1307,Z1307⟩,⟨(R (R u108 (R Z2271 u100 100) 108) u112 112),Z6937,(R (R u108 (R Z2271 u100 100) 108) u112 112),(R (R u108 (R Z2271 u100 100) 108) u112 112)⟩,Z3178⟩,⟨⟨Z698,(R Z4596 u112 112),Z698,Z698⟩,⟨Z1483,Z5954,Z1483,Z1483⟩,⟨Z2445,(R (R Z7109 u24 24) u88 88),Z2445,Z2445⟩,Z3319⟩⟩,⟨⟨⟨Z88,Z3649,Z88,Z88⟩,⟨Z830,Z5101,Z830,Z830⟩,⟨Z1636,(R (R Z6457 u24 24) u88 88),Z1636,Z1636⟩,⟨Z2771,Z7364,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z437 65),Z3881,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1040 u88 88) u116 116),Z5340,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u57 Z2067 57),Z6803,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2955 57),(R (R Z7642 u24 24) u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4332 u100 100),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1357,(R Z5690 u112 112),Z1357,Z1357⟩,⟨(R u101 Z2317 101),(R (R Z6979 u24 24) u88 88),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3205⟩,⟨⟨Z716,(R Z4668 u112 112),Z716,Z716⟩,⟨Z1515,Z6044,Z1515,Z1515⟩,⟨(R u52 Z2544 52),Z7173,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3742,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z904,Z5145,Z904,Z904⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6487 u24 24) u88 88),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2819,(R (R Z7424 u24 24) u88 88),Z2819,Z2819⟩⟩,⟨⟨Z485,Z4100,Z485,Z485⟩,⟨(R u85 Z1126 85),Z5388,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u108 Z2144 108),Z6854,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7679 u24 24) u88 88),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z650,Z4436,Z650,Z650⟩,⟨(R u91 Z1390 91),Z5752,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2361,Z7030,Z2361,Z2361⟩,Z3257⟩,⟨⟨Z738,Z4910,Z738,Z738⟩,⟨Z1535,Z6176,Z1535,Z1535⟩,⟨(R Z2591 u116 116),Z7201,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3465,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z752,Z4940,Z752,Z752⟩,⟨Z1540,Z6192,Z1540,Z1540⟩,⟨Z2613,Z7212,Z2613,Z2613⟩⟩,⟨⟨(R Z162 u8 8),Z3749,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z909,(R Z5152 u100 100),Z909,Z909⟩,⟨(R Z1733 u38 38),(R (R Z6492 u24 24) u88 88),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2830 u56 56),(R (R Z7432 u24 24) u88 88),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z496,Z4128,Z496,Z496⟩,⟨(R u85 Z1131 85),Z5405,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2152,Z6877,Z2152,Z2152⟩,⟨(R u108 Z3090 108),(R (R Z7687 u24 24) u88 88),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z663,Z4460,Z663,Z663⟩,⟨(R u27 Z1395 27),(R (R Z5769 u100 100) u112 112),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2377 u102 102) u112 112),Z7042,(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3572,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z777,Z5044,Z777,Z777⟩,⟨(R u27 Z1560 27),(R (R Z6301 u24 24) u88 88),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2661 52),Z7280,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3818,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z934,Z5184,Z934,Z934⟩,⟨Z1791,(R (R Z6736 u24 24) u88 88),Z1791,Z1791⟩,⟨(R u57 Z2918 57),(R (R Z7502 u24 24) u88 88),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4216 u100 100),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1194,Z5496,Z1194,Z1194⟩,⟨(R u108 Z2197 108),(R (R Z6920 u24 24) u88 88),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3144 121),Z7835,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z681,Z4544,Z681,Z681⟩,⟨(R u91 Z1428 91),(R Z5850 u112 112),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2420,Z7077,Z2420,Z2420⟩,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z804,Z5079,Z804,Z804⟩,⟨(R u91 Z1598 91),Z6381,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2734 101),(R (R Z7337 u24 24) u88 88),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3862,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u91 Z982 91),(R Z5261 u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6773,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2943 121),Z7552,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4287 u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1331,(R Z5616 u100 100),Z1331,Z1331⟩,⟨(R u37 Z2278 37),(R (R Z6947 u24 24) u88 88),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3192⟩,⟨⟨Z703,Z4620,Z703,Z703⟩,⟨Z1501,Z5973,Z1501,Z1501⟩,⟨(R u57 Z2490 57),(R (R Z7117 u24 24) u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3666,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u65 Z866 65),Z5125,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1651,(R (R Z6472 u24 24) u88 88),Z1651,Z1651⟩,⟨(R (R Z2779 u38 38) u56 56),Z7386,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z459,Z3890,Z459,Z459⟩,⟨(R u85 Z1086 85),Z5361,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R u121 Z2106 121),(R (R Z6824 u24 24) u88 88),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2977 121),(R (R Z7650 u24 24) u88 88),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z612,Z4360,Z612,Z612⟩,⟨(R u91 Z1378 91),(R Z5712 u100 100),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2332,Z7003,Z2332,Z2332⟩,Z3210⟩,⟨⟨Z721,Z4688,Z721,Z721⟩,⟨Z1521,Z6064,Z1521,Z1521⟩,⟨Z2560,Z7179,Z2560,Z2560⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3475,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z761,Z4979,Z761,Z761⟩,⟨Z1544,Z6221,Z1544,Z1544⟩,⟨Z2639,(R (R Z7232 u24 24) u88 88),Z2639,Z2639⟩⟩,⟨⟨(R Z167 u8 8),Z3755,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z918,Z5159,Z918,Z918⟩,⟨(R Z1737 u38 38),Z6664,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u120 Z2837 120),Z7442,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z501,Z4148,Z501,Z501⟩,⟨Z1141,(R Z5436 u112 112),Z1141,Z1141⟩,⟨(R u108 Z2157 108),Z6902,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3105,Z7696,Z3105,Z3105⟩⟩,⟨⟨(R Z669 u69 69),(R Z4476 u100 100),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1400 27),(R Z5774 u100 100),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2382,Z7050,Z2382,Z2382⟩,Z3268⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3578,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z783,(R Z5063 u100 100),Z783,Z783⟩,⟨(R u27 Z1570 27),Z6312,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R u52 Z2668 52) u56 56),Z7293,(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩⟩,⟨⟨(R u72 Z287 72),Z3824,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u27 Z941 27),Z5196,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6750,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z2931 121),(R (R Z7509 u24 24) u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4228 u112 112),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5529,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2205 108),Z6927,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3158⟩,⟨⟨Z685,(R Z4560 u100 100),Z685,Z685⟩,⟨Z1463,Z5860,Z1463,Z1463⟩,⟨(R (R Z2429 u103 103) u112 112),(R (R Z7083 u24 24) u88 88),(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z809,Z5083,Z809,Z809⟩,⟨Z1622,(R (R Z6450 u24 24) u88 88),Z1622,Z1622⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7342 u24 24) u88 88),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z3868,(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨(R u52 Z1005 52),(R Z5292 u112 112),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R Z6781 u24 24) u88 88),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R u57 Z2948 57),Z7564,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4304,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1350,(R Z5666 u100 100),Z1350,Z1350⟩,⟨(R u37 Z2291 37),Z6956,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3197⟩,⟨⟨Z707,Z4640,Z707,Z707⟩,⟨Z1505,(R (R Z5984 u24 24) u88 88),Z1505,Z1505⟩,⟨(R u121 Z2516 121),Z7136,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z884,(R Z5131 u112 112),Z884,Z884⟩,⟨(R Z1657 u88 88),(R (R Z6476 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2784,Z7395,Z2784,Z2784⟩⟩,⟨⟨Z472,Z4060,Z472,Z472⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5371,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z2122,Z6833,Z2122,Z2122⟩,⟨(R u121 Z2981 121),(R (R Z7657 u24 24) u88 88),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z639,Z4388,Z639,Z639⟩,⟨(R u91 Z1382 91),(R Z5733 u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2345,Z7008,Z2345,Z2345⟩,Z3232⟩,⟨⟨Z726,Z4708,Z726,Z726⟩,⟨Z1528,Z6104,Z1528,Z1528⟩,⟨Z2584,Z7188,Z2584,Z2584⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3495,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z768,Z4997,Z768,Z768⟩,⟨Z1548,(R (R Z6246 u24 24) u88 88),Z1548,Z1548⟩,⟨(R Z2645 u116 116),(R (R Z7237 u24 24) u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u72 Z179 72),Z3762,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z924,(R Z5172 u112 112),Z924,Z924⟩,⟨(R (R Z1761 u100 100) u102 102),Z6715,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2858 u103 103),Z7455,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z507,(R Z4164 u112 112),Z507,Z507⟩,⟨(R (R Z1169 u21 21) u24 24),Z5459,(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,⟨Z2161,Z6907,Z2161,Z2161⟩,⟨(R u57 Z3118 57),Z7756,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z673,Z4508,Z673,Z673⟩,⟨(R u27 Z1404 27),(R Z5782 u100 100),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2392,Z7058,Z2392,Z2392⟩,Z3276⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3593,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z790,Z5070,Z790,Z790⟩,⟨(R u91 Z1584 91),Z6329,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R u52 Z2673 52) u56 56),Z7301,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨(R Z321 u8 8),Z3835,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z964 91),(R Z5248 u100 100),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u52 Z1828 52),Z6758,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u121 Z2935 121),Z7513,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4248,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5590,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2259 108),(R (R Z6934 u24 24) u88 88),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3173⟩,⟨⟨Z689,(R Z4580 u100 100),Z689,Z689⟩,⟨Z1476,Z5874,Z1476,Z1476⟩,⟨(R Z2434 u103 103),Z7093,(R Z2434 u103 103),(R Z2434 u103 103)⟩,(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u72 Z817 72),Z5093,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R Z1631 u24 24),(R (R Z6454 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2758,Z7356,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z417 1),Z3876,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1036 u88 88),Z5318,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1972 37),Z6792,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2952 57),(R (R Z7638 u24 24) u88 88),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z603,Z4320,Z603,Z603⟩,⟨Z1354,Z5682,Z1354,Z1354⟩,⟨(R u101 Z2311 101),(R (R Z6973 u24 24) u88 88),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3202⟩,⟨⟨Z713,(R Z4656 u112 112),Z713,Z713⟩,⟨Z1512,Z6008,Z1512,Z1512⟩,⟨(R u121 Z2529 121),Z7161,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z896,(R Z5138 u100 100),Z896,Z896⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6484 u24 24) u88 88),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2804 u102 102),Z7408,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z481,(R Z4084 u100 100),Z481,Z481⟩,⟨Z1113,(R Z5380 u100 100),Z1113,Z1113⟩,⟨Z2137,Z6845,Z2137,Z2137⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7675 u24 24) u88 88),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z644,Z4424,Z644,Z644⟩,⟨(R u91 Z1387 91),Z5738,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2353 u38 38),Z7026,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3245⟩,⟨⟨Z733,Z4904,Z733,Z733⟩,⟨Z1532,(R (R Z6124 u24 24) u88 88),Z1532,Z1532⟩,⟨(R Z2588 u116 116),Z7196,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z773,(R Z5005 u112 112),Z773,Z773⟩,⟨Z1553,Z6252,Z1553,Z1553⟩,⟨(R u52 Z2651 52),Z7259,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3811,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z930,(R Z5177 u112 112),Z930,Z930⟩,⟨Z1786,Z6725,Z1786,Z1786⟩,⟨(R u120 (R u104 Z2899 104) 120),Z7476,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨Z511,Z4183,Z511,Z511⟩,⟨(R u85 Z1188 85),Z5479,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2170,Z6914,Z2170,Z2170⟩,⟨(R u121 Z3137 121),Z7785,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z677,Z4524,Z677,Z677⟩,⟨(R u91 Z1424 91),(R Z5796 u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2404,Z7071,Z2404,Z2404⟩,(R Z3285 u56 56)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z799 u8 8),Z5075,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1591 91),Z6362,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 Z2708 37),Z7318,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z326,Z3858,Z326,Z326⟩,⟨(R u91 Z973 91),Z5255,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1881 37),(R (R Z6767 u24 24) u88 88),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2939 121),Z7528,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z570,Z4268,Z570,Z570⟩,⟨Z1318,Z5595,Z1318,Z1318⟩,⟨(R (R u108 Z2272 108) u112 112),Z6940,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,Z3180⟩,⟨⟨Z699,Z4600,Z699,Z699⟩,⟨(R u85 Z1487 85),Z5956,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2451,(R (R Z7112 u24 24) u88 88),Z2451,Z2451⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u1 Z833 1),Z5103,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1642,(R (R Z6458 u24 24) u88 88),Z1642,Z1642⟩,⟨(R (R Z2774 u38 38) u56 56),Z7367,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3882,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1041 u88 88) u116 116),Z5351,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u121 Z2093 121),(R (R Z6818 u24 24) u88 88),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2973 121),(R (R Z7643 u24 24) u88 88),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4336,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1358,(R Z5691 u112 112),Z1358,Z1358⟩,⟨(R u101 Z2320 101),(R (R Z6980 u24 24) u88 88),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3206⟩,⟨⟨Z717,(R Z4671 u112 112),Z717,Z717⟩,⟨Z1516,(R (R Z6053 u24 24) u88 88),Z1516,Z1516⟩,⟨(R u52 Z2552 52),Z7174,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3380⟩⟩,⟨⟨⟨Z139,Z3743,Z139,Z139⟩,⟨Z905,Z5146,Z905,Z905⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6488 u24 24) u88 88),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2821,(R (R Z7425 u24 24) u88 88),Z2821,Z2821⟩⟩,⟨⟨Z486,Z4104,Z486,Z486⟩,⟨(R u85 Z1127 85),(R Z5400 u112 112),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u108 Z2145 108),Z6869,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7680 u24 24) u88 88),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z651,(R Z4443 u112 112),Z651,Z651⟩,⟨(R u91 Z1391 91),(R Z5755 u100 100),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2362,Z7035,Z2362,Z2362⟩,Z3258⟩,⟨⟨Z739,(R Z4914 u112 112),Z739,Z739⟩,⟨Z1536,(R (R Z6185 u24 24) u88 88),Z1536,Z1536⟩,⟨Z2592,(R (R Z7203 u24 24) u88 88),Z2592,Z2592⟩,Z3445⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39305 ok39305)
