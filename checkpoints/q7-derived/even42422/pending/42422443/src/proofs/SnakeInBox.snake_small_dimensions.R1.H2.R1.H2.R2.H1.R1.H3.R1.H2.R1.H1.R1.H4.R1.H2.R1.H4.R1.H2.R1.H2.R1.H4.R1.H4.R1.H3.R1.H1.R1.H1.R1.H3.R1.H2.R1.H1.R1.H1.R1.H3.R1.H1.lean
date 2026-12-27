import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s17868 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035935128759353396) (lf 57349) (lf 57349)) (node (lf 11879653543) (lf 8117459193125526880288) (lf 11879653543) (lf 11879653543)) (lf 14967070931) (lf 140204578824415)) (node (node (lf 918820095555379332) (lf 756690508969213980) (lf 918820095555379332) (lf 918820095555379332)) (lf 106114751766673) (lf 13134604257418583777378) (lf 3375385)) (node (node (lf 84626873552489231146975240) (lf 1080966175619760156) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12953575599) (lf 1639370194860933164) (lf 3195229)) (node (node (lf 12819095707) (lf 8781541966586139164680) (lf 12819095707) (lf 12819095707)) (lf 1794243) (lf 16712114405) (lf 125357412974692))) (node (node (node (lf 172037) (lf 1008913531800387648) (lf 172037) (lf 172037)) (node (lf 12483674284) (lf 130855172161606) (lf 12483674284) (lf 12483674284)) (lf 139103053717661) (lf 70926889394241)) (node (node (lf 11879587985) (lf 1116979578671136798) (lf 11879587985) (lf 11879587985)) (lf 516153) (lf 1071984270166999238) (lf 3309873)) (node (node (lf 32437673631771) (lf 8412724189696705167388) (lf 32437673631771) (lf 32437673631771)) (lf 11806492703664302850080) (lf 69826438324271) (lf 3309929)) (node (node (lf 88521357631633) (lf 1146892) (lf 88521357631633) (lf 88521357631633)) (lf 16040714439) (lf 136905641238713) (lf 878288799225069596))) (node (node (node (lf 1237127) (lf 1008922877850550356) (lf 1237127) (lf 1237127)) (node (lf 15906218125) (lf 122060555403356) (lf 15906218125) (lf 15906218125)) (lf 140202833862815) (lf 141304224686305)) (node (node (lf 46732801187861) (lf 1008922874427998292) (lf 46732801187861) (lf 46732801187861)) (lf 3825541145) (lf 136904835915977) (lf 3506491)) (node (node (lf 18143888187405) (lf 9372080982320913285148) (lf 18143888187405) (lf 18143888187405)) (lf 21744091220) (lf 9372022478413690945710) (lf 3449251)) (node (node (lf 123708011454617) (lf 8560009907512451268628) (lf 123708011454617) (lf 123708011454617)) (lf 1744981) (lf 16980598971) (lf 109964250300446))) (node (node (node (lf 110511187435657) (lf 1144037463741677664) (lf 110511187435657) (lf 110511187435657)) (lf 16040583343) (lf 123710025212065) (lf 3514795)) (node (node (lf 7822230220957885309060) (lf 8412426952121298173980) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1414197357364863002) (lf 1925227) (lf 3227975)) (node (node (lf 720662262378037388) (lf 138554572865660) (lf 720662262378037388) (lf 720662262378037388)) (lf 13490503816) (lf 2007251) (lf 3309953)) (node (node (lf 3154452519) (lf 108861986488346) (lf 3154452519) (lf 3154452519)) (lf 122060220809414) (lf 141304224653533) (lf 1116999921515298860)))) (node (node (node (node (lf 1106053) (lf 1144021519816441908) (lf 1106053) (lf 1106053)) (node (lf 128104447402121) (lf 127554087092256) (lf 128104447402121) (lf 128104447402121)) (lf 16846119067) (lf 1153061709118423230)) (node (node (lf 11745353873) (lf 1008892088102420508) (lf 11745353873) (lf 11745353873)) (lf 132504104607913) (lf 16443580645) (lf 3490077)) (node (node (lf 84122774184073) (lf 1008916278163537948) (lf 84122774184073) (lf 84122774184073)) (lf 12819325087) (lf 139104396091621) (lf 3318163)) (node (node (lf 8191210140627843104918) (lf 8781650052977196253192) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 15906611405) (lf 16980549845) (lf 138551552508028))) (node (node (node (lf 10000375941) (lf 1116999922857476160) (lf 10000375941) (lf 10000375941)) (node (lf 15704998062) (lf 1933420) (lf 15704998062) (lf 15704998062)) (lf 9298167940976811278492) (lf 14167680481138641207360)) (node (node (lf 1812111379) (lf 109962438246440) (lf 1812111379) (lf 1812111379)) (lf 1515687) (lf 1071983720075411622) (lf 3473717)) (node (node (lf 120409073901723) (lf 9371954881531346681884) (lf 120409073901723) (lf 120409073901723)) (lf 141300197695665) (lf 13503584176538449985582) (lf 3162479)) (node (node (lf 106113677910169) (lf 120955675049996) (lf 106113677910169) (lf 106113677910169)) (lf 1958095) (lf 140754200461496) (lf 878307490923020316))) (node (node (node (lf 13356032135) (lf 1117009268907638868) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567662002214) (lf 130856782774366) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 9371954918371161194654) (lf 141303956250817)) (node (node (lf 99516071190675) (lf 1117015862554853472) (lf 99516071190675) (lf 99516071190675)) (lf 12416622761) (lf 132506789388457) (lf 3408193)) (node (node (lf 10478164982626875818004) (lf 131954818482216) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1468229559387799623) (lf 132507192074417) (lf 3187075)) (node (node (lf 11611218053) (lf 120956211920916) (lf 11611218053) (lf 11611218053)) (lf 12544308438262509879316) (lf 16846119099) (lf 1135014319085289502))) (node (node (node (lf 7379382255801213173892) (lf 131956831969382) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 35737416622121) (lf 123709958095008) (lf 3227913)) (node (node (lf 5838725143) (lf 9371657643955939688476) (lf 5838725143) (lf 5838725143)) (lf 1564735) (lf 16040960235) (lf 3211601)) (node (node (lf 990879889489035404) (lf 1117024664285020260) (lf 990879889489035404) (lf 990879889489035404)) (lf 15570903176) (lf 2007157) (lf 107212988088350)) (node (node (lf 11342766215) (lf 130852219371546) (lf 11342766215) (lf 11342766215)) (lf 999917328870719638) (lf 1153060609606910172) (lf 954870335063883822)))) (node (node (node (node (lf 1597575) (lf 1008913531397734458) (lf 1597575) (lf 1597575)) (node (lf 12416524425) (lf 8560280130087163756576) (lf 12416524425) (lf 12416524425)) (lf 53332555767837) (lf 70927023841401)) (node (node (lf 113261375783046) (lf 1134992877669023772) (lf 113261375783046) (lf 113261375783046)) (lf 8855234388183685070992) (lf 61029942616135) (lf 3375401)) (node (node (lf 101715631349897) (lf 1117002669220626460) (lf 101715631349897) (lf 101715631349897)) (lf 17114325151) (lf 132507057627309) (lf 3375461)) (node (node (lf 35736342749209) (lf 8117234002149041668108) (lf 35736342749209) (lf 35736342749209)) (lf 1695823) (lf 16443416757) (lf 878304192119652376))) (node (node (node (lf 2617319431) (lf 117661167542358) (lf 2617319431) (lf 2617319431)) (node (lf 1450157) (lf 130856648556636) (lf 1450157) (lf 1450157)) (lf 69825498701911) (lf 141304358969585)) (node (node (lf 14161191059) (lf 131953878761530) (lf 14161191059) (lf 14161191059)) (lf 1368215) (lf 66527500754985) (lf 3424567)) (node (node (lf 981886983818403986) (lf 9371972895929856196636) (lf 981886983818403986) (lf 981886983818403986)) (lf 1153027620231119024) (lf 132507192058031) (lf 3359091)) (node (node (lf 123708011454623) (lf 8560280119092047478796) (lf 123708011454623) (lf 123708011454623)) (lf 22549364814) (lf 8523849851) (lf 1008913529384468508))) (node (node (node (lf 1188972293469052934) (lf 1117010368419266646) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 16040468655) (lf 1843297) (lf 9482770506747171700928)) (node (node (lf 99516071190661) (lf 131956831551590) (lf 99516071190661) (lf 99516071190661)) (lf 12953526425) (lf 136905372803273) (lf 3178821)) (node (node (lf 121506840682651) (lf 9150422825756193669166) (lf 121506840682651) (lf 121506840682651)) (lf 127008023060679) (lf 1153054011731804336) (lf 3416479)) (node (node (lf 15369412741) (lf 120956211920916) (lf 15369412741) (lf 15369412741)) (lf 134154714497172) (lf 114852675792889672658419804) (lf 109964250382376))) (node (node (node (lf 106507) (lf 136355549569144) (lf 106507) (lf 106507)) (lf 106114751783085) (lf 6913040483) (lf 3260685)) (node (node (lf 10671546515) (lf 8486258964412544385052) (lf 10671546515) (lf 10671546515)) (lf 8523358271) (lf 16846282987) (lf 3375445)) (node (node (lf 86441664369572614550798358) (lf 84671522357256) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1486246157188972554) (lf 8121131061) (lf 107214464483380)) (node (node (lf 15503515783) (lf 8560280126788628873242) (lf 15503515783) (lf 15503515783)) (lf 8255152219) (lf 70927023824991) (lf 1116999921649516590)))) (node (node (node (node (lf 1409359877) (lf 1144021520219095098) (lf 1409359877) (lf 1409359877)) (node (lf 128104984289417) (lf 120958090969136) (lf 128104984289417) (lf 128104984289417)) (lf 12839492374438441861148) (lf 70927023808577)) (node (node (lf 10805715085) (lf 954849992085504030) (lf 10805715085) (lf 10805715085)) (lf 1387172460663054356) (lf 131407277777095) (lf 3375405)) (node (node (lf 828746454143238280) (lf 9150539909450900865052) (lf 828746454143238280) (lf 828746454143238280)) (lf 11806492703664705568816) (lf 9298240007368015970476) (lf 3359079)) (node (node (lf 53328528777241) (lf 87970325725196) (lf 53328528777241) (lf 53328528777241)) (lf 6375989319) (lf 13872528070710125199416) (lf 1008913529116033048))) (node (node (node (lf 1122439) (lf 16107765955) (lf 1122439) (lf 1122439)) (node (lf 1941677) (lf 129755660517446) (lf 1941677) (lf 1941677)) (lf 105785658228184424664186958) (lf 141304358772929)) (node (node (lf 1220629) (lf 123158725263456) (lf 1220629) (lf 1220629)) (lf 8120639541) (lf 128108608659657) (lf 3359035)) (node (node (lf 51129505521691) (lf 1135039057962696732) (lf 51129505521691) (lf 51129505521691)) (lf 1153027619828400288) (lf 9372026984762366017710) (lf 3252619)) (node (node (lf 123705863938193) (lf 8781343814799604269076) (lf 123705863938193) (lf 123705863938193)) (lf 14430150867) (lf 8523833403) (lf 1135014318951071772))) (node (node (node (lf 110511187370119) (lf 1035951072684589152) (lf 110511187370119) (lf 110511187370119)) (lf 1433767) (lf 8657838173) (lf 9482761497348356702400)) (node (node (lf 7822122132367603810436) (lf 9371756720948718764056) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16711622809) (lf 9150666052579048063144) (lf 3293509)) (node (node (lf 88521223348365) (lf 131954818678848) (lf 88521223348365) (lf 88521223348365)) (lf 8486430125394151096454) (lf 1007699) (lf 3383707)) (node (node (lf 125356406538372) (lf 8560280123490093989908) (lf 125356406538372) (lf 125356406538372)) (lf 52232641470535) (lf 141304224768221) (lf 1116999921246863400))) (node (node (node (lf 1206988890263601156) (lf 1144050657881211000) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 106114751783057) (lf 7047258211) (lf 3195157)) (node (node (lf 14429642887) (lf 900815593455075356) (lf 14429642887) (lf 14429642887)) (lf 4228243487) (lf 1941613) (lf 3408215)) (node (node (lf 10805829783) (lf 108860778528776) (lf 10805829783) (lf 10805829783)) (lf 1925325) (lf 7852564565) (lf 13423370384)) (node (node (lf 57727649128457) (lf 120957017227296) (lf 57727649128457) (lf 57727649128457)) (lf 14967087323) (lf 14093889002893577273406) (lf 109964250480692))))) (node (node (node (node (node (lf 90119) (lf 131954483036212) (lf 90119) (lf 90119)) (node (lf 11342766217) (lf 8781541979780278698016) (lf 11342766217) (lf 11342766217)) (lf 16846151899) (lf 140203773386943)) (node (node (lf 918828891648401540) (lf 783712106733486108) (lf 918828891648401540) (lf 918828891648401540)) (lf 132504104607917) (lf 15638241507) (lf 3408153)) (node (node (lf 10330428900450345598996) (lf 9150422815860589019164) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12953575583) (lf 1639378441399517228) (lf 3277149)) (node (node (lf 14966579355) (lf 120955406614536) (lf 14966579355) (lf 14966579355)) (lf 1925315) (lf 16712114389) (lf 126456924602470))) (node (node (node (lf 9463472261) (lf 1026927930309902400) (lf 9463472261) (lf 9463472261)) (node (lf 15704899756) (lf 1802332) (lf 15704899756) (lf 15704899756)) (lf 9298167940976811344076) (lf 70926620958785)) (node (node (lf 88520417976457) (lf 1134993977180651550) (lf 88520417976457) (lf 88520417976457)) (lf 516119) (lf 1071984270166999206) (lf 3375413)) (node (node (lf 87421711769747) (lf 1080987066340999196) (lf 87421711769747) (lf 87421711769747)) (lf 106115691323553) (lf 69826438291503) (lf 3178861)) (node (node (lf 106113677910173) (lf 120955675049996) (lf 106113677910173) (lf 106113677910173)) (lf 1695943) (lf 141303956185273) (lf 878294296783290396))) (node (node (node (lf 1368199) (lf 1026937276360065108) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 130856648556636) (lf 1433647) (lf 1433647)) (lf 140202699579551) (lf 141304224686273)) (node (node (lf 83417800140907063963435012) (lf 1135023663994601556) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8120639529) (lf 128108608430249) (lf 3522875)) (node (node (lf 51129505521685) (lf 7822176178857304195102) (lf 51129505521685) (lf 51129505521685)) (lf 21743960068) (lf 132507192107241) (lf 3473785)) (node (node (lf 123708011454609) (lf 8117360107336654782484) (lf 123708011454609) (lf 123708011454609)) (lf 6241820755) (lf 17114816747) (lf 1008913529518686238))) (node (node (node (lf 110512261177481) (lf 131956697751652) (lf 110512261177481) (lf 110512261177481)) (lf 1450033) (lf 141302345490593) (lf 3547567)) (node (node (lf 1237015) (lf 1080950782456741916) (lf 1237015) (lf 1237015)) (lf 12819325083) (lf 7449976939) (lf 3162443)) (node (node (lf 8117288054694580748428) (lf 139654084493438) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 127556839325832) (lf 2056403) (lf 13423370251)) (node (node (lf 6912548903) (lf 1261594) (lf 6912548903) (lf 6912548903)) (lf 122060220809366) (lf 139104664527069) (lf 878300895061114926)))) (node (node (node (node (lf 1204357) (lf 878307492936286266) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 129753110380576) (lf 12416589993) (lf 12416589993)) (lf 1810525) (lf 1153061708313116862)) (node (node (lf 13892837521) (lf 1026906486611935260) (lf 13892837521) (lf 13892837521)) (lf 132503030800529) (lf 16443613413) (lf 3359007)) (node (node (lf 88520954929289) (lf 1026930676673052700) (lf 88520954929289) (lf 88520954929289)) (lf 17114325179) (lf 132507057823949) (lf 3375457)) (node (node (lf 1318945) (lf 5682263784414951669772) (lf 1318945) (lf 1318945)) (lf 14832738445) (lf 16980549813) (lf 139651064135806))) (node (node (node (lf 1155205) (lf 1135014321366990912) (lf 1155205) (lf 1155205)) (node (lf 1417261) (lf 1949806) (lf 1417261) (lf 1417261)) (lf 9298154428528259072156) (lf 141304359002353)) (node (node (lf 10109185061857406386195) (lf 131952670801960) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 1515671) (lf 1908841) (lf 3506485)) (node (node (lf 837756402579759250) (lf 8486529180390187106332) (lf 837756402579759250) (lf 837756402579759250)) (lf 141300197695649) (lf 13503584176538181550126) (lf 3285391)) (node (node (lf 123705863954585) (lf 122055186694156) (lf 123705863954585) (lf 123705863954585)) (lf 22549364814) (lf 136905574121656) (lf 109964250284060))) (node (node (node (lf 1122313) (lf 1135023667417153620) (lf 1122313) (lf 1122313)) (node (lf 11142328850567662002214) (lf 140752387571806) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 9371954918371161129118) (lf 141303956119745)) (node (node (lf 99516339626131) (lf 1135030261064368224) (lf 99516339626131) (lf 99516339626131)) (lf 12416622745) (lf 136904835899593) (lf 3440961)) (node (node (lf 10478164982626875817996) (lf 1080989266169593896) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1468220762757849094) (lf 141303419347177) (lf 3219847)) (node (node (lf 15369347241) (lf 127553281785876) (lf 15369347241) (lf 15369347241)) (lf 134705007206549) (lf 9372081034554964132026) (lf 1144021518340046878))) (node (node (node (lf 7379454313395251101828) (lf 1117019164512288870) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 35737416605737) (lf 1153045214564941984) (lf 3326217)) (node (node (lf 10268893331) (lf 900812294920142876) (lf 10268893331) (lf 10268893331)) (lf 4362592315) (lf 15906726115) (lf 3244369)) (node (node (lf 1302559) (lf 1117024664419237990) (lf 1302559) (lf 1302559)) (lf 745551) (lf 8389599349) (lf 107213659177000)) (node (node (lf 15503532199) (lf 120956614574106) (lf 15503532199) (lf 15503532199)) (lf 1794139) (lf 1139548161054703836) (lf 1008913530592428078)))) (node (node (node (node (lf 1597587) (lf 131954483085370) (lf 1597587) (lf 1597587)) (node (lf 15637881001) (lf 8781641058972081029152) (lf 15637881001) (lf 15637881001)) (lf 68725987057693) (lf 70927023841377)) (node (node (lf 113261375897744) (lf 1144000076923781148) (lf 113261375897744) (lf 113261375897744)) (lf 1482805) (lf 13208364209916567371814) (lf 3457321)) (node (node (lf 6789122479188201341064) (lf 1135017067730141212) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1581121) (lf 9298240007368016167116) (lf 3391845)) (node (node (lf 53328528793625) (lf 8559955859918876213260) (lf 53328528793625) (lf 53328528793625)) (lf 647239) (lf 9298276040562678857908) (lf 878307490654584856))) (node (node (node (lf 4764803079) (lf 123158725681248) (lf 4764803079) (lf 4764803079)) (node (lf 11879686285) (lf 130856782774366) (lf 11879686285) (lf 11879686285)) (lf 53332690001951) (lf 141304358969537)) (node (node (lf 10403111059) (lf 1116994971833925690) (lf 10403111059) (lf 10403111059)) (lf 104465954029718) (lf 66527500738601) (lf 3473719)) (node (node (lf 981886983952621714) (lf 1080990364875931676) (lf 981886983952621714) (lf 981886983952621714)) (lf 1153027620231119008) (lf 140203907735727) (lf 3391859)) (node (node (lf 106113677893785) (lf 9445732841830971326476) (lf 106113677893785) (lf 106113677893785)) (lf 2752608) (lf 8389615723) (lf 1035935127148740636))) (node (node (node (lf 1188972293469052932) (lf 1135024766928781398) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 11879702695) (lf 6510338141) (lf 9482770506747171569856)) (node (node (lf 117110136316053) (lf 136355549151352) (lf 117110136316053) (lf 117110136316053)) (lf 16711688377) (lf 136905372803241) (lf 3195205)) (node (node (lf 86322065875085) (lf 8412670162993851039802) (lf 86322065875085) (lf 86322065875085)) (lf 127007083520135) (lf 1153054011597586608) (lf 3441021)) (node (node (lf 98967590600836) (lf 130851816718356) (lf 98967590600836) (lf 98967590600836)) (lf 1098999269653364884) (lf 14020102025499227619420) (lf 1026927928699289640))) (node (node (node (lf 221195) (lf 138554572824700) (lf 221195) (lf 221195)) (lf 132503030849709) (lf 15504023779) (lf 3293453)) (node (node (lf 14429642899) (lf 1080956280014962716) (lf 14429642899) (lf 14429642899)) (lf 4228341807) (lf 1958123) (lf 3391829)) (node (node (lf 10551960982613844549654) (lf 8781343808202534502408) (lf 10551960982613844549654) (lf 10551960982613844549654)) (lf 1695949) (lf 8389566565) (lf 107214867136570)) (node (node (lf 1035923583082487942) (lf 96767761055776) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 6241869851) (lf 70927023726687) (lf 1135014320159031342)))) (node (node (node (node (lf 73733) (lf 109964250579008) (lf 73733) (lf 73733)) (node (lf 128105521160329) (lf 1622086) (lf 128105521160329) (lf 128105521160329)) (lf 139103322218709) (lf 70927023611969)) (node (node (lf 11879456909) (lf 963857191340261406) (lf 11879456909) (lf 11879456909)) (lf 12416622741) (lf 128108608413863) (lf 3408175)) (node (node (lf 828750302635278472) (lf 9371900838335818137628) (lf 828750302635278472) (lf 828750302635278472)) (lf 11806492703664705568800) (lf 9298226494919463764140) (lf 3408231)) (node (node (lf 53330676293661) (lf 8560009903114404757516) (lf 53330676293661) (lf 53330676293661)) (lf 7449731143) (lf 1693423836756607032) (lf 131954482806808))) (node (node (node (lf 10134560903) (lf 136352865214584) (lf 10134560903) (lf 10134560903)) (node (lf 15906218125) (lf 130855172161606) (lf 15906218125) (lf 15906218125)) (lf 105785658228184424664121374) (lf 141304224751857)) (node (node (lf 29139004497941) (lf 126457260146790) (lf 29139004497941) (lf 29139004497941)) (lf 4362543145) (lf 128108608659625) (lf 3391803)) (node (node (lf 15944730714125) (lf 1144046257217454108) (lf 15944730714125) (lf 15944730714125)) (lf 1630403) (lf 8855513644349823500462) (lf 3375481)) (node (node (lf 123708011454621) (lf 6493974571253223391252) (lf 123708011454621) (lf 123708011454621)) (lf 14698602707) (lf 17114833147) (lf 1144021518205829148))) (node (node (node (lf 92919001325701) (lf 131956429316192) (lf 92919001325701) (lf 92919001325701)) (lf 1564847) (lf 6510321697) (lf 3162371)) (node (node (lf 7822230220957885309074) (lf 7822131141761518780444) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1531963) (lf 8855486620552901755048) (lf 3342661)) (node (node (lf 121506840682645) (lf 131956697792612) (lf 121506840682645) (lf 121506840682645)) (lf 8486466157489704943750) (lf 1666398940121808978) (lf 3408255)) (node (node (lf 125356406571140) (lf 8781641052375011262484) (lf 125356406571140) (lf 125356406571140)) (lf 1540282755446358038) (lf 139105067180253) (lf 1135014319756378152))) (node (node (node (lf 9887652997285959254020) (lf 1144052856904466556) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 132504104607919) (lf 7315726437) (lf 3227925)) (node (node (lf 1253401) (lf 1080959578549895196) (lf 1253401) (lf 1253401)) (lf 8523341871) (lf 59930565189677) (lf 3424599)) (node (node (lf 12819112095) (lf 1114120) (lf 12819112095) (lf 12819112095)) (lf 1695939) (lf 7852564533) (lf 116561319952468)) (node (node (lf 10920940896786848227366) (lf 127554087092256) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 14832853203) (lf 14093889002892771967038) (lf 954870335466537012))))) (node (node (node (node (node (lf 155655) (lf 1116999922052169780) (lf 155655) (lf 155655)) (node (lf 15637749927) (lf 120957017227296) (lf 15637749927) (lf 15637749927)) (lf 14967070875) (lf 1153061709118554334)) (node (node (lf 918828892453732493) (lf 837755302262030364) (lf 918828892453732493) (lf 918828892453732493)) (lf 132503030833297) (lf 15906676963) (lf 3490073)) (node (node (lf 10330428896601853558792) (lf 9371783744745506291740) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 17114341567) (lf 139104396091627) (lf 3342685)) (node (node (lf 14966579351) (lf 129751499767816) (lf 14966579351) (lf 14966579351)) (lf 1925339) (lf 16712114357) (lf 16107724944))) (node (node (node (lf 10000343173) (lf 1035935129564659776) (lf 10000343173) (lf 10000343173)) (node (lf 128655344124076) (lf 1818718) (lf 128655344124076) (lf 128655344124076)) (lf 8265136760400524181660) (lf 14167680482238421467232)) (node (node (lf 97316510998665) (lf 1144001176435408926) (lf 97316510998665) (lf 97316510998665)) (lf 1396149973103722518) (lf 1044962122311188646) (lf 3391797)) (node (node (lf 102815008792731) (lf 9150593952646429409308) (lf 102815008792731) (lf 102815008792731)) (lf 141300197744817) (lf 13503584176538450182222) (lf 3195245)) (node (node (lf 123705863954589) (lf 127552744914956) (lf 123705863954589) (lf 123705863954589)) (lf 16040845519) (lf 140754200461544) (lf 878297595318222876))) (node (node (node (lf 1630343) (lf 1035944475614822484) (lf 1630343) (lf 1630343)) (node (lf 61027123601455) (lf 140752253354076) (lf 61027123601455) (lf 61027123601455)) (lf 9371954918371161194702) (lf 141304224555201)) (node (node (lf 83418980732527781374738436) (lf 1008923973939626070) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8120639513) (lf 136905372803301) (lf 3350935)) (node (node (lf 51129505521677) (lf 9150539910550412492830) (lf 51129505521677) (lf 51129505521677)) (lf 21744091140) (lf 141303419363565) (lf 3506553)) (node (node (lf 8265006124671624741008) (lf 108861583835156) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 7852499029) (lf 17114816731) (lf 1035935127282958366))) (node (node (node (lf 110512261243017) (lf 1135032463510175844) (lf 110512261243017) (lf 110512261243017)) (lf 26941189365801) (lf 141302345474209) (lf 3383707)) (node (node (lf 2080579607) (lf 9150296715071022415900) (lf 2080579607) (lf 2080579607)) (lf 16845856923) (lf 7449960547) (lf 3195211)) (node (node (lf 990879889489084564) (lf 1144046261780856928) (lf 990879889489084564) (lf 990879889489084564)) (lf 127556839325832) (lf 1859795) (lf 107212585435160)) (node (node (lf 6912598055) (lf 120956614574106) (lf 6912598055) (lf 6912598055)) (lf 118211594469526) (lf 1153060609606975724) (lf 878307492130979886)))) (node (node (node (node (lf 1597573) (lf 109964250529850) (lf 1597573) (lf 1597573)) (node (lf 11879653513) (lf 130852622024736) (lf 11879653513) (lf 11879653513)) (lf 51133398294557) (lf 1148555359906676926)) (node (node (lf 95668115996806) (lf 131951865495580) (lf 95668115996806) (lf 95668115996806)) (lf 132504104607889) (lf 1099008067021611234) (lf 3408159)) (node (node (lf 88520954912905) (lf 1035937875927810076) (lf 88520954912905) (lf 88520954912905)) (lf 12819226783) (lf 132507057823917) (lf 3490145)) (node (node (lf 18144022470681) (lf 81373255860236) (lf 18144022470681) (lf 18144022470681)) (lf 15906480269) (lf 16443547861) (lf 878287699444989976))) (node (node (node (lf 1220741) (lf 1144021520621748288) (lf 1220741) (lf 1220741)) (node (lf 59926672416781) (lf 2097280) (lf 59926672416781) (lf 59926672416781)) (lf 9298167940976408625308) (lf 141304359002337)) (node (node (lf 10134659219) (lf 954865385248292922) (lf 10134659219) (lf 10134659219)) (lf 1564839) (lf 66527500755045) (lf 3359031)) (node (node (lf 981871590655615122) (lf 1080989265364287516) (lf 981871590655615122) (lf 981871590655615122)) (lf 141300197630113) (lf 140203907735787) (lf 3309935)) (node (node (lf 106113677910161) (lf 130851279847436) (lf 106113677910161) (lf 106113677910161)) (lf 22549364814) (lf 140754200363192) (lf 954870333855924252))) (node (node (node (lf 1188963496369373188) (lf 1144030866671910996) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12819243183) (lf 9445732885811436437596) (lf 12819243183) (lf 12819243183)) (lf 9371954918370892693662) (lf 141303419248833)) (node (node (lf 99516339658901) (lf 1144037460319125600) (lf 99516339658901) (lf 99516339658901)) (lf 16711622837) (lf 136904835899561) (lf 3522881)) (node (node (lf 88521223397525) (lf 1080990365681238056) (lf 88521223397525) (lf 88521223397525)) (lf 1468229558850871302) (lf 141303419314353) (lf 3375485)) (node (node (lf 15369412777) (lf 130851816718356) (lf 15369412777) (lf 15369412777)) (lf 134155184283858) (lf 2072701) (lf 878297596123529256))) (node (node (node (lf 7379454317793767399558) (lf 1135033563021803622) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1369129474381430828) (lf 140752589668512) (lf 3195149)) (node (node (lf 10671562903) (lf 8264898035527627112476) (lf 10671562903) (lf 10671562903)) (lf 4362592303) (lf 1941739) (lf 3293521)) (node (node (lf 52228882915351) (lf 81372987424776) (lf 52228882915351) (lf 52228882915351)) (lf 876623) (lf 8121131109) (lf 107213927612460)) (node (node (lf 11745419399) (lf 122056126218266) (lf 11745419399) (lf 11745419399)) (lf 6376104027) (lf 1153060609204256988) (lf 1026927929101942830)))) (node (node (node (node (lf 106662426886276) (lf 1116999922454822970) (lf 106662426886276) (lf 106662426886276)) (node (lf 15637749897) (lf 1441840) (lf 15637749897) (lf 15637749897)) (lf 68725718556701) (lf 70927023841345)) (node (node (lf 113261375897734) (lf 756691608480841758) (lf 113261375897734) (lf 113261375897734)) (lf 169332575764533) (lf 13208337187768711561254) (lf 3506473)) (node (node (lf 720660063086346376) (lf 8265096193911231774748) (lf 720660063086346376) (lf 720660063086346376)) (lf 70922862469153) (lf 9298240007368016167084) (lf 3457381)) (node (node (lf 53330676293663) (lf 84671790792716) (lf 53330676293663) (lf 53330676293663)) (lf 778319) (lf 2039929) (lf 109964250251288))) (node (node (node (lf 4764917767) (lf 125357748936804) (lf 4764917767) (lf 4764917767)) (node (lf 15906250925) (lf 130857453863016) (lf 15906250925) (lf 15906250925)) (lf 69825498701855) (lf 141304358904033)) (node (node (lf 14161240211) (lf 1135009370343440442) (lf 14161240211) (lf 14161240211)) (lf 4362543157) (lf 1621361843598311464) (lf 3506487)) (node (node (lf 1286173) (lf 9150620974244193681436) (lf 1286173) (lf 1286173)) (lf 1153027620231053472) (lf 140203773452463) (lf 3473779)) (node (node (lf 123705863938201) (lf 6493947549655459119124) (lf 123705863938201) (lf 123705863938201)) (lf 5839167571) (lf 8389615707) (lf 131954482839580))) (node (node (node (lf 84122371432583) (lf 1144031966183538774) (lf 84122371432583) (lf 84122371432583)) (lf 12819243183) (lf 8657838175) (lf 9482770506746634698944)) (node (node (lf 117110136348821) (lf 139654084034686) (lf 117110136348821) (lf 117110136348821)) (lf 12416524441) (lf 132506789159081) (lf 3227973)) (node (node (lf 121506572230805) (lf 8486457139288823463994) (lf 121506572230805) (lf 121506572230805)) (lf 127008023044231) (lf 1007733) (lf 3539325)) (node (node (lf 125356406571176) (lf 140747421515796) (lf 125356406571176) (lf 125356406571176)) (lf 134155184283796) (lf 14020088513050675347548) (lf 1035935127954047016))) (node (node (node (lf 1155085) (lf 139654084452478) (lf 1155085) (lf 1155085)) (lf 106114751783081) (lf 1053968771944571074) (lf 3326221)) (node (node (lf 10671546503) (lf 9150341751067296202780) (lf 10671546503) (lf 10671546503)) (lf 4228341791) (lf 1925347) (lf 3490133)) (node (node (lf 10805829787) (lf 87970057289736) (lf 10805829787) (lf 10805829787)) (lf 1679555) (lf 8389566549) (lf 107215269789760)) (node (node (lf 1384489) (lf 108862389141536) (lf 1384489) (lf 1384489)) (lf 8255168603) (lf 69826438225983) (lf 878304193998700596)))) (node (node (node (node (lf 1409392645) (lf 954870336271843392) (lf 1409392645) (lf 1409392645)) (node (lf 8560118009301034123400) (lf 120959567364166) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 123709890928797) (lf 70926889590881)) (node (node (lf 10805715081) (lf 1008893187614048286) (lf 10805715081) (lf 10805715081)) (lf 16443154581) (lf 131407143526599) (lf 3440943)) (node (node (lf 828750302635262088) (lf 8265105201110486532124) (lf 828750302635262088) (lf 828750302635262088)) (lf 11806492703664705503264) (lf 9298240007367613317292) (lf 3457383)) (node (node (lf 53330676293657) (lf 96766418878476) (lf 53330676293657) (lf 53330676293657)) (lf 7449862223) (lf 1693419988130267192) (lf 1116999920173121560))) (node (node (node (lf 11208302727) (lf 138551888470140) (lf 11208302727) (lf 11208302727)) (node (lf 11879686285) (lf 140750776959046) (lf 11879686285) (lf 11879686285)) (lf 140202833862871) (lf 141304224751841)) (node (node (lf 46731190542357) (lf 16107765904) (lf 46731190542357) (lf 46731190542357)) (lf 4362543129) (lf 132506789404873) (lf 3440955)) (node (node (lf 51129237069845) (lf 9298275991627431346204) (lf 51129237069845) (lf 51129237069845)) (lf 1728707) (lf 9372026984762365821102) (lf 3408249)) (node (node (lf 106113677861009) (lf 87970862596116) (lf 106113677861009) (lf 106113677861009)) (lf 14430134419) (lf 16980599019) (lf 878297595452440606))) (node (node (node (lf 110512261111941) (lf 1117015865977405536) (lf 110512261111941) (lf 110512261111941)) (lf 1958063) (lf 8657838113) (lf 3252619)) (node (node (lf 7822230218758660702340) (lf 7895918118056491204636) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 172631513350203) (lf 9150666052579047833768) (lf 3162439)) (node (node (lf 121506840682637) (lf 131956832010342) (lf 121506840682637) (lf 121506840682637)) (lf 128106595147913) (lf 2056437) (lf 3441023)) (node (node (lf 1368103) (lf 9445732846229017837588) (lf 1368103) (lf 1368103)) (lf 122609976631495) (lf 141304224719085) (lf 109964250415148))) (node (node (node (lf 95118293082253) (lf 1035911486843437080) (lf 95118293082253) (lf 95118293082253)) (lf 106114751766697) (lf 7852597349) (lf 3277077)) (node (node (lf 18143619768329) (lf 8264979100320919928860) (lf 18143619768329) (lf 18143619768329)) (lf 8523341855) (lf 68726792429613) (lf 3473751)) (node (node (lf 14966595743) (lf 122054918258696) (lf 14966595743) (lf 14966595743)) (lf 1794255) (lf 7852433461) (lf 117660831580246)) (node (node (lf 10920940896786378440712) (lf 130852622024736) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 16846135515) (lf 141304358985967) (lf 1008913530995081268))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 1135014320561684532) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 97318121824393) (lf 122056528871456) (lf 97318121824393) (lf 97318121824393)) (lf 14698569883) (lf 1153061709118554302)) (node (node (lf 918828892453707908) (lf 954848892573876252) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751733905) (lf 15906709733) (lf 3522841)) (node (node (lf 10330428900450345598984) (lf 954873082634993692) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12819325103) (lf 139104127639725) (lf 3162463)) (node (node (lf 14966841503) (lf 130851011411976) (lf 14966841503) (lf 14966841503)) (lf 1053962173398220994) (lf 16980549861) (lf 136352529252472))) (node (node (node (lf 1122437) (lf 131954483134528) (lf 1122437) (lf 1122437)) (node (lf 15704998060) (lf 1900648) (lf 15704998060) (lf 15704998060)) (lf 9298167940976811344028) (lf 14167680482238421270592)) (node (node (lf 792721505079361672) (lf 837761899331797032) (lf 792721505079361672) (lf 792721505079361672)) (lf 1564857) (lf 1071984270166769830) (lf 3424565)) (node (node (lf 102815008776339) (lf 9298167905236374257692) (lf 102815008776339) (lf 102815008776339)) (lf 141300197744801) (lf 13503516619794991923246) (lf 3309933)) (node (node (lf 88521357598865) (lf 108861046964236) (lf 88521357598865) (lf 88521357598865)) (lf 1827023) (lf 1153058410180968632) (lf 878300893853155356))) (node (node (node (lf 13355901063) (lf 131955624009812) (lf 13355901063) (lf 13355901063)) (node (lf 1360121175547961382) (lf 129757271130206) (lf 1360121175547961382) (lf 1360121175547961382)) (lf 8265145767599913156766) (lf 141303956250849)) (node (node (lf 86321931657363) (lf 1144031962760986710) (lf 86321931657363) (lf 86321931657363)) (lf 12953526453) (lf 132506789388489) (lf 3375425)) (node (node (lf 51129237020685) (lf 7822257249148155150376) (lf 51129237020685) (lf 51129237020685)) (lf 1630279) (lf 141303419363561) (lf 3539321)) (node (node (lf 12148121769) (lf 1212436) (lf 12148121769) (lf 12148121769)) (lf 6241820693) (lf 17114816699) (lf 1116999920575774750))) (node (node (node (lf 6198790635083801870468) (lf 1144039662764933220) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737416622125) (lf 140752589668572) (lf 3211529)) (node (node (lf 5838675991) (lf 9297870667660967264284) (lf 5838675991) (lf 5838675991)) (lf 137451705688218) (lf 8255299691) (lf 3178833)) (node (node (lf 990878240020267148) (lf 1080990369707769956) (lf 990878240020267148) (lf 990878240020267148)) (lf 127556839325832) (lf 137455329886418) (lf 107212853870620)) (node (node (lf 11745435815) (lf 127553684439066) (lf 11745435815) (lf 11745435815)) (lf 122060220711062) (lf 1153060609606975708) (lf 109964250431534)))) (node (node (node (node (lf 1204359) (lf 954870335869190202) (lf 1204359) (lf 1204359)) (node (lf 15637815465) (lf 140748226822176) (lf 15637815465) (lf 15637815465)) (lf 68725987057749) (lf 2105473)) (node (node (lf 113260302041222) (lf 1116978479159509020) (lf 113260302041222) (lf 113260302041222)) (lf 8855301943827497320616) (lf 1892455) (lf 3490079)) (node (node (lf 101715094446217) (lf 131954818383900) (lf 101715094446217) (lf 101715094446217)) (lf 17114325167) (lf 139104396091565) (lf 3514795)) (node (node (lf 35736342749213) (lf 81373255860236) (lf 35736342749213) (lf 35736342749213)) (lf 129757137707148) (lf 16443547829) (lf 878300893584719896))) (node (node (node (lf 1105927) (lf 116561655914580) (lf 1105927) (lf 1105927)) (node (lf 164933992316973) (lf 127558113624156) (lf 164933992316973) (lf 164933992316973)) (lf 1826911) (lf 141304359002305)) (node (node (lf 10403094675) (lf 1008908580776837178) (lf 10403094675) (lf 10403094675)) (lf 1564823) (lf 57731273498665) (lf 3408183)) (node (node (lf 981886983952629915) (lf 9150611967044938924060) (lf 981886983952629915) (lf 981886983952629915)) (lf 869299194036617376) (lf 140203907735783) (lf 3482023)) (node (node (lf 123705863954577) (lf 140746884644876) (lf 123705863954577) (lf 123705863954577)) (lf 2752590) (lf 2056315) (lf 963877533110681628))) (node (node (node (lf 1188972292462395396) (lf 131955758227542) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1450159) (lf 8781695135152958406748) (lf 1450159) (lf 1450159)) (lf 9371950412022486253726) (lf 9482770506747171700960)) (node (node (lf 117108525703317) (lf 131956697333860) (lf 117108525703317) (lf 117108525703317)) (lf 12953526441) (lf 128108474212521) (lf 3547567)) (node (node (lf 88521223397517) (lf 1117024660258488360) (lf 88521223397517) (lf 88521223397517)) (lf 113812943986823) (lf 1153054011731837104) (lf 3391869)) (node (node (lf 15369412781) (lf 8781541973183208931348) (lf 15369412781) (lf 15369412781)) (lf 120960574963860) (lf 70926889607277) (lf 878307491728326696))) (node (node (node (lf 7379454317793767399556) (lf 1144040762276560998) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1369129474381430824) (lf 140752589652128) (lf 3244301)) (node (node (lf 14429659287) (lf 8412471988117571960860) (lf 14429659287) (lf 14429659287)) (lf 4362592287) (lf 16040943843) (lf 3342673)) (node (node (lf 10551816850933027127318) (lf 84671522357256) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 876635) (lf 8121131093) (lf 107214061830190)) (node (node (lf 15503581351) (lf 140747824168986) (lf 15503581351) (lf 15503581351)) (lf 6241869907) (lf 2089087) (lf 1035935128356700206)))) (node (node (node (node (lf 872488965) (lf 1135014320964337722) (lf 872488965) (lf 872488965)) (node (lf 101716705222793) (lf 108863462883376) (lf 101716705222793) (lf 101716705222793)) (lf 12839366271999406669852) (lf 70927023808609)) (node (node (lf 9731940489) (lf 837756401773658142) (lf 9731940489) (lf 9731940489)) (lf 1387172460663054356) (lf 131407277777123) (lf 3522857)) (node (node (lf 828750302635278484) (lf 8412670146501176623132) (lf 828750302635278484) (lf 828750302635278484)) (lf 11806208975238511067168) (lf 8855504637150434525356) (lf 3539301)) (node (node (lf 35736342732825) (lf 87970325725196) (lf 35736342732825) (lf 35736342732825)) (lf 909391) (lf 1693423836756607080) (lf 954870333587488792))) (node (node (node (lf 4765048839) (lf 126457260564582) (lf 4765048839) (lf 4765048839)) (node (lf 1417357) (lf 122059079008326) (lf 1417357) (lf 1417357)) (lf 69825364418591) (lf 141304358904001)) (node (node (lf 945840594210685075) (lf 1144016569598197818) (lf 945840594210685075) (lf 945840594210685075)) (lf 3825639449) (lf 136904835916005) (lf 3522871)) (node (node (lf 18143888236557) (lf 1117024659453181980) (lf 18143888236557) (lf 18143888236557)) (lf 9445602264933327044768) (lf 9372026984762366017742) (lf 3506547)) (node (node (lf 106113677893777) (lf 84672327663636) (lf 106113677893777) (lf 106113677893777)) (lf 6107603027) (lf 8389615675) (lf 1116999920441557020))) (node (node (node (lf 92919001325703) (lf 1026943873429831776) (lf 92919001325703) (lf 92919001325703)) (lf 16040468655) (lf 6510338081) (lf 9482770504547611443392)) (node (node (lf 6641530511650192507012) (lf 9150395792063801491480) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16711622825) (lf 136904835670185) (lf 3260741)) (node (node (lf 121506572230797) (lf 9150539925943575281722) (lf 121506572230797) (lf 121506572230797)) (lf 7896134315035445444742) (lf 958547) (lf 3359103)) (node (node (lf 125355869667460) (lf 8191345242015231868948) (lf 125355869667460) (lf 125355869667460)) (lf 1761367) (lf 141304224768237) (lf 131954482937896))) (node (node (node (lf 1206980094170578948) (lf 1135043458626453624) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 132503030849705) (lf 1876069) (lf 3358995)) (node (node (lf 14429708439) (lf 900814493943431196) (lf 14429708439) (lf 14429708439)) (lf 8523341883) (lf 2056427) (lf 3359063)) (node (node (lf 122606352326811) (lf 8781370829800298774536) (lf 122606352326811) (lf 122606352326811)) (lf 1794253) (lf 8389566517) (lf 13422952459)) (node (node (lf 57728186064937) (lf 1310752) (lf 57728186064937) (lf 57728186064937)) (lf 6376087579) (lf 14093889002893577404478) (lf 878307492533633076)))) (node (node (node (node (lf 106501) (lf 963877535526600768) (lf 106501) (lf 106501)) (node (lf 12550791341) (lf 127556637229126) (lf 12550791341) (lf 12550791341)) (lf 139103322218653) (lf 70926889590849)) (node (node (lf 11879456905) (lf 131951999713310) (lf 11879456905) (lf 11879456905)) (lf 134152768102548) (lf 131407143297191) (lf 3457327)) (node (node (lf 1269787) (lf 9371909845535072895004) (lf 1269787) (lf 1269787)) (lf 96718788228421268019740704) (lf 1957999) (lf 3539303)) (node (node (lf 88521357631641) (lf 108861046964236) (lf 88521357631641) (lf 88521357631641)) (lf 14966972615) (lf 141303956283625) (lf 1144021517937393688))) (node (node (node (lf 13355786375) (lf 139651400097918) (lf 13355786375) (lf 13355786375)) (node (lf 15906250925) (lf 8781650087062056714310) (lf 15906250925) (lf 15906250925)) (lf 123710025162911) (lf 141304224751809)) (node (node (lf 46732801155093) (lf 136352864796792) (lf 46732801155093) (lf 46732801155093)) (lf 8120705081) (lf 132506789404841) (lf 3473723)) (node (node (lf 51129237069837) (lf 9372062967922403770396) (lf 51129237069837) (lf 51129237069837)) (lf 1859779) (lf 9372026984762097385646) (lf 3424633)) (node (node (lf 123705863905425) (lf 87970862596116) (lf 123705863905425) (lf 123705863905425)) (lf 8043744303020015894674) (lf 16980599003) (lf 878307491057238046))) (node (node (node (lf 92919001391241) (lf 1135030264486920288) (lf 92919001391241) (lf 92919001391241)) (lf 16040452263) (lf 12987084341976450695200) (lf 3318163)) (node (node (lf 7822230220957683957892) (lf 8264852999531353325596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1414197357364863002) (lf 9150666052578913616040) (lf 3211591)) (node (node (lf 121506572181645) (lf 136355549610104) (lf 121506572181645) (lf 121506572181645)) (lf 15570903238) (lf 2007267) (lf 3539327)) (node (node (lf 2751782947) (lf 87971265249306) (lf 2751782947) (lf 2751782947)) (lf 122609976533143) (lf 141304224719069) (lf 131954482970668))) (node (node (node (lf 774704907479523460) (lf 711654512695427100) (lf 774704907479523460) (lf 774704907479523460)) (lf 97318390276241) (lf 7852630117) (lf 3326229)) (node (node (lf 18143619751945) (lf 8412553052910864777244) (lf 18143619751945) (lf 18143619751945)) (lf 12953575611) (lf 1639378441399517284) (lf 3490135)) (node (node (lf 10671579287) (lf 127552476479496) (lf 10671579287) (lf 10671579287)) (lf 1925327) (lf 16980582645) (lf 123158389719136)) (node (node (lf 89464347826477860678582280) (lf 108862389141536) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14832853147) (lf 141304358887647) (lf 1026927929504596020))))))
set_option maxRecDepth 524288 in
private def p17868 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c4a35dc7510d7502ae3ac80aa8d171d6434546e58e121d82370c7390dc11ac63a486b0800f1d2400346e38e921ca235ac7490e0d156e39b855a8d671cd42ad43718dca0dc2358c6e306e10a9635a82a48d5f1acc15246778d620a9232dc6af054902ae33b80aa800f196c00343bd877a2c1a16bc2d715b512de25b8ab895b318dc56c435b86760d6a52ac33b14a9235e15f88d6877f0cf41df435786760d5a23ac33f08e92a8e11c8aa297130284127817501262e1e1bf8222970b0f042124b838462088a5c0c23103ad2dfe0e9858f15812df61d0838687f70ff41fd4b7b804e00525bcc37306fa10925bbc25305651cb6384872c96eb08c40ea4b738462093c110822306fe13dc5ac809296e317cc2944705874e0fe4230870484af0ea412b4b6f805a075a5b6c5c1044d2da601d8b6896d7009c10681d680df01c40374b69807a0aca5b3c4e30a511a4634881fa96cb008c040406f802e01ba335c6c50cd501be1d786e90cda01da036c06d001201ba58ac4f316292c760198b1c94db0a942ad8a6d0d5d2d8e10982b282ff05fc15943fb87f6159a10dc21b05651ade15286cf0d6d2d8611b8b2a89eb13d411449df93be265c4ca81391345277e4ef8137028a27924efc9f9027e277a5afc6670cdb1d2c336472b862a28b2381c821105a185c41446d78e061cac36b4b258a662c925aec25b05652d6e01c802500cd2d6618482e696af13dc2b34b558726286a5a9c237044d2d462798224969f0b441984b4d8422043c03347338e66156a347c70f0d1d2c8e1158b2a961b03b4586472583062c8a33cc7250e961ba2029c74b0cf10146029800100a119ee39c867a8df71d0437d4b4b867e00525a4c039012e0242598c25d16612d1e01c8023012e01aa51fc2c7065d1bce1cb8395147d1a0e34186f2968b03ec06c4b43880a04ba58cc4631631180e301844a96831e840d687a8966700ac5994b3f867e159a59ec23704452ce60a78b3901012cee168832e96730ddc0964b37821a01a259ac385045119d63628674966708dc04347018e961c02598c4f30a792cbe11b81d2965b2884595c25d09e6088a594c039012e023a2f6c0af0bd92c9e01c809d011d2c962798228964702bc590c405025905761c5809902ba0202533c36d14cd2c7e1bc82590445095e12b80908b4316842b34b1d802e013a58dc45b14852c662ff844a962f0de41b98547093214da533ca6700f12c5612b822286570c9c19582b294cf299c2814b139482116c5034b1184ba0242350c7090d411c160be844686d71bbc38283ad06d6105a575c01f15d529e61c48a78961f01c400e814100ed2c36035806905aa045a585c17902f60aca584c1e314a11c9e22d83b2889b1c243934449889a0df42244b0781e60f8a557c30b155d2c160668b0385960a7a580c6d30dd12bfe03c8afd875a2b2e33a86c50ddd19a639c86688eaf2b2c3ab4afb95620a5a579c4d315e52be6067811695ef048416f4af58eb21d5a579c2d70b4d2bc60dd833495df06dc19a4aed95ca01e2369c74b0da52bae573807695d3135c1ea43b987720f92573c34315cb19d436286da95c71c1c3a486e68d4f1d043534ae1817e0a5a35cc7590d7112fe25f8adc95bf0b2410e4add83d61292398c731052d2b6e26685a6957f161c55f4ad9859e0c14144833095af15bc531859d0def2b2c37b4ad58b761812569c7510de52b465628104959f0b1c566c58b053d1ab6152859d0d5a2b2e3ac873a83ff0b0c0ff46938e5e1a4a564c50f0bd12b1e365873f8e821cfa562c6610e8907fe0ff8ac38b3a1a4c397874295830b1c14f4abf8a12179255ec6a50e7926de4db813f13911b362c585e68cc7198c3664abb88e6123237ec6fd0e3b1cbc38e4ab98b022acc15485a6956f161416685a68e632ad408146838ea21a0a332c6650e62156a55ac6a50d052ace23984a495631b24352c7510d492abe2e386088e33199435682a48d0b1d6438c46618cc21a12556c5c70acd2aae1798aa98b6e0b72348c7190eb21a42553c7590ded2a962dd8606954713b4111467d8e5619f22f6c3ff025917a62f6855d0bd12a86077833987720f8a08ec5890bd5045608e82ab02290cd619c82a706692a7e0bb8a9d815e04b254dc2d5043905660ac872180520202194c329064a0aca32fc65f0e412a66120838d0056020a36ac7390da92a5e1c5802902be020234ec24b054a1a743a086b086b30cec1ac43d585ae16b21e7c3cf0ac20f5254ac55d0ac60f32549c23d01051a7e397869e952307ac2534a8f85ae16aa546c0d307a12a2e16c85ac95130b642d54a8783de2a1623984a2950703dc221831107c6158c3044a81811e0244035806901ee0c3416a8a6094ff094429d4a7d88f6006c1a24a7b80f21976337865d0daa0d1253cc4ed070d29de274838680f301c403c4a758066013a539c57f0b5129c6168833694df0f6c2ad86f914db1d4439946dd8e921b72535c2a50d461d64356462d862216ec3164a6982160aca533c7270e1219ca532c40f0aea174a386c70f0e19298e1da83da8c5b1104316860894c307ac1594a5f8616171c1734a5d8752025252dc2d1037a046a29ac53512d707bc254494f92d612bc4a74a5983d6128a52bc0ef07c5254617582ed12a12956023835a94a70ad418c4a5188e2124a0e4c1c90029235e15a82bd11ad) (ReplayFast.packedGroup 6 0x303e24584850acd2bf657e8c0e98cf0e8c37686e70e5a1ad421d843902d60f5c04a835b0486123c2954c65837206943a54c63812a06bc0484c6188a60e541d841998726066214cc2b90531317e0f18c5d88e2125224ec3a9008a12741ac4a7580361ba437386eb0da61b743348a750689316e1cb83b08d67138c27386b298b3307c5ef4b878136093c62c808300122e1c0484c59849e2d1262bc01b0685315601c8097161a2ca2629c01f068531461c483850a0a10aa627c033069931361168078970b04d45c24a67845a299a625c09915bf05f43a541eb83ae076c0f58ade97d30adc5f44c4981d2298a5d8c2b90b35011e0238bb0988f017c16a81128c07180c2544c45872630321a5c39b0695310e56181fa98830ed41e44c3f95fa01da536c47114d930f609b8c08866701141d1835685a30b441994c3b81de0f92153c2af054e046a383c7070e7930e655e82988dc31b841d74c3785020cd261ac56f0b3530ce22083110c1530c616280e50ced00f61c08027007a0052617c361117930b600d804c9857132c0ec4c2984721232613c1c7044d309633686e9075d2f7e23d83448a8b15145ef4c238472089a32ec01f0cb9308607880148e172bd43854c1f96020eba605c3af0042302a60ec12113c52f1e2b88bc6926712c44994c1b8d721d32576c01f15da0d0a60cc22b044d25264a4895b0966257a60bc4e3072e1ac260ac6e90da62e2a216c66f0cda1b543748343075a0f042288427884e0ddc21640f581ea03b40344c138b822f9a608c01f153d303e00e814700ed3036019834a98172c041a14c09803e01da0fec1e3095e07f2603c1d303ae131455b4c058c1618141538c038aba16a2600c4d7151d14762b685968a2b14541bc851c8b7b16f42df838697ff0bec2fb474f895a294232bc35d007e1d3a32ac6570caa15fc5474bfd89e62e0a5fdc5710b392fe617f82e697ef01141d1809097eb18ac187853315492b162b78103158a166a5f9c61517e30bc418d43e38aba158421e83e3055e18225f7c52f0c152fb6177831a97d703945f4c0bf02052f9e0928b5887570e541d58ae308712f961778be38c3e0afc2cd8be1958e0c6a5efc4e90a31199e337866d0daa199c1a24bdd87f20e941c34b73872e0eba0c0cbd303011cce3998b7297a71b8439a4a93828a2f4c5ea4a5380562a4a333c0330cce1b7c026804f069a1a46160869087e319a41f843ef80660fb41f741998066294c00d86670dbe1ba4026834b075a03f422b819900ee1ce43378bb50daa15e41a24bdb870a10925d4c02902be021a20cc5cd026a106200cc01917512a760a98a9c802f005c5658bd4802f005c54fc14500ed05360a68a9e89d7147428b85bd09d52f661d3817d011d2f5e39a86b10dcd2f5622d83ac8ddf19ac3774a7594ea0d32529c01714a51b8637086ea97a72b2c03b4bd18e6a2f3e565807894eb12bc53a40a5814a2baa5e6c5c105cd032e00a80cb03b52f2e0c2808e968b0de411143f180360d0c5a2804c87df0fc41f7801b069601340738bca968b0f045a24bcb86860d141a5834d078a11c45374bc996520c345a44741874600fc1ac874106ad2f1e15c8598818b0314002804c8617171c1858606971700845c54bc5874e060c5944b0d961a01a25e1c233010d2efe01c809f16ee081c5df4bc18712145a5dfc10f16b5140607b83e68437138c28042098412086a5dec66d161d2eee1fc8a7896ef023c5bb809096bb09645ae4b77861a2dda5dcc155176f02bc0984b5f81620f741df4a5382822d7c5d441818736294a0bfc18102fd156e37a855a8d23078c3488b08976b0ed41ed83c915a61be25d9c10f16d12df619d8b7c976301241594baf8712178c1e5842a975b0b2c08d4bab803e11ec32ec65d00ed2ea607f804c8e9f0e843a7467d871a19f25d3c02301460202120c38d048200ac043467d8476021a338c67d0ce12e662c28b9895b7009c56d4ba581ae164406c4b2782fa0e9c5934ba3813a00e4588c3a916212e861eb848f06b52e7e1cd8491069113ae2758566973b0e2428b851b0bc215425cdc1f5009d2e6616685a896fb13a45be40e196de0a7a06dc0e10016036a5cbc23903ad0ff61fe83ff05cd2e5612e8aa2972711c40f184930af22e4638d870709012ae60ba8ab896bf2d7c03b4b8f828e0f1c39c41a184ba06825c6c3890bc2144a5c5c3c706852e2632c86570b7618320d0c09103420252359c4810e2a1aca5bdc08f00820aca2a1c4e90a86145a534c11114d12cc618382e695d700ac5754adb842a019a397c5470e5e17fc56d4b198b922d6253dca7b0da12c1e015807f846e01fa575c23300fd2b6e1c285369573053454e4a8d86fa093c0494a81828e007403d4a7b87e61ac2529c49106991d8600b8076892f120c24b84748eb30ea404947518746011404a474f89320d62103c207042e0aca3a5c3a3008a023a3a4c03f06762dea3a0c03915011ce60388aea8e6f007c53d406f872601ba39ac393075d1cce1188b888e5f0e9458c4603874a180a394c59115191c3e256895e8de70bac529407780e201da03dc07100f51b3e1d48b308d8b0e4c37946c38d9e1b0a34bc6cf0d2d1a1e36786868cef1d0433b467f8d8a19fa1b8c74b06e11bfe38786fe8deb1c3c37a46898e1e1a2238ac72f0e291c4e3a887328e131d443a747078ea2)) (q (ReplayFast.packedGroup 6 0x2d84501420593ea006c37486d3068a11dc13040cb8006282a028ca630dfa2c22001c97b14522d84028800316e61c9c52140038056006c37486e70dd61b4c334834508ee0dac58680030676011411b821103b6005416489c7019602b45998b5d06f22cf2001c39700360d1423b8a7d005608dc10881db03ea0b24377804f0006305c1f589c5143a287c669820513c205fc54e436b80361ba4369834508ee00ac594836b067601144e682370422076c00a80cb059202b40438b5d16890dae00d86e90da60d1423b8261144101465b0805100a72dcc515405192f61ba437580530da619a4028836b138d014600d834508ee0e2c11b80ff00a207d4015808703aa04d4149800484c309843774b298dd21b4c3758669161b006c1a2847701fe098402840eb80e603aa2adc3b50ab63102294cb73130d124e121852884c307d4108c02b046e075a0e9c153176d07262388b910925048e38e8742821f1c4c38d8b0881eb1a1439d859c81e3008c04b8039046e020c58f837306ea2f245948b49002a03c401182b30422072403340c78246031c4d040eb87e6305a063c023012e00e466d80f5021e031c03281c9046e2d7404181d703a603ac1ba8bca821f025c1d3804104c2043c5ae421183ce084415941c985962cba07acb4906fe2cf2063cb4705aa008c04b803901ea0dcc1bd8b650106072406380eb022d03d65a382030046025c01c8bc916522d2407a8189169a2c3266dc06915b60d7a059c0b300292f1665583af072628da3a4c35f11790c2610882030565096600a80ad16b90616048837b06fe0e9c00a8229011a03c4184412393420e8c5a48b291792048c1308259030909865e28097004e08dc583808307160592091c3a316522f2404b8749160e03c40918188830b009c01c8185011209825a6c027007202245a6817e99b3187c5e34c21804e08446104261969a0aca0c3c18704c21d4266bc30f0602194a367c3f319ad151e2ff85470d9d335e09c841698ef0e2c63b4cd5846e022459e822109ee2f9a669c07307e62f54668cc170dcd2d8e1028b6298a30ffc21542e7808a0cec11b802b05ce00545ae80b70426308614d81d28e470ffc097401980e60062173c2370ea22cf41108183030e13dc17344bb808a0cec11b802b0e4600520f5c23700562cac0f58473097612342c781d2979f0c0c19747238ea20884184c309024e0622371c6e30e452ee61ff8bb89797074400a4bbf8016075a5cdc02f173631ba020c04117952dde19d83630ef12b9e1bb83850a312b960218b7694c327a409f8a3094230e2428a8c510a3527064fc8147137901ee573807a93030e5c1c98980937f2b945c54741803e09565e783ae842f26fc5c58a04821328440a389c080bb017404f8bf704aa0e8c0848bbe80bb027c5fb82550e960e8c01c82170e8201741ac835701ee29823a0c09f17ee09543a5833b18421d02667c039004a33361af806a99970e6c606452787260fde0198a748187149c655401987ee1ac2002c0ff003200140614cc98422019a59bc039013a2cda598c2271662088a663cab9015e00b41c08014998b0e5c5ea4b0196020eca661c377070a146a660c3a702fa024a65fc00d03a532f61d38094991332241d94b7b96162dea65dc0f705652dc61ce8b70984300e4103805d184104260848b5a992f007c293873487db0db41f64beb87262f52562c2c515892f9615b8bea8e5f15ac5f243a5874a1cba5e3c2b9178d1cce05087328a7f0c0c29f4c8d8572325a59cc0991671321e1788c8c98bf0bdc6434c23895e317a14cc57105312fee15c8bfa961312bc5844ba987162ea260fc4ed184513be2c58b04877303bc1dc449789de125a16bc58105ad2b8e29383ae81c303840ea421584720852293cb01068914861a28b0116e510ee271852687db0fb4229852118c22b8c21d4b85983e0d0a25dc473097629622f6cc53170a30220aac1550bd919c633880c2985b00cc6164cb98726313a59bc025166d08560138215090e075a572cae5150132de16c85a8973b13b45ce4cb5825a32ce1be808e9963032400a4bc189da2f02655c39519552cfe1c3867f867a2cfa1b5c38b046e2ea2062c45b00360f1c07f814306d619ac33f80c4995f054c39245a58b061692656c4f30a9229fa1ccc3ed07321ac2278c53b0a720c442788b19888218220a6c405029904a60948b189957115c1d64ca98072027c12b453f83520b4229cc53f06fe14e25e3cc97157a2f1a5fec0af0255012619d8049002909461288bfc994f16dc2e94ca588663122581c59101a62c0a651c56d096632861618598993f0b1461a4c8385ee320a64ec0e70205326e35c86a29803160c6004c998aee0a5a1eac4d307a9325e2b8829494e718fc1698a72992b107c2374c93819a05825d8c571176132462db82de991f0c3c3054c8d8c2a322e2d885f897c715ac5f14c89977a1ba2643c5b90bf1321623b865c990716e421a85f898ff161463f4c81859a0a7a63fc2cd0b5531f62c880d5158131ee19d833d187531e63bf8014967305d40a78b390102003c1b9808e9513160c5444c7782ae021a63ac06909aa019a639c49b03e531c639e859c8a830e0c2a046ef80661bbc39a4c67808a1bb4633872d06de14925c3c233170d31be00481d698db009c5c04c6b88e61282377c6ef009d31a639a86ef1639) (ReplayFast.packedGroup 6 0x173420984510852284a003c01f08f62eac290814113a50016002804d04a2001c00f80aa809f2bd42fc400784562cac0038981041e013c6128050809f08ac5b78477192e25e2026c005009a097c00f804f015701d44c3404f841e013c028866d0dd214a2028cb0f12d9013e115801f16de11dc32e80c3026e093c3a8897d030625ba026c005000f1ccc4ba4005800e013c0268251041e007c03c866f0cf619a413184ab00ea09b439b84770a4e00144e7404f800e1cdc23b83a3008a0134107824f18e61d440278549093202c429c84d901ee0c4454185a30565013e00f873708ee01d4107801f00f219bc33d86690a4e274c002c141000a0a4c5ba404d800e007c03a873304a22832003c4ab04c608ac003804d00620144596403184c600c2026c22b09560134399804e809b1ccc13189f516e61ba43368761092e007c3698343081a0edc1a2847f0dd619a437386dd08c5001e026825104c612ac1a3824f0ea2001c022833b04562e0c27b822116b2060c0938a33002a32ac01686e9177a2732037c63d173101361158733049e0134027cb2b13f90136107873309f2007c24b8b7307d61ba433686d30ec20d141a1813508ee0f0420681d513f22e0c1bc84f703ae10ac0168357159e17942a6828e8063007c1cb849716e6005c37486e70dd619b436986dd0cd21d841a2834308fe0edc2318007803e01c41cb849716e6005c37486ed0dce1bac33686d30e5a19a43b08b0f068a0d0c09b847f076e001c018806f15a60f22003c04f009a03f41e486f115a602ac03781df000d01be1cb84e30e361a6c62e806f0a4a0bec1234527805a2e0227dcb890caa2a3c2ae860c89eb0b0c62144e5956e0762261c20d18d9126e53d8b8a892f01c46688b7287bf0d141d2c47717010e463758b7286af12242c581d484db007c1ef425f87421264656422d8cda1b4c2f641a183da005203dc01f084610a41e0813500f5061e11484f516ad000e0018a1482fb007c5e84075872e0952020c09d007204440138b2706ad000e2618075000601040be822d145105f600f8255072e28aa020c01f072208b4626825515da2f44339866d072a299c1e086a10dd20ecc20784510b9a0ea424b8b55008a02c402081a11481010624c83a902fa061c3a883a50486097c13686210082291224bcb270cae28da1c8c01f0722291c1ca8b2304a90e4628f8b2702fa261424d8527147101d60018a29003e08b412a8a670b9a2bb4626866d0dd20ecc207845107820e541c88b7317a219cc35084c300ea125c4ff8a05140e2834022865707f2108c05380b10e962fdc2218243162e09b43108a0e892f000c514801f189a19b43748b731456000c2618075092e000c2618a29003e313433686e9076611741168bd1178a151c51e4497808a195c24b44c3800628a400f8c4d0cde1b545ef8a2682a30544391415b82b6109a24bc0a7162110ee162859c87eb139c1fa86b0873317e4385845e80df0e5c21d4051803e01c41c9806f0066325c39a8c5900a211fc24b84fb0dd21b9c375839918a60dc436e8669076e118a24bc6d10db61b743358cb9163a1a44616446398d232e461682c103c602f40fd83c90dea1a521efc3930ccd06860d0842687bb1394359421382061a0c620415d858e0aca075c6fd1671010624c849708c20fe41ef83dd0896180429985670912130a00cc3a702fa0252001c00313420104015801b003203ac63086e90dd61b4c334834508ee084a075ca2900322d8459c804b02ba118c0758b7288c729246258a3a82bb28a400c8b611672012c39a85a101d71bb4373872d01d6118c4f6401996c228a400d815d072a31641d786e90dce1bac3698669068a11dc00c415d96c20574514804b14862dcc37686e70e5a2904231c39701320e9c0be8c4b19820d841218777117a2d9c60b854f0bde0fac231844a8427026411b821101062c7c5cd81db05921b5a00cc15d1672026439384e30032084c4f8472782ba02645278213846e08440418b1f1736084c36bc3731616023a20bcb8b0dae105a37ec009001602640ba814f1969014600d80508b4300cc00d839300a31cd437486e70dd61b4c36e866918ae01441a2441787e60f1c09e8416893702b439a404180062684015849b16c203c459c85a1008225f463086e712e203ac4c34041967202641d3817d1896010411b808306ee0de41138b3114be158c1f2844e8b4305740788982893703c44c2420987460d643a5849b02f605e41048a6900d9149e12e875089870acc5b185a109b1014600d8051009d12ee0738a6280a330341a68c2d01ce01421f7c62f15490dae581829f0b16109a1abc33b07462fdc3a58b0b002a07bc1de835a8223009c0888cc885cf0c0419842618b1a0f3210bc6dd07de1ac2102c3c5078629ba0f5c64d0669031e182860a8007031c00189a081e71ba439340cb88b62862058c35706b612641b440ad80660e4c00d86e90dce1bac29386d30dba19a462b8345189e2e4c0274003800602b45b98b61141902b64bd80030196081437480f300361b4c1a2847714fa282410b804500560cec1088015042602b405880af16ba0b9c25d40f392f6000c102838b00361ba4369834508ee0114015833b074607ac11b82111666020c00a821319aa1d445ae80f314aa130c1ab41eb874601140f5836906b10816102873516e6))) (q (q (ReplayFast.packedGroup 6 0x1cca003c2cb000e083408d400785960c9414f803d175a142c00348dd95d623721aac4ab18fe0d5246ec9df11a704c41be8ae486ab00f41aa850b84f213a61408220893f127c27483a10eb214f21aac03d0a160d54141822091a323ac258890c919f016446e48ab885611ba3bbc3bf0b96159a3acc30502b9081e0d4820686ab142c3bb829106aa073c46744a781922d2c34d833b09490d4e1a98759094d142e285877704f607bc45584b111a107be18081ef02b9142e285827b11a522fe181832317fa277a285c03d117e08821c7c50b071d23760e0811a917f0d540e7828312d122a60d980cd02251dde0e682870512233c1aac03d06aa09d4399c27d04411c3e387895c874b018452d43558eee11dc25583a505060d5437a87330d3601641a983628deb1bd443847338e6621061658116874b1ccc1d2802d040d1dde23b8949051a22fc25988a88e6f23ac2598910816f0a7c2b080b68e6706f40adc32302ba06a40ad4727821a0da2391c61114591c6e49a84af11e91c2e47e89030c2e241237ec38304511bd625987d686ab0d544a789688de30b2c19d80470d351b6e20a841310811b660f8869a8daf105420988c08dab23cc4998936807b0bfc01e82cb065e1b4604f811a84a7130c089415582aa094c48e84371251094e21a8433123d055646f88dd086223a201ec1c1035200f4581815514461b5458181c1035200f40aa829d036606f417f815d0da207b412986bb081e104c44346d5960607040d4803d02aa0a740d981bd05fe057436881ed1112230420a86bb04a7170455185ea82b7010c129808c82ab05540ad85c117f11b4606480d116061a6c63c877b0ece0ac62088a22807b06a40de82ff02ba00f410f82b08d8f1aec444840f110d1aee44888c30822232a158c043011900f617f82cb053e15745fc858f007a004c2838118807b06a40d982cb053e0bfc0ae855d17f204b401e8118840f0b2c14f81130b1e2daa02ec05d134107a616582b3040e0ac40f4869b81a232c228bc6bb0d350eae02283a308aa17cc5b983ab174219ca245c46d0bc201da242c4ed0472307c28b85190916121408185c10cfe159c20383868d67106c1e7447b846e11ea1d4c3a914ed17261bc8bda8a031724598436586760d9221fc43f0a011a562b2855f07991a4607683e7888206221aac355129612b44a64355896612c44b340f9877a00541aa80f907cd085e1c982168a0b176c28285e3167d0fc636983f08d071b1c28ac6b90a29086e10d8c5a8cfb306c16f432183c209940fd430d83ce0c32164c2c905650c7619082a1063919ee15a8afb17e119e60e1832e803301145fb8019014d068e0d18bce8ceb15f42a3451585ee1452200c40116bd0ce607b83388ce70e746334023804631520ccc04d033117f62c581d88a6f17f429b466f88662892335c097153103ce33680f28ccf026c0014005800a000a0a6c14d14490ce621f83388caf2e6406b430f8a660c3c303430d861a32ea32ac275059e0b9a306cb8700051806014867c8bdb04fc3b045b9807232f22d1c29702921a2435545a185a6160432585a88a930704168833506020a9c03082908a8f0adc570410f88e2043a29cc93b126e185c491413d9346263409e89948a5311542298a448a4f292c22c8a4085630ac415481188a4b00cc1c98a75075d14865ca8002828b0244186808e82130514084899a828b05144d8814113b105160a18145132514562dc82dc8a0f009c0eb82c906122da405944ff80562f0a27bc5830b5113ce5e98cb886b301141d1835882b30e3404c8158893313a41c48bdc892f027c001447f8dd21cd2216c01f0cba01e409a842c88f7020c1bc8b5283f307e4377423184620882231c279044111361c48b7c851f04dc147876087bf0ddc09943b780aa046a094c1290ea10ece04f897a8723163c2b3436b952231ac0eb435785960daa1a1c6e90dd619b436986690ec2315c05e8c2c849f0e9c5dd4185858607ea04fc733004e00e404f824f03090a3e33686e9195509b607783e6843719e410d425f827627920eac5db0bc6141c59f4077803e19b43698077068a0d0c09a81d4849b05040a289c8809b01345f541678266059a105c20d004e2dfc2614201841608041594217803e309403b41df868a0d0c0eac477078228420c1c393075901b61c4851515ce01b4214412787260eb41c9801f00e21ba437386eb0da619a405683450686085c2bc83c307b9040e5b68b3081fb1a1c08140c3870a10aa036c135190901760028a2880632c041a24007804a01ac5d9806c800b00c4002801f018632a4013820d07be017436d80070cea2c3c4e540c380621ccc00f89fb17be094436a839113f900c601880050e6609442618477003e0d1436a86eb16e619744e6814113f902c65cc85a90b020762055c231049a0a42018c031000a009c10c83a50e6d00c6128801f00620d1436a86eb00a500c60028219045600c202ec09f00ba333a028c4f314fd01365658c10806311dc5b74005800a00c4399801f12fe11ec0268251175604dc09a847b003e1484061800713121c944b9404d84a214844bb4031800a093c026801f04a200c423d8bab0a42001c0618135026e28cc39289e880630944026803114690136399801f04a22e0c2708379070a27ec23d8a7d1756148436c86d5026a113437584ff0766) (ReplayFast.packedGroup 6 0xb2c02f8009023202dc1c58007066a210454b820b1606248c322811b085601541c081088417017c58182cb08a20d5c11f8a97037a0edc34d4165858630d202fc05f000e13bc120800280bf00243ac800700be0cd40d981bd1606221c19a81b3037a07044488b991112103c522807f8c3a184c49f405f82320cac0b2820b01a2017c03f416d83c20b0c650873b0d722bd438c82e102da322a02fc119047a00f408980b700be015437e8bcb0421097e0e38220847b0cac5d64237924e239c21a8940844b2344488420f9116223c259888084170cac4204165819a059208cc15d060600f41658119070a04bc0d980cd022d081e10881c7188e020a100c1c103d507ce444887f086a224a0f4c59703431d5c62f417f8e6e242a0adc925124212cc4764119822600f4114400982ba0c0c089803d026a068400440c38e1e256a004c119000e070419a8645026a044c01e8b03016e030c0bf838306f2056c0438009021105fe01e8113044a056e581803d000e044c08c81c1066a1914061815d02b60b2c0e78b03007a001c3ac811903820cd432686450c96071c0f488cf03da045a0adc2cb160604d41c5842b054e045c1c08b6500aa1a6a061c13513be030c1144119826a05741818113007a2c0c08c817f17fa07cc0ad89de83e704d401e817f022608dc0688425010d07b614e80c901a21a6c5a58381070631ec3bb41e99292137c192417f9082046609a815d0606044c01e81bd023205fc0d0cb35025d05fe09a8357027a00ac23d4161826a1b5c35d4119807a1d64089815d060606f41938161173204d45fe8b030232112463d81a103d205fc0f681ef0d9a158c2de839f07c907be09a88b50d7604844f541ed882628b44f2861d024222ca0f4cb99119223340e9844b08061b3439188ca83a70dfc11441a186e60ddc2254119826a2ff4512811914ae15842b185e7034222bc460889d1196048420a89e4834305fc21a8c1d116d05fe44c88a1114a104430b8a448233142c08c88a50862226a0b0c1351606056e2e48228823310cc21a88c682270c040ae410985961a6c00a8027022502de16580c9016d029629485268087184449440078232165408480c901a20294021800706aa098c58182cb02c2073c0e6815b002a016408d8a5b06461ccc06480d104f606820adc7a30f5a056c2b781ef09ea078c3d941618232042406880a50086001c1aa8b03059605840bf8b81041e01941b2869a82ff0164637811b064608020b0c5950192034413182cb04fa09c4141815b002a016408d8161064605720b0c0c901a2012436c84d906cd056e3d287a3030a1eb208cc109053a034400382cb023231fc26584d70b52130419683290236075c02c827103e504660528043000e04640de888e82330b2c08d8061111d0426165811905960a7c2c784c2814b029400381b3019a05940a881610716018452940a5800e00f4084815b00c201940528b05019a163c11e8a53040e2efc1ef415b821200f4165815109fe0ddc0e9812f0352044a0a8c2cb1151042601e82cb021203345fe81a90da10426165811705960a7c2c785850aba1584021803d03820c8c0d481b3065a05441008b430c12097c52b822b0506055429c8a4d136626fc4ee404386aa00f4165813502b607b40f4820b00860a7c10382d10212163c191820104bd010e0f481ed026a001c01e82cb01922ff4098837d07021014203809f02fe295c36c804306b60d8a105c13501362baa0f4c1ed026a001c1aa82cb03d22bac0de8061064a082c08941e983da056c00383550156070419181bd08120344064810d06ca118c0d0c15d03d20684148446382b600f426e442586f20892204c13506ae04f2168c2cb06ae070408b425f977e04aa0f6c03d03da09ec0ad8220847f0dd41c0842483db0b2c107823f0b1e0a7c241815b026a001c581825f07f60b44148830102ba07b434d83750cfe109421585d90a91097e10782cb047e163c14f825f05a300f40ad846284bf03240ad8135000e00f416582910602057437888dd021a0d8211fc15b059608fc26c858501c108fe0ad800703de0e94148415b847e0a040ad413d827a26dc0a3825e847f04d401e82cb047e0ddc16881310192045a168c2d10466277a168c23f06ea04d400382cb05a20d5c34d805902350b4600382cb081108fe1408135160608fc1688aeb13be10ac1c0823f026a001c58182cb084e1026467869b022d0b4609a8b0318a20b2c08b8135007a0b2c0648721117e234c0ae423f826a00f42c58acf047e03241688bb9026210242f542d1826a0a0457582d1047e073c567858b1606277c21285c9070216fc1fd85e508ea1b6419442d1959e001c16588cf0c8a1a6c29f82d106f60e0463d8305089e11b2399c881110e220c447818583c20614161856f1585137613d8220800f001c13d828304eb00f411042539212244430e891281870de40614231886e3122105ca9705022ea2003c2cb000e163c14e820b02b6094a105c2cb037a0a041058112800f00f460f82cb000e06f414f832d1732137419180c901a208c4138827502ba07b40eb8b4b091908c601e823089bb083c26f84dd039e07bc148450b919a231421b889c815726944f3813713f5001e00380aa89d3241c489840f12110c964fd89e7027228ba055c32505a20c0401e84e901550c961688301007a)) (q (ReplayFast.packedGroup 6 0xab419781bd007a016445340938b6210d417e839880b30b2c0038009055a0cbc0de81c1007a22bc01e8007059600241568331065e062c0de81a9082a225c30781650e8a1c3422f84350596001c00482ad06620cbc0de803d116e18dc458404980860b2c0038009055a0cbc01f83310c1e06a40de8049082a15d42db8ca70ea61d3439f86b900be016400382cb00120ab419781a9037a228202fc2f515ed01660b28c3505420b7c090889480930b2c0038009055a0cbc0d481bd114600fc01e800705960024156832f037a06a40d981c11606109c0248bfd03dd012601e800705960024156832f037a06a40d981c100922c1c2044049825604bc0078cb280870b2c0038009055a0cbc0de8b0311860b2c0038009055a0cbc0d981c11606109c0de88c1007e0b2c0038009055a0cc4307832f036606a401e8b030826010c4a2895705ea04842db82df13ca1b0c5fe8755053e15a46534043807e104c165800700120ab4198860f065e06a401e8b030ad6010c1618049096612c402c8ca70ea6016e39f859a80b32c0c165880f12a625542c786d9053d01260de804880af10d417e8c8a8093183c209856b19421cf43848ca71159010e4a1894705ea04842db867d194d00fe165800700120ab419781b3037a2c0c44382cb000e0024156832f036607040248043007e0cc40d481bd007a015c31b888c80af222444785cd02a202a2024c043007e001c004803d05960ab419781bd03520cc40d981c1160622443178889023608f2021c2cb000e00241568331065e06cc0de8649111900fe2558c7f007e0b2c0038009055a0cbc0d981bd041d00fe25582cb000e00241568331065e06cc01e8b030b1e074414f80c9021a31fc024803f0c6e190c0f681f106ce089201fc4ab18fe243c36a83650db1002601f84ab18fe00fc08c805f019a02dc004800700ae024c1ba80431796030a021c15d0012046405b805f019a00fc003805709560c0c0898043014a01640bf404385962c0c0048119016e017c066803f0086001c02b80930226163c0e7805b119e109c1c7810880b723ac47c88f704ca285202bc4ab1536016c02b806502b71eac00a4093807e046402f80cd0012001c04980c382fe083c03080c280b301640618352814b029438d892e814b029447784ad11e1029625884b31255024e02f8043000e00fc255815d0606044c3ac803d014a056c02c8093069e0d8a0adc2cb0b1e0a7c58181ec82ab0dec2a040938126030e0de80a6814b0b2c2c7829f039e001c0528201008600fc255811900be0334004822515762a142a28335021a094c0c340a5807e046402f80cd0012044c052858f02110296004811900be033401f89490daa12ac0ae830302261d6416580c3053e0b442af84a3094a0e841a8853d070a113c08b81c1064e02940ad40c3808600fc2558759000e00f458182cb0186233c0f640c38c9e1c9c19a40438226002408c805f019a00fc2c58acf000e010c084815501a212ac54d805700ca129c06141558226002408c805f019a00fc2c58043021225241d2888c821312ac0e686d5156611cc251849f1575010e0038acf007e12ac08c805f019a00243218335008601fe2848552808712ac165810d043a0da40bf403f8232017c066800902ba0c0c0898759000e0b2c01f858b00fe042402181550656190c49b8b0302da046c165856f11b6246c21a81f282db24542b7892482ab0b2c003803f0b160424021811900be03340048b03066a06f408dc8870ade223a084c63f0b51010e003803f00fe0b2c08c805f019a02dc004815d0606044c3ac803d0086074c195864302da081c0aa811b00aa31ec0844207859607ce08d8b0300aa248c2dc809516f22c4a046c0390119074e003803f00fe010c08c805f019a00240ae83030eb200f419a81bd02db2224054c1f30152221203fc1c10c8a0cd2021c0090232017c066892500120574181811900be03343ac803d022600fc481822111ca24fc21a8237037a30dc3218936807f2c0c01e875902ba0c0c004811900be033410381cf02da082c01f88ff11c224c448b892f124210d40a881e8807f082c0b6811900be0334004815d06061d6401e8b03047e00fc38581d300fe010c492423f8ada15e448c423d910a07cc11bc88f015307a4449403f807a1d64089815d023205b405b8187007e02a20e9c1d3128102a608c805f019a2c0c0b68427040e08ac004815d059603ec1498117064e02a20e9c237124e07a449e40a993de26bc4ea8a45015200743388a80830f046402f80cd1606109c004815d0596046c52d83270d8e291201fcb0303da00fc14e8b0303a608a40c38385077d074e1818c3b04da0eec0e9844a841705b41658207039e046402f80cd016e00240ae83030eb200f45818585053e071c2d4832b0c9231fc08d820b047e09b40aa823c847f0c0c22481ed187601642b283bb0c06136a11ec427148207b402c84e884170cec01f810882db081c08c805f019a00240ae830302261d64003803d0382080419a860f0c9623ec0e7892d05d224e42b989371202238c49d816d038e23ca0b6c5b702d907a630b81e8840f044c13a41518ade15d449e40cd8366324a02fc05f0716082c0d98b05019a05442c78027040d084616183208417017c10581c1037a2a5c1ab420b80be001c58183350416190c10084268417) (q (ReplayFast.packedGroup 6 0x8de256883a846308c443642358f9e187c3ec423190d6187c412422d903620ec30f883c844b21d44388619104d088643988710c3e209a0cfc22110b5059e1c08013033e059a110c8730c3a21c210ec383046a089a109c8750c2a21ca108c3e10ef9083e0068011002631e2105c4b10f0d081e2c883d083f70cec1b0877883f31de40f9c33b06bd07c62b78596820303940c8810083df039c1628ad10b3502d605a8c0e825718fc09541ed8a1e18ec2f441df896608420eac643058e09ec17341bd837a2cea0e9c5c10bd50666051811081ff1fcc30f87f0816702cc12680ff134502ce4e08996807700ec059419381da0c442208189155e2ee423540ef81de03b422741758ade16720b8c56b0c3a166a0b1c2b7017615dc398416181ce2fa20acc41f02b1015602a86ca82b319045644157884204720a9c2cf04fa0cba011c02302c501e615d847103c615ec14a86a30d521a1438a86931612125424081fb00f2138c1cd826b16ce1b8c281414b81ce32743408687154e1d1c1ed85570b35052664881490d121b02075c14901d6052a04dc1210135053615b8c98824f04840934143818202f43c7413b817a274209bc1bd14e104a63528c8c824f039404d400f851a0c1431b8331024e17142e1856315de30dc0d6800f0556070c59280c702520e9c223838706760f92094c5110a9d049e1468637060a2bbc61b830f0c0e06b4007852d0451003e2e38aaf14be0c3c3038b21001e2972081c4c706bd03fe0a1898c81e7094429040eb8276278a062c6e9045601da057c383067e0cf41bd8489097214dc2b340ad8bae177433f40a183ca148c528409b85ea0b7c0b8808b8d1e1b0203cc1e104d207ea039c2ed17c5014e00b83b2805303cc6084019821a2b6a00bc00b1342014c00b89f700e6288c0148019171e01144f18cc7138d01ce00589a100a6005c4fb801b071201cc512839501161ba437686e70dd619b4369872d0dca1b743348c0900f2315c1a28135045615e40ef85cd0bb617842f18a2d0cfe115404d822d075228ac2f986270c4a0afc0508a1b185a30341a18160814317cc1ca83a3008a0eac631836f0925026e00589a100a6006c0398a2501161ba4336807904561b4c604813503be178451685e3068a11dc1ca838909f201c402583eb07f60dc404d8a1b075628ac2a183690939026e00d86e90da60d1462b85790dce1b741ca803314ea303405683d907b9022e1ca83ae80e7002c4d080530712005c4fb870508c20fe41eb822d0dbe1ba45b98a2b089a311450d4053800a28a200bc18b00162684025808b002e271c08a80c5161e03fc0a0878d144619b403986e900a5022e00589a1026a1d8433686e9033232ac50d8a250676014c0798a2280a7126402940178016268400b8a23071201cc1d3872507f2278c5d78137187a1ce432e866d078211dc0cc842b14360754282840109d501ce1c4818b0016268400d8a25072a0a3c22b8cab13c62bfc37483ff0456122c11640178016268400c801713c60e543928a2480172e1c005800280bb17fc51240298052278c00cc019005728a400181d300b900a650d802b0006149427c802913422e3c0268127138e27dc229814c8053286c01980eb13ee03145f589c70dd21bac057815300520fc2015c04b06c2102c01589a101d6026c4fb845b018a22e44e38caf08d100ae50d8b8f009a271c4fb8ab902ea028454640198016012c4d085ed0cda1ba46308a250e6a286c015801916e60974515402b934217b433686e90e6a286c01580a101e627da015cc61144a011456f825713ee3314515400b871a08ec0058a2303de278c1f981ed00560e5c1c98a2b143609745a8812916f900ae1f9807309361ac44e386e702b22f544fb400b847613b41c6802b13c631dc0ab83ff00160034042812d01160e1a015c23b023e064c01540f982061462015c66b12f6006c5c38a15144e0da40fc8a1b06760d64199802b049e03e20f6c66b12f6006c5c38a15047613841c681ef13c607b4513836903f2286c19d83a306b22e545518387150e040c66141ef8cd625ec07589f7018a271c0a9860083db19ac4bd801b047613841b6838d023e07b451684590762105c01886e9138e11dc38086010832146a0f6c23b09c20e342a585190bae2cc20e9c4f90c1907463198606835316dc02f419389da307c551838d090e0c1c5e6851a830f11dc5c6417f805a09620b6ca6b0211024e20781930c26024a0b0c0e708da119c0c5840b0425057635e86a7191905462b782310dee166a097c2bf0ade06445f28ab515c10466311811882570b4c2d3411b85a6192c27b40098012029a08cc2bf03362f8461a41138ade0ed438941098aee0a52068c583196d03362aa8559079103260dc80c380fa05a205bc585190102a6072819317d10296073810480b3106c1e640558d4e0a52024c78b0c321e1a023c443062203dc304856307d1010e2e5867e807f0bcc16e403d892e029a004c0550129001e01e8009000e079c12f40078596001c004803f159e034406482ad065e04341988643037a1e1400a8047185d00fe01f82cb000e0024156832f036606a40de81c1066200f4581842700861614324829f17fa058445889e50242227a021c2cb000e0024156832f037a00f40218049116a0b2c0038009055a0cbc0de803d116600fc16580070012) (ReplayFast.packedGroup 6 0x5840b9810f04260e2c41f410f87060dec19d82651866045c2d7818f021e12dc047853a831f0dec0f9838b098213c2087c51f10721f444178835106214bc2ba83b5021e20da0b9cae9107e045c2ae8af3107105b6516862102d905260b9814882db0e9c1ea818f029305b442b808f811e05220c7ca2d074e05ce268883282db11dc00684e482c30cf42c1808b06f20f320a4c2d70479034e008837b0129023e286839a81170cf420e837e807f0cfc19d8837097e1f42004ca2d0c3e0c4c008837b0f6e0884153808f001220542e3830f012900260478a2d0626187c1c182db0b6e034c147800905760ad411a8c2710090026516814905220b6c18982a70f8e0bbc1108009191e10f442880e9007e1f8413982dd0d7a19dc0458315142900fe1c18c188013052414881b50f8e0bbc1898221067e0dec19d80ff0f0e00243f08267007e1afc34f824703ba0794254823082930a440da87c705de0a9c189822106f6147c2978533046203fc0f2878700121f84133803f0a2e0922004c28500fa0022069c5b7062628b430f82a7011e1f1c1778221057a064407280d30cee047e045852f0a6608c40f280fe81170774516833f067612a411881e501fe323c217817301160b72069ca2d0c3e023c3e382ef0d7a2aa2047ca2d054e0a4418982210c3e0cec18881a5053a0d5c220804717de147c299881510a208c407f89510b6e07940a480d3145a0c4c1108291054e11041888bef046207940b180ed023e0b7c04786bf188e1a7c11a826904950526516861f06ae205414e853312a20cec0238851034a064c516861f03ca034e3ce82bd01ce0b52060ca2d0c3e0c4c0068013026a030405c82ed04420a4415383a501a61e745d280d914be065c40a82eb02921f1c188844117de05820a4c33d0242052420583cc81a704d451682ed05220a9c1d280b90c3e0cec0b187c7031e0c5c17780d3077220140b68851056a326440a80e90d462abc345842f02e50c5e0c780b91092297c20a881505d604840a442ed826a003400982ed01a22e6406f42ed826a0034009865682c308c40b08135145a0a4415383a50626088405c861f067e0cf420583cb155a2054175816d01a61e7415e8197029204843e3829d067214cc42880ff01ce079416ac6770d7a2aaa0b6c0b9026a0034009880501ae0ad464c86a30d7206a43e38163862206ac3484161945a0a9c14883130442187c19e83cd152a16441f1830f100a214407f82b519320bb40f286a30e3203a43e3811786222c62060c0c102c20eac516861f079e045c0b68804822f04d45168291054e0e9418982210c3e0cfc19e833b056a32643518163051e0ee442883d10aba0c3c07f82ed062e08d425f82d50462045c0f2871882c728b430f8291054e0cf40cb83d107c621440738162875704d4516861f07020dd42158849082a27220b0c0c1173204d41d583cf06760ec41af8a2d0c4220cc3fc882f107e2a2c15a8c9904ca1e543558831032e19840b043b1818204d41d583cf0762105442384d1105d0ec609a83ab139103060608b99026a28b4189837506760a4415383a502da08b41b0846f174e04f2103c59107a505b609a838106ea0cf410340c1826a28b430f831307020dd419f833d06760304214842b075608841538805074a0ad405d828f077221441e8855d061e03fc1768317046a12fc16a823103ca05b408bc0e301d2045c0d587c6862f0bb415a81e104d2042435186a50e321b2407180e9062e1f1c0c5831107cd0306516800d01820f3c1d8814305b202c61ea80b08183187c40280c107670f3c424414382861fec05d87968763211c0608802871f0e3c41343ab87020dd419e842b0b060f421d3c8730c42216a1ccc3990e050e961c0801302620d5c09642a7854e187c30c887a840f081c21541bf837e1dd21d0c589067a0f321cfc36104590e6e19f8581098a12321ccc39910c2186442e43998c46186c43c438f90ea186c42d438b867613441af438797320762132c33d06760992047c01106f6023c048853318650dfe2c183cc86fb0cfc24684cd197d0de6516838106ea003419e80130f7210ac30f87b701a22e642c1837381ae0f421b6c87110ea184443943698c2e21c21b3ca2d001a004c06b80df038203440cf4365801a161c2fe435986ea00340408281010d0d5e2208aae86ab00340ed435385060e0c13d822284eb0cfc19d827486a3218c27e8872869f1bd4431433384f22e0a196c00d00220cec194cccd16ed0c9e193832910c2184442f43298c2e187443d432790ee21e4309885c824f1f0c3d88811024e1e62192c33b06c10c86243851285d30cfc19d853112d50b8640d82e109960882173c2e10442132c41c42e1898e131411642d185a221ec30d885e85a3188430a886085230a4443b862310bd0b2e006848703b10ab6556822680b3162402c42a790f2185443b429d945a0a4430f8615186621e214aca2d105620a4308861d105a30cc41042938a1e14240eb42918c3e188442e428f8f3a187c3c942758a5e1282136c33f0676209456e87ce84cb10f41f0425f895e1f5a12ec5bb0cfd096641484ad1045042615a810882ab195456c8154846f08dc41a4253801a075a128c4b11075093e20787b084830cec0318362847f20ec41e8611107d03fe07f87e4846b08d43ed420b84161daa11ec00d180d))))) (q (q (q (ReplayFast.packedGroup 6 0x2a627c800281370cf419f8007001220b40458aad00a22e64414856b145a187441080670f520e041ba816b01d606343c9810f085611aa023c33d067e001c004882d01162ab45cc88290ad628b430e882100ce1ea419d843d008e295c3df80eb031a1e4a045c00900a22e64414856b145a1874410806707020dd42c888aa80cf00245168007105a0cec033881d045a099440f808b0aba163c08b88230f7e03a41af8009105228b41108007105a12ac26a82350586167456b873b085e1a140a48604811720a41168265103e088433f85af03e612ac17084d5097a208c11a823108e20b0c0898c7080cf0cf406a841d040d014600480510136209c0338ab709a2206a033c009013601440338821104e02ec054808a81770b6440d84d10b59022e3fb8827001a004c3c9808b103a037420780bf13a102a600480510136019c413838106ea108c045c0c11035019e004805101de0144004809b011620741c083750f5210ac20a81bf0f52207400680130f26036409d405181360e041ba8051011606ec21581bb002600340e080d906ea070c0408381036204b4228813d016101460038381067a0dec19d8051055e0c1418188610f96112c1f4866f10a90146028809b05a60cc2028c00706a621d4191809b05a6014460181d080a30e0c58a82710452001c1a9887501360e04006801106f6004c19d8a5f155e0c2c0bb8051162a04b4140827d0366019c41c84c106c5026e51680bb01ca03d4054861d000e026c10740f5851a070c0cf40e5817628b4054861d0012004441080e5052a06bc12b40e5801202a4516861d104203ec3c980f5000e00244168a2d0442062c2e3830b06ae0c3c29787bf01fe042411880e505f2079408340fb945a02a430e80091042001c416818b035606d41d28a5f01d502ee51680a90c3a062c003800901760884416882101f6171c557830b06ae0c3c21e852f0f7e03fc40f823105f203a40f28109020e06fc3c94107858a041c38c868082130cec025839e81f728b4054861d001202ec41080fb035e1dd207dc009017628b4054861d104203d60c580eb01df06e43ba40eb80260e0409980090f7e202c2db87a900be048435e86c10d4e1a24075840b082a20740778793021e1fdc1e782b901723262077c2f5000e00244168a2d0442039408f8c30817728b4054861d0316001c1c0800d0022004c058813501360c9c0cf8c79060a06b409b87c3025a1e6452f88110b6e0bd40d481270d7a10bc61880c717de14cc42c81e50fd5026e516861d016204d40c58381002606c40e181c1025a1da43c587650136297c3b9409b81ca0c143c285b705ea017c04d86bd085e30c40638bef0a661e0c0f2876e816302c40dd81c30ecd02c6006801100261ec40db8c788153001c004882910f20c1405482c7066200244148a2d01de04240cf40a9801220a44028577015203d41ac80ef0f6e20140038879001220a40c58a2d033e0d9c0d881c1074a1f1c3ce8a5f027a0adc05d8815081604842d140a9801220a440280a901621e740a680bb0f6e03d60db878681630024414800710f20c145a740a9801220a40038879060a02a45a7879c815303ec3558661001220a4402810910ba0e041ba800d00261e1c0d681b70f8e10a406b80a90765001e0048a2d0bde02c4193836d000e184441480f50213070c3c340f5945a184419a80ef851a1e1a003ca2d016217bc193800907020dd40068013105603d4084800701de070c0d881bb010204b421587b902c3036409e40ef945a02c42f7836d064e002441580ef02c22bc2077ca2d016217bc193810907020dd4455400787020dec0e0800701de11b2084c0b1001220ac51685ef06da04240b0c28d0f1104262f78a2d0162002441580f50b22010c19382c702120cda021c38307020bfc021410f867a1ca2084c1c30f1103d651680b10bde0db419d80f5107a13541af40f5945a02c42f7836d0676034c081823e81632e6451680b101ea034400685a110722ba40ec40f590e6184c42d40b181a20b4c00680b081a30024413838b1035002651680090bde18541538213071620f2004c313145a002443d80d1044221dc084886501ea12ac2568275046103d6004887b145a03441898877057e0424432856d021e03d40a4410f801221ec51680d105220c4c43b82bf02122194116826510a615b461987c905de03a43568a2d04420cfc19d81dd021e12a411a823109aa07942a8827701fd0526110851f0a6614bc07f823103ca2942084ca2d06260344084822c821f08840f181e104620ba407f410981a228b418982210676040a068c00901a2023c43940d180120424439408b801a0cf400980d10b0613dc04582cd06e50426004810909a220f2084c009156e20f457480d3801a0762060c4d10b490026516862101820024069810905a20e9c187855d15e60522084c0d3018200240b0810f02120e2c174883f04ca0c3c2ae85af0b8e32dc57987d1105e20d43ca8831101a20dc15d81e30aea039c1da82eb14d904260878a2d067e0cec109884710c6099429a85751072213c4348ae9076a097c2388b991006042435186a90cca1c542e78480821f28b4189833f067a0cec16b8581096e32dc0478213108e1f5c3cd886904ca2ab42ba82bb03c6213c40980e705d61c643518ae110060b9c55b40d38182002451680d302da) (ReplayFast.packedGroup 6 0x1fea06ac06b00ce0e0419e837b0122304c0e2844b0246295c3c3878b0ed21dec06a877c81230034008801318f21e1c3c5877301221dc40d08bb0822701ac03384ef038a07346098112823b0bc4175881882270034008801318f21e1c3c5877301221e043c1856d095a07a202ac05500ce03bc093806b0706044c27781c51826089a089c055197d035615f815080ab019c19f800d002201542c38c290396131c089405580ce049c287816b021228b4315863b0706003402a836503b2074c2f582290b5e0ba40508787057e1dfc06a811d01821e2a06ac8670fa6210c060816481430354050411d9946058c3ea40c185e21cec57a80910bf101560338109145a18ec19f833b097e071c02a885d10ae1ff442c84ad178d015603381c7067e0cec25f81270a1e05ac0848a2d0c5618ec077806b00aa17045f381d3043e04740e285690f0e0dec19e83810896295c15f859b0e762bd43be878b057e0bc421880c10bf6211429187e8818310c40a885fb0f8a148c3de40558316030415f80550ffe219c5f88ab1191903064028879102a0ad43418bf080ab062c15f856d018221bc400805517e1030615f818b02c61cf43a386a50cc605b43fa8299017203040b3880f0cea1e42084c06b02121dd40aa877e8213019c2bf816081df0424077816182ba1dfa077ca2d01de019c3c2863b0f0d03be0848161145a03bc4fb416d85d60c6a0b0c59502c103be033812700d603bc09184ef0eea183c15f877b0ee230d42b7873d0d4a0a5c05c81688213019c2bf81090f0e1dfc516806b0c461dd2084c1270212019c2c587708213019c0b4857f0f0e02e43078569021102ee19f833d017505ae035877482c715b4256859882c301ac033825d07310576035877500ce186c12e878a82ab188c3c3414d867e0cf42c58566824f019c006801100261d9c63c83a105621dea08bc00d002605843d640bb8176159a035c067022e01aa05dc381002617042ec813113bd01ae033806b0b1209743c580bb024e1dfa0a4c36910b504ee2bf825c8253019c02cc33d00b1049e033833d00b201aa091c0cf018101ae035877a81831624050c33d08420f4a04dcaa714c501ae03580670142026c0608784823f15fc3c340c18a3e019c2dd81f5067e0cf429785670f06161c2bf858b04161e043c387711612048c5fd40a18f161e14033833f0142161c284848d098e1de2050c11f01761dfc09b878700d60cec3c087790966049c3b780c1014204a43c140c1824e1dbc09b878700d61e04259871f0d0a1a5c39d81df01821db43b282830401049e08f81370f0e01ac3c084b30ade019c13d830103aa049c3b887650cea2af421d413787161de205dca2d00ce185c3c38785017613443bc411f80ce045e3218784812304dc08b406b8ed601ac3c280670512190c3bc84d50aa101ae3b58067067e0cec3c284bf0c860552033c0670f0a0244006801103f601ac08f84d10f0d04a625e835e80cf0244006801103f601ac3c2833b02060d7c25584bd0252019c30787890ad632843a18693058607ec025878103fa1e0a09bc42f0862041c3be4133867a16441e6412b87060dd428981cf0a3104a6048876a824f070453841218ae2042208fc0910659045e21a8768822701ac0fd410f867e0cf41c8409181221e1207bc381067a0dec19d83e107ca03dc2254109857230e45d84107867a0cec07b83e881f7148c5ff40ef801a004400980ee812302440fc40ef8eea31e40ce8764812303ec08382ff059e03bc008837b0122079c5bd832e820f03ec16784c909a612ac19f833b097e019c307864d0c6e1e2c083886d10ee219440b885f0a3a1cec3428af50142317c64187f308621f241868852820f12ac26984c901f60b3c033864d0c6e1e2c30785b1067e0cec25f800d0022004c3c187870f021dcc63c82f70a3a1cec3428af5014217e402b876f08621da4186877c81ff16dc17582dc81f7134c25580fb038e1dd43c4877119b21e1a07dc4c909a612ac19f833b097e002430787890f061e1c3c087750eda15ac15f84fd08e21664383848080130024023882a800f011c003887a81eb0d443ef40ef81de03d410c81fa81eb2ddc10680ef801a004419d8789008e1e142a6832881d70cfc19d81e103c61dbc29a878281cb0bac18c4043860a010a071c58106f9034600f834480af184c02b40c1858a05d205dc57f0255026e18283ee808f1734023400589f20012045c39d07e9019e3c4804780a6011a028c3830502088a023c04700a20cd2023c0d10012011c51688290c3a2084028846c808f002451688290c3a208402387f70572001c4168051085e10f4220881f0f7e03a4045880b0b6e019c04d8a63103a1074237409b801220a409486f8811703a40048829145a0884003882d067e0cf42e38aad06160c3c28f852f01fe08c417c81e50d5e0a9438e86ff0e9e298c411858d1039019e00487bf1052011c3fb87a902ba017a023c007001220b4516833f067a2e64414856b0c3a208403387a9011619fc55685af1016011c40f809b085e11043df80eb00be03a40c686bd0f261bec0878a631039026e004833d067e001c416808b155a202c0288b99105215ac516861d1042019c33f85af074a088404d87bf052a0c440b1851f0a6614bc0c4879301fe08c407182c505e6079435b846b0d3a1d5420582630baa)) (q (ReplayFast.packedGroup 6 0x1241c181c30c8a30dc11182790669023e04780910b760534007800d0142133c0ed40a1811e16ec0a68cbe811f02842dd8049000609fc04740a1801e012419d80a100c60d82066c04901830cec0308360814316ec0a682cb012316ec00780490482023e1b2867e81130e0c15640798afe0cfc19e85670b82087419a407386ea2cca035c1f10e762bd42fb887480cf052443a405b81ae0f3a02ac0a70a96199a028c33d04c100fe31c804710e5008e02481b91929003e02a8833001e206c41c8023007e20ec31182bf145a0144315883d00b60c74365873f02e1016e41e881b10760afc311800d0022004c0cd819502b61f040b887470cc6039440685c717cd015e044822280a3206c419803f1076188c51682bf001a0044009865300a2066c0ca819d02b61f043ca84ef18261fe4091880d158e1bca028c83f05e220cc41d8623145a0afc024833f063e1b2c39f8c35105e16240568a15050a0a2c2a6848d04a500fe40d8057007e20fa011c839001e0154028802300af18c409d800880470154007883900a2206c419883b0c460afc516862b107a015c01181710e761d1c35c866300ce016c5f687c080b70154419800f103620e4028883b0c4628b4315883d00ae008c15f833b02e21cec35c80670e8a1c3439e87090ad61d8c024838106ea00340088013034e016c214815b0826174c22f8a010b6616d41ca8bd680b703b402481a7019e016a033c049001a0044009818b033606540ad87c1019e03b402dcc470fa209ac13487dd0fce087c07f880c804720ec41e856b10360afc419862307020dd4006801106f6004c4178423081e30d439d873d0e8a2a9c56987090e1a016c0c5819b032a056c3e08a65194e033440680b9024a008c08a405b905e20cc024833d0676117c21783e11062329450281a70f81015e419883b1036188c516862b107a1e540ce80490e5e01cc0334051903620cc41f861b145a00fc41d8653057e016c3ca8051033a015a02dc833107e0e041bd833b00b620bc1dc8445106210c4512405b857e0bc430d800d0022004c61a81190e761d1c0ad866317e206543e08c130a2a203202bc589107e20cc19e80f707a220c405c8431029501463ca883b107e20cc4178c9f01ee1cec4188aa7086212ea01fc61b145a18ec41e803f0ebe198c3ad87090b620034008801314ca20bc0288bf30316066c0ca819d02b61f043ca82d901da2be2028c2bb057a1f443ca84d3151100fe6438057085e10c43e081071061003e01f805110720124006800f04ba161c2c581da80a300fc02a8833107e20e43218a2d0c2e29cc41d404f809209e4027403f907a011c01f86371071013e0288048807f20f4023860f00aa012441f85b1007e1f4407b8831009e20dc035883b04a215ac2cb873b15ea016a027c0f7107a011c027806b8c9220e2027c83f106620c4218883d0b62011c307883b0c9e0b0c17481710fce1cec17d804e807f20f441f804700aa07d441c8649007e03dc41d856b008e183c418806b0eba1cfc2cb8bb1046e07343fc406b8b62011c307804900b703ec02d80678fce02243e0405580aa20e202dc2fd086e322a02ac0550fa200fc047883b00ce183c32686410c6a206c41e883f057e16c402d80fb00f21f9a033c0550fa2023c41d803f145a011c41e806b00ce20d411b881b0ada0afc30c883f0c5a2fd412e87c10fce0f8c17781e5106203a4356408f8c8e0f5202dc0470c1e15ac02d875c80f3012419e833b190e10bc1f08089106210dc3e040678c820124145806680ab012402a883b00f2098c0478091107a190451680a100ce206a050c61904d220fc5fa87e68123015441d88350ada0cf419d80470c1e193431a8ca3103620fc39d82690b621a1457a87e7190e0ba4217883707c211c4611883107b21992047c06b107a011c326881b04d209ac3f387dd05d220dc0e784b119b21fe203cc05510760b0c03c806b107a011c2b5860f0c9a18d440d883f05e2166c047874680d701243208587145a097441f861900d6206a03cc055107620d403c809100b220f2048c2c3008e183c32686351946206c41f874705e2023e331831880f3015441d8835096615b4161859d0e8e198c03c883d008e183c3268635103620fc178831880f3015441d882f106a12cc3208a2d00f2206c30c883f17ea06143f340798c820124035c28d00cf070c19a405583ea0034323808f070d01263c2813700aa01243bc405582520152024c78506760d7c1b0804b09aa12ac0b587870ef601243b5856f00ce03ac13481fe80cf019c3c2825d0b162fd42f7833b06be12f426a84ab020605ac2e687e30fde1fb403c87cc809305ac03580491459020e28484c709190206255882904b2208c259826c80d7019c02a86410f0901560358775001a00440098c7900aa019c0ae8623023d0156516806700aa17642ef867e80ab019c006837500aa020c0408381067a00441bd8013067631e43c2850f03da2b243c3860f0c5602843b8809117621704609873b02ae1da42258aa70ef6329410840a180aa1e140338375001a02040418ac90c561e2c035877503da1e1c307850f0026004463c858b09de02842f587650ef616bc0608c9e81c7074c113405580aa1e1206ac0e303b501560848a2d01de049c033833f067618ec315816b00aa12fc08980d48247048c5d8859b0ade) (ReplayFast.packedGroup 6 0x3c02c84cf0595001e19d803f001e040c008800f019a001c011804307020dd4214800d002600f402d4043807e003c0088081001a31f40ec403f804600fc02380070086193c182801100920e041ba800d002600f4027858d00a210a41e780d706aa0a040de405180460044027858d000e00f401f80470086193c1828355009206dc006815303b1013e0118011000e0f041c08375067a0f341e8842902be04d439c89a08087001c008802300920e0c1c08375067a160c1698043079a10a40db8333065d00fe00380110046003401f88770b060b4c0078c010b5600f4615403f8022003c0278081007e014409980d2807f008c00380110b2a003c02780810fb60e041ba842918fa201c01f8bb117f60c9c25584b104ea21b201fc023001e013c04087db05860cec3a1869306be0d8425e84c7009621b40fe8864807b0e041ba8c7d085204ca003c0070092070c14681ea800f004408d8871004600440078049019a0cec1af84ab007e001c307836100c6012c027856b0b2e1cec3a28af50cc2015402f80230022003c02480cd06760d84025835f095600fc02780070c1e15ac2cb873b15ea1cf43a2866100aa1c240e185910266102c030803d0ba216bc087403d80920dd400684f9039e021c04f803c80c3010c16380070c1e012433f85af0ba203d4140867880bf003419e801301ae0f442c681d880ab001c3078049038631f420e83cf08d202e4217805505420b1415c8c8b11b1015609088090f1e322c1518104809f008c4394011809200440278055038618e419a405580460154030802307020dd42118a2280ab013c0118049036e0dd41c0842300220c14033805501860cbc16382cf197d0156024800d0026017c02a4067809e004418281bd00910186030884b0f72104442f40618db6093c3d6405983e6003a008c33b001e0d7c008804f000501560068013147e0372008c0110046001c326838306ea0c82008c00f0092030419d83810092004401183750846004c00681b701b201841b040118092008c003838106ea108c02c864f051a0cec008805506c50046011838106ea108c02c801100ce0124003864f01022b0404b800d00d60762008c049000e193c146800d00220dec00980dd01b20b1c0d1806f065d019e011838106ea108c02c8067058e0124003864f051a00441bd832f060601be66b809480d711dc05981690f1a1eb43d3865d017e2632033c02307020dd421180590676001c32781030b2501660118007001a004c19d832500b2037403080670b3e0d7a033c023000e192402c806705a6010c1974067804601241c18375001a0a0428c80d480c30c4c02483810026028c0db81ad025a04f408b80b1168201843c64059800e1924024800d002602dc06c81b705a60124006801301ba1614095805900860cbc143828101c101863dd80930f71017e0db80d880af015c0074059867e132c2464023801e008c02bc33b014d008e007800d00460204149402380ae008c0478059015a28b403c838e80b3008c0478067015a28b202bc00f00920cec04e83608047023c0078381067e003400880130676033402b858b00b201bc01181c700e6183c320807d01b20a7c15481cf029a0d3c2d785c10bb204c403f836100c20664254805f022e04f428f811d00d61eda03fc07d06ea2ccc03e80570b1601cc32080bb0f6901f6024805700de008c03e81b900e6071c00681cf015a2e0401e407380ae003c037802300b203340478049001a004c5168073159a03640dc8159186e0892039ca2d00ae01bc011808f00920b1c11282850a1e000a011c00f011e015c011807f00260334006805901b22b3c1ba808707020894516814d0b821764098807280ff00342c5807f03ae020602484d5048101fe19f808280bf004c066800d00b20364567858b067a0cec31e882900be207c1f282ab053d017e3c980e70f52183c40e80bd158a062c05d40238046015c2c5841f070602b40714057801e0cec1b08057083e012400780cd001a004c03183a101ba032465f4057801e033400680130676024406b80570d661eb43d387a90f1a15f415a8547017e1aac33083250096040405287a1087e1eba02bc0a100ae0dd4006801301ae01fc02f8a2d0bb204f404382331429017e03f800f0026003406b86b3028602842e085af00ae0244047804901020e2c074805f01d606bc06789bb136a04e44e185db0005033e0248285019d020635980e480ff003c009800d01ae1acc048808f01ca098c0078013001a035c3598143014217042d78091011e0124320838b145a03a402f80eb035e01fc18a89bc80ff20a43fb87930ade0ae42a386a50e7a1674255807f0101017e07688290fee202c3c9856f00be326c2a340ed91ae03b430c8809025e1e7a076c805102a15f414b8c9b00bd03ae3e387bf0c321f2a072c143001a21d440188270f36211c2be81970cf6183c1128ae9185607ca050c00f06760d84007804900c6024404780a101ca28b41128abf01a503a642688490c322072072c00f067602b4053c49706c101ce09e87b480c3012419d835f06c2018c26c4057802601241c0812d035e024409885c100ae087c07280a100e6023c0078049001a004c053803d00c2143c06b8225145a1ed42f080b281cb0e0c5c140578702004c024812d0706015a067c28b197d02862bf867e8123))) (q (q (ReplayFast.packedGroup 5 0xd2a000c09f0152027c0018043013e085400080090a3e017402385e10aa2017400f839304aa325c11584771781000601d800900ba00040a3800b042a28ba005c0270a3e0d1c255805d003a0e4c12a822b06d606040178491028227dc60580bd013a22ec666806510f9000601d8001042a002c02e40018076002402e8071072606045b9802f00021ba437386d30dba2e7c12689f7006a02745ec8b8501a2275c2bc8479004500d602e824d00ba04fc1c98b730dce1b745cf86ed0cbe1cb435086e90da606040008255006a00dc2488071170a034402d840d078611e41b884e7040a1c4c332868d0d3208bc02c816f0cb60fb40fb826f057e12d201dc21700b9002604f80088017272c0a38a2e8013000c10a804f0006002451a800b174627da005c18b00ba002c02880ab042d002602e80470bc2173400f840b07261cd43a08217192e2e1437686e7045628b423b847908fa1b9436e800913ee2e8c5ce40098726017401d814108ba18a431384ad00120d2401a855b0be22ed2027c05f13ee2e8c24b8a3100ba2e3c1c98741042e325c115813f08ee2a8c12d8043004e076c02789b880bf000c5ca87350dd219b402e8b0f009a010c4ed405581e60152028c38907fe014202ec00b1341016e23e83c50681016612285f50a55015e06583ad0dd219b454f8a1880ab002c4d6401184b605ec0084021871a008201ec0991531008611d803c8037006c1c986ef03c60082009c01b00261bba01dc72b1429001e003803a80a3001c1d4404f800e141a025c00702fd01260038a78802b001c00a4047808e08ac0be404780ee11fa021c007007208e45518c2102fd00fe2808226807b13b407c40238116156a010cae3170a15e40e4401780360e4c39a83f707261cd43778ae3170a13cc37386eb0af20f1c23886dd0cd212046068c2d0e2e039c16080fc80270e4c39a8ae3170a13cc37386eb0af211c40f186dd0cd212040e48ccb185a1c44073809a80230274046400f8bc20e24036822b00f610b41c28186801b005c4bd400987261b841a6400780460dd41c1800d000e144c02b40078676003c1af8023000e00242a6854b0005003602c800d098e003a006c059067a00342c683d1002602e4008802310e6001c004860f0676003c32c8871019a09941b0856b0f36213c02581ee80270164011800700121944008c4cb001d003600681cf067e008c003800900b2003c2658651067a00342c78088801b004c00780cd001a0374008800f0046001c0048059099619642288651099e11dc514803d0dd21b4c1a28021197e08ac057821b139900f6011800700120cec5b983ad03060e5402e8a208023) (ReplayFast.packedGroup 4 0xe408880110565003e01c8c7506be008a004c553172a1542002c497000a2c9c0044005964e000c00780a30009003e017800f00062e5400b8389003a26ba00bc9ab135e26a40128c61182a263a007c003172a00cc00c86c5002e000400c800f1479006601c809d06ba082200bc001013a006445e835d002d00ce04e80410e91003e232800e805f085400140198072027400c402580720274012810d166e2d6c1af83a317ee1d2c0a281e702f20b2419584fb18ca036c017869514b20d6a00ec5e1003900be1de80df1542035a011c039013a01a2010cb9513f90026512860f172a002430580c715aa323c011817b0ea230141b0895f12c2187c4ac4009804211542f98965001200bc019400988aa01141d18c630486316c1d1804508aa0e742f986ed0dce19cc39686b5091e2dc41ad836f001100ce1b0896280470274011402f813a2352011c60b191e05ec0464021972a11541ca8021007a26b2010c01f000230fc51083a3090a0ddc1c48a6114622ae457e89cc803b13b411c851880370e1401f4017933e28745c789c4802708e40ed400b88b62662004c3d7087100161c6823b0042053c042400180ba0014000800900ba013400b4001800225ea004c03300ba007c0388393075e2e1464b84f30a4a1b9c1a18579003611c436e80130046)) (q (ReplayFast.packedGroup 3 0x9c0158c1f1546010c183801500260014605898b0d9e2642000c001001a03c400383a3134d006e00b8263001a000c015866b1331001e003802a802f0e5c00d8053002e008c00f8056804700ac006866b0045005e029802b0002005c50b402380a6267200dc053003500860158b951635004600080110055002623b822b00122f0200ec0210055006e006800313e5002e00589a88033007c5b980c500e9005e1d180068027263c1e389a880232e5451d400f805a2a8c009829b0095001e11c8c1f0092006c17183fc800b307c01382e5000e02d41848b968007000c10a809d008200e40138005199a080c007810b013a) (q (ReplayFast.packedGroup 2 0x16003800480070034001801c8013000402a4005802200061cb80170002007c002800915262dcc374866d161e00ac00680431391001e1d1800680130e5c00b8001003e098c015801900ea2b8c2f08008800b0034131800313ed0006006801704c6000c1cb801b000203c40058b730dd21c0400680f10072) (ReplayFast.packedGroup 1 0x100560854006400180020024002802b172a003404f8003003e00e401080290062322423b800f13b5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17868 : (runProg 6 (evenMask 217) (s17868,get4 s17868 0) p17868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  intro h8 h30 h36 h38 h44 h56 h71 h82 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6505 u30 30) u44 44) u94 94) u108 108)
  have u89 := (R (R (R (R Z6506 u30 30) u44 44) u94 94) u108 108)
  have u59 := (R (R (R (R Z6507 u30 30) u44 44) u94 94) u108 108)
  have u123 := (R (R (R (R Z6508 u30 30) u44 44) u94 94) u108 108)
  have u34 := (R (R (R (R (R Z7690 u30 30) u44 44) u94 94) u98 98) u108 108)
  have u40 := (R (R (R (R (R Z7705 u30 30) u44 44) u94 94) u104 104) u108 108)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s17868 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4452,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1016 82),Z7455,(R u82 Z1016 82),(R u82 Z1016 82)⟩,(R u101 Z2313 101),Z3251⟩,⟨⟨(R Z295 u69 69),(R Z4752 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1241,(R Z2563 u18 18),Z3432⟩,⟨⟨Z586,(R Z5134 u56 56),Z586,Z586⟩,(R u91 Z1584 91),(R (R Z2776 u38 38) u56 56),Z3743⟩,⟨⟨(R u71 Z764 71),Z6854,(R u71 Z764 71),(R u71 Z764 71)⟩,(R u101 Z1898 101),(R u121 Z2974 121),(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4528,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z7703 u30 30) u94 94),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,Z2374,Z3280⟩,⟨⟨(R u71 Z387 71),(R Z4781 u8 8),(R u71 Z387 71),(R u71 Z387 71)⟩,(R u27 Z1363 27),(R Z2641 u123 123),Z3550⟩,⟨⟨Z621,Z5172,Z621,Z621⟩,(R Z1632 u30 30),Z2821,Z3799⟩,⟨⟨Z805,(R (R (R (R Z6985 u30 30) u44 44) u94 94) u108 108),Z805,Z805⟩,(R u101 Z1996 101),Z3093,Z4124⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4596,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u82 Z1140 82),(R (R Z7818 u44 44) u108 108),(R u82 Z1140 82),(R u82 Z1140 82)⟩,Z2418,Z3304⟩,⟨⟨Z478,(R Z4869 u8 8),Z478,Z478⟩,(R u27 Z1402 27),Z2681,Z3595⟩,⟨⟨Z682,Z5192,Z682,Z682⟩,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z2858,Z3861⟩,⟨⟨Z822,Z7198,Z822,Z822⟩,Z2117,(R u121 Z3138 121),(R Z4216 u36 36)⟩⟩,⟨⟨⟨Z185,Z4672,Z185,Z185⟩,(R u71 Z1194 71),Z2465,Z3337⟩,⟨⟨Z511,Z5067,Z511,Z511⟩,(R (R Z1473 u21 21) u25 25),Z2700,Z3645⟩,⟨⟨(R Z718 u94 94),(R (R Z5784 u36 36) u56 56),(R Z718 u94 94),(R Z718 u94 94)⟩,(R (R (R Z1866 u98 98) u104 104) u108 108),(R u121 Z2933 121),Z3891⟩,⟨⟨(R u27 Z941 27),(R (R Z7344 u30 30) u94 94),(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R Z2217 u108 108) u123 123),Z3198,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4468,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1025,(R (R Z7470 u44 44) u108 108),Z1025,Z1025⟩,(R u101 Z2322 101),(R Z3260 u123 123)⟩,⟨⟨(R u71 Z334 71),(R Z4761 u8 8),(R u71 Z334 71),(R u71 Z334 71)⟩,Z1245,(R u82 Z2582 82),Z3456⟩,⟨⟨Z593,(R Z5150 u36 36),Z593,Z593⟩,(R u91 Z1591 91),Z2790,Z3756⟩,⟨⟨Z773,Z6876,Z773,Z773⟩,(R u101 Z1939 101),(R u121 Z2978 121),(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4544,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R (R (R (R Z7715 u30 30) u44 44) u94 94) u108 108),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,Z2379,(R Z3290 u56 56)⟩,⟨⟨(R u1 Z411 1),(R (R Z4789 u8 8) u36 36),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u91 Z1380 91),(R Z2646 u123 123),Z3568⟩,⟨⟨Z660,Z5177,Z660,Z660⟩,Z1650,(R Z2830 u56 56),Z3818⟩,⟨⟨Z809,(R (R Z7016 u44 44) u108 108),Z809,Z809⟩,(R u101 (R u71 Z2000 71) 101),(R (R Z3101 u108 108) u123 123),Z4148⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4612,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1170 u21 21),(R (R Z7825 u44 44) u108 108),(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2431,Z3308⟩,⟨⟨Z488,(R Z4886 u8 8),Z488,Z488⟩,(R u91 Z1422 91),Z2686,Z3615⟩,⟨⟨(R Z694 u30 30),(R (R Z5378 u36 36) u56 56),(R Z694 u30 30),(R Z694 u30 30)⟩,(R (R Z1786 u33 33) u36 36),Z2892,Z3866⟩,⟨⟨(R u82 Z921 82),(R (R Z7242 u30 30) u94 94),(R u82 Z921 82),(R u82 Z921 82)⟩,(R Z2140 u44 44),(R u121 Z3150 121),Z4248⟩⟩,⟨⟨⟨Z189,(R Z4696 u56 56),Z189,Z189⟩,Z1206,(R (R Z2483 u104 104) u108 108),Z3353⟩,⟨⟨(R u27 Z531 27),Z5072,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1553,(R u101 Z2729 101),Z3690⟩,⟨⟨(R Z723 u94 94),(R Z5857 u56 56),(R Z723 u94 94),(R Z723 u94 94)⟩,(R (R (R Z1870 u98 98) u104 104) u108 108),Z2946,(R Z3984 u8 8)⟩,⟨⟨(R u91 Z970 91),(R (R Z7351 u30 30) u94 94),(R u91 Z970 91),(R u91 Z970 91)⟩,(R Z2222 u123 123),(R Z3208 u94 94),Z4388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4488,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z1029 82),Z7475,(R u82 Z1029 82),(R u82 Z1029 82)⟩,Z2342,Z3265⟩,⟨⟨(R u71 (R Z349 u69 69) 71),(R Z4766 u8 8),(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,Z1250,Z2600,Z3508⟩,⟨⟨Z608,(R Z5154 u36 36),Z608,Z608⟩,(R u91 Z1598 91),Z2795,Z3775⟩,⟨⟨Z783,Z6911,Z783,Z783⟩,Z1958,(R u121 Z2982 121),Z4076⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4560 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 (R u82 Z1122 82) 85),(R (R Z7721 u30 30) u94 94),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,Z2388,Z3295⟩,⟨⟨(R u65 Z441 65),(R (R Z4845 u8 8) u56 56),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1390 91),Z2656,Z3575⟩,⟨⟨(R Z669 u69 69),Z5182,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1654 u94 94),Z2839,Z3833⟩,⟨⟨Z813,Z7023,Z813,Z813⟩,(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R u57 Z3106 57),Z4164⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4640,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,(R u85 Z1178 85),Z2435,Z3312⟩,⟨⟨Z499,(R (R Z4894 u8 8) u56 56),Z499,Z499⟩,(R u91 Z1426 91),Z2690,Z3632⟩,⟨⟨Z701,Z5529,Z701,Z701⟩,Z1799,(R Z2910 u104 104),Z3875⟩,⟨⟨(R u82 Z929 82),(R (R Z7272 u44 44) u108 108),(R u82 Z929 82),(R u82 Z929 82)⟩,(R (R Z2167 u98 98) u108 108),Z3179,(R Z4276 u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4712 u56 56),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1229,(R u57 Z2490 57),Z3376⟩,⟨⟨(R u91 Z550 91),Z5083,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u27 Z1560 27),(R u101 Z2740 101),Z3707⟩,⟨⟨Z747,(R (R Z6772 u44 44) u108 108),Z747,Z747⟩,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R u57 Z2950 57),(R Z4000 u8 8)⟩,⟨⟨(R u91 Z982 91),Z7384,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u37 Z2284 37),Z3214,Z4412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4512,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1034,(R (R Z7667 u44 44) u108 108),Z1034,Z1034⟩,(R Z2353 u38 38),Z3271⟩,⟨⟨(R u71 Z381 71),(R Z4775 u8 8),(R u71 Z381 71),(R u71 Z381 71)⟩,(R (R Z1331 u18 18) u25 25),Z2626,Z3527⟩,⟨⟨(R Z615 u108 108),Z5162,(R Z615 u108 108),(R Z615 u108 108)⟩,(R Z1628 u30 30),Z2803,Z3784⟩,⟨⟨Z790,(R (R Z6939 u44 44) u108 108),Z790,Z790⟩,(R u37 Z1969 37),(R Z3074 u59 59),Z4096⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4576 u36 36) u56 56),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 (R u82 Z1128 82) 85),(R (R Z7779 u44 44) u108 108),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,Z2403,Z3300⟩,⟨⟨Z459,(R (R Z4861 u8 8) u36 36),Z459,Z459⟩,(R u27 Z1398 27),Z2676,Z3589⟩,⟨⟨Z675,(R Z5188 u56 56),Z675,Z675⟩,(R Z1658 u94 94),Z2854,Z3854⟩,⟨⟨Z818,Z7186,Z818,Z818⟩,(R u121 Z2093 121),(R u57 Z3118 57),Z4184⟩⟩,⟨⟨⟨Z176,Z4656,Z176,Z176⟩,(R u85 (R u71 Z1186 71) 85),(R u40 Z2449 40),Z3316⟩,⟨⟨Z507,Z4990,Z507,Z507⟩,(R u91 Z1430 91),Z2695,Z3639⟩,⟨⟨Z708,(R (R Z5713 u36 36) u56 56),Z708,Z708⟩,Z1814,(R u57 Z2924 57),Z3881⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z7279,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,Z2181,Z3187,Z4304⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4728,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,Z1235,(R u34 Z2544 34),Z3413⟩,⟨⟨(R u91 Z558 91),(R Z5105 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,(R u27 Z1570 27),Z2753,Z3718⟩,⟨⟨(R u71 Z755 71),(R (R Z6830 u30 30) u94 94),(R u71 Z755 71),(R u71 Z755 71)⟩,(R u101 Z1892 101),(R u57 Z2954 57),(R (R Z4012 u8 8) u36 36)⟩,⟨⟨Z1008,(R (R Z7438 u30 30) u94 94),Z1008,Z1008⟩,(R u101 Z2304 101),(R Z3234 u59 59),(R Z4432 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4456 u56 56),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u82 Z1018 82),Z7459,(R u82 Z1018 82),(R u82 Z1018 82)⟩,(R u101 Z2316 101),Z3257⟩,⟨⟨(R Z296 u69 69),(R Z4754 u8 8),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1242,(R u82 Z2571 82),Z3433⟩,⟨⟨(R Z588 u44 44),Z5135,(R Z588 u44 44),(R Z588 u44 44)⟩,(R u91 Z1585 91),(R (R Z2777 u38 38) u56 56),Z3746⟩,⟨⟨(R u71 Z765 71),(R (R Z6863 u44 44) u108 108),(R u71 Z765 71),(R u71 Z765 71)⟩,(R u101 Z1899 101),(R u121 Z2975 121),(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4532,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R (R (R (R Z7712 u30 30) u44 44) u94 94) u108 108),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,Z2376,Z3283⟩,⟨⟨Z390,(R Z4782 u8 8),Z390,Z390⟩,(R u27 Z1372 27),(R Z2642 u123 123),Z3563⟩,⟨⟨Z645,(R Z5174 u56 56),Z645,Z645⟩,Z1640,Z2824,Z3810⟩,⟨⟨Z806,(R (R Z6986 u30 30) u94 94),Z806,Z806⟩,(R u101 (R u71 Z1997 71) 101),Z3096,Z4128⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4600,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1148,(R (R Z7821 u44 44) u108 108),Z1148,Z1148⟩,Z2427,Z3305⟩,⟨⟨Z480,(R Z4874 u8 8),Z480,Z480⟩,(R u27 Z1403 27),Z2683,Z3596⟩,⟨⟨Z684,Z5199,Z684,Z684⟩,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z2886,Z3862⟩,⟨⟨Z823,Z7232,Z823,Z823⟩,(R u34 Z2122 34),(R u121 Z3142 121),Z4228⟩⟩,⟨⟨⟨Z186,(R Z4680 u56 56),Z186,Z186⟩,Z1201,Z2471,Z3339⟩,⟨⟨Z512,(R Z5069 u56 56),Z512,Z512⟩,(R u85 Z1487 85),(R u37 Z2703 37),Z3661⟩,⟨⟨Z719,(R (R Z5785 u36 36) u56 56),Z719,Z719⟩,(R (R Z1867 u98 98) u104 104),(R u121 Z2940 121),(R Z3934 u36 36)⟩,⟨⟨(R u27 Z945 27),(R (R (R (R Z7346 u30 30) u44 44) u94 94) u108 108),(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R Z2219 u108 108) u123 123),Z3201,Z4372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4472,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z1026 82),(R (R Z7471 u44 44) u108 108),(R u82 Z1026 82),(R u82 Z1026 82)⟩,Z2329,(R Z3262 u123 123)⟩,⟨⟨(R u71 Z335 71),(R Z4762 u8 8),(R u71 Z335 71),(R u71 Z335 71)⟩,Z1246,(R u82 Z2585 82),Z3460⟩,⟨⟨Z596,(R Z5151 u36 36),Z596,Z596⟩,(R u91 Z1592 91),Z2791,Z3758⟩,⟨⟨Z777,Z6901,Z777,Z777⟩,(R u101 Z1940 101),(R u121 Z2979 121),(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4548,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1095,(R (R (R (R Z7716 u30 30) u44 44) u94 94) u108 108),Z1095,Z1095⟩,Z2380,Z3292⟩,⟨⟨(R Z429 u25 25),(R (R Z4795 u8 8) u56 56),(R Z429 u25 25),(R Z429 u25 25)⟩,(R u91 Z1381 91),Z2647,Z3569⟩,⟨⟨(R Z665 u69 69),Z5178,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1651,(R Z2831 u56 56),Z3823⟩,⟨⟨Z810,(R (R Z7017 u44 44) u108 108),Z810,Z810⟩,(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),(R (R Z3102 u108 108) u123 123),(R Z4152 u36 36)⟩⟩,⟨⟨⟨Z141,Z4616,Z141,Z141⟩,⟨(R Z1173 u7 7),(R (R Z7826 u44 44) u108 108),(R Z1173 u7 7),(R Z1173 u7 7)⟩,Z2432,Z3309⟩,⟨⟨Z491,(R Z4887 u8 8),Z491,Z491⟩,(R u91 Z1423 91),Z2687,Z3616⟩,⟨⟨(R Z695 u30 30),(R Z5404 u56 56),(R Z695 u30 30),(R Z695 u30 30)⟩,(R (R Z1787 u33 33) u36 36),Z2896,Z3868⟩,⟨⟨(R u82 Z922 82),(R (R Z7244 u30 30) u94 94),(R u82 Z922 82),(R u82 Z922 82)⟩,Z2162,Z3155,Z4252⟩⟩,⟨⟨⟨Z190,Z4700,Z190,Z190⟩,Z1212,(R Z2485 u104 104),Z3359⟩,⟨⟨(R u91 Z541 91),(R Z5078 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u27 Z1554 27),(R u101 Z2732 101),Z3691⟩,⟨⟨Z724,(R Z5863 u56 56),Z724,Z724⟩,(R u37 Z1879 37),(R u57 Z2947 57),(R Z3988 u8 8)⟩,⟨⟨(R u91 Z971 91),(R (R Z7377 u44 44) u108 108),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2276,(R Z3209 u94 94),Z4396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4500 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z1030 82),Z7477,(R u82 Z1030 82),(R u82 Z1030 82)⟩,Z2345,Z3267⟩,⟨⟨(R u71 (R Z350 u69 69) 71),(R Z4767 u8 8),(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,Z1307,(R Z2616 u59 59),Z3512⟩,⟨⟨Z612,(R Z5155 u36 36),Z612,Z612⟩,Z1606,Z2800,Z3776⟩,⟨⟨Z784,Z6913,Z784,Z784⟩,(R u40 (R u37 Z1959 37) 40),Z2998,Z4080⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4564 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1124 85),(R (R Z7725 u30 30) u94 94),(R u85 Z1124 85),(R u85 Z1124 85)⟩,Z2389,Z3297⟩,⟨⟨(R u65 Z443 65),(R Z4846 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2662,Z3577⟩,⟨⟨(R Z670 u69 69),(R Z5183 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1655 u94 94),Z2841,Z3835⟩,⟨⟨Z815,Z7030,Z815,Z815⟩,(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),(R u57 Z3110 57),Z4172⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4644,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,(R u71 Z1180 71),(R u40 Z2437 40),Z3313⟩,⟨⟨Z501,(R (R Z4898 u8 8) u56 56),Z501,Z501⟩,(R u91 Z1427 91),Z2691,Z3633⟩,⟨⟨Z702,Z5674,Z702,Z702⟩,Z1801,(R Z2911 u104 104),Z3876⟩,⟨⟨(R u82 (R Z930 u81 81) 82),(R (R Z7276 u44 44) u108 108),(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,(R Z2168 u98 98),(R Z3181 u30 30),Z4292⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4716 u56 56),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1231,(R u121 Z2516 121),Z3378⟩,⟨⟨(R u91 Z554 91),(R Z5084 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u27 Z1564 27),(R u101 (R u85 Z2742 85) 101),Z3708⟩,⟨⟨(R Z749 u7 7),Z6777,(R Z749 u7 7),(R Z749 u7 7)⟩,(R u101 Z1889 101),(R u57 Z2951 57),(R Z4004 u8 8)⟩,⟨⟨(R Z985 u81 81),(R (R Z7427 u44 44) u108 108),(R Z985 u81 81),(R Z985 u81 81)⟩,(R u37 Z2285 37),Z3219,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z4516 u36 36),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1035,(R (R (R (R Z7698 u30 30) u44 44) u94 94) u108 108),Z1035,Z1035⟩,Z2367,Z3274⟩,⟨⟨(R u71 Z382 71),(R Z4776 u8 8),(R u71 Z382 71),(R u71 Z382 71)⟩,(R u82 Z1347 82),Z2630,Z3538⟩,⟨⟨(R Z616 u108 108),Z5164,(R Z616 u108 108),(R Z616 u108 108)⟩,(R Z1629 u30 30),Z2804,Z3786⟩,⟨⟨Z793,Z6942,Z793,Z793⟩,(R u37 Z1970 37),(R (R Z3075 u44 44) u59 59),(R Z4108 u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4580 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1131 85),(R (R Z7780 u44 44) u108 108),(R u85 Z1131 85),(R u85 Z1131 85)⟩,Z2406,Z3301⟩,⟨⟨Z471,(R (R Z4863 u8 8) u36 36),Z471,Z471⟩,(R u27 Z1399 27),Z2677,Z3591⟩,⟨⟨Z676,(R Z5189 u56 56),Z676,Z676⟩,(R u101 (R u65 Z1698 65) 101),Z2855,Z3858⟩,⟨⟨Z819,Z7190,Z819,Z819⟩,(R u121 Z2102 121),(R u121 Z3132 121),Z4188⟩⟩,⟨⟨⟨Z181,(R Z4660 u56 56),Z181,Z181⟩,(R u85 (R u71 Z1188 71) 85),(R u40 Z2450 40),Z3317⟩,⟨⟨Z508,Z5064,Z508,Z508⟩,Z1447,Z2696,Z3641⟩,⟨⟨Z710,(R (R Z5775 u36 36) u56 56),Z710,Z710⟩,Z1817,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z3882⟩,⟨⟨(R u82 (R Z934 u81 81) 82),Z7281,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,(R (R Z2193 u44 44) u59 59),Z3192,Z4308⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4732,(R Z272 u38 38),(R Z272 u38 38)⟩,Z1236,(R u34 Z2553 34),Z3415⟩,⟨⟨Z565,(R Z5111 u56 56),Z565,Z565⟩,(R u27 Z1571 27),Z2760,Z3719⟩,⟨⟨(R u71 Z758 71),(R (R (R (R Z6832 u30 30) u44 44) u94 94) u108 108),(R u71 Z758 71),(R u71 Z758 71)⟩,(R u101 Z1894 101),(R u57 Z2955 57),(R Z4016 u8 8)⟩,⟨⟨(R Z1011 u18 18),(R (R Z7440 u30 30) u94 94),(R Z1011 u18 18),(R Z1011 u18 18)⟩,(R u101 Z2307 101),(R Z3236 u59 59),Z4436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4460,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z1019 82),(R (R Z7468 u44 44) u108 108),(R u82 Z1019 82),(R u82 Z1019 82)⟩,(R u101 Z2317 101),(R Z3258 u123 123)⟩,⟨⟨(R Z297 u69 69),(R Z4756 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1243,(R u82 Z2574 82),Z3437⟩,⟨⟨(R Z589 u44 44),Z5137,(R Z589 u44 44),(R Z589 u44 44)⟩,(R u91 Z1586 91),Z2781,Z3749⟩,⟨⟨(R u71 Z768 71),(R (R Z6866 u44 44) u108 108),(R u71 Z768 71),(R u71 Z768 71)⟩,(R u101 Z1901 101),(R u121 Z2976 121),(R (R Z4036 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4536,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R (R (R Z7713 u30 30) u44 44) u94 94) u108 108),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,Z2377,(R Z3285 u56 56)⟩,⟨⟨Z391,(R Z4783 u8 8),Z391,Z391⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z2644 u123 123),Z3564⟩,⟨⟨Z647,Z5175,Z647,Z647⟩,Z1641,(R Z2827 u56 56),Z3811⟩,⟨⟨Z807,(R (R Z6988 u30 30) u94 94),Z807,Z807⟩,(R u101 Z1998 101),(R (R Z3099 u108 108) u123 123),Z4136⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4604,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1157,(R (R Z7822 u44 44) u108 108),Z1157,Z1157⟩,Z2429,Z3306⟩,⟨⟨Z481,(R Z4876 u8 8),Z481,Z481⟩,(R u27 Z1404 27),Z2684,Z3613⟩,⟨⟨Z686,Z5282,Z686,Z686⟩,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z2887,Z3863⟩,⟨⟨Z828,(R (R Z7239 u30 30) u94 94),Z828,Z828⟩,(R u34 Z2134 34),(R u121 Z3143 121),Z4236⟩⟩,⟨⟨⟨Z187,Z4688,Z187,Z187⟩,Z1202,Z2477,Z3341⟩,⟨⟨(R u27 Z518 27),Z5070,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u85 Z1493 85),(R u37 Z2712 37),Z3663⟩,⟨⟨(R Z720 u94 94),(R Z5849 u56 56),(R Z720 u94 94),(R Z720 u94 94)⟩,(R (R Z1868 u98 98) u108 108),(R u121 Z2942 121),(R Z3976 u8 8)⟩,⟨⟨(R u27 Z954 27),(R (R Z7347 u30 30) u94 94),(R u27 Z954 27),(R u27 Z954 27)⟩,(R (R Z2220 u108 108) u123 123),(R Z3206 u94 94),Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4476 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z1027 82),(R (R Z7472 u44 44) u108 108),(R u82 Z1027 82),(R u82 Z1027 82)⟩,Z2336,(R Z3263 u123 123)⟩,⟨⟨(R u71 (R Z347 u69 69) 71),(R (R Z4764 u8 8) u56 56),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,Z1247,(R Z2588 u98 98),Z3462⟩,⟨⟨Z602,(R Z5152 u36 36),Z602,Z602⟩,(R u91 Z1596 91),Z2792,Z3762⟩,⟨⟨Z778,(R (R Z6906 u30 30) u94 94),Z778,Z778⟩,(R u101 Z1941 101),(R u121 Z2980 121),Z4052⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4552,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1111,(R (R (R (R Z7717 u30 30) u44 44) u94 94) u108 108),Z1111,Z1111⟩,Z2381,Z3293⟩,⟨⟨(R u65 Z434 65),(R Z4840 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u91 Z1387 91),Z2649,Z3572⟩,⟨⟨(R Z666 u69 69),(R Z5179 u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1652,Z2834,Z3824⟩,⟨⟨Z811,(R (R Z7020 u44 44) u108 108),Z811,Z811⟩,(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R (R Z3103 u108 108) u123 123),Z4156⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4620,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1176 85),Z7836,(R u85 Z1176 85),(R u85 Z1176 85)⟩,Z2433,Z3310⟩,⟨⟨Z497,(R Z4888 u8 8),Z497,Z497⟩,(R u91 Z1424 91),Z2688,Z3619⟩,⟨⟨Z698,(R Z5408 u56 56),Z698,Z698⟩,(R (R Z1788 u33 33) u36 36),Z2903,Z3873⟩,⟨⟨(R u82 Z924 82),(R (R Z7246 u30 30) u94 94),(R u82 Z924 82),(R u82 Z924 82)⟩,(R (R Z2164 u98 98) u108 108),Z3158,Z4260⟩⟩,⟨⟨⟨Z192,Z4704,Z192,Z192⟩,(R (R Z1225 u8 8) u56 56),(R (R Z2486 u104 104) u108 108),Z3373⟩,⟨⟨(R u91 Z544 91),Z5081,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u27 Z1558 27),(R u101 (R u85 Z2736 85) 101),Z3694⟩,⟨⟨Z737,(R (R Z6753 u30 30) u94 94),Z737,Z737⟩,(R u37 Z1880 37),(R u57 Z2948 57),(R Z3992 u8 8)⟩,⟨⟨(R u91 Z979 91),(R (R Z7378 u44 44) u108 108),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u37 Z2278 37),(R Z3210 u94 94),Z4400⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4504,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u82 Z1031 82),(R (R (R (R Z7636 u30 30) u44 44) u94 94) u108 108),(R u82 Z1031 82),(R u82 Z1031 82)⟩,Z2348,Z3268⟩,⟨⟨(R u71 (R Z352 u69 69) 71),(R Z4768 u8 8),(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,(R (R (R Z1329 u18 18) u25 25) u30 30),(R Z2618 u59 59),Z3514⟩,⟨⟨(R Z613 u108 108),Z5158,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1626,Z2801,Z3780⟩,⟨⟨Z787,(R (R Z6921 u30 30) u94 94),Z787,Z787⟩,(R u40 (R u37 Z1960 37) 40),Z3052,(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4568 u36 36),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1125 85),(R (R Z7728 u30 30) u94 94),(R u85 Z1125 85),(R u85 Z1125 85)⟩,Z2392,Z3298⟩,⟨⟨(R u65 Z450 65),(R Z4847 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u27 Z1395 27),(R (R Z2672 u36 36) u56 56),Z3578⟩,⟨⟨Z671,Z5184,Z671,Z671⟩,(R Z1656 u94 94),Z2850,Z3839⟩,⟨⟨Z816,Z7176,Z816,Z816⟩,(R u57 Z2067 57),(R u57 Z3111 57),(R Z4176 u56 56)⟩⟩,⟨⟨⟨Z172,Z4648,Z172,Z172⟩,(R u71 Z1182 71),(R u40 Z2443 40),Z3314⟩,⟨⟨Z504,(R (R Z4900 u8 8) u56 56),Z504,Z504⟩,(R u91 Z1428 91),Z2692,Z3635⟩,⟨⟨Z704,Z5675,Z704,Z704⟩,Z1811,(R u57 Z2915 57),Z3879⟩,⟨⟨(R u82 (R Z931 u81 81) 82),(R (R Z7277 u44 44) u108 108),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,(R (R Z2169 u98 98) u108 108),(R Z3183 u30 30),Z4296⟩⟩,⟨⟨⟨Z247,(R Z4720 u56 56),Z247,Z247⟩,Z1232,(R Z2537 u81 81),Z3380⟩,⟨⟨(R u91 Z555 91),Z5085,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u27 Z1565 27),(R u101 (R u85 Z2745 85) 101),Z3713⟩,⟨⟨(R u71 Z752 71),(R (R Z6782 u30 30) u94 94),(R u71 Z752 71),(R u71 Z752 71)⟩,(R u101 Z1890 101),(R u57 Z2952 57),(R Z4008 u8 8)⟩,⟨⟨Z989,(R (R Z7435 u30 30) u94 94),Z989,Z989⟩,(R u37 Z2290 37),Z3231,Z4424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4520,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1040,(R (R Z7699 u30 30) u94 94),Z1040,Z1040⟩,Z2368,Z3276⟩,⟨⟨(R u71 Z384 71),(R Z4777 u8 8),(R u71 Z384 71),(R u71 Z384 71)⟩,(R u82 Z1353 82),Z2632,Z3539⟩,⟨⟨(R Z617 u108 108),Z5165,(R Z617 u108 108),(R Z617 u108 108)⟩,(R Z1630 u30 30),Z2805,Z3789⟩,⟨⟨Z796,(R (R Z6975 u44 44) u108 108),Z796,Z796⟩,(R u37 Z1972 37),(R (R Z3076 u44 44) u59 59),Z4112⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4584 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1133 82),(R (R Z7781 u44 44) u108 108),(R u82 Z1133 82),(R u82 Z1133 82)⟩,Z2414,Z3302⟩,⟨⟨Z472,(R (R (R Z4864 u8 8) u36 36) u56 56),Z472,Z472⟩,(R u27 Z1400 27),Z2679,Z3593⟩,⟨⟨Z678,Z5190,Z678,Z678⟩,(R u101 (R u65 Z1703 65) 101),Z2856,Z3859⟩,⟨⟨Z820,(R (R Z7191 u30 30) u94 94),Z820,Z820⟩,(R u121 Z2106 121),(R u121 Z3136 121),Z4200⟩⟩,⟨⟨⟨Z183,Z4664,Z183,Z183⟩,(R u85 (R u71 Z1190 71) 85),(R u40 Z2455 40),Z3322⟩,⟨⟨Z509,Z5065,Z509,Z509⟩,(R (R (R Z1469 u21 21) u25 25) u30 30),Z2698,Z3642⟩,⟨⟨Z712,(R (R Z5779 u36 36) u56 56),Z712,Z712⟩,Z1854,(R u121 Z2931 121),Z3883⟩,⟨⟨Z936,Z7286,Z936,Z936⟩,Z2207,Z3195,(R Z4332 u36 36)⟩⟩,⟨⟨⟨Z287,(R Z4746 u8 8),Z287,Z287⟩,Z1238,(R u34 Z2555 34),Z3417⟩,⟨⟨Z570,Z5131,Z570,Z570⟩,(R u27 Z1572 27),Z2771,Z3721⟩,⟨⟨(R u71 Z759 71),(R (R Z6834 u30 30) u94 94),(R u71 Z759 71),(R u71 Z759 71)⟩,(R u101 Z1895 101),(R u57 Z2956 57),(R Z4020 u8 8)⟩,⟨⟨(R Z1013 u18 18),(R (R Z7442 u30 30) u94 94),(R Z1013 u18 18),(R Z1013 u18 18)⟩,(R u101 Z2310 101),Z3239,Z4444⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4464,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1021,(R (R Z7469 u44 44) u108 108),Z1021,Z1021⟩,(R u101 Z2320 101),(R Z3259 u123 123)⟩,⟨⟨(R Z298 u69 69),(R Z4759 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1244,(R u82 Z2580 82),Z3439⟩,⟨⟨(R Z590 u44 44),(R Z5148 u36 36),(R Z590 u44 44),(R Z590 u44 44)⟩,(R u91 Z1590 91),Z2788,Z3750⟩,⟨⟨(R u71 Z770 71),(R (R Z6867 u44 44) u108 108),(R u71 Z770 71),(R u71 Z770 71)⟩,(R u101 (R Z1904 u69 69) 101),(R u121 Z2977 121),(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4540 u56 56),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R (R (R (R Z7714 u30 30) u44 44) u94 94) u108 108),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,Z2378,(R Z3288 u56 56)⟩,⟨⟨(R Z405 u104 104),(R Z4787 u8 8),(R Z405 u104 104),(R Z405 u104 104)⟩,(R u91 Z1379 91),(R Z2645 u123 123),Z3566⟩,⟨⟨Z656,Z5176,Z656,Z656⟩,Z1642,(R Z2829 u56 56),Z3816⟩,⟨⟨Z808,(R (R Z7002 u44 44) u108 108),Z808,Z808⟩,(R u101 (R u71 Z1999 71) 101),(R Z3100 u123 123),Z4140⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4608 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1169 u7 7) u21 21),(R (R Z7824 u44 44) u108 108),(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,Z2430,Z3307⟩,⟨⟨Z486,(R Z4882 u8 8),Z486,Z486⟩,(R u91 Z1421 91),Z2685,Z3614⟩,⟨⟨Z689,Z5354,Z689,Z689⟩,Z1765,Z2890,Z3864⟩,⟨⟨(R u82 Z920 82),(R (R (R (R Z7241 u30 30) u44 44) u94 94) u108 108),(R u82 Z920 82),(R u82 Z920 82)⟩,(R u34 Z2135 34),(R u121 Z3144 121),Z4244⟩⟩,⟨⟨⟨Z188,Z4692,Z188,Z188⟩,Z1203,(R (R Z2482 u104 104) u108 108),Z3352⟩,⟨⟨(R u27 Z522 27),Z5071,(R u27 Z522 27),(R u27 Z522 27)⟩,(R (R Z1496 u89 89) u94 94),(R u37 Z2714 37),Z3689⟩,⟨⟨(R Z722 u94 94),(R Z5853 u56 56),(R Z722 u94 94),(R Z722 u94 94)⟩,(R (R Z1869 u104 104) u108 108),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R Z3980 u8 8)⟩,⟨⟨(R u91 Z967 91),(R (R Z7349 u30 30) u94 94),(R u91 Z967 91),(R u91 Z967 91)⟩,(R (R Z2221 u108 108) u123 123),(R Z3207 u94 94),(R Z4384 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4480,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1028 82),(R (R Z7473 u44 44) u108 108),(R u82 Z1028 82),(R u82 Z1028 82)⟩,Z2341,Z3264⟩,⟨⟨(R u71 (R Z348 u69 69) 71),(R Z4765 u8 8),(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,Z1249,Z2594,Z3465⟩,⟨⟨Z605,(R (R Z5153 u36 36) u56 56),Z605,Z605⟩,(R u91 Z1597 91),Z2794,Z3763⟩,⟨⟨Z780,(R (R Z6910 u44 44) u108 108),Z780,Z780⟩,(R (R Z1957 u98 98) u104 104),(R u121 Z2981 121),Z4072⟩⟩,⟨⟨⟨Z88,(R Z4556 u36 36),Z88,Z88⟩,⟨(R (R (R Z1117 u18 18) u21 21) u30 30),(R (R Z7719 u30 30) u94 94),(R (R (R Z1117 u18 18) u21 21) u30 30),(R (R (R Z1117 u18 18) u21 21) u30 30)⟩,Z2382,Z3294⟩,⟨⟨(R u65 Z437 65),(R Z4842 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1388 91),Z2651,Z3574⟩,⟨⟨(R Z668 u69 69),Z5180,(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1653 u94 94),Z2837,Z3830⟩,⟨⟨Z812,(R (R Z7021 u44 44) u108 108),Z812,Z812⟩,(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),Z3105,Z4160⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4636 u56 56),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 (R u71 Z1177 71) 85),Z7838,(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,Z2434,Z3311⟩,⟨⟨Z498,(R (R Z4890 u8 8) u56 56),Z498,Z498⟩,(R u91 Z1425 91),Z2689,Z3620⟩,⟨⟨Z699,(R Z5412 u56 56),Z699,Z699⟩,Z1798,(R Z2909 u104 104),Z3874⟩,⟨⟨(R u82 Z927 82),Z7263,(R u82 Z927 82),(R u82 Z927 82)⟩,(R (R Z2165 u98 98) u108 108),Z3160,Z4272⟩⟩,⟨⟨⟨Z193,Z4708,Z193,Z193⟩,(R (R Z1226 u8 8) u56 56),(R (R Z2487 u104 104) u108 108),Z3375⟩,⟨⟨(R u91 Z548 91),Z5082,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u27 Z1559 27),(R u101 Z2738 101),Z3696⟩,⟨⟨(R Z745 u7 7),(R (R Z6768 u30 30) u94 94),(R Z745 u7 7),(R Z745 u7 7)⟩,(R u37 Z1885 37),(R u57 Z2949 57),(R Z3996 u8 8)⟩,⟨⟨(R u91 Z980 91),(R (R Z7382 u44 44) u108 108),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u37 Z2281 37),Z3211,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4508,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,(R (R Z7653 u44 44) u108 108),Z1032,Z1032⟩,(R Z2351 u38 38),Z3270⟩,⟨⟨(R u71 Z380 71),(R Z4772 u8 8),(R u71 Z380 71),(R u71 Z380 71)⟩,(R (R Z1330 u25 25) u30 30),Z2621,Z3515⟩,⟨⟨(R Z614 u108 108),Z5159,(R Z614 u108 108),(R Z614 u108 108)⟩,(R Z1627 u30 30),Z2802,Z3783⟩,⟨⟨Z789,(R (R Z6935 u30 30) u94 94),Z789,Z789⟩,(R u40 (R u37 Z1961 37) 40),(R (R Z3073 u44 44) u59 59),Z4088⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4572 u36 36),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 (R u82 Z1127 82) 85),(R (R Z7777 u44 44) u108 108),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,Z2401,Z3299⟩,⟨⟨(R Z455 u89 89),(R Z4848 u8 8),(R Z455 u89 89),(R Z455 u89 89)⟩,(R u27 Z1397 27),Z2675,Z3579⟩,⟨⟨Z673,(R Z5187 u56 56),Z673,Z673⟩,Z1657,Z2853,Z3840⟩,⟨⟨Z817,(R (R Z7177 u30 30) u94 94),Z817,Z817⟩,(R u57 Z2070 57),(R u57 Z3112 57),Z4180⟩⟩,⟨⟨⟨Z175,Z4652,Z175,Z175⟩,(R u71 Z1184 71),(R u40 Z2444 40),Z3315⟩,⟨⟨Z506,Z4988,Z506,Z506⟩,(R u91 Z1429 91),Z2693,Z3637⟩,⟨⟨Z706,Z5677,Z706,Z706⟩,Z1813,(R u57 Z2917 57),Z3880⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z7278,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,Z2170,Z3186,(R Z4300 u56 56)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4724,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,Z1234,Z2541,Z3401⟩,⟨⟨(R u91 Z557 91),(R Z5092 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u27 Z1566 27),(R u101 (R u85 Z2746 85) 101),Z3716⟩,⟨⟨Z754,Z6791,Z754,Z754⟩,(R u101 Z1891 101),(R u57 Z2953 57),(R (R Z4009 u8 8) u36 36)⟩,⟨⟨Z1007,(R (R (R (R Z7437 u30 30) u44 44) u94 94) u108 108),Z1007,Z1007⟩,(R u37 Z2291 37),(R Z3233 u59 59),Z4428⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4524,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u85 Z1070 85),(R (R Z7701 u30 30) u94 94),(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2371,Z3277⟩,⟨⟨(R u71 Z385 71),(R (R Z4780 u8 8) u56 56),(R u71 Z385 71),(R u71 Z385 71)⟩,(R (R Z1356 u89 89) u94 94),Z2639,Z3540⟩,⟨⟨Z618,Z5171,Z618,Z618⟩,Z1631,Z2806,Z3792⟩,⟨⟨Z804,(R (R Z6983 u30 30) u94 94),Z804,Z804⟩,(R u101 Z1995 101),Z3089,Z4120⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4588 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 Z1134 82),Z7789,(R u82 Z1134 82),(R u82 Z1134 82)⟩,Z2415,Z3303⟩,⟨⟨Z475,(R (R Z4865 u8 8) u36 36),Z475,Z475⟩,(R u27 Z1401 27),Z2680,Z3594⟩,⟨⟨Z680,Z5191,Z680,Z680⟩,(R u101 (R u65 Z1704 65) 101),Z2857,Z3860⟩,⟨⟨Z821,(R (R Z7195 u44 44) u108 108),Z821,Z821⟩,Z2112,(R u121 Z3137 121),Z4212⟩⟩,⟨⟨⟨Z184,Z4668,Z184,Z184⟩,(R u71 Z1193 71),(R Z2458 u44 44),Z3326⟩,⟨⟨Z510,Z5066,Z510,Z510⟩,(R (R Z1470 u25 25) u30 30),Z2699,Z3644⟩,⟨⟨Z715,(R (R Z5783 u36 36) u56 56),Z715,Z715⟩,(R (R (R Z1865 u98 98) u104 104) u108 108),(R u121 Z2932 121),Z3886⟩,⟨⟨(R u27 Z938 27),(R (R Z7296 u30 30) u94 94),(R u27 Z938 27),(R u27 Z938 27)⟩,Z2214,Z3196,(R Z4356 u56 56)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4751 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1239,(R u34 Z2558 34),Z3420⟩,⟨⟨Z576,Z5132,Z576,Z576⟩,(R u91 Z1580 91),(R (R Z2774 u38 38) u56 56),Z3722⟩,⟨⟨(R u71 Z761 71),(R (R Z6835 u30 30) u94 94),(R u71 Z761 71),(R u71 Z761 71)⟩,(R u101 Z1896 101),(R u121 Z2973 121),(R Z4024 u8 8)⟩,⟨⟨Z1014,(R (R Z7454 u44 44) u108 108),Z1014,Z1014⟩,(R u101 Z2311 101),Z3245,Z4448⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17868 ok17868)
