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
private def s37542 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770506747171569856) (lf 8191246178216592326704) (lf 57349)) (node (lf 88521357631633) (lf 1144021519279570988) (lf 88521357631633) (lf 88521357631633)) (node (lf 141300197744817) (lf 1144046261780856928) (lf 141300197744817) (lf 141300197744817)) (node (lf 136904835916005) (lf 990866690986868744) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 106507) (lf 3424567) (lf 8781650087062056714310) (lf 106507)) (node (lf 15637815465) (lf 1144031966183538774) (lf 15637815465) (lf 15637815465)) (node (lf 5436465223) (lf 1153002877057654804) (lf 5436465223) (lf 5436465223)) (node (lf 13503584176538449985582) (lf 1152998479011282956) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7822122132367603810436) (lf 3309929) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 97318390276241) (lf 16107765904) (lf 97318390276241) (lf 97318390276241)) (node (lf 16846135515) (lf 108863664291910) (lf 16846135515) (lf 16846135515)) (node (lf 8389566517) (lf 1153002877057794068) (lf 8389566517) (lf 8389566517))) (node (node (lf 15944730714125) (lf 878287699444989976) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416524441) (lf 9371909845535072895004) (lf 12416524441) (lf 12416524441)) (node (lf 70925010313249) (lf 1153057309057876060) (lf 70925010313249) (lf 70925010313249)) (node (lf 139105067180253) (lf 130852219371546) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1089541) (lf 3227913) (lf 990900775847247940) (lf 1089541)) (node (lf 123705863905425) (lf 1035935128759353396) (lf 123705863905425) (lf 123705863905425)) (node (lf 1728707) (lf 135798813392904) (lf 1728707) (lf 1728707)) (node (lf 132506789159081) (lf 8781713103371979554824) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11745353873) (lf 3178821) (lf 1153042459476590672) (lf 11745353873)) (node (lf 15704998062) (lf 1135033563021803622) (lf 15704998062) (lf 15704998062)) (node (lf 22549364817) (lf 891800691847618592) (lf 22549364817) (lf 22549364817)) (node (lf 8855513644349823500462) (lf 120955675049996) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429708439) (lf 3473779) (lf 14429708439) (lf 14429708439)) (node (lf 417811) (lf 7084360455804573614104) (lf 417811) (lf 417811)) (node (lf 12839492372788973043740) (lf 1153030364848906310) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1040503) (lf 129752305074196) (lf 1040503) (lf 1040503))) (node (node (lf 88521223397525) (lf 878297595318222876) (lf 88521223397525) (lf 88521223397525)) (node (lf 3959857181) (lf 9372062967922403770396) (lf 3959857181) (lf 3959857181)) (node (lf 6913024035) (lf 5903624711100845686792) (lf 6913024035) (lf 6913024035)) (node (lf 115457138711701987074490430) (lf 10737975328) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 4764917767) (lf 3424537) (lf 15972810820) (lf 4764917767)) (node (lf 125356406571176) (lf 109964250579008) (lf 125356406571176) (lf 125356406571176)) (node (lf 7896134315035445444742) (lf 98415686483980) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943843) (lf 7305604284502109274124) (lf 16040943843) (lf 16040943843))) (node (node (lf 97316510998665) (lf 3211601) (lf 129757271130206) (lf 97316510998665)) (node (lf 1433647) (lf 954848892573876252) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509764628) (lf 1071944680231256096) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1153054011731837104) (lf 9445804899425009385484) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 101715631349909) (lf 3383707) (lf 101715631349909) (lf 101715631349909)) (node (lf 93696104730989123072213014) (lf 8412471988117571960860) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332690034719) (lf 129754385449040) (lf 53332690034719) (lf 53332690034719)) (node (lf 1153058410315284712) (lf 792718201376342042) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 52229017165851) (lf 878304192522305566) (lf 52229017165851) (lf 52229017165851)) (node (lf 11658900732827557789724) (lf 9298113870836938735660) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 134706081112293) (lf 720650711733633032) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023841377) (lf 990879885126402080) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1188972293469052932) (lf 3522851) (lf 1044943972181082182) (lf 1188972293469052932)) (node (lf 1384489) (lf 126457260564582) (lf 1384489) (lf 1384489)) (node (lf 1695949) (lf 1062947927746248716) (lf 1695949) (lf 1695949)) (node (lf 132507057823917) (lf 8707583855704349605900) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46731190542357) (lf 3162463) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941189365801) (lf 131952670801960) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108007568553951430) (lf 12013142084) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007219) (lf 7305703368091958116372) (lf 2007219) (lf 2007219))) (node (node (lf 87421711769747) (lf 107214464483380) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825639465) (lf 8486367050803601473564) (lf 3825639465) (lf 3825639465)) (node (lf 140202699579551) (lf 15570231400) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114816747) (lf 8191246166121964421146) (lf 17114816747) (lf 17114816747))) (node (node (lf 14966841503) (lf 131954482937896) (lf 14966841503) (lf 14966841503)) (node (lf 12819325103) (lf 1035937878343729216) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777063) (lf 74772159954952) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304358969537) (lf 9445723845626832846880) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 90119) (lf 3162371) (lf 120958090969136) (lf 90119)) (node (lf 106113677910169) (lf 954870335063883822) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197695649) (lf 135799081689100) (lf 141300197695649) (lf 141300197695649)) (node (lf 132506789404873) (lf 1152996279988125704) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1206988890263601156) (lf 3359035) (lf 9445795924111591833670) (lf 1206988890263601156)) (node (lf 101716705222793) (lf 131956428505155) (lf 101716705222793) (lf 101716705222793)) (node (lf 7449731143) (lf 98416626008090) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090799) (lf 8191246158425383026700) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7822230220957885309060) (lf 3244397) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030833297) (lf 1144031962760986710) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967070875) (lf 990900781685899334) (lf 14967070875) (lf 14967070875)) (node (lf 16712114405) (lf 8707754996888236507156) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129237069837) (lf 878304192119652376) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341787) (lf 9298167905236374257692) (lf 4228341787) (lf 4228341787)) (node (lf 12987084341976450596896) (lf 5903588682303826657288) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 139104664527069) (lf 8707854079378573721626) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1409392645) (lf 3178765) (lf 1071965570347876420) (lf 1409392645)) (node (lf 8265006124671624773784) (lf 1144021519816441908) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1459212463387459588) (lf 1112510063367127048) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9150634525732254580904) (lf 6493920523659648335884) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 95668115996806) (lf 3293509) (lf 1153043558988234832) (lf 95668115996806)) (node (lf 59926672416781) (lf 139654084452478) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 87968916832288) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 130851279847436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13745439023113) (lf 3408249) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 1144046256949018648) (lf 1482805) (lf 1482805)) (node (lf 139103322218653) (lf 974928) (lf 139103322218653) (lf 139103322218653)) (node (lf 2089207) (lf 8560280123490093989908) (lf 2089207) (lf 2089207))) (node (node (lf 121506572230805) (lf 109964250284060) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362510381) (lf 1080958479172468766) (lf 4362510381) (lf 4362510381)) (node (lf 1876069) (lf 666607517010395144) (lf 1876069) (lf 1876069)) (node (lf 141304358887647) (lf 1062937480237973536) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 11208302727) (lf 3195163) (lf 1062970465587003460) (lf 11208302727)) (node (lf 1368103) (lf 1026927930309902400) (lf 1368103) (lf 1368103)) (node (lf 15570903238) (lf 76973800554508) (lf 15570903238) (lf 15570903238)) (node (lf 2056427) (lf 8191048000041778364428) (lf 2056427) (lf 2056427))) (node (node (lf 1812111379) (lf 3342673) (lf 140753058660456) (lf 1812111379)) (node (lf 12819243183) (lf 1116978479159509020) (lf 12819243183) (lf 12819243183)) (node (lf 120960574963860) (lf 96762392371248) (lf 120960574963860) (lf 120960574963860)) (node (lf 958547) (lf 693635711844433940) (lf 958547) (lf 958547))) (node (node (lf 720660063086346376) (lf 3539327) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1515671) (lf 900814493943431196) (lf 1515671) (lf 1515671)) (node (lf 69825498701855) (lf 130853897093200) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153058410315186360) (lf 8191147086930162090010) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10551960982613844549654) (lf 1008913529518686238) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 4362592303) (lf 9371954890327439704108) (lf 4362592303) (lf 4362592303)) (node (lf 1099008067021611234) (lf 8117288043145546956808) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70927023611969) (lf 1071944679627030560) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 92919001325701) (lf 3522857) (lf 120959567364166) (lf 92919001325701)) (node (lf 10920724719606218145800) (lf 139651400097918) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1695939) (lf 1071933685114978316) (lf 1695939) (lf 1695939)) (node (lf 9298240007368016167116) (lf 7305703363693911605260) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 83418980732527781374738436) (lf 3490145) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1369129474381430828) (lf 954865385248292922) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 9076798001593970114710) (lf 974916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056371) (lf 8191147083631627206676) (lf 2056371) (lf 2056371))) (node (node (lf 102815008776339) (lf 13423370384) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362543129) (lf 1008916278163537948) (lf 4362543129) (lf 4362543129)) (node (lf 9371954918371161129118) (lf 15972810803) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9372081034554964132026) (lf 9445624763136495632410) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 35736342749209) (lf 878300894926897196) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325167) (lf 9298194946625347829824) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394278) (lf 1044909887320522760) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304224751857) (lf 8781713116566119088160) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 130853695766576) (lf 77978150488493595035746308)) (node (lf 123708011454623) (lf 1116999921649516590) (lf 123708011454623) (lf 123708011454623)) (node (lf 1153027620231119008) (lf 1112466082901360648) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136905372803301) (lf 130851011411976) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 95118293082253) (lf 3195197) (lf 15570108496) (lf 95118293082253)) (node (lf 8560118009301034123400) (lf 1144037463741677664) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1695943) (lf 990890334647713818) (lf 1695943) (lf 1695943)) (node (lf 140203907735727) (lf 9445624755439914237964) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5838725143) (lf 3211631) (lf 5838725143) (lf 5838725143)) (node (lf 132504104607889) (lf 131956697333860) (lf 132504104607889) (lf 132504104607889)) (node (lf 1810525) (lf 1062958375723958342) (lf 1810525) (lf 1810525)) (node (lf 16980549845) (lf 990873288056635412) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129505521685) (lf 1008913529116033048) (lf 51129505521685) (lf 51129505521685)) (node (lf 16845889723) (lf 9150611967044938924060) (lf 16845889723) (lf 16845889723)) (node (lf 141302345474209) (lf 76974940848136) (lf 141302345474209) (lf 141302345474209)) (node (lf 1153060609606910172) (lf 792721500716531744) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 10000343173) (lf 3293453) (lf 127550328799300) (lf 10000343173)) (node (lf 1306097771362959395) (lf 963877535123947578) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 56630687948871) (lf 666609718650896396) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449976939) (lf 81373255860236) (lf 7449976939) (lf 7449976939))) (node (node (lf 113261375897734) (lf 3227975) (lf 1153051255569743952) (lf 113261375897734)) (node (lf 15906250925) (lf 702645114417414168) (lf 15906250925) (lf 15906250925)) (node (lf 51132995625029) (lf 16577200160) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192074417) (lf 8781641047976964751372) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 31337759285257) (lf 3506553) (lf 31337759285257) (lf 31337759285257)) (node (lf 16443154581) (lf 8264852999531353325596) (lf 16443154581) (lf 16443154581)) (node (lf 8265136760400524181660) (lf 120954265763920) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 13872528070710259515496) (lf 9445777882225291624468) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 121506840682637) (lf 1035935127148740636) (lf 121506840682637) (lf 121506840682637)) (node (lf 8389140525) (lf 1035937876733116456) (lf 8389140525) (lf 8389140525)) (node (lf 59930430971973) (lf 693629113969360904) (lf 59930430971973) (lf 59930430971973)) (node (lf 140203773386943) (lf 108862389141536) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1630343) (lf 3408159) (lf 1071978764487606340) (lf 1630343)) (node (lf 6912598055) (lf 1116999922857476160) (lf 6912598055) (lf 6912598055)) (node (lf 127556839325832) (lf 9396215820) (lf 127556839325832) (lf 127556839325832)) (node (lf 1639378441399517284) (lf 6493974566855176880140) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10403094675) (lf 3359063) (lf 8560289170271767347292) (lf 10403094675)) (node (lf 12819243183) (lf 954849992085504030) (lf 12819243183) (lf 12819243183)) (node (lf 1761367) (lf 990888681219186736) (lf 1761367) (lf 1761367)) (node (lf 1007667) (lf 6493974571253223391252) (lf 1007667) (lf 1007667))) (node (node (lf 828750302635262088) (lf 13423370251) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1466519) (lf 900822190524940316) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424664186958) (lf 140749501890640) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8389615707) (lf 10335322138) (lf 8389615707) (lf 8389615707))) (node (node (lf 122606352326811) (lf 1144021518340046878) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523341883) (lf 1080987067548958766) (lf 8523341883) (lf 8523341883)) (node (lf 61029808365639) (lf 9445453616455050592264) (lf 61029808365639) (lf 61029808365639)) (node (lf 70926620958785) (lf 127554087092256) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 110512261177481) (lf 3244337) (lf 130855172161606) (lf 110512261177481)) (node (lf 11879653543) (lf 131955624009812) (lf 11879653543) (lf 11879653543)) (node (lf 1925315) (lf 98416223354900) (lf 1925315) (lf 1925315)) (node (lf 9298226494919463764140) (lf 891789696731480076) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516339626131) (lf 3457381) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849709) (lf 1135009370343440442) (lf 132503030849709) (lf 132503030849709)) (node (lf 8255152219) (lf 135804450734148) (lf 8255152219) (lf 8255152219)) (node (lf 9224480056518695862450) (lf 891794094777991188) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 981886983952629915) (lf 125357412974692) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639513) (lf 1117002669220626460) (lf 8120639513) (lf 8120639513)) (node (lf 53332690051153) (lf 1112511168515915868) (lf 53332690051153) (lf 53332690051153)) (node (lf 8389615725) (lf 1044919782925271066) (lf 8389615725) (lf 8389615725))) (node (node (lf 53330676293661) (lf 109964250415148) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362543153) (lf 131956429357152) (lf 4362543153) (lf 4362543153)) (node (lf 1908841) (lf 891787498379329544) (lf 1908841) (lf 1908841)) (node (lf 141304224686273) (lf 990888681219326000) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 8560289146082511536176) (lf 1204359)) (node (lf 106113677893777) (lf 109964250480692) (lf 106113677893777) (lf 106113677893777)) (node (lf 1597507) (lf 1112473779482869768) (lf 1597507) (lf 1597507)) (node (lf 136904835899561) (lf 8781641045777941495816) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 918828892453732493) (lf 3350935) (lf 999920069864292432) (lf 918828892453732493)) (node (lf 12483674284) (lf 1135032463510175844) (lf 12483674284) (lf 12483674284)) (node (lf 184724396580942) (lf 1153006175592538138) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773485231) (lf 1044912086343876620) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429659287) (lf 3482023) (lf 14429659287) (lf 14429659287)) (node (lf 8855301943827497287824) (lf 138554572406908) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 68725987057693) (lf 1071965574978715718) (lf 68725987057693) (lf 68725987057693)) (node (lf 16443416757) (lf 1071938082557263892) (lf 16443416757) (lf 16443416757))) (node (node (lf 1946329101) (lf 1135014318682636312) (lf 1946329101) (lf 1946329101)) (node (lf 4362559533) (lf 1117024659453181980) (lf 4362559533) (lf 4362559533)) (node (lf 140752589668512) (lf 8707493781512778776584) (lf 140752589668512) (lf 140752589668512)) (node (lf 70927023726687) (lf 8707655924293503942688) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1220741) (lf 3277077) (lf 14764703812) (lf 1220741)) (node (lf 15369412777) (lf 131954483085370) (lf 15369412777) (lf 15369412777)) (node (lf 12027736550504384708614) (lf 806232303625043980) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960235) (lf 8707529812508821061644) (lf 16040960235) (lf 16040960235))) (node (node (lf 10805715081) (lf 3260747) (lf 129757136912476) (lf 10805715081)) (node (lf 11879686285) (lf 783712106733486108) (lf 11879686285) (lf 11879686285)) (node (lf 64327135043605) (lf 1112511164489383968) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347121) (lf 9445732841830971326476) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10330428900450345598984) (lf 3309947) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516147) (lf 9297870667660967264284) (lf 516147) (lf 516147)) (node (lf 9298167940976408625308) (lf 135804584968272) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 13872528070710259417144) (lf 720660608143589402) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 990879889489084556) (lf 1135014318951071772) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8388976669) (lf 1080990365681238056) (lf 8388976669) (lf 8388976669)) (node (lf 13134604255219359170628) (lf 8117261021547782684680) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 9445881518900173848766) (lf 8707755003485306273824) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9740061028098481635332) (lf 3277089) (lf 1071986461069115460) (lf 9740061028098481635332)) (node (lf 11745419399) (lf 117661167542358) (lf 11745419399) (lf 11745419399)) (node (lf 876623) (lf 1112511163147206668) (lf 876623) (lf 876623)) (node (lf 1639378441399468076) (lf 87970325725196) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 7748434236364146507923) (lf 3195229) (lf 8781695135152958406748) (lf 7748434236364146507923)) (node (lf 1958063) (lf 1134993977180651550) (lf 1958063) (lf 1958063)) (node (lf 12618104419007622332438) (lf 1112519961656279088) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023669) (lf 87970862596116) (lf 2023669) (lf 2023669))) (node (node (lf 85232590831888008332066826) (lf 107212988088350) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1368215) (lf 9150422815860589019164) (lf 1368215) (lf 1368215)) (node (lf 140202833862871) (lf 14898937907) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114833147) (lf 1062934181703090202) (lf 17114833147) (lf 17114833147))) (node (node (lf 10671579287) (lf 878307491728326696) (lf 10671579287) (lf 10671579287)) (node (lf 12953575611) (lf 1080969476167958586) (lf 12953575611) (lf 12953575611)) (node (lf 108203214782563847118569510) (lf 8560081958509419560968) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 141304359002353) (lf 8191345248612301635616) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 7379454313395251101828) (lf 3391797) (lf 8707854103567829532742) (lf 7379454313395251101828)) (node (lf 128104984289447) (lf 1008923977362178134) (lf 128104984289447) (lf 128104984289447)) (node (lf 14832738445) (lf 9932529684) (lf 14832738445) (lf 14832738445)) (node (lf 69826438291503) (lf 999876089398984716) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516071190661) (lf 3424615) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751783057) (lf 1135012668878323776) (lf 106114751783057) (lf 106114751783057)) (node (lf 6107586587) (lf 129754385449028) (lf 6107586587) (lf 6107586587)) (node (lf 8121131093) (lf 999880487445495828) (lf 8121131093) (lf 8121131093))) (node (node (lf 18143888236565) (lf 16107724944) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622837) (lf 1080980469271134236) (lf 16711622837) (lf 16711622837)) (node (lf 53332689952801) (lf 1062970466325332060) (lf 53332689952801) (lf 53332689952801)) (node (lf 8389501021) (lf 120956614574106) (lf 8389501021) (lf 8389501021))) (node (node (lf 10625756967207516225564) (lf 131952938418187) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35737953509409) (lf 138554572865660) (lf 35737953509409) (lf 35737953509409)) (node (lf 66527500738601) (lf 8707754990291166740488) (lf 66527500738601) (lf 66527500738601)) (node (lf 141303956119745) (lf 1071953475719954480) (lf 141303956119745) (lf 141303956119745)))))) (node (node (node (node (node (lf 90117) (lf 9482770506746634698944) (lf 8781541988576371720240) (lf 90117)) (node (lf 106113677910173) (lf 878300895061114926) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744801) (lf 1080990369707769956) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608659657) (lf 999873890375827464) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 221195) (lf 3473719) (lf 8707908146763358076998) (lf 221195)) (node (lf 12416524425) (lf 1026943873429831776) (lf 12416524425) (lf 12416524425)) (node (lf 6376005711) (lf 1153057304226037780) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538181550126) (lf 891789697402585100) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7822230220957885309074) (lf 3342697) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132503030833321) (lf 136352864796792) (lf 132503030833321) (lf 132503030833321)) (node (lf 14832853147) (lf 108859637760070) (lf 14832853147) (lf 14832853147)) (node (lf 7852564565) (lf 891794095449096212) (lf 7852564565) (lf 7852564565))) (node (node (lf 1946378261) (lf 878288798956634136) (lf 1946378261) (lf 1946378261)) (node (lf 16711622825) (lf 8412724189696705167388) (lf 16711622825) (lf 16711622825)) (node (lf 70925010214945) (lf 1112518865902731368) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224719085) (lf 140747824168986) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 872488965) (lf 3260681) (lf 999907975236206660) (lf 872488965)) (node (lf 123708011454617) (lf 131954483036212) (lf 123708011454617) (lf 123708011454617)) (node (lf 1859779) (lf 1112497968739041288) (lf 1859779) (lf 1859779)) (node (lf 136904835670185) (lf 9445795890026731372552) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13892837521) (lf 3195205) (lf 1044957166320730192) (lf 13892837521)) (node (lf 1417261) (lf 1144040762276560998) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 891800695136108576) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762365821102) (lf 122055186694156) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14429642887) (lf 3506547) (lf 14429642887) (lf 14429642887)) (node (lf 1482931) (lf 9371756720948718764056) (lf 1482931) (lf 1482931)) (node (lf 139103322218709) (lf 1153057307581481030) (lf 139103322218709) (lf 139103322218709)) (node (lf 974951) (lf 130851816718356) (lf 974951) (lf 974951))) (node (node (lf 88521223397517) (lf 878300893853155356) (lf 88521223397517) (lf 88521223397517)) (node (lf 8389091381) (lf 9372080982320913285148) (lf 8389091381) (lf 8389091381)) (node (lf 15504023779) (lf 6493920521460625080328) (lf 15504023779) (lf 15504023779)) (node (lf 115457101795695841518534718) (lf 990879885126303776) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9666409167489918369799) (lf 3490073) (lf 17180917828) (lf 9666409167489918369799)) (node (lf 125355869667460) (lf 954870336271843392) (lf 125355869667460) (lf 125355869667460)) (node (lf 8486430125394151096454) (lf 135799081828364) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846282987) (lf 693631313797922828) (lf 16846282987) (lf 16846282987))) (node (node (lf 97317584773261) (lf 3244369) (lf 130856782774366) (lf 97317584773261)) (node (lf 61026184060967) (lf 1008892088102420508) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510330785941) (lf 98418102403120) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153054011731804336) (lf 6493947549655459119124) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 101715094446217) (lf 3408255) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515699) (lf 8486258964412544385052) (lf 1515699) (lf 1515699)) (node (lf 69825498701911) (lf 129750358917200) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445854497302812360888) (lf 7305703371390492999706) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 52229017165847) (lf 878307491057238046) (lf 52229017165847) (lf 52229017165847)) (node (lf 11658900736126092673052) (lf 8265105209906579554348) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 15906709733) (lf 7305631303900850290696) (lf 15906709733) (lf 15906709733)) (node (lf 70927023841345) (lf 999887084515360800) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 84122371432583) (lf 3375401) (lf 1062958370958999622) (lf 84122371432583)) (node (lf 26940786663433) (lf 16107765955) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679555) (lf 1112518859728715788) (lf 1679555) (lf 1679555)) (node (lf 139104396091565) (lf 8781370831999322030092) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801155093) (lf 3318163) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622121) (lf 864785696119324716) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108007568553951382) (lf 16576544836) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056439) (lf 792714903646765076) (lf 2056439) (lf 2056439))) (node (node (lf 102815008792731) (lf 107214867136570) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639449) (lf 1080969474154692636) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918371161194702) (lf 16577790056) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17114816731) (lf 8560181047596826542106) (lf 17114816731) (lf 17114816731))) (node (node (lf 8191210140627843104918) (lf 1116999921246863400) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325087) (lf 131954818678848) (lf 12819325087) (lf 12819325087)) (node (lf 128108608413863) (lf 9127362568) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304358904033) (lf 9445732852826087604256) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 155655) (lf 3195139) (lf 122057602613296) (lf 155655)) (node (lf 123705863954585) (lf 1008913530592428078) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197630113) (lf 630578718045208584) (lf 141300197630113) (lf 141300197630113)) (node (lf 132506789404841) (lf 120955406614536) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1206988891270258698) (lf 3391803) (lf 9445804931310846591046) (lf 1206988891270258698)) (node (lf 128105521225897) (lf 131956429316192) (lf 128105521225897) (lf 128105521225897)) (node (lf 7449862223) (lf 135800021352474) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735783) (lf 8560181039900245147660) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2080579607) (lf 3260781) (lf 2080579607) (lf 2080579607)) (node (lf 106114751733905) (lf 131956428898400) (lf 106114751733905) (lf 106114751733905)) (node (lf 14698569883) (lf 1112510067527876678) (lf 14698569883) (lf 14698569883)) (node (lf 16712114389) (lf 8781541973183208931348) (lf 16712114389) (lf 16712114389))) (node (node (lf 6241361947) (lf 878307490654584856) (lf 6241361947) (lf 6241361947)) (node (lf 8254873627) (lf 9371954881531346681884) (lf 8254873627) (lf 8254873627)) (node (lf 141302345490653) (lf 630578719186059272) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872513900345131228) (lf 8781641055673546145818) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630618117) (lf 3195149) (lf 655428) (lf 4630618117)) (node (lf 8265006124671624773776) (lf 878307492936286266) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1459221259480481796) (lf 1112516660436992008) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9150666052579047833768) (lf 666609715228344332) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113260302041222) (lf 3342661) (lf 1062977062656868432) (lf 113260302041222)) (node (lf 7315234829) (lf 1135043458626453624) (lf 7315234829) (lf 7315234829)) (node (lf 14698569875) (lf 135800424103968) (lf 14698569875) (lf 14698569875)) (node (lf 141303419363565) (lf 140746884644876) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 18143619768329) (lf 3424633) (lf 18143619768329) (lf 18143619768329)) (node (lf 11363716797751741530132) (lf 900806797361922076) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 121510330736797) (lf 2023504) (lf 121510330736797) (lf 121510330736797)) (node (lf 2023655) (lf 8707854076080038838292) (lf 2023655) (lf 2023655))) (node (node (lf 121506572230797) (lf 954870333855924252) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362510365) (lf 9371720695450234617886) (lf 4362510365) (lf 4362510365)) (node (lf 57731139264581) (lf 81372987424776) (lf 57731139264581) (lf 57731139264581)) (node (lf 141304358887615) (lf 1071944679626932256) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13355786375) (lf 3277083) (lf 1071977664975962180) (lf 13355786375)) (node (lf 3154452519) (lf 1035935129564659776) (lf 3154452519) (lf 3154452519)) (node (lf 13490503816) (lf 135799081926668) (lf 13490503816) (lf 13490503816)) (node (lf 1941613) (lf 8559982881516640485388) (lf 1941613) (lf 1941613))) (node (node (lf 1812127763) (lf 3391829) (lf 130857722298476) (lf 1812127763)) (node (lf 1450159) (lf 1134992877669023772) (lf 1450159) (lf 1450159)) (node (lf 134154714497172) (lf 11811577904) (lf 134154714497172) (lf 134154714497172)) (node (lf 958515) (lf 84672327663636) (lf 958515) (lf 958515))) (node (node (lf 828750302635278484) (lf 3211649) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 2023609) (lf 9297933718055750565916) (lf 2023609) (lf 2023609)) (node (lf 52232909938719) (lf 130849870561360) (lf 52232909938719) (lf 52232909938719)) (node (lf 2056315) (lf 8560081968405024210970) (lf 2056315) (lf 2056315))) (node (node (lf 10551960982613777399830) (lf 1035935127282958366) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 1080990365949673516) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 8191075019440519381000) (lf 1892455) (lf 1892455)) (node (lf 70926889590881) (lf 1153009474127659040) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 110511187370117) (lf 3440943) (lf 122059079008326) (lf 110511187370117)) (node (lf 10920940896786848227366) (lf 1008922877850550356) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1794255) (lf 1153057303689166860) (lf 1794255) (lf 1794255)) (node (lf 9298240007368016167084) (lf 96766418878476) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 83418980840616371454885892) (lf 3514795) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1369129474381430824) (lf 1008908580776837178) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1794139) (lf 2023492) (lf 1794139) (lf 1794139)) (node (lf 1859795) (lf 8560081965106489327636) (lf 1859795) (lf 1859795))) (node (node (lf 120409073901723) (lf 116561319952468) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120705081) (lf 1026930676673052700) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918370892693662) (lf 15973376110) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 2072701) (lf 10335420442) (lf 2072701) (lf 2072701))) (node (node (lf 53328528793625) (lf 878304193461829676) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325151) (lf 1135039060378615872) (lf 17114325151) (lf 17114325151)) (node (lf 9076843046387410583718) (lf 1062924286098440200) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304224751841) (lf 891809487940780080) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 140749300564016) (lf 1106053)) (node (lf 88521223381137) (lf 1135014320159031342) (lf 88521223381137) (lf 88521223381137)) (node (lf 1153027620231053472) (lf 666607515064238088) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 132506789388489) (lf 8191345235418162102280) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 774704907479523460) (lf 3277117) (lf 15838576720) (lf 774704907479523460)) (node (lf 12550791341) (lf 1035953271707844708) (lf 12550791341) (lf 12550791341)) (node (lf 16040845519) (lf 1112510064575086618) (lf 16040845519) (lf 16040845519)) (node (lf 132507191861423) (lf 9395896332) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10268893331) (lf 3285391) (lf 10268893331) (lf 10268893331)) (node (lf 8855301943827497320616) (lf 131956831551590) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 53332555817045) (lf 1062958371697426502) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980549813) (lf 999880487445594132) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214830093) (lf 1035935126880305176) (lf 2214830093) (lf 2214830093)) (node (lf 16845856923) (lf 9371972895929856196636) (lf 16845856923) (lf 16845856923)) (node (lf 140752589668572) (lf 8117197971152999383048) (lf 140752589668572) (lf 140752589668572)) (node (lf 1139548161054703836) (lf 96767761055776) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1122437) (lf 3326221) (lf 129749620490308) (lf 1122437)) (node (lf 12148121769) (lf 1008913531397734458) (lf 12148121769) (lf 12148121769)) (node (lf 12027736550504854511682) (lf 806229005090111500) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8255283307) (lf 8117234002149041668108) (lf 8255283307) (lf 8255283307))) (node (node (lf 9731940489) (lf 3342663) (lf 1153052355081388112) (lf 9731940489)) (node (lf 1417357) (lf 109961364504600) (lf 1417357) (lf 1417357)) (node (lf 46734814781461) (lf 990879885126164512) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419363505) (lf 8560289126291302236172) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 31338296188937) (lf 3539321) (lf 31338296188937) (lf 31338296188937)) (node (lf 1098979476296319124) (lf 8412426952121298173980) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9298167940976811344028) (lf 122052099571763) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 113643749955258445950943288) (lf 6493974574551758274586) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121506572181645) (lf 131951864864796) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389140509) (lf 131954818482216) (lf 8389140509) (lf 8389140509)) (node (lf 64328745918533) (lf 7305604282303086018568) (lf 64328745918533) (lf 64328745918533)) (node (lf 9445881521099734106334) (lf 8117459193125526880288) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13355901063) (lf 3440927) (lf 1153043558988234820) (lf 13355901063)) (node (lf 11745435815) (lf 1135014321366990912) (lf 11745435815) (lf 11745435815)) (node (lf 15570903176) (lf 16577036300) (lf 15570903176) (lf 15570903176)) (node (lf 1639370194860933164) (lf 720652910756888588) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 14161191059) (lf 3408215) (lf 8781650099156684619868) (lf 14161191059)) (node (lf 16040468655) (lf 963857191340261406) (lf 16040468655) (lf 16040468655)) (node (lf 52232641470535) (lf 999895880608145456) (lf 52232641470535) (lf 52232641470535)) (node (lf 811091) (lf 720657308803399700) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 126456924258315) (lf 1269787) (lf 1269787)) (node (lf 1564839) (lf 8264979100320919928860) (lf 1564839) (lf 1564839)) (node (lf 105784551419033653416149022) (lf 140746079264848) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8389615675) (lf 990876586591420442) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805829783) (lf 878296496611885096) (lf 10805829783) (lf 10805829783)) (node (lf 4228243487) (lf 7822284277342989189172) (lf 4228243487) (lf 4228243487)) (node (lf 61029808136231) (lf 792708305771692040) (lf 61029808136231) (lf 61029808136231)) (node (lf 14167680482238421467200) (lf 129753110380576) (lf 14167680482238421467200) (lf 14167680482238421467200)))) (node (node (node (lf 110512261243017) (lf 3260721) (lf 140750776959046) (lf 110512261243017)) (node (lf 11342766217) (lf 1117009268907638868) (lf 11342766217) (lf 11342766217)) (node (lf 1925339) (lf 135799618699284) (lf 1925339) (lf 1925339)) (node (lf 9298240007367613317292) (lf 76971183210508) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117110136283283) (lf 3539301) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783081) (lf 1144016569598197818) (lf 106114751783081) (lf 106114751783081)) (node (lf 6241869851) (lf 135804584968260) (lf 6241869851) (lf 6241869851)) (node (lf 2007157) (lf 81369229721620) (lf 2007157) (lf 2007157))) (node (node (lf 981886983818403986) (lf 126456924602470) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953526453) (lf 1135017067730141212) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329693) (lf 1044956066809086003) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889492573) (lf 1062934181703188506) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 53330676293657) (lf 954870334929666092) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362477601) (lf 131956697792612) (lf 4362477601) (lf 4362477601)) (node (lf 66527500755045) (lf 108860778528776) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304224555201) (lf 999895880608284720) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1597575) (lf 3424519) (lf 8781650074967428808752) (lf 1597575)) (node (lf 123705863938193) (lf 954870335466537012) (lf 123705863938193) (lf 123705863938193)) (node (lf 565315) (lf 74771354509320) (lf 565315) (lf 565315)) (node (lf 128108474212521) (lf 8707863076682223829000) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 918828892453707908) (lf 3440961) (lf 1044956066809086032) (lf 918828892453707908)) (node (lf 15704899756) (lf 1144039662764933220) (lf 15704899756) (lf 15704899756)) (node (lf 184724396580942) (lf 792721498770374688) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773452463) (lf 1062926485121794060) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546515) (lf 3359091) (lf 10671546515) (lf 10671546515)) (node (lf 434227) (lf 139654084034686) (lf 434227) (lf 434227)) (node (lf 68725718556701) (lf 1071965570952183878) (lf 68725718556701) (lf 68725718556701)) (node (lf 9298276040562678857908) (lf 1153002877057892372) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 51129237020685) (lf 878288799225069596) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362559517) (lf 1135039057962696732) (lf 4362559517) (lf 4362559517)) (node (lf 140752589652128) (lf 8781280757807751200776) (lf 140752589652128) (lf 140752589652128)) (node (lf 69827243663423) (lf 8781442900588476366880) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 1105927) (lf 3326229) (lf 14898937924) (lf 1105927)) (node (lf 15369412781) (lf 1116999922454822970) (lf 15369412781) (lf 15369412781)) (node (lf 113812943986823) (lf 720652914179440652) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906726115) (lf 8781316788803793485836) (lf 15906726115) (lf 15906726115))) (node (node (lf 11879456905) (lf 3293515) (lf 130856648556636) (lf 11879456905)) (node (lf 15906250925) (lf 837755302262030364) (lf 15906250925) (lf 15906250925)) (node (lf 12544308438262509879364) (lf 1112516662047604768) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303419314353) (lf 8781695091172493295628) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 88520954929301) (lf 3391869) (lf 88520954929301) (lf 88520954929301)) (node (lf 417831) (lf 9371657643955939688476) (lf 417831) (lf 417831)) (node (lf 1826911) (lf 127555362160720) (lf 1826911) (lf 1826911)) (node (lf 141303956283625) (lf 87971265249306) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 990878240020267148) (lf 1144021518205829148) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11658630516849915559964) (lf 1117024660258488360) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 130307766132963) (lf 8191047997842755108872) (lf 130307766132963) (lf 130307766132963)) (node (lf 9408965512754617893054) (lf 8781541979780278698016) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1188963496369373188) (lf 3293473) (lf 13288210502) (lf 1188963496369373188)) (node (lf 15503581351) (lf 123158724870155) (lf 15503581351) (lf 15503581351)) (node (lf 647179) (lf 1044912086343639052) (lf 647179) (lf 647179)) (node (lf 139104396091627) (lf 8117288045344570212364) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1220629) (lf 3277149) (lf 8781713149551467921500) (lf 1220629)) (node (lf 16040452263) (lf 1144001176435408926) (lf 16040452263) (lf 16040452263)) (node (lf 122609976631495) (lf 1153018270220443696) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056437) (lf 8117288049742616723476) (lf 2056437) (lf 2056437))) (node (node (lf 85232590957989897477251082) (lf 107213659177000) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 2023591) (lf 9371783744745506291740) (lf 2023591) (lf 2023591)) (node (lf 123710025162911) (lf 16577708126) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980599019) (lf 1071941381092048922) (lf 16980599019) (lf 16980599019))) (node (node (lf 12819095707) (lf 109964250382376) (lf 12819095707) (lf 12819095707)) (node (lf 12953575599) (lf 131954818629690) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777123) (lf 8707655911099364409352) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304359002337) (lf 8560280130087163756576) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 7379454317793297612932) (lf 3424565) (lf 8781641079862801956934) (lf 7379454317793297612932)) (node (lf 128104447402121) (lf 1035945575126450262) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906480269) (lf 990873288056397844) (lf 15906480269) (lf 15906480269)) (node (lf 13503584176538450182222) (lf 1044912086343778316) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 117110136316053) (lf 3457383) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607919) (lf 1144019868133081152) (lf 132504104607919) (lf 132504104607919)) (node (lf 8255135771) (lf 130853897093188) (lf 8255135771) (lf 8255135771)) (node (lf 8121131061) (lf 1044916484390289428) (lf 8121131061) (lf 8121131061))) (node (node (lf 18143888236557) (lf 136352529252472) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526441) (lf 9150539909450900865052) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329633) (lf 1071977669606621276) (lf 70925010329633) (lf 70925010329633)) (node (lf 114852675792889672658419804) (lf 122056126218266) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10625756967207516225560) (lf 131954482970668) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 70922862469153) (lf 139654084493438) (lf 70922862469153) (lf 70922862469153)) (node (lf 1621361843598311524) (lf 8781541966586139164680) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 141303419248833) (lf 891809488611885104) (lf 141303419248833) (lf 141303419248833)))))) (node (node (node (node (node (lf 155653) (lf 9482770504547611443392) (lf 11811815472) (lf 155653)) (node (lf 123705863954589) (lf 878307492130979886) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115288670369) (lf 1117024664285020260) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608659625) (lf 1062924286098538504) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1155085) (lf 3506487) (lf 9445777909713082318918) (lf 1155085)) (node (lf 15637881001) (lf 1035951072684589152) (lf 15637881001) (lf 15637881001)) (node (lf 7449747535) (lf 720660606197432346) (lf 7449747535) (lf 7449747535)) (node (lf 132507192090855) (lf 108861046964236) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7822230218758660702340) (lf 3178861) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751766673) (lf 1135023663994601556) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967070931) (lf 135802974240838) (lf 14967070931) (lf 14967070931)) (node (lf 7852433461) (lf 108861583835156) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129237069845) (lf 878296495538143256) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622809) (lf 1080987066340999196) (lf 16711622809) (lf 16711622809)) (node (lf 12987084341976450695248) (lf 5460866824533992112136) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 141304224719069) (lf 8191345245313766752282) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1409359877) (lf 3293449) (lf 1044943972181000260) (lf 1409359877)) (node (lf 123708011454609) (lf 1116999922052169780) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042021381) (lf 98415418146824) (lf 55531042021381) (lf 55531042021381)) (node (lf 9150666052579048063144) (lf 5682263784414951669772) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13892968593) (lf 3227973) (lf 1062971565098647632) (lf 13892968593)) (node (lf 3288702989) (lf 136355549569144) (lf 3288702989) (lf 3288702989)) (node (lf 14430150867) (lf 87966299349024) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762097385646) (lf 127552744914956) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1253401) (lf 3252619) (lf 1253401) (lf 1253401)) (node (lf 1532083) (lf 7822284261949826400280) (lf 1532083) (lf 1532083)) (node (lf 123709890928797) (lf 655411) (lf 123709890928797) (lf 123709890928797)) (node (lf 974935) (lf 140747421515796) (lf 974935) (lf 974935))) (node (node (lf 121506840682651) (lf 878304192388087836) (lf 121506840682651) (lf 121506840682651)) (node (lf 8389091373) (lf 7895981169550786134046) (lf 8389091373) (lf 8389091373)) (node (lf 15772475619) (lf 666607516205088776) (lf 15772475619) (lf 15772475619)) (node (lf 141304358985967) (lf 999887084515262496) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1122439) (lf 3522841) (lf 999920069864292420) (lf 1122439)) (node (lf 125356406538372) (lf 963877535526600768) (lf 125356406538372) (lf 125356406538372)) (node (lf 8486466157489704943750) (lf 1112497969007476748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958123) (lf 84671790792716) (lf 1958123) (lf 1958123))) (node (node (lf 792721505079361672) (lf 3260753) (lf 140752387571806) (lf 792721505079361672)) (node (lf 61027123601455) (lf 1026906486611935260) (lf 61027123601455) (lf 61027123601455)) (node (lf 134705007206549) (lf 135801497747504) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153054011597586608) (lf 693635711039127572) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 101715631349897) (lf 3441023) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564857) (lf 1080956280014962716) (lf 1564857) (lf 1564857)) (node (lf 53332690001951) (lf 135805524607056) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153058410315284664) (lf 96767358402586) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 52231030448159) (lf 109964250300446) (lf 52231030448159) (lf 52231030448159)) (node (lf 1564735) (lf 9371909854331165917228) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 720650712538939400) (lf 16443580645) (lf 16443580645)) (node (lf 70927023808609) (lf 1044923081460154400) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 92919001325703) (lf 3408169) (lf 1071965570347958342) (lf 92919001325703)) (node (lf 31339370061833) (lf 136352865214584) (lf 31339370061833) (lf 31339370061833)) (node (lf 1794253) (lf 1071933684510515212) (lf 1794253) (lf 1794253)) (node (lf 132507057627309) (lf 9445453618654073847820) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46732801187861) (lf 3375457) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416605737) (lf 131952939237420) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108003719927611542) (lf 557107) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056419) (lf 96766955749396) (lf 2056419) (lf 2056419))) (node (node (lf 120407194837147) (lf 107215269789760) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639541) (lf 9298023790048298139676) (lf 8120639541) (lf 8120639541)) (node (lf 8265145767599913156766) (lf 15839158380) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17114816699) (lf 8707755000186771390490) (lf 17114816699) (lf 17114816699))) (node (node (lf 1318945) (lf 1135014319756378152) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 9298122889031309770816) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 990866690986770440) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304358904001) (lf 8781695102167609573408) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 548871) (lf 3227907) (lf 127555160834096) (lf 548871)) (node (lf 106113677910161) (lf 1035935128356700206) (lf 106113677910161) (lf 106113677910161)) (node (lf 869299194036617376) (lf 806221308240166920) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 136904835915977) (lf 127552476479496) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9887652997285959254020) (lf 3440955) (lf 14764703824) (lf 9887652997285959254020)) (node (lf 128104984289417) (lf 1117015865977405536) (lf 128104984289417) (lf 128104984289417)) (node (lf 14966972615) (lf 84667764465690) (lf 14966972615) (lf 14966972615)) (node (lf 132507192058031) (lf 8707754992490189996044) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5838675991) (lf 3309933) (lf 5838675991) (lf 5838675991)) (node (lf 132504104607913) (lf 1135030261064368224) (lf 132504104607913) (lf 132504104607913)) (node (lf 16846119067) (lf 1112516664597741638) (lf 16846119067) (lf 16846119067)) (node (lf 16712114357) (lf 9445624759837960749076) (lf 16712114357) (lf 16712114357))) (node (node (lf 18143888187405) (lf 109964250251288) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104751532957909018) (lf 8486529180390187106332) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025212065) (lf 7305541231908302716936) (lf 123710025212065) (lf 123710025212065)) (node (lf 1153060609606975724) (lf 8781650062872800903194) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 4630683653) (lf 3244301) (lf 120952453726276) (lf 4630683653)) (node (lf 8265006124671624741008) (lf 109964250529850) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11953940565910645915652) (lf 1071931486091722760) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9150666052578913616040) (lf 7305577262904345001996) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113261375783046) (lf 3162439) (lf 1153049056546455632) (lf 113261375783046)) (node (lf 1450157) (lf 1144050657881211000) (lf 1450157) (lf 1450157)) (node (lf 8043744303020015894674) (lf 10737836064) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192107185) (lf 8191345237617185357836) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 18143619751945) (lf 3449251) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416622741) (lf 7822131141761518780444) (lf 12416622741) (lf 12416622741)) (node (lf 139103053717661) (lf 120952453726259) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023639) (lf 8781641052375011262484) (lf 2023639) (lf 2023639))) (node (node (lf 88521223348365) (lf 963877533110681628) (lf 88521223348365) (lf 88521223348365)) (node (lf 8389140533) (lf 1080969474288910366) (lf 8389140533) (lf 8389140533)) (node (lf 59930162520133) (lf 8117233999950018412552) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304358756543) (lf 1153009474127560736) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1237127) (lf 3293467) (lf 1044957166320730180) (lf 1237127)) (node (lf 6912548903) (lf 131954280783936) (lf 6912548903) (lf 6912548903)) (node (lf 127556839325832) (lf 9395658764) (lf 127556839325832) (lf 127556839325832)) (node (lf 68726792478821) (lf 8707556834106585333772) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 5570256915) (lf 3473749) (lf 140753327095916) (lf 5570256915)) (node (lf 16040468655) (lf 1144000076923781148) (lf 16040468655) (lf 16040468655)) (node (lf 1098999269653364884) (lf 12013928496) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1007715) (lf 8117261028144852451348) (lf 1007715) (lf 1007715))) (node (node (lf 828746454143238280) (lf 3309953) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564851) (lf 1080959578549895196) (lf 1564851) (lf 1564851)) (node (lf 69825364451359) (lf 135805658841168) (lf 69825364451359) (lf 69825364451359)) (node (lf 8523849851) (lf 891797393312874522) (lf 8523849851) (lf 8523849851))) (node (node (lf 88521357615255) (lf 131954482855966) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523358271) (lf 1144046258291195948) (lf 8523358271) (lf 8523358271)) (node (lf 57731273482311) (lf 8707583853505326350344) (lf 57731273482311) (lf 57731273482311)) (node (lf 70926889590849) (lf 120957017227296) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 92919001391241) (lf 3178801) (lf 127556637229126) (lf 92919001391241)) (node (lf 10920940896786378440712) (lf 1026937276360065108) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1925327) (lf 806229005626982420) (lf 1925327) (lf 1925327)) (node (lf 8855504637150434525356) (lf 8191147079233580695564) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 86321931657363) (lf 3375461) (lf 86321931657363) (lf 86321931657363)) (node (lf 1369129474381414440) (lf 131953878761530) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6376104027) (lf 120952453627955) (lf 6376104027) (lf 6376104027)) (node (lf 1859763) (lf 8707655917696434176020) (lf 1859763) (lf 1859763))) (node (node (lf 837756402579759250) (lf 117660831580246) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825541145) (lf 1035937875927810076) (lf 3825541145) (lf 3825541145)) (node (lf 9371950412022486253726) (lf 15972884590) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889607277) (lf 990876586591518746) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 53330676293663) (lf 878307491996762156) (lf 53330676293663) (lf 53330676293663)) (node (lf 1581121) (lf 1144046259633373248) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 1071931485487398920) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304224751809) (lf 96762392510512) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 8191345257408394657840) (lf 1204357)) (node (lf 106113677893785) (lf 878304193998700596) (lf 106113677893785) (lf 106113677893785)) (node (lf 9445602264933327044768) (lf 806225706286743560) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132506789388457) (lf 8560280116893024223240) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 918820095555379332) (lf 3309885) (lf 15972810832) (lf 918820095555379332)) (node (lf 15772016813) (lf 131956697751652) (lf 15772016813) (lf 15772016813)) (node (lf 1827023) (lf 1112516661644951578) (lf 1827023) (lf 1827023)) (node (lf 140203773485287) (lf 990868890010124300) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10671562903) (lf 3309935) (lf 10671562903) (lf 10671562903)) (node (lf 8855234388183685070992) (lf 1135033559599251558) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 68725987057749) (lf 1112518863621029958) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443547861) (lf 1044916484390387732) (lf 16443547861) (lf 16443547861))) (node (node (lf 51129505521677) (lf 131954482806808) (lf 51129505521677) (lf 51129505521677)) (node (lf 1126004372998078618) (lf 1080990364875931676) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709958095008) (lf 8190984947447971807240) (lf 123709958095008) (lf 123709958095008)) (node (lf 1153060609204256988) (lf 8117360113933724549152) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 10000375941) (lf 3195157) (lf 130849266335812) (lf 10000375941)) (node (lf 11611218053) (lf 1026927929907249210) (lf 11611218053) (lf 11611218053)) (node (lf 12027664488512300269574) (lf 1112473779751305228) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449960547) (lf 8191020978444014092300) (lf 7449960547) (lf 7449960547))) (node (node (lf 10805715085) (lf 3162443) (lf 122060555403356) (lf 10805715085)) (node (lf 1941677) (lf 711654512695427100) (lf 1941677) (lf 1941677)) (node (lf 64327672045637) (lf 1112510064977739808) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419347177) (lf 8707863078881247084556) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10330428900450345598996) (lf 3187075) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 466995) (lf 1080950782456741916) (lf 466995) (lf 466995)) (node (lf 9298167940976811278492) (lf 122057803939920) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 13872528070710259515448) (lf 720660607338283034) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 720662262378037388) (lf 131954482839580) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8389042221) (lf 1080987067146305576) (lf 8389042221) (lf 8389042221)) (node (lf 107598678076773038304280644) (lf 693629114774667272) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 9445881521099734106302) (lf 8191246169420499304480) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13356032135) (lf 3178785) (lf 1062977062656868420) (lf 13356032135)) (node (lf 11342766215) (lf 1144021520621748288) (lf 11342766215) (lf 11342766215)) (node (lf 647235) (lf 1112510063635562508) (lf 647235) (lf 647235)) (node (lf 1639378441399517228) (lf 7305631306099873546252) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 10403111059) (lf 3473751) (lf 9445732885811436437596) (lf 10403111059)) (node (lf 1433767) (lf 1008893187614048286) (lf 1433767) (lf 1433767)) (node (lf 52232641372183) (lf 1112516663121346608) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 7305631310497920057364) (lf 679987) (lf 679987))) (node (node (lf 32437673631771) (lf 107212585435160) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564823) (lf 8412553052910864777244) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424664121374) (lf 140754065293392) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8523833403) (lf 999883785980379162) (lf 8523833403) (lf 8523833403))) (node (node (lf 12819112095) (lf 878300894658461736) (lf 12819112095) (lf 12819112095)) (node (lf 8523341871) (lf 1080969475765305396) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563847118798886) (lf 96766150443016) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 14167680482238421270592) (lf 130852622024736) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 6198790635083801870468) (lf 3309873) (lf 8191345269503022563398) (lf 6198790635083801870468)) (node (lf 15637749927) (lf 1135023667417153620) (lf 15637749927) (lf 15637749927)) (node (lf 1053962173398220994) (lf 81369229582356) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1957999) (lf 9395798028) (lf 1957999) (lf 1957999))) (node (node (lf 99516339658901) (lf 3359079) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524493969) (lf 131954281414720) (lf 97318524493969) (lf 97318524493969)) (node (lf 8255168603) (lf 127555362160708) (lf 8255168603) (lf 8255168603)) (node (lf 8389599349) (lf 9932668948) (lf 8389599349) (lf 8389599349))) (node (node (lf 981886983952621714) (lf 16107307019) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416622761) (lf 8265096193911231774748) (lf 12416622761) (lf 12416622761)) (node (lf 53332690051105) (lf 1112516666074136668) (lf 53332690051105) (lf 53332690051105)) (node (lf 8658067565) (lf 1071941381092147226) (lf 8658067565) (lf 8658067565))) (node (node (lf 10625612834976808796184) (lf 1008913530458210348) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8657575985) (lf 131956832010342) (lf 8657575985) (lf 8657575985)) (node (lf 57731273498665) (lf 8117459179931387346952) (lf 57731273498665) (lf 57731273498665)) (node (lf 141303956250849) (lf 1044931877553078320) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 1597587) (lf 3178761) (lf 108857020432452) (lf 1597587)) (node (lf 123708011454621) (lf 1008913530995081268) (lf 123708011454621) (lf 123708011454621)) (node (lf 581699) (lf 98415418048520) (lf 581699) (lf 581699)) (node (lf 136905372803273) (lf 8781650052977196253192) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10671497351) (lf 3522881) (lf 1062970465587003472) (lf 10671497351)) (node (lf 128655344124076) (lf 131956831969382) (lf 128655344124076) (lf 128655344124076)) (node (lf 22549241934) (lf 1112485875721568288) (lf 22549241934) (lf 22549241934)) (node (lf 9372026984762366017742) (lf 1071933684510752780) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14429642899) (lf 3391859) (lf 14429642899) (lf 14429642899)) (node (lf 483379) (lf 1144052853481914492) (lf 483379) (lf 483379)) (node (lf 12839366271999406669852) (lf 1112519963132674118) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023543) (lf 120956211920916) (lf 2023543) (lf 2023543))) (node (node (lf 6241361941) (lf 878294296783290396) (lf 6241361941) (lf 6241361941)) (node (lf 8389140539) (lf 1144046257217454108) (lf 8389140539) (lf 8389140539)) (node (lf 6913040483) (lf 9445363544462503018504) (lf 6913040483) (lf 6913040483)) (node (lf 115457138711704186634747966) (lf 891800691847757856) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 2617319431) (lf 3375385) (lf 15570108484) (lf 2617319431)) (node (lf 15369412741) (lf 1135014320964337722) (lf 15369412741) (lf 15369412741)) (node (lf 127008023060679) (lf 1112477078286237708) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846266603) (lf 5903651734897633214476) (lf 16846266603) (lf 16846266603))) (node (node (lf 11879587985) (lf 3342667) (lf 140752253354076) (lf 11879587985)) (node (lf 130304007577741) (lf 864776900026302492) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544200348022960848916) (lf 1112518861070893088) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9445818464107210014896) (lf 9445777877827245113356) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 88520954929289) (lf 3416479) (lf 88520954929289) (lf 88520954929289)) (node (lf 417815) (lf 900812294920142876) (lf 417815) (lf 417815)) (node (lf 53332690034775) (lf 135805256138832) (lf 53332690034775) (lf 53332690034775)) (node (lf 136905641238713) (lf 8117288053041151606810) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 990879889489035404) (lf 878297595452440606) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11658900736126495391788) (lf 1080969475228434476) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 15638241507) (lf 8707556831907562078216) (lf 15638241507) (lf 15638241507)) (node (lf 2105473) (lf 9445624766435030515744) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1188972292462395396) (lf 3326241) (lf 990900775847329862) (lf 1188972292462395396)) (node (lf 15503515783) (lf 123158725681248) (lf 15503515783) (lf 15503515783)) (node (lf 876635) (lf 1044933529236733964) (lf 876635) (lf 876635)) (node (lf 139104396091621) (lf 8191075021639542636556) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46730922074131) (lf 3293533) (lf 8781695136252470034526) (lf 46730922074131)) (node (lf 16040583343) (lf 837761899331797032) (lf 16040583343) (lf 16040583343)) (node (lf 118211661586583) (lf 108863664209988) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007267) (lf 8560009907512451268628) (lf 2007267) (lf 2007267))) (node (node (lf 85232590957988797898440714) (lf 107213927612460) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9076653869361316282518) (lf 7822284264148849655836) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862815) (lf 15570108467) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980599003) (lf 891797393983979546) (lf 16980599003) (lf 16980599003))) (node (node (lf 14966579355) (lf 1026927928699289640) (lf 14966579355) (lf 14966579355)) (node (lf 12953575583) (lf 1080987068354265146) (lf 12953575583) (lf 12953575583)) (node (lf 128108608643271) (lf 8781442887394336833544) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304359002305) (lf 8707854082677108604960) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 7379454317793767399558) (lf 3359031) (lf 9445723866517553774662) (lf 7379454317793767399558)) (node (lf 12416589993) (lf 131955758227542) (lf 12416589993) (lf 12416589993)) (node (lf 129757137707148) (lf 1044916484390150164) (lf 129757137707148) (lf 129757137707148)) (node (lf 13503584176538450182190) (lf 1062926485121695756) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 117110136348821) (lf 3506535) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030849681) (lf 123158725263456) (lf 132503030849681) (lf 132503030849681)) (node (lf 14967087323) (lf 135805658841156) (lf 14967087323) (lf 14967087323)) (node (lf 8389566565) (lf 1062930883168206868) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214830107) (lf 138551552508028) (lf 2214830107) (lf 2214830107)) (node (lf 12953526425) (lf 9371900838335818137628) (lf 12953526425) (lf 12953526425)) (node (lf 70925010313297) (lf 1112519964609069148) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224768237) (lf 127553684439066) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10625756967207516209176) (lf 1116999921515298860) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 96718788228421268019740704) (lf 1117024664016584800) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1621353597059760168) (lf 9445624753240890982408) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 9482770506747171700960) (lf 108863462883376) (lf 9482770506747171700960) (lf 9482770506747171700960)))))) (node (node (node (node (node (lf 548869) (lf 9482761497348356702400) (lf 999895880608383024) (lf 548869)) (node (lf 88521357598865) (lf 109964250431534) (lf 88521357598865) (lf 88521357598865)) (node (lf 141300197695665) (lf 1117024664419237990) (lf 141300197695665) (lf 141300197695665)) (node (lf 136905372803303) (lf 1071931485487497224) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1206980094170578948) (lf 3522871) (lf 8781713137456840015942) (lf 1206980094170578948)) (node (lf 15637749897) (lf 131956428505099) (lf 15637749897) (lf 15637749897)) (node (lf 6375989319) (lf 792718200235491354) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735787) (lf 8117459182130410602508) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7822230220957683957892) (lf 3195245) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607917) (lf 1008923973939626070) (lf 132504104607917) (lf 132504104607917)) (node (lf 16846151899) (lf 13289021510) (lf 16846151899) (lf 16846151899)) (node (lf 16980582645) (lf 8191246162823429537812) (lf 16980582645) (lf 16980582645))) (node (node (lf 1946378253) (lf 878300893584719896) (lf 1946378253) (lf 1946378253)) (node (lf 1531963) (lf 9150593952646429409308) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695200) (lf 5682227753418909384712) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224653533) (lf 8560280126788628873242) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4630585349) (lf 3326217) (lf 1062958370958917700) (lf 4630585349)) (node (lf 8264866511433774596240) (lf 1135014320561684532) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1459221260487139394) (lf 990866690986631176) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8855486620552901755048) (lf 5903624713299868942348) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13892837511) (lf 3260741) (lf 1071978764487606352) (lf 13892837511)) (node (lf 7315267629) (lf 138554572824700) (lf 7315267629) (lf 7315267629)) (node (lf 14698602707) (lf 98417028759584) (lf 14698602707) (lf 14698602707)) (node (lf 9372022478413690945710) (lf 129751768203276) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 18143619768341) (lf 3375481) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466515) (lf 9371954879332323426328) (lf 1466515) (lf 1466515)) (node (lf 123709890863261) (lf 1466448) (lf 123709890863261) (lf 123709890863261)) (node (lf 2040055) (lf 8191345242015231868948) (lf 2040055) (lf 2040055))) (node (node (lf 86322065875085) (lf 878307490923020316) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389091357) (lf 8264916051025648255006) (lf 8389091357) (lf 8389091357)) (node (lf 1053968771944571074) (lf 7305577260705321746440) (lf 1053968771944571074) (lf 1053968771944571074)) (node (lf 141304358985951) (lf 1044923081460056096) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 10134560903) (lf 3162395) (lf 1044956066809086020) (lf 10134560903)) (node (lf 125356406571140) (lf 1008913531800387648) (lf 125356406571140) (lf 125356406571140)) (node (lf 128106595147913) (lf 98415686582284) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925347) (lf 8117261023746805940236) (lf 1925347) (lf 1925347))) (node (node (lf 1204243) (lf 3293521) (lf 130857453863016) (lf 1204243)) (node (lf 1360147564766552102) (lf 131951865495580) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 134155184283858) (lf 891809487940640816) (lf 134155184283858) (lf 134155184283858)) (node (lf 974965) (lf 7305604288900155785236) (lf 974965) (lf 974965))) (node (node (lf 6789122479188201341064) (lf 3473791) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515687) (lf 9150341751067296202780) (lf 1515687) (lf 1515687)) (node (lf 69825498701903) (lf 130849266335795) (lf 69825498701903) (lf 69825498701903)) (node (lf 1121531563521933496) (lf 8117360110635189665818) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 52228882915351) (lf 963877533244899358) (lf 52228882915351) (lf 52228882915351)) (node (lf 4362592315) (lf 1080987067414741036) (lf 4362592315) (lf 4362592315)) (node (lf 16443613413) (lf 87970057289736) (lf 16443613413) (lf 16443613413)) (node (lf 70927023808577) (lf 1062937480238071840) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 110511187370119) (lf 3457321) (lf 1153030364848586822) (lf 110511187370119)) (node (lf 57727649128457) (lf 138551888470140) (lf 57727649128457) (lf 57727649128457)) (node (lf 1925325) (lf 1071955127001006092) (lf 1925325) (lf 1925325)) (node (lf 139104127590573) (lf 792710504794947596) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83417800140907063963435012) (lf 3440993) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1369121227842879528) (lf 131953476108340) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1108007568553853078) (lf 1466436) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056403) (lf 8117360107336654782484) (lf 2056403) (lf 2056403))) (node (node (lf 102814874558611) (lf 13422952459) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362543145) (lf 954873082634993692) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918371161194654) (lf 16577822828) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16846119099) (lf 8781541976481743814682) (lf 16846119099) (lf 16846119099))) (node (node (lf 53328528793629) (lf 1144021519011135528) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819226783) (lf 1080987068756918336) (lf 12819226783) (lf 12819226783)) (node (lf 9076870068535266394310) (lf 999873890375729160) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304358772929) (lf 9445777888822361391136) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 129754184122416) (lf 548883)) (node (lf 123705863954577) (lf 131954482987054) (lf 123705863954577) (lf 123705863954577)) (node (lf 1153027620231119024) (lf 630578722608611336) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 128108608430249) (lf 129751499767816) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 86321394720901) (lf 3178813) (lf 14898937936) (lf 86321394720901)) (node (lf 128105521160329) (lf 1135030264486920288) (lf 128105521160329) (lf 128105521160329)) (node (lf 16040714439) (lf 990876586591281178) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735759) (lf 8781541968785162420236) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2080563219) (lf 3342701) (lf 2080563219) (lf 2080563219)) (node (lf 132503030800529) (lf 1144037460319125600) (lf 132503030800529) (lf 132503030800529)) (node (lf 9224371956933029675162) (lf 1062958370958917683) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549861) (lf 9932767252) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214830101) (lf 954870333587488792) (lf 2214830101) (lf 2214830101)) (node (lf 12819325083) (lf 1080989265364287516) (lf 12819325083) (lf 12819325083)) (node (lf 141302345490593) (lf 630578719991365640) (lf 141302345490593) (lf 141302345490593)) (node (lf 1153060609606975708) (lf 792721499911225376) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 9463472261) (lf 3260685) (lf 122052099571780) (lf 9463472261)) (node (lf 8265006124671490523280) (lf 954870335869190202) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1630279) (lf 666609714087493644) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 666609716033650700) (lf 1925227) (lf 1925227))) (node (node (lf 113261375897744) (lf 3211591) (lf 1071986461069115472) (lf 113261375897744)) (node (lf 11879686285) (lf 1144052856904466556) (lf 11879686285) (lf 11879686285)) (node (lf 1744981) (lf 12013797408) (lf 1744981) (lf 1744981)) (node (lf 141303419363561) (lf 8560280119092047478796) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 31338296188949) (lf 3473785) (lf 31338296188949) (lf 31338296188949)) (node (lf 16443187381) (lf 7895918118056491204636) (lf 16443187381) (lf 16443187381)) (node (lf 9298167940976811344076) (lf 120958292295760) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2039929) (lf 9445732846229017837588) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682645) (lf 1008913529384468508) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362444829) (lf 131954818400286) (lf 4362444829) (lf 4362444829)) (node (lf 64328745951333) (lf 8781316786604770230280) (lf 64328745951333) (lf 64328745951333)) (node (lf 140204578824415) (lf 891800692518862880) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1368199) (lf 3326235) (lf 1062971565098647620) (lf 1368199)) (node (lf 6912532515) (lf 131954483134528) (lf 6912532515) (lf 6912532515)) (node (lf 127556839325832) (lf 12013633548) (lf 127556839325832) (lf 127556839325832)) (node (lf 68726792429613) (lf 8781343810401557757964) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10134659219) (lf 3490133) (lf 140753461313646) (lf 10134659219)) (node (lf 11879702695) (lf 837756401773658142) (lf 11879702695) (lf 11879702695)) (node (lf 134155184283796) (lf 16577331248) (lf 134155184283796) (lf 134155184283796)) (node (lf 1007699) (lf 8707556838504631844884) (lf 1007699) (lf 1007699))) (node (node (lf 828750302635278472) (lf 107214463729675) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1466535) (lf 7084360458003596869660) (lf 1466535) (lf 1466535)) (node (lf 69825364418591) (lf 140746078945331) (lf 69825364418591) (lf 69825364418591)) (node (lf 8389615723) (lf 84667764604954) (lf 8389615723) (lf 8389615723))) (node (node (lf 10805829787) (lf 1135014319085289502) (lf 10805829787) (lf 10805829787)) (node (lf 4228341807) (lf 1035937877135769646) (lf 4228341807) (lf 4228341807)) (node (lf 61029942616135) (lf 8781370829800298774536) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926889394241) (lf 122056528871456) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 110511187435657) (lf 3211569) (lf 129755660517446) (lf 110511187435657)) (node (lf 89464347826477860678582280) (lf 1035944475614822484) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1794243) (lf 792714901700608020) (lf 1794243) (lf 1794243)) (node (lf 9298240007368015970476) (lf 8781442889593360089100) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 99516071190675) (lf 3391845) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783085) (lf 1116994971833925690) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241869907) (lf 120958292295748) (lf 6241869907) (lf 6241869907)) (node (lf 1728691) (lf 8781442893991406600212) (lf 1728691) (lf 1728691))) (node (node (lf 981871590655615122) (lf 123158389719136) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120639529) (lf 131954818383900) (lf 8120639529) (lf 8120639529)) (node (lf 1843297) (lf 17181335680) (lf 1843297) (lf 1843297)) (node (lf 68727732019293) (lf 999883785980477466) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 53328528777241) (lf 109962705862667) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592305) (lf 131955758268502) (lf 4362592305) (lf 4362592305)) (node (lf 9076870067985174806694) (lf 1152996279988027400) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304224686305) (lf 11811717168) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1597573) (lf 3358983) (lf 8781641067768174051376) (lf 1597573)) (node (lf 123705863938201) (lf 878307492533633076) (lf 123705863938201) (lf 123705863938201)) (node (lf 1153027619828400288) (lf 1112470480947937288) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 136904835899593) (lf 8707854069482969071624) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918828891648401540) (lf 3326269) (lf 17180917840) (lf 918828891648401540)) (node (lf 15772115117) (lf 1117018065000661092) (lf 15772115117) (lf 15772115117)) (node (lf 1958095) (lf 1071941381091909658) (lf 1958095) (lf 1958095)) (node (lf 131407411994799) (lf 999876089399083020) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10268893319) (lf 3342703) (lf 10268893319) (lf 10268893319)) (node (lf 8855301943827497320592) (lf 136355549151352) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332555767837) (lf 1071965570347876403) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443547829) (lf 1062930883168305172) (lf 16443547829) (lf 16443547829))) (node (node (lf 6241394717) (lf 1116999920173121560) (lf 6241394717) (lf 6241394717)) (node (lf 4362559541) (lf 9150620974244193681436) (lf 4362559541) (lf 4362559541)) (node (lf 1153045214564941984) (lf 8559919828922833928200) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2089087) (lf 8191147090228696973344) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1155205) (lf 3227925) (lf 140746078945348) (lf 1155205)) (node (lf 15369347241) (lf 1035935129162006586) (lf 15369347241) (lf 15369347241)) (node (lf 12027736546106338197510) (lf 720652909616037900) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8255299691) (lf 8559955859918876213260) (lf 8255299691) (lf 8255299691))) (node (node (lf 11879456909) (lf 3195211) (lf 127558113624156) (lf 11879456909)) (node (lf 15906218125) (lf 756690508969213980) (lf 15906218125) (lf 15906218125)) (node (lf 51132995510293) (lf 999897534305124384) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507057856689) (lf 8781650055176219508748) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10330428896601853558792) (lf 3219847) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516153) (lf 9150296715071022415900) (lf 516153) (lf 516153)) (node (lf 9298154428528259072156) (lf 122053777408080) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 13872496543863466164280) (lf 7305631313796454940698) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 990879889489084564) (lf 1116999920441557020) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8389042205) (lf 1080989266169593896) (lf 8389042205) (lf 8389042205)) (node (lf 13134604257418583777378) (lf 84671522357256) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 9445881521099733975230) (lf 8560181050895361425440) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1122313) (lf 3211553) (lf 1071984262045827140) (lf 1122313)) (node (lf 15503532199) (lf 116561655914580) (lf 15503532199) (lf 15503532199)) (node (lf 745551) (lf 999897532962947084) (lf 745551) (lf 745551)) (node (lf 13429788191944845590572) (lf 720652911562194956) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14161240211) (lf 3490135) (lf 8707908158857985982556) (lf 14161240211)) (node (lf 1564847) (lf 1116979578671136798) (lf 1564847) (lf 1564847)) (node (lf 12618104422856248672278) (lf 1071953475719815216) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 111830139851395718072385586) (lf 720657309608706068) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85231410240267290920763402) (lf 107212853870620) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 2023615) (lf 1080966175619760156) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424395685918) (lf 16577691740) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 114248139091603012690067514) (lf 1044919782925172762) (lf 114248139091603012690067514) (lf 114248139091603012690067514))) (node (node (lf 14966595743) (lf 878304193193394216) (lf 14966595743) (lf 14966595743)) (node (lf 8523341855) (lf 1144046258828066868) (lf 8523341855) (lf 8523341855)) (node (lf 108203214755541699262988326) (lf 8117360100739585015816) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304359002361) (lf 140748226822176) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 7379382255801213173892) (lf 3326257) (lf 8560280150977884684358) (lf 7379382255801213173892)) (node (lf 97318121824393) (lf 1144030866671910996) (lf 97318121824393) (lf 97318121824393)) (node (lf 15906611405) (lf 98416223453204) (lf 15906611405) (lf 15906611405)) (node (lf 69826438324327) (lf 990868890010025996) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117108525703317) (lf 3408231) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030849705) (lf 1116998270368809024) (lf 132503030849705) (lf 132503030849705)) (node (lf 6376087579) (lf 135805256138820) (lf 6376087579) (lf 6376087579)) (node (lf 8121131109) (lf 990873288056537108) (lf 8121131109) (lf 8121131109))) (node (node (lf 1286173) (lf 16107307075) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 8412670146501176623132) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329681) (lf 1062970465587003443) (lf 70925010329681) (lf 70925010329681)) (node (lf 8658067549) (lf 1153006175592775706) (lf 8658067549) (lf 8658067549))) (node (node (lf 10625756950164884652056) (lf 1035935128222482476) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8657575969) (lf 136355549610104) (lf 8657575969) (lf 8657575969)) (node (lf 66527500754985) (lf 8191246156226359771144) (lf 66527500754985) (lf 66527500754985)) (node (lf 141303956250817) (lf 1062946276330995760) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 106662426886276) (lf 3211529) (lf 13288128580) (lf 106662426886276)) (node (lf 106113677861009) (lf 1026927929504596020) (lf 106113677861009) (lf 106113677861009)) (node (lf 1630403) (lf 74774777200648) (lf 1630403) (lf 1630403)) (node (lf 136905372803241) (lf 8781695088973470040072) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11745239175) (lf 3547567) (lf 1071977664975962192) (lf 11745239175)) (node (lf 15704998060) (lf 1117019164512288870) (lf 15704998060) (lf 15704998060)) (node (lf 184724396580942) (lf 98417028661280) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762366017710) (lf 1152998479011381260) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10671546503) (lf 3424627) (lf 10671546503) (lf 10671546503)) (node (lf 417827) (lf 7084252369413516525592) (lf 417827) (lf 417827)) (node (lf 12839492374438441861148) (lf 1153030368271532102) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 991351) (lf 127553281785876) (lf 991351) (lf 991351))) (node (node (lf 6241361933) (lf 878296495806578716) (lf 6241361933) (lf 6241361933)) (node (lf 3959857197) (lf 9298275991627431346204) (lf 3959857197) (lf 3959857197)) (node (lf 7181475939) (lf 5682263782215928414216) (lf 7181475939) (lf 7181475939)) (node (lf 115457138711704186634616894) (lf 87966299488288) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4764803079) (lf 3408153) (lf 15838576708) (lf 4764803079)) (node (lf 98967590600836) (lf 1144021520219095098) (lf 98967590600836) (lf 98967590600836)) (node (lf 127007083520135) (lf 1112485874379390988) (lf 127007083520135) (lf 127007083520135)) (node (lf 1941739) (lf 693631312992616460) (lf 1941739) (lf 1941739))) (node (node (lf 88520417976457) (lf 3178833) (lf 127558247841886) (lf 88520417976457)) (node (lf 15906218125) (lf 109961632940060) (lf 15906218125) (lf 15906218125)) (node (lf 12544308438262509879316) (lf 1071944679626792992) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1085498367919587504) (lf 8781713105571002810380) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 88520954912905) (lf 3359103) (lf 88520954912905) (lf 88520954912905)) (node (lf 516119) (lf 8264898035527627112476) (lf 516119) (lf 516119)) (node (lf 69825498701915) (lf 129749620490291) (lf 69825498701915) (lf 69825498701915)) (node (lf 141303956185273) (lf 8560009910810986151962) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1302559) (lf 878300893987373086) (lf 1302559) (lf 1302559)) (node (lf 11658900736126495326236) (lf 9298023798844391161900) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 15906676963) (lf 6493974564656153624584) (lf 15906676963) (lf 15906676963)) (node (lf 70927023841401) (lf 10738073632) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1188972293469052934) (lf 3457315) (lf 999907975236288582) (lf 1188972293469052934)) (node (lf 1035923583082487942) (lf 125357748936804) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12175328519692063621130) (lf 1112516660705427468) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 132507057823949) (lf 8560009903114404757516) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 29139004497941) (lf 3342685) (lf 8781713150650979549278) (lf 29139004497941)) (node (lf 1450033) (lf 109962438246440) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 135802974158916) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007251) (lf 792714902841458708) (lf 2007251) (lf 2007251))) (node (node (lf 85232590957989897410068490) (lf 107214061830190) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362543157) (lf 7896071240443822080028) (lf 4362543157) (lf 4362543157)) (node (lf 122610245099679) (lf 15570722920) (lf 122610245099679) (lf 122610245099679)) (node (lf 16980598971) (lf 8117459189826991996954) (lf 16980598971) (lf 16980598971))) (node (node (lf 14966579351) (lf 1035935127954047016) (lf 14966579351) (lf 14966579351)) (node (lf 17114341567) (lf 1008916280579457088) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777095) (lf 891787497708224520) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304358969585) (lf 8781641058972081029152) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 7379454317793767399556) (lf 3408183) (lf 8707863110767084290118) (lf 7379454317793767399556)) (node (lf 11879653513) (lf 1135024766928781398) (lf 11879653513) (lf 11879653513)) (node (lf 1695823) (lf 1112519959777230868) (lf 1695823) (lf 1695823)) (node (lf 13503516619794991923246) (lf 1071933684510654476) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6641530511650192507012) (lf 3539303) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751766697) (lf 126457260146790) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832853203) (lf 108857020432435) (lf 14832853203) (lf 14832853203)) (node (lf 8389566549) (lf 1071938082557165588) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129505521691) (lf 139651064135806) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711688377) (lf 8265105201110486532124) (lf 16711688377) (lf 16711688377)) (node (lf 53332555735073) (lf 1153042459476590643) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224768221) (lf 129752707727386) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88521357631641) (lf 1135014320024813612) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115691323553) (lf 1135039062526099552) (lf 106115691323553) (lf 106115691323553)) (node (lf 132506789404901) (lf 9127460872) (lf 132506789404901) (lf 132506789404901)) (node (lf 9482770506747171700928) (lf 8117459201921619902512) (lf 9482770506747171700928) (lf 9482770506747171700928)))))))
set_option maxRecDepth 524288 in
private def p37542 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48e62328461246f1cb43948562a467119c16a829aa447116c22b8463242d47d6141807a9203240421551ef810e20a44158935126e211c40f815900160172896d1f5246647bc2418459225a160c911903aa46b02f4918c2d30159488e91180512461488e9119038a46311847d0903f03ae02ac05880bd01720b047f792311bc544b689690428e7b1cf437851f5a25a47d2919c481203d48c61548023011220c4471890d10ea19543e782e8a45f008c02e522d9f72484472a522b83ae077479b522982f6479406491b29097244c42552279ce2409c2339226a44315fc85d512da3f212142b7846508c248842b487a92081043e0ad815d021e44b40e45221a44247bc8fc848508b6115c23381bf03ae07749148fab1f523cd40c39226a45348848f7848508b6115c23390411ea240fc0bd92278556022c4148935244b211c0ad838705b20a82910d221244711e473a5221a3f215bc232846123e21ea42b481d7243f40e490ec57f1f41486e3d48568a433119c23086af0bbe1a7290bc159018e007a8dbc905121a24d44718847106246da90ad209011148463bc9210a4270b4c14d52118556067c87ac65521ea022a46ec6550ad62372907c40308120d72906c46324170c9c00f5209a1ea1952903d1e121d9481685a857f1f9d480e241906aa237008c133911aa4030b6405851ff824a07cc03d91fd84c20bb28fdc76b0ca947e6241903aa3ef0b6405651ef8902120c242847b08ee47dc8f791f920a241148118e7900a21aac2bf8b011f4a0b6487681cf04023d540c48b6ea3f347dc8f7856f08ce119423091f10d561ea4580856901421a8a8fbc477207247d62be9042a3df120c8f7903aa3e7238c43a51ef88ee12042b7846708ca11848f791f10d561ea42b4869d087a40840eb857f1f3947c62429040a3df11dc242856f08ca11842b285630f52412c2bf81d71f5547b60eb8564a3d7232446f849b08ae14728d7c02b235d47a600a847b0135479e147814300f5443623b910ca3cb0204014818d010d478e03c80770702052a8f0c1d303aa0d728efc24d21c147762bf84a08ad7238c48645678ad611ac2b3468f8d1e1a1c23a51db823a138a8b1c72907ca458a3dbc7290f6d47663af878ca3af0c8c07a8377066547562c68534917b22f422f51d3914623028e8c02b0112473e24d91cd9066226446451cb87be103a267c727099d208649288208e931c9c3a45189a31224fa8e4c937120d44163939104a38f0e1488251c18c3e47028e2c3df0fca10528e1c941127d470639383830e8546fe10e8412a37b086420951bb819205628dcd1a9011146de043800502b1228e49b88a2a36b44e421551b382b246c687b8828a35f46ac04344cf8c46133a8d6c4a509c946ae21491a99066226445551a7925a21ea444c941111146960c48ec48c17182c8d051a386ea0a428d0c2570bd54576393838322b9467e39386190e854676393915ca3371c9c1c187070c3e1d0a8bbc70f22ed46661bd83df061a103a8cbc0fb0a61465638f86f921e61cdc468d18911a144b61a0912d10a5464e0ce8e46a3231ca43ac87b2a31f24f4465518da30204da8c5c32306e61c4c199487d86821cdc43e91899282249a137c36f0e3e09ba433c91910cd461e1b98244a30b198c3c85183925a24aa8c0c813126145fe30986c4a2fb1d643c6426f84de1cdc8bdc867123224ba8bcc32306e60cca8bbc65d0f1945d643c8928a2e70c243625171926e215a44ec7130f1d205640a889ca2df168c2e44841925a21028b6c8d511f7246447d516b8e4e1c248b283470e8545a6393870d06f21d0a48dc93d107d206640c891b0dad459e43c883ea2cb168c2f54879927a21e28b1c7650f6d458640c887d068123d64a088f4a2bf096c34685eca2bb1c1c3a1515b8dd20d72421c7590de1204e4098842a2b30c9439487650de1455e47a894110c545564a088d0a2a71d643da51518c7e0a6a8a7c42901d2229c8a6c91310711e56281816e8f231e5436d8790882f1cb408c84a509c505463888792829305441a481488827105c1a28412a29707448a4c0d102dd451e38a85c8a28b1f9c1ef87b6a2870e041485141835a44fe01a8094a27b0df4104814e880f101c200835c920322a42fe88119022240289dc2bf08f600dc04b5139921244de49288a4a26b0d4c207513388f200d40d98094a2630dfc3a4512f90d644b649688808887107c221512b8e4e133e1c187488993132436f84cea2531b6c37384c6a24f0ae404b512584ae17b2891c3830e8d44861c28748a23f096c2d185e8a23b04842b083eb09c61b9c3db511b81120b9c88cc82b126e21ba88bc2cd0d41445620d85b1004e10aa407c089105a203c452842aa22716c43295111905e443e48988daa21b18fc23a510b8c7211d2884c2b70cd902260408088a20f00fc02e51058e0e1d12881c2cb015944061be8414a1ff135c36b88d321fb24f448e48ad926a22b287dc28700f11f6e1f587590fb543e609e835ca1ef24d442350f5921a238c41848e991d623a2879c4a309ad1f6e394855d0fb61eda878c72b04ae0d72877c3e50eca0e52876c497016143ae1e581ed07f943a61be821f029d439e394869b180f096c2f74bbb980e17d45dd50e584ae17a2145c11909c509e6145827906b9438e0298444a1c316742ea4235846a007a398c71f0e61) (ReplayFast.packedGroup 6 0x2c6622d845702f646da42cc7a909fa11e40d9858b0a62490c2b143898712480a420c2b30135176635787a50d450e2628281bf090a49cc22c81dd163221046d385d91f620e240be8f651ed219542c1929087130fcc22c83891eca3da432a8583121607e43d1c91310b10e261f9845b08b2115c1c48655120a241c49a8937108e21bc0ad82e9070e0b04363c64505660a721c4c3f30906121422d84572112344c687858303f2215c42d893711c621244488875129a056c0ac83c305d20bb43ea838907160324065824b04ca1e8c93f86c6908312149398505037e077458c924b07e62efc950817d10814a8623f84591eca36cc32a80450166241c056893705824a7e43782e8908311fc22c88410caa37e494ec045016647da435c93510d921061f9848508b6115c4828907121624d449b8913108e215c437889302b605640fa82e905da0f0c1c480c90196092c1b082c7026e21044354bbf8a0a06fc2429273177e4a6e0c9817d1c812efe22d8459177e390487a8f64977f11645df929788b6115c94ad28f1209492e28281bf163211fc22d84572496370c915804505b202b40598e5510e7061c8db45d996321ea4439929507e61214939847f08b24a5c32a9079250a17644379299926e236294bc645252d4a5628281bf1632116c22b924b24563ecc482818b251f24d4423928d82b621ee16c925c90e714140ee8da7090a49cc0df8b190f5211fc22d845908ae21ec32a924b1eca0fcc0be928510de21cc49b89131092224442c8159078607d406380c90652049478481b3006a03fa942c2e905da0b0413390830d5e496632286a290f711e43d4847f09fa162c2b1872d03be07740df8905120e242c49a89371226215c437889324a20fcc17482ed0496099443d817702fa063c29892431d8d21ee0fa83bf078604b4095831d079e1b1c496886b058d1b1e440887b06821b1c1955251908e1cb427e81df037e116c22b922b05b249740af815b019205dc76a85312487130c2724da780ae12149398b1908b6490c49b886f1b4e3ee474683f303260ba404582c11062238c44a925e9b4f116432a926712163954720891307e605f4690c89318470b6492f4b19890a41c22ecc4572529141624292731b4e120c23f845b08b2494493285d91bf237dc6fd8c231bfa49e42c787a91bea15a42b392110a0a363405a80ab162b013427245d9a4a21214939848308fe176492c907f2102499c74480b511f30b6405745d9890a120c9398da7251a0b7c23f8459211642246908791250a195405a8907015e2c6449b82c10d8a1a34348886f0be22c5458e82e905ce09342ec83cd0f4223e493fc92d12894966242927324a211fc2c79259016a02ac057804f009a0b0416c845b08b2115c68e90871a32483c32a822d045624144838909024a05dc0d681a3126a24dc4928f0b1ece211c43788370192009407382e9072e057292cc48508fe496493f89370f52207c2b48473251e3a34011929385b202c4351803b0d5e01741339082a51f11fc22c865524ce242449288a505b21a8c3578e8b222a39c2946c47f24da49fc942927520fe499c7445285a112499c748527fa10e499c747526d816a493c00980aaa4a312149398da7090611fc22c845724fe0214934925124da37e493c8655251a37d2928d2031f6212149398da708b2115c94292510caa242c48988db251e4a5483e528f88b2121493992510caa4a3c23f92930f5215a42399296a4a341e42bf9250a52f0fcc23f8457120e242c49b891310de236c17482ed0582099c35186af20ee4a562bf9262a527121493984590ade494432a9291920e24dc9305251a4a241e2947c48508b2115c843907b0caa4a362bf81972517242c887851ea50b3ec41f9848524e6369c93f847f08b211e427e92852116422432a8907126e21bc17482c1251302c400d92878c8a11d2942c47f09fa48f41f9845924ee1ea43d690871a321954483890b126e244c437889305d20bb416082610162004c027804d06ba4a0c194832d0786063c7855283856608fa940c4fd0ad149fe16f847f1f6a0fcc92c893710de0ba4160927d815e02c493dc0450189496622c89070caa496293ccdf71bf637f493ac4fd0f5249d27dac483090a11fc22d84591f7a3ed47dd922d0f523ecc93bc4fd24eb162c2b4527385460a9c843927185b249be322829aa4db39546e19269808a02cc0555263832e147a930c8c10941369e6d3845920de1954483893710de11fc93080b524c5498622c906f0caa241c49b88c11f62160c2504da788b241bc32a890d11c620c4483893710de11fc22d926924c249946c69215011648440c3802902ee37d46d98da724d703443ca5265808a02e40555261a4ca011493080b0a4d341bc742926780464852932c2df018a498e057926185820fd4174525f877e49761c3925b8c8a0a8292cce8d08fe116c4159243011601140c980ab01723ee292bc19301154946241907f24a205dc0c5819d1eca3c2492ac0d124a714240b7525188ae147c46d8913118a12825dfc65520dd2be62948bbf01222be2924c459249241fa927c479016a49360d88094a49711647dc9249854e1952923c56917ce491634786c0a48720ac48384590caa37e474692418046022291fd1f3118d485622c9214a47b1cb4394856ca477116c22a856f0a6a14cc89684af235d)) (q (ReplayFast.packedGroup 6 0x21cc84381d711f121ce1c48775162a12142c6923908ca11fc0eb9265015602bc2b485651a2e0064027804d07d221cc0bb81870332089c0b792a11d8d2c56242858d08ca369c1c4876b08fe115458a8e8d210e409c0eb802b24ea0224844883110660fd4471889910ea225445582e905da10a421582c104c212bc2d480b10a66004c0bb891a962b0e243ba84850b1a48e429d84651b4e1dac23f81d70172159493c8d17004621cc0448177076620c429988e3094a21d417482c1162a02c268bce9124363a3a439c47f090a14ec1c4877503ae49e46d3845b08b2022c41888e3121a21d444a86530b5221cc17482ed157b0b0413080b10026246e233824506524acc1dd48739b4e116c045882b126e207c4148935108e20cc44c88c908fe163423281d70ad20e243ba853b08ce1dac1f8839d07de246c058803b10e649d468f84a12476069487782a090e7008c439826300b9246e22d808b105224d442388331132232441888e310ea14ec16082e704c60b64439c48508ca079422d84571a2e346c0878f670942069491d45278a4e417a295c3730819149e82d906f0a4e0e243ba891b1e6e121427e8da707121dac23f845b08aa14ac55e83f30a0a20c441588e3126e21d442b82e9058221cc057491b87121dd424285271b4e1dac16f847f018a0114295891b157b13f46228e911d1e162c93a87a90a6a14bc0ee81df0ac6490c0da491b87e63cdc27e847f08b6115428288311056238c49b887510ae0ba416080b110e706fc0fc856f0a5e12bc8d7901e8a57121427e847f1f6a39547de8fbb245621cc2c587a91052158c49a92508a4f246c2338da707120b7c23f84590a4e3edc90190631d063ebc80e87750a0a0fcc833883111c6243443a865322260ba417685a920c20b0413086af0d462bd405687ab081a004c8c345279236369c23f845b08b2115c79b85271a0a418c7418faf01160fcc41888e3121a21d432982e905da16a41608261015e02b40df81e103ba077c009804f1eba091491492171e05149e79b84671b4e11fc22d8457090a149c7469087011623e441481bf03ba24d49128f648a4f0e243ba846708ca369c3b58527158e3a2c16f83f3157a104c3fd8ac324763a12293c527247214ac1c48775090a119c6d3847f08b23a2c1f98d1911f206fc0f081dd03be06d472086530b520b6405680190026013c90b8105024a07d442d88e310ea0bb41308244a42f0c8c7ce4d1988fe116c22c8e8f1a32022c41888e3121a21d432982e905da16a41608261015e02b40f081dd03be004c02781b5048a3e76196835c9d1712147da8fbb245606fc94b82d91f39246e82f84671b4e0e2423f845b08b23cdc48d90631d0640743ba92cf2446022c83388310f5249d447180a1121a1a8c88986af20c1246e16f8f371236031402284651b4e0e243b5847f08b63a2c7dc8e8d07e6022c91d88311056238c49b887510ae480617481f920cb0b040df80b09d17121416f8f37018a01146d383890eea488c90081bf014207747208033008a119c6d3847f08b23a2a48dc91b20bf480c82d4fb79ec64194245905e9ec712142419080923705dc16f80c5008a015c2888da7071211fc22d845708aa3d8c7dc8e8d204e0fcc0458831105220ac4718935126e21d4423885705d20bb416080b1037e07740fa81b51eca0db406d8159235e032c06686ff097e04dc465c91b11953d8e0bb82df018a119c6d392cf24460e243ba8177008a119c6d3847f08b248040df80a103ba06d472080311d1741cc3d48e8b0d463d3435791131ec53a2e22c846708c611fc22d84570f52489c35191130d5e3a2c0458829126a211c90b4f9d88fe11647ce8fbd22261ea47db86af0d45480623f9200a59f0b7c062804508fe116c22b84851d063ebc04583f3106220a4471893510ea211c17482c1016206fc0ee8f5d05420e1c0ad522385be0314022847f1f763a3c1f98505106220a4471893510ea211c17482c1016200cc0df81dd24463d9a966c4fd24ea45f42b452cb84ce0172964c12502014b1e2848170a437163c90d47b18f6215a2962d07f242241d2961c45b08b23a44844921120f937d622d84591b1a37e49088df49337266c10689a6908300dc42052c188461bc295fc2c125714af60928058a577421c95cc645256f0acc14d52b5926e244c322886f11260ba41df82c125670e1c15052a783464a9c04a4891926e2242958c37d08194abe2b9851ea55b0dec20752ab88b6115c482890d126a238c423883102b2001404652a9865a0412953c46502dd46ee22d845723754a9609f8076a51f022c94788289c83116c486929711c63904418808aa547116c22c90871d1e484483d52a182820d7437784e487130e2482d529b802647da8dbd1b70ca94a4692e815aa4ff11cc15052579eba3c0c935905ca49712bc2905249806e4a0a8dbc907121624dc489886f11260ba41df82c1070e0acc14c4f6183ba49aa79bcf6103ba4a6c79b81871ca93d860bb8f611caa4a6c0c78509229238b27b0c1770326067c0c381991f663cdc9358ed49e0f244c4494da7854e0a947464d13913220ca687c027085121ce22d81870115141622d9256871314140df8483090a116c22b838903ae073c84092491ec2241449a88471a1e21cc7444d0f88b6115c05a887b02b6062c0c1907522663c1a5dfc2d924b5) (q (ReplayFast.packedGroup 6 0x6fc0ee81df1e72216476b8183237510e622c82a71166195448688e310620e2421c8b19890e120474b85051f8510e61c482a708b222cc32a890d11c620c458c8907126e21bc240847f087249d43bf81bf03c2077478a83f30a0a0ba462382c1072a496a79bc45b08ae1414721817d237605641e181f51c5e031c194812502053c5672b8f39030e4aaa58cc48909023f242828e9c88730e24244848108722c62459c8b30ed60e244358f029e1b05dc0be85350a063dba435c479054e1224240847f09fa340429a852f1f9205dc0d981ab07e63c647ba80c9095e1224240886b1c0e3c2481a486b88fe49a468f81bf058246ec174886b108d3c260168455025a453a459c38911661dac244848116323c0e2438481211d2c6623f8d01212922ce3b584870902423c21cc2a70912120416f847f08b6116422b84550872395c74e8e7324ea37f40df81dd0d5e390c74c817d0b62444c4828909126a249442388a502b20014215443988ca122424082df08fe3c243d492751bfa158c0df81dd0d5e1344153848108b6116422b84551e063e7c7a7903107e6064c2828b19106220cc414865311c6226449a88751166211c17681590bea002c21c4f03854e116c22c84570056022441888e3121a21d444a8653222616a47e28f7107e6064c91482e905da3c5416082611e0537f63d48dfc9e130a9c16f847f08b6116422b8fc907e6064c282883111c6243443a88950ca60ba417685a90582098493e81bf03ba3dd49148f191e0700e448d4ec7805616c44074e8b822a478a743d29911813a0e0ee92549c83241c49b88c09bfb200c3fe837f081a078416e856908e61a8a6fac2c105d1340693a81df1a0137c616c8645054249f435181dd21dd20d640f8061926e20d202fc0610002017a6d3d1130b6246d268cc02b08b6115429a852f02ee12bc8d5808c9a2b045489e4d1181d6342e49288369a13460c4734d03908e24d44504cff8846191c23a485b8846007a1c4c38920b520e609691bb03ea149e423893510a90e26293838908fe1214241883919fe216c681876b016a075c05780ab009e013468487791a2a34448438d19211134260eb8d091a1641ec83e8d19a41e0b742c787a9100208b41c2835c99ff41d43bc907e90b70e2441c8d03090a49cc293847f1a3206fc67f8fb920f2421c84483f30afe065c3d482d910e6347c42d8df911c621d49424d1f808a02cc0564d19871220e4681848524e6149c23f926919fe3ee483c9087211237e41f987a91a32420c357847f1a370b6492c4d1984ce0bb491f91dc99ff1de483448398a4e0e243b5847f08f220e40d88cff1f6e345e92780b5253533fe27e91d4907320e49014b15808a00bc059807890e307f4464885d9132217241cc48524e6149c1c4876b107206fc0ee81df10e21dd484382d9257521c627e847905be11fc58a8d0108263ef468f8d231ed20fcc0be88711e1a06cc29b89a7098a130c67f847490e346ec423893510da215417681f504c2049409688711bf9340627e858b0f5214bc2b1872d235933fe32186410de12c5627e847921163eec7b3858b07e605f429a81b31e1646ec423893510da215417681f504c204940968dfb10e3011401780b300e920e61c4876b0a4e121493988390eea421c27e8870907313f441c887188f211fc16c9288907311fc242848324d249e427e847921163eec2c583f30a6a14bc0bb81b3035612bc7858f67025a032401280e9106e20e4492891310e2208c17482c1016200ec02d4527871211fc22d84591b4e149c67f8d01090a120c58a92a31a064b0c68b81d70f52341493284731bea008c044882b126e207c68c92112525346623f82d901621a8c01d86af259641da68bc45b08b24b12682c1d72435340e3ba877720f13406831877920b92c561c4852719fe369c16f847f08b6115c24292a3162a0fcc0c98505106220a441588e3126a24dc43a884710ae0ba4160920324fa06fc0ee88730afe4a447af4cff9d1a1de47434b1588b611649168fb290e70fcc0fc45279b4e0e2429388731a023edc90190631d061dd4833859119fe11cc58a901c99ff1dac22d84570a6a14bc0bb81af034a12bc67f4d019b4e1dac22d845709fa163429a852f02ee06bc0d284af1a023a0c67fcf0319fe3d72680c4851b4e116c22b8d010eea3a347848f6519ff022c01480c9105220b449a8925108e20dc67f4d0188fe075c93284fd0a76116c22b8d1724f2022c0118829105a24d44928847106e340c93a8f0d1a023da2681c45b08ae3c2c7b38d01819233fe0ae83a301d521ce2938da70712119c4398fb72406418c741901d0eea419c2c88b158eea419c0158d011a0a1dac23f8459011220c4471890d2226418435782d90d461a843d585e111f20d24026920691f3483c1ae873f100d21ce2938da7071221cc8318e830eea419c58a901d005634042c692390a7611fc0eb9265015602bc6f8804f009a0b04044920f106220a4416822b11c624d4492817710ea211c41b88f8962b40740158089106220a441688e3126a249443a8847106e163429d846508fe075c05c85691be22c5417483b311f12c56680846708ca0b040588019054243bc0d2816e91f3340c67f846503ca14443b5845b08ae0ba417383f1073a0fbc1d68263021e3d740d2853324ae05bc25780c701d521ce23f8485162a) (ReplayFast.packedGroup 6 0x10e6240843902ee05f40c781970b133db492a8f1088730fcc15384890902116421c83f3054e116484f8779236d10e621c85058caa242c4898d2088731de4240908c88630a9c0f383890912120422d845908ae3f047e487790caa2414483890b126a24dc4898847103e224c46d8431037e077479c818b251910c61c4848109123f240f38fc1087210c4611443982ee062c0ce8f3924aa3b5a218c389090212247e483f51f961ea41f783f11952079c7e082c7090e11fc22b85210a3e12bc2b7856908e6142428384310b12239c472892d128224ac49f87a117462e743f4879317421bcc39a443189023ce41f783f108fe49a46e2803f09123f246528ca9090e116c22b81b7006a10c41e0810f02ba0ca413180c7000a4af40824431870e0b6414e8091015d0b1e0f38389090e120422d8459058e0ef684c8e9724224292163c3890902079c16383f309120b7c23f8c49071212040f382c708620fcc244845908ae0a9c1de81bf03ba06e421c87790caa2414483890b121a24d449b891311c6211c42b889311b620c49258f36887334c46968e9510723db21dec389090212240f383bd05be11fc16c927c8863064c0cb8e94877b116c22c909f24223a72163c45b08b23f1c7e092111cad079e0f384390b320e2424090930712079c16384390d3215bc240843102fa0ef40ee8f6a877b063c0be8177054e0fcc27e83890912120423f8459247a1a1434a87750caa241c4858937122621bc4a588930faa1e5c2b683bd175a1e5406b80d509c90ef6282832910f60ef234acf1b24d63dda342cf7524d63c62218c38903ce0b1c21c82df08261a641f984fd08f21224240847f0d2a1f4c2ad886b134e2d8c5af847508621a145b0486b88f2120423f8529212e1dd45f58a5317ca11d4218868517d11f4e1f984fd05be104c23c923d0fa6269c5b18475248a1a24321856d0162013427286df094a1e3429b47d3854e0fcc84b877515f11a662408fbe8a0b00d417482c1016200640269243020d10e61c481e7090e12042c5908e858f15bc21c858b09020b7c23f886b07e61a6474d82a503260b1c2824699890212242b784390b1621ac1f982df08fe11641538699037e077465587750caa241c486893711c6215c418850510e605f47214699882649f434c8177032605f40c78e4324d638ba34cc2d90d2b42cc360877516c614a45f54439890e120416f847f1d2e42947e182a903260fcc58c82c7906220ac471893710ea215c17481f9058206fc93e41e7871210e44598479090e120422c81e7215242947e1877507ea0a9c32a890b1226224c163817702fa063c7868f6f1e26140c068853102e61c448ec42c7890e12242408c23214d079e45982df0826122424082c7215e3f1c1f981e70d1f0a8c93841e78902122485784fd08f211fc22d845703ce06fc0ee8f7302fa1a3c3b5887b077e056c87b888e8d1f05f42408489215e11e423f85350a5e06cc25790331e2e0324784929d1c09079e2b481e70d221a645278474858f13f4459847905be104c240847f08b2115415382c707e61a3c32a89071212242c49b8925122621bc45288930fa6077434a817702fa2eb42989133095e02cc7a78d0f1b691a56240869496cb12242408f7523763c6234ac3f308f20b7c23f86950d823d740d98b65134e14c423a87110c861e3234ac69515e91f4e16f8df503cf15a405780b10036491c92281e68d2b3c545de468f88f21224240847f0ed61dd429a852f216605dc0d981ab095e3c6c7bb903701923c2494e8e08858f0a9c27e88b305be104c244848108fe11647e58fc90eea0fd432a8905120e24244858935126e2494489884710de252c45288930d1e06fc0ee8f39090232a423c847f08aa0bb417482c1058e347c0bb8dc50a6212bc6878f9e8d1f13f423c92690ad237143cb87d30e5e13f42b482ed05d2098413382c11f8a02c400d84750d1e1a545f586250e1e4b32459c8b3090e120422c8e9721524294154877524122c62459c48909020b7c23f84fd10d60fcc4598c499a7e350c74d82a50a0a20c4471887505d20b0493e81bf03ba20e47b948b387e612242408459054e22cc0df81dd19561dd432a8905120e242c4868935126e244c471884710de224c418850505da0ba46248e4302fa0b1e125848908b6115c1df83c3063a0d841e7815901960b1a655ce9f1aa6353c41c8f7691670a9c1f982df0912120423f845924fa15a416088b30eea19544838937253d22ce8598d510d2237c2435c4591f8e3f2c72b82a70eea195448688e3106221ac0bb818703323ce47b08ed690d7116c045443987121224243848108fe10e469f8d41214a350c8578fc724ea06fc0f081dd1ee620e474d84791a021dfc42cc395177d20e60be83f308b6115c1528505106220a441588e3126a24dc43a884710ae0ba4176815902b607d412583cf01960db4163c341225e0b1a21cc389116610e47818459054e195448589131126241c49b886f10ae241449a88470912120423f84fd10d632ac41c87a924ea158c0ee81df0e5a21647aecbad07e60ba4160925e975b05f40c78ec890730fcc23f845b08ae0ba41608d1f1c0e00dc5d681bf03ba3dd40be883902b20f0c0fa8f19018e0ca409281b301fd2eb693b80af0fb21f745f381e7975a2ef40f38f1581222d8a655c489090211fc6558fc924ea)))) (q (q (ReplayFast.packedGroup 6 0x13c16a80b091b707f446cd17111b122ce316862b0b4617ba452c44b0c4d224e133805e911f207c415c937105521ee210847490ef0a8443ac32521dd21be5238a550f8a2942436c8db1226229a435c69124b5216642c8ead0316392242cc187033e3e1242ac1cf24d5211e3b187b690731de432a48378046099c044911905d920ce01191ee852b0a5423a47d3a2320ba23d6c5a904891eae16b835c8d8f01140188074872b0c941f183948d0b10341a481e289cb13940c9817d032e391a2c4c2d921d91396272819f031638f2272ce5b030e3cf221cc45908ae1de421c445b87ce0f8c92d4455864a0e52218c72d09c90ef61f982e88713192437841e785660a7a02cc1e707121224243848108fe016421883bd03ae073c8538f6f1a2e062c84c443183ce01641c48489090e120423f845b08b2115c1de81bf03ae073c85390a51ede345c34790990ef24a5432a43bd83ce016405a83890912120423f80af05b2425202cc1e70712121c240868500b206fc0eb81cf1ede1a3c74b818708b6115c94740598712079c3428487090211fc932805902ee10c41de8d8f030e06646da926b1b5110c62189099033e3a5a218c17708623a540c5819d1c864954717443182ee061c0cc819f0b110ef61de817708623a5c0c381991ede49ac78944318d8e11fc2c684fd24ea15a422a84308d8f05dc74d818703323dcc9358f1688ab1a3c23f84590eea1954933890f08aa1a5644c887688ab311c0bb868f05d20b04058801902de43bc5df443182ee3a7c0c381990d290ef623f926507ea0ef46c78e031c12067c93a8e00877b0ecc1fa868f08fe10c41de845524ce067c84e44559d2a3a7c0c58d050a12390a218ce9724ce42921dec47f24ea3a7c93390b080b311fc0f3926507121204342868f090e116c22c80591b1e380c70283bd242238021dec47f24ca116c22c92751c121dd487a405980b20e2424081e70d0a1a3c24383bd0862426474b90a50ef2499a218c38903ce01641de84810d0a1a3c23f845b08aa35046a2909d1d36022c41888e310ea225417482c10162013c026925f0eee42c4907843088ab0e240f38059077a1a1434784590d8e1204347847f0eea1de42188d2f2142100c68285090a0e21621dec4810d0a1a3c243847f08b60ef474b8d351a724294933808b0ed61dd441890a911c6164443a82e905da0b0413380b12146013c02686af241e200c3d588f8877b1204342868f08fe116c22a858d09fa49d41de8e9b0046022c418883311c6226443a889511560ba417682c104c202c4009925f0ed640cc2158d190b52246a1dec68f08b20ef4363c655120e4ad448543bd807e1204347847f08b611543b587751d3e008c0458831105640dc471893710ea225440f8d19101e017417485a91579016623f81e724ca0e2424086850d1e116c22c8059077a363c70092111c090ef61c481e70d0a1204347847f24ca0164243845b08b20ef41c481e70d0a1204347847f24ca01641f783f107ea0fb40f2848708b6115c21886c71a7e350c74d90b1004634140458509105220ac7b98935126e21ec423881f021e098c88346c783ce0e24240847f08b219544848925114a499c74f858f0f52341428387ad0f261c1c36388048f5b200c363c6af1d32445473944318902116c3b586c70ef23a6c85880230b1e1ea4045880310561abc49b843121551b1e240845b1d2a4284011858f0f52022c401882b0d5e24dc84d8431903e10c202cc3f5090e120423f80591c0649d4704405987de0fc41fa83ed090e120422d86c71d2e4294854926700461644045876b073a20a4415882d126a24dc4928847103e20dc02c8f6f034a140c2998795045212bc06380d1024a03a478940598902121c69b8d33007e079422d8457021e057413180c900b21f4c78946c7807e0fbc1f883f503ca121c240847f08b6115c22a858d09fa49d48588e9f1aa6353c933802301161dac1ce8833105220ac44c8935126e40dc4558847103e10a402e84af04c614cc08781a51eed1a1624484870902116c22c90af1d3a429c0eb9211213e1b1c0bb818703321a12363c4590902122485782a71d3a11fc24390a703ae49947038023011220c4471890d0ca616a44168925106e20ac49b881f105224d4423889510ea499c3ba90b308b6484484f92770f4e1eb427e858d0aca1dac6a68d490d8e0ba417682c104c202c4009804f009a091448d835d065e14bc67f84a50de11b1e24384890902429c2c6803f1a8e352c0f2845b08ae0fb41f8839d07de0eb4363810f02ba098c06480591e321f4e09281af04511b1e7ba81a50f2a08a434280c7024a039a282c283028601d221cd28b0ca910c61339106858f247436b41e787121224243848108b2079c1639099214e42947e18779032e0a9c1f98504858f0e24163848121250b1e16381e7071210e4218469981c607d221cc4390902077434c817d032e3db234cc43903ba06fc1f982a70902116434c87d30caa242c4898893077e0e1c16c86c68fa70fcc15382df08fe116c22b876b0eea1de48508f6d10f6056c423893510da21543e9909b0d5e37f42b781f88fa711fc17482ed0582099c68f8e008d330fcc15384890902116c22c8457213e3dd43bc8655120a241c4858935126e244c42388571126236c5b281590786148401a80c7065212bc082812503e9) (ReplayFast.packedGroup 6 0x18ec37851e788ee479a901c7870cdd47be06986f0a3db344c45e51e78cda19c43c386c2a3c717a437584e2a3bf3c3435051db8a1a0e4c0b951d584c201728e3c2b10cd946de1bc87449a0b034c25641099a0a0cca081c109002a040a8dac2b5048546ce280850308a946be920888f245d46b631f82b1053546ae1518088a343073c0584ec78a161bc218cc0bd1d8e0b4c48e81d503a6478413c84050631467e16c8da8a337167412685d50e06466647b88bb0b6d461e3c4887b8f0213fc43d86f0a2e3073c7db516b85760a046825165911e021a8afc19b096e24f28abc84511e5454e15b8096a24b0b64892514f88ee1e1c3345145896e10a289ec375066544c6414808ca25f201c40287590f75449605682010161448e1f287650f7544862d185e8a23f16dc4718884a23b1184236866ca1fb0b0417350f9815601341ae50f58c721aa433650f3859636a2877c4f302b94396276851ca1c7051487c50e1915642c66898086a15f22b445050ab915a10da853c6b70b8619b2852c2c11b51426e1f08454903b22b440e5027806e409a80ec28700e9248635789210f524072844c7a90ac5420e064818502b141ee3b38394a0ef03240ac5075850a090a831c0d9003d35166a2842aa0c3118404a505f806e41761598092a04f0abc049501d88e61a727dcc2c711ed3ede0d091489f6b1b9c2184f858922014416080b09eef066c014808c9eeb195422e851e9a37068468d4d478072351a7b9c9150cfd003e87b84f3001e056242fc85f12893dc687b84f302ba003e007887e9ed313cc064815c9ecf173c21b4f658046021a7b1c79709a2159a49dc4f712753d8615492409ebf0b4c057413b827605041ae45db8b7a176c2d34ec7817a0b4c6a9c497015d352e248805123ed34e624880510161346e068810096c3178412f42898bbe110a13bc27705120d724a6c49100a202aa4a0c04b083e34e2087c083021d240620d8900927b02048d7480f8056203a49dc0291a9524e62408b60926f120424e493588363b1a496c2a924cd24961568d528bb3190c2ec49238062479a490c49324351ec624987b0923f1c8c8ef49198e4643822ebc7230bad175639185d48853106c214442d883610b2213c41b084d10ae20d842a871b0c741c644d78e4a135a489c72521e51cd638f87348e731c7c39c47338e3e1cca39bc71f0e6d136639284d88f3f1c843cf47a18e421e823cec7210f39057e041815e82af020c0ab415d810605720adc08302b510ce20e8432886f107421b48f18be62fda0acc08302b10cae18d832a886b107421a40878102021a045c08101150236040808c90ab068442a48ef916a244a475c4971a3522d62408f62913f124c93a4817913e205a434c89f10d1211644f8844913324b445a485f925a217a405c92d1015225e44c8896909f2264427483b913220ea441c9371105004649b801091af23ac46b48cf91d6233a118c9190461238e48c88f0858f24f416348e1927a24ea45dc93d11dd222e49e888a80872504021475791c61d5a45cc8e3129922564718894901b249440648b1924a22c243fc93510fd202649a8808916f24d4470475792721d5a36bc9230dad22d648f86d6910b248436b445f9172117a441c8b708bd220645d845e90ff22d422f4341910a0d02430c8830681217e4408340903721fc1a0423190be08c240bc8610461010e40b80429017206c021401190160042406c80d00212026404801097cb106c2d8802717c93d7639391c69e9f1cac8d0460b8e56182a79ec4a923b53cde39491529e370e0c8cf4f158e56457a300c60122d53c3639591649e131f948cc4f038e52451274ec729223938f639391209c0f1c9c8984e038e4e448a700c72b223d37f63959124888b107c2224df1883e438a3d9c7290f651eee39487ba8f6b1ca43da44ad884212b23a3c7270e8d1d0e39387428e831c9c3a047b98e521ee206cc32701b11d16393874486670c8c19945eb8e5617aa603c72b180d17be39585ee8bcf1cac2f34dc58e5643922f4c72b0bd117b639585ec8883107c22045a78846169a145c72d0515138639684e089d31cb427444e38e5a138a273c72d09cd247624b891c9b6b1fa48cd4da9856a45426a9c0bd0596073c0578d4f88da0a6a6a6c0bd00a212448814d4b8102060406491b301193526156829a9a8f0d740a0832d01fd3516451881e9a870ab41214d41847e1c5c8bc44ff8a0213fa69fc5a9048534e6019801e9a6f0e4c3784d3588c211ac2984d33859e097a698c2cf06b9245647189149a5f0ab41204d21855a0b2c14c829b08da19241ca80ae9a331e643404d17892a13f42c691ec9a1f125c9184d058072090a680c75f053d32a60238ca899ff172c3134cab806609fc1214b6181022d825b2c0bf16c932a6024835c989311e49264c238c621a025f4d15704d52f962158bada272194a5b2c47903622d8e017809480ff00ac03f4b61804601fa413c899104d01fe03f849c96bf06943ca407f918220ac043407d80fa004c03f4b198c8a484a57cc7790a3d2af601f922e927f0d0436b90fd10fd24ae142835c923b013c16d80ac923707641ae44ff89fe1bc2489cfb7090e1224853428f851e0d72486c3851009221e1a0889f110d212649b884892170acc93849099212062c0cb8f3892133f040be8f6c920f191c15048f986ba)) (q (ReplayFast.packedGroup 6 0x4c2a9f0c06d0702051a9efc2070ac91ec63d885ee842701bc1098148a7bb11e442052ad86164ab297ed2fd00b54f6e1308b5ca7b3122421a53d784d64f568bd8736a357128c25f4bd3905646aa5a7c2f905352c865a78b2101c22f4a9e9d1cf010d2f4e06f8bd296432c8458f4b258bf2098c43e4b219642039459253d18b3a24fa9e7c17b26ad4f36028849108814f2e1be8410a793046421853c786aa0d140a753c58e6e4f0e45d8928a78345d419553bfa5d612729dec30508252d7601c8244969f2c7c5a780e316b94eee0cc8086a7730acc04b53b788f206c404c53b58df21cd29d9c5230e221e2a9d8c55d07d61ee29d7c0730c421142024c46f0066012400f4d45804e35149d253ad88962c029d5d25b10ea1a9a08bc1170226007a9d4c325177d4e9e8e9849aa74b009c02d53a3805602229d0c61704894e7e15a85c8a73b00b49cb48c5909623129cdc82b2733230424e53978b6210aa994c6ab26514e5615a829e8b7716ec27f5239805648e29c9c11d003d4e46019824491cb470c472538fa3a612729c6c02d08514d6e24e802d26b54b1637d92c4972b17dc5ca51b9805646e4214538b8e561ca434e5389830e022a9c3c03901fd4b9e174805923e64b9a9c2cbb317e617e45fb53838c62121443f5381837e13442ab537f855219529bec19b26c2444428e537ba5e64de646088a322894dde276848311054dd68e69356a6e720b44159137118210a424d84af0a7315bc299c53308ca14e29b8c17b0552022a9b7c11f022a01da9b6c75f26594dae01592fe81d73da407583a30a41420e2799082a6d30adc9b3c63f053d4d96214886d0a394d8e23d913ea6c300a40cd8086a6bf193428f535d807e10d29add1d308514d660c493578056021a830c02f20c2347a9aac86711094d4e24b8d1ea2cf0cac8b38136a6a309342fa826ca69f08fc121861122d14d363dc87b3068a4d2e36d8744a693188c70146738dee1cc2335c66b08ce19ca9a3c25b0bd11d6e3ad875d08e94d161ea879ca68717cc48c534185ba07540574289888e012c1444803900a200c3838e02901f106c407533f8c8a352299ec6fb0e6d4cee1ec8454a673014424880aca66f1d343ce53358fb20fa43488f36a6671be409a91810e694cc63af845507c236a2997c6db0dbe156427183550f6d4cb60b18394a65744545f2913708b2230c24e53298c7219ba993c7590f6d4abe27692aea4a320b4415913724a210aa481c84f12054c967b38001010d4c8e35684970d414c86242849ca63f00fc690d31d1ecd24964928d20a63b4bac49b531b855a11cc281850105360a7c1648454a633065497492f2a62f15f424c5315806e493a989c87f120a1952893c037224d494601f881f115e016c02e843706da4942277c03f09da13ba95ad2b522914c2613593090b6d234e01f9165004e106c40f88af1182016c21a849b025615e40f78087127a20b446991370e0610aa988c0bd03ae08b218cc6b106311b5636a84d6a2af455c2db530f88e619b2986c1a52617140c298530991762192983c4730a614c162c59088a60700d40d9809aa46b009491a5301a6024734979530180464bfe0ca8086a5fb4bc424d5089892642228a5c1a1229545ae2e1916aa5f71c9c312480d901a20b297cc49503ae02aa97bc7870b2214d42398668a5eb21fc45f52f38afe126a978c82711914b7696e8436a5df00fc8b2c02322c94bb63c3852ea5d722c446151df8c721ab41698497123a477c33652e9a39a021a973c8c709394b9649b92e3a39a0222970c4f311054b7e0148088a5bb17d488351f5828647d296dc58b0825369e20d8da6a5b3030481352d78ebe115296ac47b22a503c600f80f1048d4b4e857842aa5a3077c05552cf88ce0a6a954c5072551221e443893289e3009c21492c900b513be27884ef004e10d402d810d259d4b2625792c8a59f10a42158435086e12d42ce90fea59b49a41f38d1ea59711c40f34127824e24fa872d0e508514a8601792a0a1cb21b487252c586ca1cca961c8a71156453441392bd81d2002c02d52bb819249da1f2c76507ca1ed295ac3e302e545160169144a56712540ee9268a5570af404b4f5f816e3d7a954c64908e93a2e7458076a5470abc04d52a18182449a94fc4770cd94a760f0927c851f18c4329427b84f60a3a94dc82b23c94a5e27e910ca52b122c43f4d31815634c4056529386ee0cca31ec63d0119135626a893ea5230b6c16e835c8c77130c31d47ab85aa1eaa947c1df251b07841ae4d3187ce34c2872c57521c94a2e0d4928981a205ca942c125255149e60638158a4ef070493ac4f702b145960c6916524693d9e2448f669237076c48d52738922107c886526789f213ec92fc4bf0daf233c36b52578946167425f85b724ab238c4665251849a2fa448f48d38946135c25f918f11a5149e29381f6a49b0e3c1ae524b828632a2923c05506b9491606480e8a48711dc3c484c50a6d48ee1bb814ea47318f40435235825a016a144c48f051148b623d922ca46311ec15f8037013548b615b809aa457453441751b78e1a46da80ec033203948a607f87190201489e3af8394a44b075c24a9264a44702e424b891d23c2499290dc0b9008a47de24b91f6a42f164429a4bcb8b9e2f2a909c4972469482624485cf0865481e06889408c7b46a4215463b8c7a) (q (ReplayFast.packedGroup 6 0x4c3c335876b253e0cec19a80431016332219dc33b23624d84429880b863a0c6c015880a90a7321c8b88c6e80870c7418d802b066a010c64d880b854a067ca2c433b863a0c6c0158cd1054a02244188895078206640c38c7b22e2323a19ac02b19a232cc0e5c2a529563c1c0444043a6d606542bf8043105e4c0488784570a3d010e9b091b1067a0cd419d8339083602049b581950afe20bc415880d0f46443c460851f299a13b4405804310a620f40e5813703ed538624a81d7015d537e00b823ea9bb1254058532381a205d294dc46108da19c287cd29b094143c68f090f8823f0b4c24b86392646343c3518315062e02bc08f83eb06f643c2a6dc72d02420d7297dc72b25f5536620383129a33122c68c54d78056531449b54d5a3a65042a69c115029553462d4876b0cd5533e9908c8c89bb047426e516786c6459a7b8c0831ee1003e041800ea99b120497952f788ee4bda999c3712665532e24293169243124c490521181024842a57c025295d4eee01693baa7130aac9c44925817a2492991c2d32645429e15d90a6a2bf106c8af4817863e205a118c31f04611a961ee86a4a89f02d4a27546b879a51aaa32c3d128c950262fa9408a81b1beca0650618166418299ec36526794d0624b93409ebf125c7af4f69830a3da248fc5f5123d2eb65d6842aa60711e498153958c7e4e52a64c6470b4d190638991d68bb719042ed4f3d8e5a3cf278dc7091e35531ea62849c8213042412054a5856a5292a62d1d30855530e28181a50a69530625783c10ed614da688c02b06420c6c6889356a97f0fec17454bd8d6a0ba41fa8c80a97710ac8e99320a97318fc33754b78c6219faa14c50b09c531e69b08c7889bb046426e9428a9570a94a5554b58e2e1722a59c4af271f4e3c2145359918250428d8c18926b246c48774d59995a452c6ac54b1806204fc68d50ef86420c74877480d86420c7c015880d26ad18162d186051b894d86015832106364d8425b819b1a233444416493d883624f2a57c321063652b609680e6a4d706a4935522ba456039aa55c31d0636064ca554f5d8fd63d72a55c3f3077552a601f93a4a94f12049fc52a580624a92a52c033050e170c12154a3a3523ddaa50c3850e89511e97991cd288d527e2e78b12a37705e48dd48c5a906231495d549d82de526e23580aaa93302d415b93b6a92f03bc00f529f8c7e4a7aa41c48329053e7602a8f9ca92b13b428f549388ea4b0621092c0a92311e41599302a57705e495d548f834e034427852bd857e19c28f5c0b71a1d20ee2bf8027096e04b40c891eb104e20ec95e548d834e3a0a922c17924895006a0089368e831c2c3a0548b8b520a3aa44c6490729521e20e84ed090e21fa321c6a10d3e0fac32193eb8aba1eda8a5c50922954c2e05e93eaa0f711e4985416b82d641eaa42d1450269520e2bc849aa52b13b494a46a584124f2a34fc6a508da1a7aa40c0d102d9015620f8055003d51fe061913aa67f0b3499f547d8a8a4f9a07dc71901f64a4aa3dc6f70bf251e61b78732a8ef0dc49da545f87a2517aa3ac10d02694d263859348a257187c89554738fda0dfc88254718a52166aa37c0f50369491e37d9246a8db0fa43dc546b8f8651a63a6879ea8cf183434e529ba5362302a32c7550f3d518e49b91cd011551862d49238a8bf1d542a4879ea8b71c34a2d545d86f20ccaa2dc3790e8d516604683c11e0f3c1c41754578e3203f48bc4ecb9d9605ec0c08ed89d973b2c0c68f3aa8ab107c21093c8a8a725bc00f545186fe1f848e5544f839e068c953809500321184055511985d24464046544d85da4464045544ba47e0ba2a24c3f50eee1f52a23c19501154d4e16c9352a88b0b9c1b382e8a8870a9473e54418356026aa1fc2a5033e022aa1ec0770c4201d2a1dc5e304bd4f1643a85668b6b4f142da543992521cdaa1bc051003d50d60bd8f58a86717941ae543188e21a9aa17c12d07e607f2a0fc3f5283d441e01f9107126d12962528104a3eb00cc8fa468380a2231c341891508ba19eaa16c38703cd3a1e743851ea5eb4bd424c4d4f855e353a134c86110ce09a2a15c70d23ad50a691484c70201509e0098242a84b00cc6a154238b46179aa10c83501cd441e978805c903b00fc883881d1ecd507e3bb83be839b03540e6816ea83b065c439541ba222022aa0cc5c70b7e1bc2a0bd1cf26c11a0e24888c7117e245445b85550aa206fc26880b1088a0b042e58682a82b086c102894ca82702c410780aca82315c4241849ea25b127489684a0a81f1214241905091a71204469530f88ca4c3aa06c3650655502e242914523a64c5aa04c24d0baf16742eb52dd804e230445f88c3114622b441092dd0855501e242849ea23f18c431b911ea59f4e3c9cb50f58b8611ec15f90f49a9f02dc16592cf012e004c6a780aca59f0b2c967540587e60bb2a01c1970aea13b457c54019c82194a9ffc02708514ff62ce85b10c663ee448c53fb88ee11cc32d8536a7f300fc21b53f7855202229fac2a924294fce454856b0ca14fc609084e2a163170c33548df8a3e42c446f53ef8a12136c06b84aca7db02d49f5c1d71299468e121824704ae468a9f4d1b1010d4bb627e858b25d913062428f22897b130436484bca7cf0444489524786ca1cd2029c053248d4f96014808727c7473449b530b8356) (ReplayFast.packedGroup 6 0x2f6e72c8ea50b62057c2248033008a53942408937259e230445f8001114622b47b38437084e172c2578ea9092e1914876925b0d421a9c36287d90eca21d43f187a9265a0764a71853317b62972a72c15f1d094ee6056846908da125400f82a101520f8e08d83e2a73b0704a8045ff8c8e52d20b0c6311759057e0af84911a3e107ca519269259a058490382d50bfd481e95980b300660acc82f809708f206da889cf1f23763df20b0c49124d24b3405981609f3b04840f14bdb8af248120b0c94120be046c0b081e297a33f449ce8ed8924712bc213415f9cd6057c753484d8ab62c2c0508bd08bff00cc02281df0142540a282c033008a0284282891a82bf17fc42688a9118e057c144892282bf3a949cb8005005a057c491d3211d51057e718864505b212749038d390542115c72281bf070e057a2ffc41f294600cc24880450ad63e7422382870882110c03d85e30232444c2ff8923253917fe2488045088e110426d8033050e01ec08c841f2946110c2f1814b06fa0ddc4a0824529ca08fc2d485ff1a720a8c1498be30cb20e745ed51139f3a111c9dc4f9d8ad63e74889543380660a0ca7752a985d23e160df8f84a2273a9475485b1054e0a3a7cec56b05123e7488980450922107ca5181e128660a24903864505b234e492d887508aa05ac35388eb255210f4362847d0b16158a889cea51c6249c401682a3259e116488955038a0a0d72a80c17d10e550ce220844323ea137ca1941e183c2531616e8d389f3b12444a082d91a72046ca6241db835249ac068810703b2076c7ce54ff87d20f6c4004f8b89223e2a41cc2a7107153f679e801ea0ef05e483b525da4ba057aa7cc4f329f153ee3d486af11d54c4e3189312912f0f0c32a8897121d53e60bf851c8bc3246c2f094f8a88311e4a2054f99236028412f54f78566028495b82990c924cb2495c08309e64bcc9c188be84eb09d4495400fa5e6003c45f54f5835653ce2818536a9e3063c0fe54e780a2107c159803729ce007c3d580d9050a53be196823ea0c70acc01b930320c5154e0e084f70aa553b623c94eb8356210246ed4030ef22372a74c50302e14a761ae87ab253931be0418c6ea9cf0acc69c92b7053207740f0864908a952f6028841f056600dca5e801ea9cb07740f080d923ea0d729dcc0510922110479e8940a34702cc01793b88c0b0acc01b92712346168c30285c90e2e08faa71d4c5003d533e1ee840ca98b0b6492d927d02d2116c0f154c1837e34e2a5ecd3905320f8e1f1816903c523660cb85752806236443954ab832607e2945c5032515528e022803324150c5e16880af07ba0c5aa2cc23d003d4d8600a8242a6470c8c12352e380764754a1352a5837a4c8c0dc511180560624952911101194b4602692d0a54b13cc0c4851ea38f1ca439681d70ad946c620f844d12d146a623284730cdd34c60278d309fc702f4028894d03a634c27c5c72b0e5a01442224f07839e05c26bfc187033e3e2a6b9c4770cd64fec3384d59833e066476d4d2d833e3f7a689c08d235210a2688c0bd05a207540544d0389e613b46dd4cdba28a340c8414cd7890a120c8694cd1890a12046fd46e9827e1b1a08fc0bd05a653849a08639092e1ab4351811f062e1ba420587b69997528c8a24cc9805632ce971849c995b18fc8e34c9b890a12047dd4c998ae215f47f14c979db245147e64c8f9fb6066c76e4c8d889201e2643c48926b932162408c81807e4b7263ed4c5290531e62418c6f89ee21fa073c12d246a002c0734c278d6e42c2609c03f1ecd214e27b81c102b5214631f82cb05392036193832502e5202e2bc858321a91b4617181f88397072c6524043856a010a0e5c02b03951b2e0468f0707750cf6141807483931c542654043808616a487981c919950ce602280b925490726015842b1156344c15280888087010c0e4833886770a7c84d829a867311dc31f86711b524e543c0909a839343cc02181c9199611dc19d831d063600ac0d28503039e21540b7801d054a022441891f3112a0ce40cc94c11a210ce615284770c7e443414d8671092e0b043c394bd0d8507268798ccb00560a940448831112a52ac6564043a1e6010c0e48cc91a5a202c8d893610ed6323463a8cb322e10726021833b21e600ac42981c923620ce4152880b01121ddc4158c9911821aaca678c9686734d8420d8081039e0ce4152819f101620343b5877700764a6c64080b124ca1ad41608c13223631f219cd17108ca11cc338876b101507260f2833d06421b4419c86cb063a0c6c325802b054a02244188829112a43dc6138c8f030e055c0ae83c1077613dc1fa81c90ef623844284c278056106c040831f06420a940448829101200ec4188895063a0c6c0e78c6f18f606641e083bb0ed60fd494d8d7f24ca02c435a8c270582446c6b94c6f8056106c040831f06420a940448829101200ec8b880d1007211bc00f4853805633446438c6f033e452c4298086866b20ac9ac4043a1e60cd40218cc9194a4dac78394aa808743cc19a91b10676010c64d8cd71062225463c94ab190931e666b882b1182504463c84a10afe356266bc02b01120ee40434c9b99361ddc9b58cdb10561aac4608cd7090a4bca8e9c42919a7474c2504c6f98de4d846684c87990e46c46684cb388ca11cc338485390564d64669433ba1e6))))) (q (q (q (ReplayFast.packedGroup 6 0x237646e8dc6964b2c942b441138106044a61fc5df088930ee25186d78dae46aa46ece0f121623749908e10986f0a9c3bc8c098c621952592c79705821a0246ec8c723e623048e482a7280a0ef413082c111ba194c57dc5a911f92bde46088a3085616a446391f3054e5014491c26111fb00dc159824291bb18bc95b4891854e1de43b6c1971ee91c7623c81b30a6d037606e88088bc3069c94444f18b3a46642ea40a781da0314053834b06ae1c7439387291f16304461e8c63187e30246228027126e120488388c1118e22fc4618265114647cc456882127fe10ac9ae94a90e06043420683f3077a2bec57b83d51649029e0538e6a8723120401388c1117e230c45188ad10424ffc21593f926ba0174381824d09464ff211ad47b02af23ec49740a79cb2055c75380a705823aa499088c723e60ef20fcc32d16b9029e3b6802702ae3a9c07680c52672248c46088c7117e230c46491c91122228c8f988ad104221749ff842b0e0616a42d682350c62029c93e80a908d611b400c80130076013402792e3054248d402e82a3070e098432a8245065207e471684f107e605dc1dd41f9864a121425793f926ba23742e584d1065a0cc4a6484ad0721029e3188027085616a44569339037e178400c80130076013402780a725c648d402e82a304c21954122832311fa38b4278832d07e605dc94e81f90af23a2247ec027085616a402e8261048a0c8c24285ad27fe1c0c45693f911ba0cb41ae94cf07d60fcc1de867915f517860df8631004e10ac2d693ff0e064ce4056846908da125414d82a105460e1c1f18655003e00e446e85e11c5923762428027007e441c9fc935d295248d413282630e46128c0958c2f077a1dc4162893e846b009c49188c1114610ac2d493ff0e06230c41088bf115a31a46328e8f090200fc88393f926ba52a491a823504c2098c48f84a3025638ec47e93fd0072235c12184d705462372491c93726423a3a3b6c0ed1b211a660418c7882c7114c58041579d4e03b406281571b120b640b1445b858e23dc48f4163804e30ec61b84970cea106c99c80ad1caa004c01d89370902441c96e88c1117e09841318e5f2392228c45693ff08564fe49ae87030b5216b448f84a3048623dc9fe82a3058e19543a8876d11063994357897482af0b6407680c5123a125c33a9339015a49f400c8013003600ec026927108b6496c151832502d601641ae9287093a11f446088c30a22228c4108157046a4ffc91a93a5095e4a1471641579192217446391f31182228c4488387037e0fcc34c94051b0a055c130832d1b0e09140b185a91246041a58ac8f5124e1cda467c261048508d60138937220e230445f88c325ba098c45188ad104210a421593f926ba48d438189192356233c47e40ed81da08d4371802f01660acc82f809708c2119c934932d03cd08d662980ed81da046e01780b3008a0acc04b923308c2118c96692691a3e007c08d802f046a3a2c58a80748a0b45148464381818e4972076c0ed1d25050e0a194ee82bf4a448768b612519049e2e785b10c6210ac5d6890111520b847b940ed82be03b4093411389e64e0a076c02f01660114a868505240e03b40398b1505660e0404b8243047e044c2319458a40f00bc0598045092a4b44903814307030b5c1c04e8b84a600bc1418234962b0ddc94145059a3e11b495b438185aa08d61ae82b3241903b658a8381005e02cc022850508c211a45b18097046a03b4089814a8a0b2c54139802f0166011496692691a3e4dbc0f185051d15543603b901d0891035606a801eaa17520c24e848120d545ee8bd826caa1315fc80a520da41a025aa83c02d259d541601684b723a5141601780b3008a14140d3920d227d421e2428481210d48fe24e923f05cd19de2248b008aab19dc2aa550386461b8437685c9048953960228588a2cf13440008434824f049c753416982d24a2a1dfc28304e60d720abc3f3119221744608891109205f40ab83bf03ea0eec065870122cd17861f98698824f39ac72c94e50902127446391f3024e14e616083bc824f5394240849d117e00cc022841b0bc2049c93e846908da125414d82a1003e0a8c29c80d127190e461ae83910de14e367548ea31c8a2f6e3188c6e8a730e1c240849d1192217446088a3112238c4751938d07e6063c2bc81fd01c60eea093c5e129ca120424e88c910ba231c8f988c1114647245ed841b037e049c71881bf1192217446091c9050e00cc7548631054e0fcc14786550b521dac3bc8775048a3a84755832d2a06049407d80f50a7207eaa81c8c7122a22fc1438033008a407403d80a32a060d4c12f840d0b961834304867b0f2e1ffaa81cc4f123639140418c791d46077c94e4127805a4e3425984b908563aa46268c510b5a18c415383f3280a063c32a82e9049607d43b882c506da049a2f0d4e509021274464885d1182228c44885e117b505a61928287008a05a22f0c04521da06fc24b80ad050e313c938925b08b60a8c1c383f30d3238c4a8181698bc2050c0b455039c8a1154a8085d90b063aaa0b4c5e102d2058ca77c32d270d1a669c6818f0d320eea1dec2a7077942ae2408937259e22fc00090aaa3eb173c5fa4bdb97b63a940af8449006601147428481126e4b3c45f8001005a22b47b382d90d7e319c71d8a6323ea538e00f80cf0f55) (ReplayFast.packedGroup 6 0x96c79e8444867b011405c81450066543403a841f09223e2c4a682732946075487841458066051419e42838ae24e9a093c3db081d03b69128e890902489462c8e351d12315c759802d2446049c75b40e9806602e402286e9027e09cc141950d23c22532053c0ed014e1304074900488bf10ac89c865681d337fc07488231f863f1c013841b08be3f0427682a70ef2242c1598fc90c62122c6d38bad26263f142d489f913de188447e48258c624a5222fc45f29223b5a22fcfc708be3f048a288a90ad6242c61b8fc888bf11e422f94eb1e71117e7e382a7004e106c04184f7030603244858fc90c62122c22f8bad11024c4c42585a923e6057447e839d23f9208e0748dff21262094847882307e6009c42b8035211a3dac0cb88db01a2069c96490e490af070446c908c904b5244411c825211e0fcc87f847910ae208c3d18b1f038231e242bc479211e0fcc87f802710ae2c7ea758f6a90af05f442b4853837e49aa1c5c17d24ee214c1c580cd24bd236e2ba9403032e236a42bc1c100b607d40058857109249da074c0e91f7d207e38a84c681d337fc40f80e9291a3daa074c149104a43fc013847907e62c7c2578429114e22ac8a688271f72002c07494eb1d9103a60c780e8963f43fc7878f6b031e06ac83d92db163d31e60be81f4903f37fc849881f197e418c63c88a90ad6225401a908d02fe0a9c1f9877907860ca448582b3212a522c1234c79804e10ac2d4911518f24242831c059211a0a9c041841b09e61de4989890b212932fe6ff90932922207e40f8825a11a32fc78745058a0a3c3a40fd0ff092a009c23c84fd054e0fcc0be8825083e11d43179063103e208c8e488a30f4610a40fe84af0ade47ec297506389fa125420f805102fa0fcc87f8153004e017c130916d114e1e8c0fa81fd037e15bc2b284db09be418a8b6cafb085543fe0968f0e904b209445588271f76416a412c3f3054e009c21585a920b63eec41291f323fa23f27ddc03f1f7348d47874f47883622b4277887e9e67106c456887f27fa10da774c62f28593b0e318848910fd395631884891105361e25a84b121fd32fe013812d228a12dc0c892c299471fec2094ca18ef24c4a64dc3df0f7131969ed805c912f0ca415383f30ef2065c44b471d8072076a260c0a71d2504c624b805d04c22d74196929c814f03b40538131121613042429010898304c464d890b1baa106c01b871d18ca3e5c7cd863109823e542b88499118222fc46188a326ee31bc410914500123ccca478ed0898300dc24e841b118222fc8e488a318de4ffc79984af098131960988c9b12161c7401b8dd5004e106c24e88c1117e230c6509299114620849ff842b095e16a46518cbf1b0e395406881a7020204946324e559dce500c7744d878c62361c08994031e91361e80a8c6f1e8d328e80b94032035328664d813112163754013871d006e106c46088bf1186472403088a310424ffc21584af0b52404431884c11b0e3282260c4790356140c04d84c10a6d328631894911dd231bc761471d8e3a32847cd8f95093a106c46088bf1146044c8a28ca29943375420d849d117e32fc80890091dca044c72a471d9f26375424e84fd1182472445193ff095e3ee420f80510e3a009c21585a908f232827dcc8c111464ffc25791c91f721c768088ee50c621c727dcc8c3104204b4a548ffc9f67009c9674ed5918247725f4c91f049a04cc5f44e55a91a3d12660c57f201132fe41d900899473b44a468f32994304b472a4c9b8262403a64bc441088a177c2294605807e120401388c1117e230c64288a3115a20849ff842b27f2466c02e42eb89064b3a098c2eb0262181246ec4b71f991816990890b1fa904c646e82eb22da04c44608605004e228c21585a9222a3f4464b8c7980a200dc20f920b1f1623f400f8285019e034c06887ab29ce52f2302c8dd05d645b40988479004e2304451842b0b52014401b841f24163e2c2488605056623f44208097003e0a14a7b8d390f5604746f8860f0881181624880510c0a20e62298442826304c449b932112163eea098c8c12392228c098890b193618c463c88391f6531e60138c789937326c65f4131804e2304451842b0b5a16cc2d493ff1186208446391f3239201644858cbf0c6233046518ca1054e195415988fd0ee24c0c1308ed500be017417682e7096604c4094803d079224fa660c0271182228c63cc42b0b5231e265fc0271182228c21585ad0b664ffc45f88ad2392330465f8fbb0722441c9ae93f9054e1954251891f0ee23ee28b6c2eb1fa5248e2d489229eeb244c8b6891e9ee7477485c4bdb8f560a6a57bc48317b51c76981871d09830a8c8fd42eb91ba0bac48584c115ee4c848ee90ba9d17119c95b4e2d854e5012260c90b05d62374716849d08b20164745949109813a2e028841f08f2009c09682a71caa16a45d64e55806e0acc47e8841048e007c13081770652031ca10805e9c5b0bac46e8af7804e2bda6c3c479056604b402f8261006e026c12081770652039a63cc923220d31a639f8624872300fc1c842eb91ba242c6348c791182231c46488a323e62174013842b0b520fcc47e8261220e0bac16090b920de15fca60941c98d323746348c79a642432a634c8c11146230c4108c6929223c82634c027085616a40968c659246017a631c26309e1)) (q (ReplayFast.packedGroup 6 0x2d40eb81bf10da493c041841b0bfa13cc66d884e90db03b484947af81da3a4a39ec48b18dd176e2ef85db0b1a13f426f84db0ad21ebc34886f10b8a1cf2427c7791aee3b8c7898f19054e122c98945fd8106106c84c909f09ee18c424588bd109e17f46bb8f108bfb03240c1815882773ba47b4411b892a075c05840ed814e03b408d803713de27e409d944f249e17f48048cbf201517f6927944f13de27e409d80b50836075c9f694e105823d1480890091ffa020c27984850c62044c72a88bf115e244424c935d0d0215bc7b1413b816a2c942fe900b249e513c05a891d268240246668ccf1e8a15c44368ee5035a04ec16c91f70032040492d912908a927e601b89ef004e242c61189f90ae25044a8288c1118647244518821085616a461b8cd093f327bc611890b289e015c20d89f919222fbc9904c91a1864fb483849f993de308c485944f00ae106c49b89f917df231c45f891502262fbc7bd4c23921627bc013841b1846120c967849d118222fc46188a3104210ac2d48c909847242c92789ef00ae42ec99088c7117e245485a8bef890a02d420d849503ae4fb4a70844b0582259c5808c2327061b043cb84eb0b1e15a24f7d00f006e02d40f2944f1af214ec5f789ef0ae213b4a088d7b118201447c5894d1aca3dfc94c8849114606fc0ea84c118a24ffc1a38f21095e06b409d8101031649e25f7cd79090614eca278057016a079424b9341123a36ec2b8941111822fbc6b28d671efe4a64451906f18a24ffc0288c971e4212bc6d34dbba49e42e26d3cf3d035a3cda6bcd24f03ca35e485c8d7b27da43026bdd08720de432c5f793209af317f48604d77835a417a668c0b520be0acc47e81ad012e48cc99192e3048e0dd463f8cd09923493ca2780b51af218c46378c911f0e324c6bb4d79a49e02d46be8d7b21b235de15988fd012e48cc971828519a311848f080aa994315c4436d14510da314262bc013002a02d40e781a3293927be241849d11822124927944f016a35e46bb8f89010613dc4f79079129a06fc82f8177035a05640648f2a93f300fc0138481126e230445f88c3114622b441093ff13f210aa628c4f3096e061428e46058c0a24da08dc0a701da046c6ea80371942242c08d8c570836513c9278cd11b4e3144a0888bf1b6e044c7084c51883631426d3d44f016a12540eb93ed25a20acc04b846508ce0a7c19d88750dce34de218856c99a3493c08d8e0a997f106ca0888bf1e8a044c8084ca19c1e046e017944f016a046a62bc485090633449f68e1c98a338746dd8e13054e020c2798ca096bf1cb43948566823700bc08d82b30dc6025c233833a964b004c8fb48d98b9e2a722fec0b505b2538213dc491088625342f181d503a609ec871807c81db03b473544dd85460cea1c8c5cf0bf903b607684851d52029c076848109062d7c74240ed9d4e127446091c911b203b47548c371d4103b646c80ed1d4e127445f8027259e015c0538675092e2c941c88051192e14ec20d88571b4e00e40d0917109ba50a21c8c53b093a230445193ff095e230c41088bf083631346288e8510ae0e44a54803918de049468d8e44964b19d4076849d014e2c945afccbf1d452c9601388c1114610ac9ff88c3104222fc4568c571d09236675380ed014e23645928d37093a2304451841b004e4b3c45f842b0b5214ec7c58c4f1d4a4e340e781a50a062d7c0e68f071a72005416b829304ea090a69bc0ed00ae112c74280a701da3a9c46c8b250a76009c24e88c1114610ac2d488bf115a4b3c20d803f086e441c6298c4f1d4a4e342e58261039e06942818b5f1e0e189c31480d70d821ceca648d36964b009c24e88c1114610ac9ff87031186208445f88ad083619d4592801900763b5c19e805d26ba10dc1318c4d18a2391425193fd18dd2c9624b853b093a22fc01392cf00ae106c5928e85192e3cf419e8da69e6f04ec0804da7892e3a9472285df18de18bc5d7c2d927552c9624b8675093a230445193ff095e22fc20d8c4d18a20e4463782d91c8a504c5d748d99d4e03b424e88c7122a029c46c8ed71b4e2c94751849103ae163427e8d390ad20b043cb8c231d512c967448e8f092a075c2c684fd0c622c940584ed780a23a126d3c0a701da127446c8e851d46029c65fc1d7190b0b6469c473d86ba09d439e862491b322fc456935d11b23a8a63cc7790316147a62bc03f13f12fbe01388c1114610ac9ff87031186208445f88ad007e32149ae843729520174086859d04ca455ca4249f9804e27e402e4baf839e069469a80b0963f043448949f9a6ba10dca54810d1ee927be24180270836127446088bf190a228c44188ad0c0a4ffc215859f26ba1c0c269911e91b706fc1c040ed81da364246cc4d11a2d2206309844c8caf1f7479b433d839e2d7a076c657014e02e491280450066051419e813f18a603b41438079088e22046279222910322d442bce311d463a84141c2832289195e0538657027e0cf232bc0a7067a03b462780b9008a314c09e81450cae082e01980b9008a0a1c03c813d028a478410581ff10460914301884b8f56097a411c0fb06661c4c29946578f5602a2076cc53189e029c19e813d008a02e40a280331d4e489491186bf0982139c22480ed00f22fbc13983bf23c202a45d783e90a9e2fea260c41f09224ce44a691e1003e) (q (ReplayFast.packedGroup 6 0x443c41480810512416c0b481950aea13b49af948682d3032c0539093055224d48488131211e46e440785ad0b6600ac9fb882921ee20c48f9808507863c3c8468045092e34946948fbf1a560ef41c582c11ed649f40b480ac87873efc154893500ae125c40785ad0b6646e401593f7105e1e8c418889523e634946948085031a12cc0afc4fb077904c624b80a701963efc84982a9101e16a401593f7105a20846938d2b010a057c6ff80c5123a4b440988d4b20b504c67dd803f0261057e05380cb1f7e424c154880f0b5224d4848802b27ee20c444a815f032a457c78783cf0652225c32683f307850f3e1438b5c82bf032c0538fbf21260aa449a9091050e011424b880f0b5200ac9fb883123e6349c6958085079e3c3ca7d9097297e0b0493e81df03f2057a1e7d08d09fa3efc154893521220a1c40785ad0b6646e401593f7105e1e8c41490f7106222548f98085031a12cc2c29097079e1abc44f858b211221345da81bf0da116162598057092e16b42d98d251a523efca5f84fb858249f40df8636879f423429d8d251a52425c2c2889f11ce06fc0ee88991ed613ec83b410f83ae2482066c045017217f2065c3cf0196029c06682a503ca00ac0448cb323724b9441888291056115c2428483095e47cc87b88c1219635a46b69071218612849fa8051244a15bc28a876b0236384485d82c10a660ba4a2282e702ee06941ce83ef04c6043c7c040cd8056033415493f7196646e497288311056120c9fa84af23e6230425085150ade1dac24b893f00b2014464b8bd113de42d25e8c5df0ade125c0eb8b5f03c234e449082c105b60ba43e78d6f0bb642f249fd225051241aa1e7c3cf014e00ac49f82a9126a32cc24290c6927f0f3c053802b21962336242881b854a32ca1e7c0cb079e029a302c051083e02e40a294a3244514e602280b9028a488a1e7c4970056033415493f7126a32cc8dc92e51056120c9fa906d118242fc02884a1244a075c08d856f0a2a114c85b844309fa1a6c2b440cd8056033486084830d1e32ca066c675244a075c7078605190a41ba065c0a7119a00ac1548cb327ea1dac8dc93f71056230425085150ade12bc241847f26424b9441891f3019602140668fb11f9a3f3c7ea8051051213f429780c5192e253499c85610582486417487cf1fad033605388cd00560aa465993f523724fdc41588c10942120c40785ad0b664c84972882921ee20c48f9881b0ed614542b784af08ae35a486190bb20e235b429983cf02ee14e47c091bb02b2056c066875324bd14e60ee85391a71206e05380cb010a076c05380cb119a00ac9fb882b118212842c182a925ca542ca7d9072879f06fc0f68df51a71076e02882891035032e05388cd00564fdc4169137272e20ac460882f0f4620a487b883123e60aa440792e5196646e499084a10b6616b422b848327ea12bc28a8bd109421dac2b78d611fa241b478f90c71ac635746af90bf216e160c01c85332192076c0bb889f1efa06fca0283f3077a1dc40ac815b049607d41e780cb019a0db449f4bd1890600ac9cb80db17a2431c85f90b70b06432444f81bf03ba444a62bc1a91d05236e16c94c0919b029c15280a718ae23340158089237220ac46093212196236c2578f211fa6107c028803924163e2c7b981db1efd236e0538c57119a029c01580891056230441490f700a2107c24e8f2108ae00e416c801f11b634e2632c2610652090262bcc570546319441588c1264249c48654c65a3ca3f4a62bd15f00560224414882b1fa642e487b88c12642520c24e84a12196430422b8583219a227c0df81dd20ee3dfa466c0a7054a00ac044882b118224dc837483f89e6499a412c8cd0266219c13546d7834a53a225fc8ad27f24d74251810d026a20f441f88f522aa463c2ea8913104a12fa118c1af0a65072e127823081bb00ac9fb882d104220a44568831112a47cc154841b007e2af440791b900b6099413185a90b6616b406e80db18ca01640e5832927f24d7439184a3021a1b5c0c983f3077a0f0c1dd8771079e24fa36bc8310ad620a40408fc9026a18c4761937f107a1d4440c40dd8552203c2d685b300564fdc4168821157a098c01f805b237244dc41488ad106215ac040841b18ae4fe49ae87230946037478c8c750c623b0c9bf8f470ea21b5a06ed3f7105222b49ae84a327f21c8c4168821007e016c418856b010204b406e8ca51f9208c43188ec326fe1d444424c5789123c8c0968fc890cb16cc01f88ad08b211749ae84a31e6520760d285031e0d037606e805a903703148fb454d890e31ba1fcc26710390b0e0bd93e918ad07161b8873683870c8c082412f838a070c2a685410d020b0c40d83f9025e07f231bc3f303ea04bc07183c30ee20bb4163824b10ca09b227ac63709ea21fa648c25b0bd9315e0bd9276984707741ca48e58f3e23942c34bef890a52da5e9c48519912c962e594a693f3120492849efa24a14ca31ac635223d2446324829a919704d446591aa917b0dcc1ae48af8906437a436c5a9101d1ebe01594d7126e16a44608bd3048517f601990fa81db49c415192e4814f17f407680a70f5e3dac427cc57289d17f63d7803701da401442780ed014e1ebc05a85fd129a21b4927808308360164153908d09e61de49899094909f242c3d745fd8f5e242c07680a70f5e) (ReplayFast.packedGroup 6 0x64c7e34d3380564e6c0434d2f8b5212bc6b94d298902126a642c4770cd646a464285349a4b340419d4d178e0e1e3a67fc8450269336e3bb92ae99a711cc29b4cd186060bdc14d4ccf8b5233fa65fc86d1c1d32b62d480390502350a652c0390502325e25f9238990b05dca304c758b5232b2634ccd30855319623b8cac97a71adc88e4bd18c7e4cc414f4bb5806201e4925807c90db0aac4364b5da36e1d14384824485930ab4164831490db21b40f044c1914613020e1c327038521b6436858a96571cac393862a93f30c8c11f49ef892a0774055493f8c8a445a49dd1cd26d509e613c8314926b44143a2870b0a6d22f691782611a85110619188bc859b0b3492d42dda6aa09aa0f0c44103c20b7484843c1825a0f020f0c2dd03c20aac49a82ab0056037499f8e1e901f014413885e51a65078616582dd055600ac044882b118220b489b8821101e16a449a8bd3124a4cfc1568d491fca0a64324948303c2308c49d48998f520b3492c43c180be319407342dd85ba37fc01588990556203c2d48089105a208416e83c1059624ee6a4846d055a0b2c97180b087830a040158089105a342c4108831112a46e4257880f0b520ab41658d491a860a64120846708e6192401c838706524cb40c983c101ce1dac3bc85371e212486a44829891330b7444c491d859634e244cc9251f7d0b7616e933f1131239e8e1879e913300ac15580dd1c21138e15580dc85bb0aac27188e7267e0a040158089105a342c41082df0be2037416e880f0b52226448e8f0a89c70aac40785a909223e2c02888e705020b2ca1d8d3912421ac42ef8c970d3e189409083eb0ac23a7439f84e30dde0d72490c02b101e16a406e8281005602244168d0b10422264791891d831a039c483c3291a5d239e155802b01ba249499f8fd491b71fac8db48998072350a44bc19f030e3db2401d12f1006380c36d87ba910b1dd4604486586de4f5a426cbef122a1dc646393208da318bc1658d488cfb02f416594e08c9b15dc24c46378ee630222eed1690489176e2de85dd2991162e13f94248b0b18c4328454b833e3ca2282d3f3085513ee156829e898310ac25fc5a91a85129639387291009121e90590e288830aac49a43cf8c622f921e1c05506b90e2e46193208713423425b8f0e85bb00ac4fc428f84b2007a144c05108810996015852f0a6a12bc0bb8d1283f31c84391867a83c3387488a90dc81db06a4a7940cb8542241c1c440a78196403c05382ab01d9076e9908161a39a3d92076c0cb200a029c076900b09063322076c0a70056032c802816101ba40440eb82d901da34e47fe41618196029c0159005011220b489b9397201a021406e901102c2076c7fe41618196401405380e980564b9206ec4851965032e0659093014e0aa407480dd0196058424b8d2b1a4e37fc9208935105a424489b81f91e1e14141328051192e07848478f3d067a3dac46d893a83c3014424b81d703c20a3c08d42659bfe0aa4920882d226e14147878821105222b48dc880f1a4a34a433a802b0102106c82d844b157a00fc131805b10ca0384132908f090e15349ae887f1ed6152c0e781a5165509961549241105a44dc2828d1709a20a220fcc2a91bfe24d4848880f0b52349c695849703ca00e4132841f00a2325ca7e805103c2137c08d929104ea07e2132c0db0552490441688212372203c2d685b3105224d401580810836416c55e803f04ca098c02d8059097d0b6e79e84a509c50a3e16d85da851300ac9fb8829115a416c02c935c841721d45df4161814e03a406e80cb1bfe425431882a9248220c42b5937f0ed60a3c2d685b30b522f94848882d226e20a4456891523e6349c6958081083646e425781611e1e1414259820b211e122c39e887f1ed613ac19e81a51e0e07341c780190a6e14cc13a846128260a4c9b0420b8c623494694849503ae163427e8d170ad213443cb8c870ee2416c4428d3911f60b0417394090cf90586318808108360584847873d252a3dac42a908c82c312bc3b58161242242320b0c58d046103a6065909301ba032c053802b055203a46938d2b0a72058484a40e981960374912908f1a4e34ac05382a901720114015841b0b5216c48488287006614e407490951e1e18c4665908d04164994054846b05123dac0d28f070526090a144c1810e7a44c2105c0b9008a082c80e415f817201140a28033244a107c7c594a3098104c613090fc825f0a1c0198447128203bc03d40dd814e032c0428131025e37fc062909300563efc9fb883123e60ef4160933901ba416a097c0cb026242540538fbf21260aa440785a9126a42448dc802b27ee20c444a91f3008a0a1c0af812f1e1d057e01990930552349c695939106520cc40c983f3077a0eec16083870542241c238864923de007a097cfbf055200ac9fb883123e618c402b85ad0b6620bc3d18895122a20a46928d290102106c0c684b302be423c24584f510fe0b1c09786370779057e7df818d055234946948085092a057a0b4c575292904c624b80a70196424c154880f0b5224d4848802b27ee20c48f98d271a5602140988169018a247414486af1602112c02885df129a4ce464b82dd29b6048413a8c688513423c7df8599212e52fc2bd82c115fa4ce42254169819604c484780a71f7e424c15489352122203c01593f7105e)))) (q (q (ReplayFast.packedGroup 6 0x1bc2073c1bf123901868508575215100f605d8133007a01846f180bb01ce21b46c240e7890a02ec01692cf1c190186099848501ce01847158023055632ca030c0e700c204ca073c133007a121405d802703c24b3c752403d817600f46f1886d1e6500f6099803d1dea018673a84852736479201ec0bb03c238c40138485093a2304451842b0b5a16cc9ff88c3104222fc20d8631246a12cc004887f118620842d488c100c200f4151818f078100f631888c7122a07e44618821118201848e485f105be19543a8818f246a00f4096805f01ce52bc16e41339d2621b4815412b865e171412040d39a9e02ec0698dc701a60eec095931f1fa104ae22f813301a604ac26190f31f52358465244c381a6396222fc1330776034c095848908be008c27782a3059600e4879828113f2350c65e8fa90b0a130a277c023091232ca22fd0f31cc104ce1dd80d3025602ec277863102660aac7298e5b0ef2009c01c82811a8616a428241338c6210bc24c8e531cb61de401386371812117c73289050b520a044568b25026513be069812b091213bc16582ab054630e461e8e53004e00e414084c30486161626885a925a64d72277c3bb0c62034c09584991ca6009c6568bac8933008c06e43bb81a6395c7cf886d09dd034e6a780d284d3044c45f40d384d2034c1dd80bb0c8e12642c28de91bca4c840ca88c1117e20ac45693248b0b0204244819300fd126605d8d8b1b2e364c2bf9407118222fc45188ad1ece00049cb90f31b3109a606983bb0256161424480bb04d2362c6f2819525e62304415808b055643cc6f54269891202ec134893b10da0f268798e1684d30a0401c80bb1b2615fc8798d990c62126446091c90ef212fc32840d3825600e421780bb01a6113432383bb0cea0b7c2dd86490546138c3cd8c1f183637a42e7893717ea2bfc45f830f06220bf44568bb117c22f3c7b3824b06ce0f2402082688f370eec05d886d21e602042448d5f00fd19262448cc91c2637a22ddc0bb1b2e173c87980bb1b2e362c8558d9881a704ac1dd864722d6034a1c5c5c10b75034e06980bb1b3202ec6f580390502064c64b40d3855a0a0401c823f05963524324847113f2350c2e285bd091202ec3cd82ab1822130c37884d101a6516401d843511620e2a3cdc28100720ab44fc8d430b5218c424486530f3624146088d8b115a130c8b38bac8f37064c045876fa39a4c82323c3bb0b0b02ec2c28d8e89c737f4a1182428777353c1dd44c18c6250021ddc3bb098243cc73a903f0046138a261c039055a0a046a4931b047e192432383310de2130c68243bba1e63a4c260812b206600e415682cb05320e1c01181930556021c41888290ad622544568885182640dc81886bb050208fc189832907751d5e23585368983353c09584c10ead15560e08554898300e40139321220e230413084c08eaf43cc0958039004e00fc24480bb0f36312c6238e9b0ede18c476b82cb055a0a646a487571d320e1c23886490c8e065c1408243047e16a42e2832d08561bc445080d31ee2007c721804f009a49323cdc1e11a964d5c91c882d0b52208445e476f8072009c6258c471d363b5c16582ad1a924c6c74c86490c8e0a0412185a90b8a10ac37888a10986034c77447579d2a078484e467ba6ee4d622fdc03f126e4bc491a412b9a9e04aa099c6bb114904ae09581331d250d861bb882285bb0d8416e4133825602ec09985859bc221b48798e0489df43cc7e34133826604ac05d803f03c243cc7714133825602ec6f0812b1de64bbc7cf812b891202ec76188d3025604cc6c48d851816303c6cb802d0b9e43cc6cc86310b624e5c48088a9114244dc2b58915102222b446185850cf619fc2fd8f6729061efc1ea874d0f3e092c1b7804110bd04ce98f8ea48257234c79985f111a63b0c16f803f004e3cdc09585112642441c46088bf1186228c456882127fe10aca538c87246a52a438185d3104a46aa095c027007e17c424482df21e63c4c6178c311c7238cc31893210afe441c46088c7117e230c8e988a3115a208425884b5085613bca5394a90b5a174c099812b04d60b2c156829910c60e1c40c91610ede1e6c3ab4f379cb2234e76188d3017607848798e0e91a73cdc49d88d31ec720ac7a3c1931ec93cde05d81e121e63f4a78bc8c1118620ac45188211eca4ffc07094a89d873b0c78b80bb1b153c5e79b8ec31e2e38aa79bce531d873b0c79b4f398176378a761c0bb1d853cde05d8dc721e6390601184e31f5118dea658e410c6d0bd605882f501553cce05d8d909e3f0d1c2f74f19892a4a5a78bc03f25de39cc789d23525e24c82785c47b25553ba625688ad09a2321a771cfc71d36459478b4ed7a22a42bc6094ecd86de09aa761cde325de3bd205dc9250066011405d82cb2771214615888509d3b05ec043882b1182520a741c583093d384e2428cb31beb000469044e78232139a61ac49525a130ce61a8c3306b936ee24284831d6d121e0be8e5e80d701ac2434da7830e067c7664d7b82f606347674d2f805620ac4518087085610a40bb8d2e91bb237476c493b927653326bcc18d27c9202e2bf880a8b03160484c4d778dc6456a6b7c17503752ece5fb8bf50bee2eca1ddc3ed0775350613f80331a82162a6b6c1991e4135a613e827106b935860c9819f1fb9357e0c98dcc9a97) (q (ReplayFast.packedGroup 6 0xa4c74d4ee39d862b0c76bc51515813b563bc8ec395962c1428b8b0c9d3b006412e816f08d6142435091229d37013c0544b6184be2d842f28c8c80930f641bb83330db61b6499d87170646012400e890502993a6615394428093082410a837706660f6436c84410db64cec0b780490299398607c80ef00aa13a437384a722924cea573c3770666051c38b8caa84ef0dcc191872922464a44937425586ee0c8c1ae827715ce095472bc0f9292d363e27685711b1d38e6a6a914497a352c45e84e13857e090a706c63f056a4e54336866f0b8e16fc692875f25821bc428584749c0b00bc05980969bc3148c2644649856619226c9c7610f65363e25b937c9acb125c8854d6188ce4c1a699c7670675300e20f844e8a1f1bac372850e97731bac36e84c6976f300c5db85f31771300e2fc85f718051e2615b93028f031204699465b8f02196c3c494929abf073c9324c6180563a72261d383098530c601f8c609793092c170826a978b094c6184bc386460dd41ae4bab8c0644825d3c22508192e965d28bc3174e153c5e44ba5978a2e942a18baa978b15142a48bc498cf11ec6334d4b81662d8a687c0512672046e08d80c482f307040bc4c1b88ee306a2a6c41d0a99341e10194ce993315fc64c49019f1624025f0c37f17c1341606892b486571c14195412b850a04aa0e5c5a103951ba605c86e899f712548e34c278576309a653c021194d33e632592e69067020c419468389161a0a078c03901e1337601383f8997b1c4c1224cb78f4a1a72490c1cf017a2532293c921053505e695d857902f204b42934caf90564982656c2d903ba2fba2fec04b0bf932a60fc8ca5816644ea64fc82b1da9325e05b80a6862f0b0495b42799a1e013416986b1062e09e2647c86d014d3226687805123bd319e15b863f08ea05ac14f4c6189024bf2625c387272919fe191837523c112262e78631091219fa623c69107d21ed261cc0e31de930c61f394da985f42f482184b71e49307e7f79009096e3b9234bc2f306f6049a216c02b21c210b216ec69704b60b7260dc787242d30566a780a691330adc8d4449389262262609c57f25e6230494c91c91121303e0c48f64981711dc9764bef808a53725f0c7f70c221d0a5e7c37f0e121fe43a2436384464f2c20983db278e01bc18a432b86c6038c195445b8e46167422d4bb1973a2e643e28b84975b2eb485e8571212d2eb62b9857721192c96862908f0afa42d2573c359068e0532571c03f09024b7424e4ab1a33e029a526c0ad07ce02aa0c6c18d191e397a0c6ca4d1d5e06347944a4d8322065471b49058066090c1ba83bf19520352480c4911fc50476254811d01b1234e01b92a2917b1c2c3a248b1a63a529a452c3250b09110e028849108851bbe15d82810b8609021a8c47b016a4502166c327083e50da01ec1a5007907e605d80a682c3218c6b24021859a0b7c43180a719f20b3416f8863014e0084a51841f19ba4f8c0b04165918224da0b0c021059a0b7c43180a7294611bc64f88a50552022c9b88177101a3222010c2cd114a0aa41a1835106460c9c0b288c11056022c96f9241011205dc60a802102c105960fc82cd05be03144528863014e4c842508937093a44b42418d0708fe0aa41a686ef06a2107c0289339129a482c1608021011220c48f982e919f622f422288b10d1211d42af8cb703c60a2c0f981f102ca2ac2458c325064622c245ec32506461a34458caed072e2b9a454c0a719cd22960fc8c4e910b125c876927b015d21c60159239011205dc9b94863864a4e5242fc57f005a4dec25b845726c920fe1929366904b288c1cb8a388f3712049bd45bb87e625920fcc0370f36482c0fc82b30b7507e616682df069a0d0c206913b104a327c67c83f3054e07e2412d13b059a208e16f80a68f370c94965475187e6269a324c09708ce079a2ddc3250b75191e012863784ce441a2ddc09f053116ce192936889670ae401b84b28b5b008c65945a58326022a2c2c2ad0531141623c92a089df0be414c44c3917e501a259c28113f10f061928850859b32bc1e08ccd19ce0b3443690f31ac90b3619290f318c2003416643c19a9e3332166c2cd18cd0eee438849a865f0d0c1a8814e84fb11940ba41f985662b8a0b0c14f01fd04ce031814e807b140c406400f88f600bc8a9400d81a600f4099800d001e3a1405d81f9090a4c04436902118ae05847a6400f801a04cc0698e850176003c0fcc86d1bbd003e436902304fa520a006c3c11e6600f4099800d065e0f040288491017607e422f83bb08a6501c22185cb1182228c259800f1cee445475744b39c7e445472543c1896604ca007c57f001d058624e817b02c10cbe006832f007905fe0288491083e05fa197c0bb00720a260288491083e114c0bfd4fd0511003e0bf84850c62003c495832f037e07a44a68d3907820be4526400f82fe003a0fcce7518ae121406d86310836009c24e88c1118e22fc451891527fe10ac0fc85ad0b6631347228083107e4e0a006c13309663ccc01e81330966130a004c009001a4e0a261d3211cea23044518027195a10aa259d321118220ac17ac1930556022a13ecf63118109c602884911f1609c413e928f05e9117e0ee891c8783253417e8d38877715fc750432fa80e231c464885d122a07dc7c28bee85bb16942f441e18e2e) (ReplayFast.packedGroup 6 0xa042868717066616f41648177031203ec19185a709fe13bc18a83db0882096472b8463258214c429b877f06c5169e14083770a1a1c5c19985a709df012416484ee8b4f03bc1648177031201241bb8323062a0f6c2208b811a6204fc225450d85920ddc28686250e1a0422286c2c90312301456f8314859305dc0c480fb060a0bfc183850d04460ffc11d902705920d842998b5b027e51cc97d875c859308ec02484bf03120c1417783070a1a0ffc104840b0b4e0bfc5cb813f236e0b242f1818b18aa1d7475745e386ee392c2f18c328ebb11042f1c6250bc6112a164c19f0a1a012418282ef07fe08242d3818719260b222d3c17702e211ac057450d82ee01241bb850d08ca169c0b980ef0295169e2d382af09c9169e286846302ee06241bb85a706c2395c352c067029d169e0c483770d491436182817701f614342d3902709ca14dc237850d02ee062407d83770a661a966a98e570295169e0bb80fb29e60ddc0a5817700920ddc19180ef227e398413b8b51088114360bb80490e26462c15d80ef0b4e4a2c0b9850d0f25169e0bb8305204e1a9415d823b23161c4c18382ff097e03ec191848709ca4bec2988d6108de1d7427f878d0b4e2d2c20346a5a31606241bb8d530fe6395c35293cb08d211bca2a83df0ada16625b9c24b10c92ae655b8ac115722b245b4c24b1d9a0dbc37c93d4961f034c6e14b0785f60a620c4c18905f60c1c365c049053118ae5b48b710f962dca2c2c46719a50bce2a793e6852f44cc182930283130ddc0c486d90e2e0cc414b86cb04120ffc164c2cf08810a5e1bb821f060a35040a3418980924e541bb82c9043e0ccc20591b70c5601248eb82092902409c1ff80ef01f212fc58387910b0a0bbc1798b0f088235d464a8c5f03120a5a587c2590486216c2e4458580921612583c2c90092475c11180fb176918ae140862d0c5608ec602831495ab2c3c583854f15a92ed66b084fa890f2ed42438e4a976b061c0c98f3e96db3d5c0c38e7a96cf1c9c39487fc88031ddc3ba9048859310041644b2b96ce2dcc28a8b6896073a7479f818b1fb50b2658193cb07b601245b682c896074f2c1ed8049160510061bb840104fe053a200c4bf08022cac6b1440186ee0c8c2008333009248ec74d8bb49d3b065c0be8f869a63409c69844bf8be2516c25f4d3189ca2d460b9846b1a612d265b98b51074a2d225d9c5f1270a45bc5d944bf809212fc74dc2f916db0c1414c4ae18bca18e42478b110d4512fe0248ae1097e0c1c14c4b3d967a17dc5b64d5380ce369a5fac5370b352c5e25687690de12c4639483df08812b9e1048ae6897f2b845fa8315097e08ec58845ed81de216c72b841f0bd510fe21f8d530bd92b8658b8bf505f6301457085f7162530161ed872b04b6110258bcc0505f62c5a730c3dd07fe52042724c058092301414c465f8cbe11f26d3c223029d301625f823b060e30126c1c21501ea051a5fac23906160c3458884bf809212fc1798b0385fe0a62478c8f117e92b7e03790e8897f2b7c2d485f1097e0c1c5ca8bb71606395c033843f08992ede5db8aa496072c0c6abc377029512fe58184bf00722b9a56fc5a9270a0c4456f4b97972e355c712818b1c65355e0c19192972f06646d34b038b520ddc5cb83071b06355a56fcb030bf22b7a726cb3d0bf22dc26c1c0f90485355e655814c996b0ccc36f80d8972f087c2d48b9507fe1cac2208209059d2d6e09f8452968f2e5c2fa8b4696a72d4c5ac87c516b52eee23882a0976f17e44f04b95976e2eec6024b8186ee0c8c20f80531cad2dfe28d851914d52d2e12e8e5696772d145ca8b98852f35d462f82971b0501261ec804906ee1034598c0bb029d1b2e2c58146852f0aac3bc8b4a84ef09dc61e819718a909de0cf8193196901261ec8223043e082410a804901f203bc198829716fe2cc413b8b3b165e1b2c220905f18b11b2e07d822304123a6c10a821f0d964cec3af905f1d5a2e0476b8ec2970326bc5c48e570ef209646d48eb496ff0f645af8d5700aa110259dc2970412012407780f9043e0ddc1ec8b3b088235dc99d92a718a52cee14b80fb044608240248e9b027e03e410a821f0d964cec3af905f16fe244412982590486395c7508b3b0b8646c25bfd05f056a3a8459dc18b1daa3932365c35b06620c8c8a4846f0ece142c5c08e570de208ec12e94c8852f03ec111820900923a6c07780f9042a021459d8b7f00aa355c365819f030e21648a4846f17020a5c72b4d57a296355c7da933a9aaf452c9e246cb809204fc59d838707da0ca46ab86cb0056008c6f34d578446087c104821500922cec5bf82a31702452499d891104b2255c72b4b8188de11cc72b825905352dfe1ec844116be356a59dc0fb044608240248e9b0662085410f83d90a762cc413b8b2f033e2cec6ab844096772cbc0c3819f06622cec12c8ee9052e2e941dc8b0d15b2152458e429786620c8c11d82969677395c2378b3a852f0d6c12e82970ece2cee8a48f78852f4cec8a494c91d8d09de1ec83230e52458c43a87650fca09dc22092c105260a5c74e8e569663012410a820907b21cb47308440965f2cbc5988b7f0a9e2e2a598c5490a8a2e02597cb31165e150c59d4ee98ebe36a43c942cf809e0b3c0544e9ba4d608c43af933a8093082410f837707b20ccc36c84410092))) (q (ReplayFast.packedGroup 6 0xd861b78bc885c30b845b94133880e04cc111821f22660d82099c407009e03ec20981330fe218b4299413386ee101c13e8363031a11e402784131aae44cc09980fb170a1fcc0a7853700c611bc0da4133880e03ec1bb856f06c213fc899821f0266395a230c36f2769101e13e80fb0dae190491887910fe22de436b87130c8248c43c986e70f221fc43f687f3064609641ab920f0f7a09f41ee82551622013c024872116ae101c28385d917321be423045d98a760a2c597450795be2eca230c731124e470ca328b9c880f1c4c320837724621e4c3738791006e08cc036809b0522118420385d91a72029c27488ef165e141a390c641158d1b5e13e8b11009e1b5c2098215043e03ec5608413042a087c1118acb236e2b0c28a90bd0db31f2c3e08ba08daf0d8c191825906ae483c36b86d901f21edc82e41c784961c841b79479124e22248e19161071a071ca3447b786c61edc0248255031a01b40318bbb28b223f2432c23305311ede191825906ae483c91d475d97122ce42a48ba28a0f141c8174757967a2dc236fcac5159217e455b46d9864609641ab920f1aad1b5e07a81b686c709641ee804906ee0d8c2398171042a03d40a546498c9223f22bac5750ae23e42324c23327c2025a316c223194517865618ab50a922b322c5cfa30af240b22c2c7310a1b4624a3244ef9c9a2daa243cb87170617e459f436384aa0124150427d84b20f7412a804902ee121c13e429d91e22fca13ec27d009e088c20987f302ee095402480fb031a0d8c14e847108ce13bc04d801303690a760248255053a13be07d8049009e095413e822308261fcc1b182590a1a0ddc11d80fb0092013c588827d0446104c3fd87f30ff209641ab823309de354c285814a8a1b0ddc07d817708f214dc9e3814b08de2d8c0318e5686c705dc272858505410a5e230875684fb05dc12c83dd04aa012407d829706c65204286827d09c914360bb804906c6095415980f90eba026a285c33101de03e41918e5710b611bc2389455162d141e7f98fa5209e304c82244efa70a18b458143639aae0a5e0bb825907ba0954024821f052e0d8c243d27f02e10d8e0bb8361172e0c5601b8648859306740c58ec8852f0124588825504b20f7410f8403052e46dc0bb948101f60c542b39455080e0d8c1648487097e2274373875b091a10c225fc17715e23b0c0aa8f78890f14641d38aef0f9642f21b1caeb088215a4283889d06c5110623682a0880f11842328568862b05dca40831510b24d8c3c88189080d0c5612f828b0dbe1b9c3c78315080f2bac1b1c3a716190c56164854915e60e9c58e42c995a22b5c56d85170f8a42f212fcad504be2b6c2a18ad2852f05dc07d827d9ac20a8212fc5450a922c2212cc2551622013c02480fb06ee10342208223043e082410a86d9066603e4a40864905420a5c6b084ee84ab013c02480fb06ee0f6c20684410446087c10482150db20ccc07c83db08821b6419994810e4e049c6028b11272a192414b84ef0a66358469287f1047608cc3128b95014e2db20dac3771cae007c0198146831b0ddc0778cb483132eb4592414d8f7e2e2a027c1b50e5e053407780f9031a013c0c484bf05be03ec1bb827d047608e412f801f1aa6019c0a78d1521d20ffc55c80ef01f20bec12c825516220a5e3968b5f165e356a12fc99d1356097c37c8c0510ca09344d8427d836a053407c818d009e062425f80fb06ee0c8c14b827d1a860a040398c031cad09f60339427029e0ffc13e42978e5e03bc07c82df06ee0bfc1778307052e097c00f8067029e0b241ff8440859303bc07c805516961894228425f934226745b489aa836b053419880f903120ddc19181b50e4e516c30b86230e8a18342058407029e090c03382ef04bd06d60c6804f031206d410f8ac8852f4bec6b1427d8502358c6b441b586ee053c0378ac8829b0ddc0a6837706661c5c2c5418d831a062410a80f5036e0a3c0da847900de449a0c6c1890092063414b806f00e64b648eb80f50e2e0ae48938ae726c209f214bc18d00920ddc14788d308ca17840b88209028d0a3e1bb8d82831b01241bb818d01ea52041048b30831b0ddc0a5837706661c5c38686db0dbe1b6402780490646088c1ff8209042a102c36b8d69258e1edc286828b05460c1c5978bb121aa3ae47978ccb20a5013e25f804906ee0c8c0bb82c906c60a3c14b804f06662b9c2d3818d0db21c5c1ff8d690a19013e14b828f06c605dc0c4804906ee0c8c0779481251605cc104846b08de142428582770176246c1458b4b009e1114226429782ee02dc813428f86c605dc0c484bf06ee0a3c813821f00de2c0c14b8146851f0d8c1648189097e121c11183ff043e1a9407c80ef027e300c5838255192a061c62f4255888209541478314960f0b240248b068ebb119c14e46a582ee0d845cb45bd8326061c79a45a786ee0d84111814a8a1b4d840b6436380920d8c17d82c9053113be2de819f030e324a1b1c28103120ddc28687170c2e170c199836306ae1b8c39484ef0b4e1e4c3fe89252795178e0cf8cf08b7b0d6c1ab8c55031630ca2d3c3770502143438b833306c613bc37180ef0b8605dc0c480fb0a661e3420584ff0d4a516227fc46308de14c2277c35702ee062407d83770446369c6a993cb25b2395c3f9827708c611bc29b436386ee) (q (ReplayFast.packedGroup 6 0x5b636185c30d81053671f8e77030a38aa099c037012503e60fc80c480c709fc03140f5925e24a4471918f0b721b4c25d40ef8e564bec5ca8d7480cb029c7fb40638066509c03c405585f646b2029c46308e219c2027c2230ff61052024c04900c6013c1298864809f0ddc0278063064601548c580f901de0d4c206813f081e1fc410f835b12f2007c02993ac80ab01541bb804f00c60d4c206821f081e012403287f701ea0e9c576406586ee013c0318353081a087c024806502662bc41bb804f00c60d4c206821f00922bbc02a8377009e018c1a9840d043e01240a68adc829f1d342a483d711c905361bb804f00c60d4c206821f044601245758049009e0ddc0318353081e10340f2821f0412146c56787bd08c224c447485870a920ddc027806306a6103c206821f00922bcc3f28aec826701541d380f586ee013c0318353081a082410f8ad900aa0124027837700c60d4c206821f0412085411180fb0a6603d4a4084be81eb0124027837700c60d4c206821f0412085411180f520be1a9207ac16d02e20064a4d406586ee013c0318353081a087c07d8b0500aa0ddc027806306a6103402480fb00c902be8c1873480cb087c03240698a920f5ca344065874e2ba202ac377009e018c1a9840d042a087c07d8ac106ee013c0318353081a0854111806900ca01542078209043e012405787e5158d032e6848586815f2b0c564876b051e0ca2034c06500aa013c031804906ee0d4c206821f0412103c10a822301f62b2c3ee8ac3029e139a032c377009e018c1a9840f081a085410f87f7158d01562f8945b00aa0ddc027806306a6103410a821f0dbd01562f88377009e018c1a9840f081a08541ad804901f61c5c11e833301de04fca2d805500ca1f943f8850b04ba11443ab40658be2516c5b78b3b18062d2a031c0630be2516c031836301ea04cc0c6827d009e0194057846300d251641e2406984b209f41b1818d01ea04cc031804f00ca17c41ee825500d206d419884ee80d30ddc07d804904fa0d8c0c680f50266018c065804f00ca02bc12a871704762d246a985330cbe0532032c5f1228601a40328073080726a400f40af80c60d8c07a813304fa013c05783c589de1b7c0e3c06f038d0cc603381c7087d06d60da8b47172106d60da8b410be62d0a0dac5f70bf22e32057c0f50196013c03185f104b20f741ab8255162201240da833100ce02bc21d844c86630ddc38b833301f6142a14ec469286102be05781c7843e03120dac3770e2e0ccc11d804f036a18b406580630be20d8c07a813304fa1d5c8b791212652104c09f862b066106d6031836301ea04cc13e8255036a1c5c0a641b584fa0d8c07a813300c64e1459d85f104b20f7412a8b1106ee06d419985a70dba17a42f5848f087a1a8c239856d0296088c2018189090d06d606580630be209641ab8b11009e012407d8377036a354c28541b58ffa2d6c20940cb84aa09f41b180f50266018c389918b009e032c0a681b501f217c48a1806500e617b414e41b584aa09f41b180f50266018c38980cb029a4e1456f8ac6829b17c411c8b3b1e1a168c2f48ae122dd032e027918b00c617c41b180f5026609f43f884130196197436240cb8be20ddc09f829108a613ba031c36301ea04cc13e825907ba0d5c12a8b11009e0ddc19180cb0e26071c0a68063036a483c3f88b9901f60f140a783770df22cb45be854908810f165ba86f9170d06d61bb804f01961c4c0a6806306c603d4099827d01f6104c10f814f95821be4564414d8fda1d12031c04f0196071c1bb836301ea04cc0c6827d04b20f741ab825516220124191814d080e483c3f883c5095a2cbc0a7806328aa06d2256c3770883053c07d806f00c601b45c28bef110a34e405888b31a6a481485140a9808a02a2203c04f0196071c0a6836301ea04cc13e825907ba2c440248413043e0f1656183298bc20ca455d41c784461fcc209414d84fa0d8c07a8133170e09f412c83dd06c603d40998b11009209540658b5905322cdc5d08549095a087c9de87f11731032e07d8049162209641ee827d06c603d409984070476071c1e280cb16aa2ccc5c98b7717222e0c2a4828f0a0d032e1e281c706c603d4099827d04b20f74588804901f6159c0658b5308821b640a68b868acf1bdc3818b7a89cf2aec2f084ad95920ca62838acc81970124588825504b20d8c0e3818d0662032c1944441895a2e8a194c36301ea04cc07d81c70a66101c151827d04b20ddc09283290296100c22044ad8eba2e242838b9e88833e0c7558f25217a0324014922b1eed0cc61b180f5026603ec299827d04b20ddc0a790e908063b8c85e40cb81f60d5c285804b066203ec1ab832308820a840658473095911061ee93c909ce129c2208568878b071c1bb840704760d8c07a8133031a09f412c83dd06ae2c4402480fb06461c3419982330e8a483c3fb945b029e0f142b384e7165e16122b3c3dd06ae159c28593c900ce1bac25387b10c4d161629990b50a16019c59543c5883e012c0da41c7880e0d8c07a813304fa09641ee82551622013c02482230c5a104c3de87f9169a08ec5c783c517361bf45cc8b57166a2e740e382331689071e3a9831d038d141e3e28584880f0954365428f8df21bfc5cf4133842a51ba07ac40708f204cc10a91d701ea0a3c38b80330c91) (ReplayFast.packedGroup 6 0x19d416f808907e6104c520917f0c42182430e8a4913b2292c528816d846a247a08cc017245a196c0b684811562127445f88ad1182228c04482df08260fcc520896508e2118c04889ed0232294c3388abd076a16a430980db142e531c21391690e2e475c00080270dfe29444c585c7086904664b2809108e21dac08c81a71a490466044802108e2005c20f81b715760a7c1c981188cb705b4558808905be104c1f9896508e2196c04881ab0366349455ec9ed0902127445f88ad148211c42318a530ce20ed42d48613142e531c8b48239000200b452889d9086e17dc798465b802e48b20b6c08905be2ac420983f312ca0084237846308d2107c691816d0cb648c4529847108c6107c04889ed0ce20ed450b85c3256e45a411c90851e2a29444ec85f7149505b620f8d2301120b7c20983f312ca2ac4010847108c641f40cb89a70122079c55e875f0ce21b4c0b64abd88e2118c00b8421283204643b592bc9577348c6c0879b19052ac6531841f157625e40598ab108992aee16f80891576029c7d64abb85be022420983f3149d2ac623884630b864422044cab1016a0222491c0270902233e8838923298d022620f8ab12086022446780171d3e3a4405c80a71b3a2b8c75e85c3157609848da4abb8112410c20f8ab11d223a7c05c8d9d004e441a48dc0170b86384a467c0bd156102268218ab1002e107c48d9067017202f43ad8e09014e404c55d82b5157a170c467808892372ac405e9043083e246c9d1882b11821d6c99080e921152ac65589013003611a48814ab188c6005c5648c4922822ac2564cac91d552b3e25b935a959b107c22589689593425c20f907320862b1615280e8958725a4560c41f08912af616f891a95770b7c361841f0846179c83390ad11b242ca55cca53144e0e5c51e4ab78df21cc2075c183005a03aa55ac70f0b912ac62648c2f12d528464d38a2b074e294a2e3c10d06e2463439a45bf8b863a92193c5bf0b8e170c9cf94b881af0c9c06b94188c9b120c32641818302469477b48b39166064c0cb818f1c6526763f684be87130e24815491b854a404a47bc6630fd21e42478c7590e0e1f5c3c648e586f60c348e243618bf20d82468c7f106e60bec09348cb843e4ac2459cd591c4e067472d48a98ebe1e4a453c0bf0289035650987cd1421011e02380d48233108452994190dbd045608c81150ad9229637c8736911f1bd43e58734911314a43f79184910b14b40a8486b842a4ac2432c37b05fe103242dc70917c121169cd808a907f0dc43e286c9821a51d441e884522aa24cc26b86c90e6920e607280e1130d1ede7658e748ec3038478e46e7843e4402343c31107be1f9420786870ec61d8437391bd277a08343db8349044a21ac64d8839092a159423a841f086120e633286c0826b4cf48c081348d0f0c443f283df237a4ef462387b5041a1edc34382a08f6f1d948b18875188e1ed4929801921d91ec61b9840e8ee3184c224425b8d3a096c351476990b617aa3aec3f3032651323add33f15611406280875b0a6d1d5e5fe8bff0f9a2f9a3a2cc1b0d6a1d123a9d1cf27ed1d161c592f68e4323041518d2e830306040cd8f78842f085ca384575856615d447e46ed86e60dec12246eb854632ca370cdf529751b7e44e82468db30a4c3b446d78efa1e0c960465188ba194216ac2d522a11b4e15b82d922a11b2e15b847b0c7e19c401b92311b524e5447e82d725ae091c0d383750d4b1c4c19940eb819213cc25b91451142229c87b914d221e03aa32fc55f27e119261288679123101f62b884ed25e9018e13f806300fa08fc38b91d68c770be48d6462b993e4daa313c13f203917b62b8941680f7012c223807a8bc30b6468745d99a4a19ba2d3c64b1829168e31f847b08e916163f087b48aeb44f4123456788e6490c31d45478c7e4e546d4847b0b860f8496b867083c729340f1453f8b52453a0a5c6b52405045e08b814a84f3125c13c4533a67e3fa2285c03929c5053e28a81eb0f82053a277c10d0b32164c0f285111195139e37c82f311a21cd225fc37f0e8512ce1bf87f911790b1e37c84a3058d12b638594a0890f086c220c091037910fe3ee840e88771c34a2e412382464e4a203c7ed081d0f3e6c991910cdd0f0605b912686631494263428f8a46131a120c241199909660108d2684830b2c452423d851e08f443180a7198508f612c82a3107e096411e82a902c108f6120833104b20a8c191823d0c2a091c01b8c4e847b0a3c12c82a3064608fc01b823c86630a3c12c82a3069e0d0c198424184b20a8c01989f9050e0a3c12c82a3069e0d0c1928863053e090423894a305210cc614882418dda1b8419185c904810a3e19884b3051e0582198c3c104b20a8c37686e1064a0c8c2e4833104810f1602884911071096612c816086c712542c681d725010ca62488051279a1824222425984b20ca4259828f851e24941b1427d84fa3022194c25901760a3c1948d4f0c620f144368c0d17ca31721e2cc4109323072194c25901760ca21b1c00d194d0cc617b8298865333841478c251a760f3c0b0427d8ad61dc2044c02304fa0222147d3a91ad509f64478abc84bb173c530425982c2192c45442558b3a23dc45d85b8847b029c6204209812203120dac53f0a8e4c4a0c6c97f0f8e25ea0c2cf970aea3e520b8c7692581)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe5c4eb43e98f6a014c6d486df00fe10842da933507d24c9c29d8aa506d61f4454587db0ab2273453e8111232a0a3c53845b580fe192c36f885b0f6a21ec59b84231b52107c3548c070b6a278c3108a648b6b0dac3e38a9b15461bdc2ce85b4966f11c4231866d166e2a9243dc7b500a601fc32e887b00a6199c42d85c108e2108c2108b3fa2b20a7a3dac7b510b62764527862114812cf61c19104851f1c441474b3b955a1f0c55540539b522cec42d805305264e5259dc7b510b601fc56b89e10c3a276a59cc72708e2118c21184690ebe461c68b4b378f9a1f1c557866315512cce1fa83f71f1d1ed602a84710f6a0dec584405388e2118c337861500a51ed600b87b513c22cc6331865d04852cbe03a844a8f6b216c02a807f13ca27843548b2f13c61efc4f383df0f6a1d944eb91cb06e60e8c4ea4b2f80aa0dfc5864ae18dbe33d467b8ae0965b1f2c5234b118f9a1f3c5464b0d88e22c260938743081d236600d8469015a0834058485b8dbe40f23a1c3d905411b7e2f888d90e86216c58486630cba1b7c2118017083e2a7c7a782428dbf1d0c584865d0cc608f446c85f100aa11c42318423002e11a458685f916221ca43ac91870dbd2c9634585e696231974331807f164a1f1c5888b2d165e0a743614b2f802e23441234b2d8846107c2f58b2b868e44d2592c423083e2a8c7a789e69623108c20f8a4b1e9e2762586c65d00fe108c20f8a930bce17ac345834706a62a6c20787c714912c2642d874311b217c402a807f0846107c5848261161a179c2f5868d0d162c44573844d164a17e454c87bf15352c961a9834700fe005c00d8aab155a1f0c3e08a51151a10541128b60962311c420f85f1084623643a1885b16122c342f3868d0cc20a6a586c41f153e17e4549877114c12c2642d874311b217c402a807f16122a7c56a8aa113be1efc3e5837b15462a148e2822512e52c26211841f0bce108c20f8f4f0d16278c4f287bf13cd216e2f88423083e216c2f583470e91216e2f88743002e216c331865d22ba090a42dc5f111b201fc550885b15461f0c7038a4a90b7236455087430be211c42318b091496216c338868712e52c268b483ad14412c0e2ac84e08e8717c446c80550846107c54e8f4f0bd60d1c1a98743176e2c0c2078a4e940b08944bc48d98be2281446c8ce715c12366238846927162362570c46315c12b7656e8aa4960b17d44f04b03954a0fb403f84210e5e1f1c55e8a9515521ca43ac8ce7283128162f8807f002e08f45028b031612014c123915d0e262c345888b050be61f1c54d8b1d8e522c5e3ac92c0962329442f98a48961b2c0c2f885cb00aa2c1c3614b09960628142e585f100aa01fc3318b050be62a643e686c3160e2922582cb03140a17c4582878f15d225ea583c6971e120a723c7c78f14bd2c168958b03940a17c400b8b030bea17dc2ee8a96960717c420f844913b52bce00b8242940b17c402a8a050d852bbe2fb8a64940b28146d44ad98a2a26ba502ca050cc2537c575865d00aa01fc3488ad906e6049a56ccad70bee2aac56c8aac940b281478d865d00fe2bbc579897f12fa1efc4bd4af38be201fc5748ae695df1a446d44ae9883e01c42264ae794ca299c3df8a68940b17c402a86c28d5b107c66f85cf19f9035606a8a0480ab1ab457386ad15d21974330807f15d601541cc8aef15e227b43e689fe95e3108c2108af3147a294c1d487c7144e2bc45574af3884610841da83b10f7e285c5158a5515e31c5c8ac4aef95de27f256bcad713c92bbe55583b114a10abe157895a95d7005c9a74ae98d5a2b9c00b8d4295cf0bdc8d6478f8be62992356c2df0482118c3c786ad11b22b862348e0c91b3107c21185e719be33dc46c8cfc95bf2a9454e8add8bee27823a1c47108c646743a187090cd11ab63c786ad083e11245314ad595aa2a8256dc9fd13ee17dc4e94ad98f86294256bc9d90f9a278a56aca9f0f9a292a569ca4114ca1f345334ad195522a943e38a4e95930c144bc4abd954e2a943e68a4e9237246c54541ff88de00740ff8d6e957725f410d8a8e92372a9c3e58aa490f72aa43e38aa48f1f11c423190a68b7711c4158829e81132aa43e18aa680ff107c83980891d56410c48d81930102425c240807e85e313844b641eb98a249140f59082855f17dc4bd425d88de11a4a2a856c83d307a44e481f3138508d683288728233006c23482f1061202b2044d043046a325c2318017012e0abc08c80891f96404c20985ba846b04640448fcb002e08d47858abb0b76404a11ac41f0232419c211823501821e3c35b86ad215a11342f3825d21651e3e08c8235057a35446aa847108c6108c234866d0cde1c3c43d8d010f1d08d608c8d5508d2118c80980891f960fcc2098d511c1a08d45204abb802e3c2c2094ab185ca298c30d89e0923702247eb4881942e109e1d18a2a874b02dc78541198232109c8094399874a0e641ce89fe874b27b41d28a52873f22044f6839f142d22061cc839713d107a60f581e9148d196e32d89e9144e0e9450a465b8cb627ac1da8a3c8cb70e7c1d189fe884f118c1e0411981120b7c08c8fad014e022408c8427194a3742213c089083e04647de84811f5a12744618821004e2b8c01f805d1fce098448d41198232410a11ac41f01662204365411995620b7c08c86c50d82) (ReplayFast.packedGroup 6 0x17243878775157728941d68aaa8eeb014c03f838302160c0c21185c90e1e2af425e87cd157645cc4be430387320e0c25e885b0406042c029807f002e09141238b370eea1f44211841f1e9e14a45ab8a8b150a0c0c2f98b5e966f0e6400b8247048a0e0c25e885b040601fc2388463166e14a42968b5b151a1d645b08c4706062cce599930d10ed2cde00b8399048a0e0c123810b00a601fc3bacabd06061b121ccc05300fe40fc3ba839891e3108ca5a439980fe0e0c08580530406216c25e8b6b166e1ed455e839911e225f259bc05300fe0e0c101885b097a2dac81f823904662aec3e68a970c9e27f2478c21b06122cca27dc44b15a50e0e0298017070613ec303861188461c2430885c889f712f442d820300a601fc27d852911e22d6227dc3830216014c03f8423002e13ec1228709166e172227dc07f097a022442d820308e2108c210870d087645640d784fb16650e0e25e807f08e2108c210826122562cf4044838304661c3459f4383a25612f41308b3d07062db61d68a2296d701fc294871322fa2d6a17ec2fd05352d8e5458b618fa22a925afc3f51fe92d6e5ad8a910f8e2a325adc7d10f922ab259ecb3d13c12d6655487c915152d5e54187d1152d2d5620f8b538c3a112225ec10b00a601fc25e8b528f1b16742dc4607a36e091225ecb5510b61444101810b0a5214b45238a43149e042c5248017097a181c528915d0bb9181e381810b00a601fc3e28a550eb21b9c3c68a4b0e2617cc50b80f5267912f60858a490e06014c03f85f1097a29443e28a5501ea1d6499e878d0e26285a25ec5f114921c0c00b8db50c0e0914525843b0b3a036c2dc925509792d5642d82030216014c03f842316aa14a4387878d148e17243ac8a550f8a293c3088a5096ab042c029807f16a7294c502c775207d216e42d810b140a23645294b458c46091242dc07f00a6100442d4b038842107c581485b91b22d14101810b00fe2af455d885b16a62cca55dc07f15561f1c557810b157a11c455d439980fe2aac3e38aaf0216108c00b8421048608fc38b9159073228f255dc29b08e2311c3b2829e90b7216c55d4b53861225f25a2c8d907052b2638584c68707014c21183830e1217243088aa68707005c00e91b7144e09141c188bd14ea2b244cc810518712b2671e861f154d236602987908c33108c2e4861929bd080e101805311b2080c502c053080201fa46cc7911371080e08589a700fe006c2348181040626dc3e887c7135e26ec4da93350fb602c2101c10b134e0604029807f040626bc3e488f11375080e08589a703023d744c085231356007400b8101236e30e44d1418180fe11bc2318017084200744dc85370f9a26dc25691b70e16049e07f84ca8217049c46c8a05021504d65528aa90f7e2a9a085c12700fe2b240858b45030204d45458aa90a5a1f045534181824e014c03f879108022a9a09ac8d91592080c237846902162d142b48215024e06bc21d8a8b139a26545388a231552038c2a48ef88217049c46c8ac9042a080c0f281810be2014c03f891b0f2206bc296918b139a26545528a711446042c1b280e302692d1646c805311e20dfc2318ac9043201fc23788bd0a5e10044be4ac9824e25e456488d9024e014c03f847108de005c00e820d043e3edc07f922906460dcc5a28a8b136a28e44e681551eb2322c9608775154e1d648db8aa916a31f145524b4587b201542074ac980a611bc231842115921e442988b2b8e22132a564c07f024e246c21d8b4491b311c446c829b024e104c17c897891b3104c0938ac88e87005c3878cbc8d2f118c00b8095060a026a093c12710f6104a093c8d908e21d0c46c801716561a5c0938b4f86e608fa595c8d9164b11c414d4af188c6005c57848d980a60c1c36088d905262efa570c55d22c51af600b82468303060435e887b860e11c43a1c2fb05351b9e211841f16491af602986c5030112fe1578972830325e4029841f0dce4ef435e84bf017e060225fc423083e1b9c1828b2b0bd6014c35e8a9d237a26d400e846f277a08340b7847116da12fc34b8743255912fe5828add152a1c2425f46bd8846107c1828b2b0bd64ef4112807f002e1a1c35e829d160e0f6c09387b106fe0914584870f273d1b9e02986e706221b12373c471169e014c2318017237a27ec04d8e991cce0aac7fb46df952a193c55345b5976e2a520c0c44d14c505360c0814c80ab0be46a4405380fe1b7c43d80550b6a2d441ed80530dce2b842378017003a104c09391bd041a08941bf837301fe05bc77d8f57030626d44db89af0d221f144dd405390f6014c1308b4c96a316d402a841311b216d25a6c0170036107c5a5cc8d23612b8643d80550d862b82584cb0916962a443df8a8e96971f143e58aae96132aac55687c1151921ee2da805508e221ec1b98b0890f721ec0294b49883e112a5a3c5c30cd12d165538a23076e26d2578c09b0432025a2dac5b500a60ad44f68a4f04c201fc2388017269e090c14f8a510cba0e1c5784b438846107c3468c06968309341374b3994822c4430b8abc966f2c4455e861714c52c46309861115a5275e4eb8aaf0f922a3a4ebc7cf0f862a4243dc26107d1216e3e787d115551ed65888aab0fa22a3a2dac05500fe0fd47f743e9802e170c122405380a60fa43da9105236e0d0c1c189d51672)) (q (ReplayFast.packedGroup 6 0x1bdc38f93b107ca273c51e83cb063a044443e807f157a108c20f82490c8617bc56b8ad50c42094436182f701a91bfe55e86750d221a2c06a8ad504a2246225ec07f07da116c25e8ad28c872af4126824b15aa2d0c06a44bd88b601fc1f68abd083e1dc222dc18108b61844553445b8302116c55344ad802e108400e84ad0e1622f425e8379024d116e0c0845b0c031874533445b830245a453384cf0733005c12243838c3a1d020c0c07f0f9e0e6422d818113ae0e0c62386db23821dd20c0c45b07660e640c086010c862d545a18a691606311c36d874b0eca52848e089db14ae297c4c68a59145a29841b3824d0dfe043439284a3063a0f1c9e84643a36e2db2300c07f084610843848611011245641ce8a3888b70ecc1cc807f0ee61e440c0883908b602245aa8a6888b711c4234841f16062b849d883030e96190c22d86010c221a82321c46915822d54306864288b719d453189db14ae297c52c8a2d0d161bfc251831d08b6298241cc4cf14d20c0c36d91c114c51e4603f87cf0f211dd641c87748f230e0c895885b0eeb1e4454186118c221dd242dc07f070620e630e8a5c8f2316a400b85dc8303108438584bd0302131a3bacf1b15d51dce00d8469016118463308610897b10842928ac88803108c20f8a610c16276a1ccc07f0f9a0fb400d8469157a13bc1cc839d14761d9462380b0873301fc27787b50f9a2b841ce8a3a86070fac9f542038c2e2d120a6c7190999042e8958b5c81cb20e450d80df131d014e03f8053040605dc0a68401060612f43ba8791207e039455787731dee13243c640e580fe1dd4072820306061f0c1cc40e5840605dc0a68775097a1e44181810b00a601fc5298a17207e1dcc77b80df01ca262c2568a428eeb0c0c200814d0216014c03f80170eea1e2c6da861104891e2e5ac8a4e83071e2c0cc81831c7d1e2e76281871c551dd646c814d0e0e12f41818727040605dc085846f08c63d74291893506864b043af8ef502ee2c841cd8a1501be262225ec303029a080c0bb8017003a12f2200c303029a080c0bb8017003a100425ec107095a03fa200c10b0eea12f4529814d040605dc029807f0f2210023bac14d040605dc029846f08c61c1c3ac8b1d0f160d0c49a44bd8eea12f23c8c46f08c6108429b870b09951dd61d98202897b080c18183998756289a1c1caa70f9e2a2a181d1b7029b080c18184bd073212f40a687750706216c191871316391dd625e807f0f9a12f41018303167512f610181770606042c508810b14a205344e68b1d0e262c421c1c14d040605dc00b801d16be041c3888ce71639053600e820302ee11bc1818173097a042c03f877514a2293c52a87bf14a61e441c1886f166e0532437c10b0eea0e0c50b8a5100fe29543df8a530f6e080c0bb8017003a148c08388ba870712f403f810b0eea293c3c88a5114aa1efc5298b5f07051e46101817700a6118c00b809b22e602523bac07f04060c0c58b820307320c0e10181770216014c03f8017003a1e443db886f09de1d7c18193b3020e216c3ba486f80fe042c3c887b7040605dc0298017003a294452a87bf14a61d7c18193b3142e041c55d47b796b621ba3c8c10b00fe108c21091590f6e1e443da8a51165a294a3c8c20302ee014c23784630e2214c43c847b7840605dc3db8874897b042c5b7807f097a294c0298a0496df080c0bb807f097a1ed427787b710ea080c03f84bd16761f341cc4b3b873628f23dbc46f003a05cc570816e89df2cec3e687c7155d12f62f8820300a601fc25e8b1106461c4c1818b1d16be2c5c1918713163a080c0bb810b00a601fc231801714aa1f145238383013608cc4ec879106de1444291823b1486292445286f901e90e0e085807f06461c4c58e8a550f8a291c00e820302ee11bc029830302e6108420f814d0f6e0e0c291858d1316290c27083710df203842778a4496bf014c1818203021601fc3c883230e262c7400e817708de05cc00b8b5f14aa1f1452385230202291c0bb846310822dac2de8e5302fa38fa5b5c22112c92d7e1918713163a2c5e3e3839b147d2c461018177021601fc00b801d1622041c3888b370a462c5c3e88b5b16af2a2c59ec7290eb208f49604b17948e1f146738ceb162e295259bc20302ee005c00e810716671c44595c421098d2c46085805310b6285c55dc791117701fc0858203139a22ec52a87c5148e148c52180e51de9273611e8a4e91771d64394817708de118c00e92c10e2214c43ed816f074221d4515485b80fe10843e38b2b11b2080c0bb807f08de118c298885b07ee0eac1cd8ed3145228542c6916290b705dc237801d0f1a1f6c0b78875073628540728a2e82ab27340aa8a388f1b29dc0728a28897b080c0858a51097a1dd61d58a24897b080c0858a5100a60c0c1ccc39b14750e0e389929286071c4c8ec4203821601fc23884630406216c25e838307320c0c3ba85290a5a2d6c39487590f1a2a345b0823d266a4b043a1828116651e3603f810b0406216c25e838307320c0c3ba852916b61d6429685f10a220dac3e88a8b14d61be48bb8b5701ea1cda3bac017157a1ed42928775162209123bacabd0be2108c20f86150c162b543ba88bb12522aec3e6933d144d1dd63ba87cd14ea2a642ce86f90b711dd654b8aab0dfa1e32181c399070612f402984230606) (q (ReplayFast.packedGroup 6 0x183c2f544ef88de1084234841f09c210c40908568899f038c2e344bf86ca4f0492344bd8842107c09084e8895b0dc439a44a78e021bd4512443f8f1e2982213c6792689104600b801b003a104213fc27f158510464b2945303e6255213fc411084e0f641bd823d04fe006c23480ad0156094c20690f1039e1b8c99d442788220dec30a861f0be2108c20f860b047a01d43de87fb0fca25fc2138aa115562a6451e8a8f0ce6249c47a91c30c925194a2f8a130a86273c5e28a7e884f17c430f861508220dec03a87fb0fca25fc3de874d0846107c305823d002e006c00e897312f625c44b1945307a219cc49388f5238619243cf806912be150c4ac8bc512d91046208823312ca25f41d689608823185430f85f10846107c30580890f7a25f44b9897b12e225944ae86f506d6193c2ce8733278616da044c089009e294a024c04f00922aba039c07318050a3636f89fa84ff104413f828d159909fe8d8827f082110562388cd08823005c00d841f12fa013c4bc86bb1695101e397895b05be108c20f86b30bce46c44b984bf00ae2d021ffc423083e092c126895f21ce25ca1e9c9c1074626fa1dcc54515010e161d6839d14290e0e20f844d13b505c61ef817086f31c2430c43418566151a18ec3df087d0c0e1bc840681df1c9c07741c78622071a17fc47b25790bde015842a80d31f0403442ef86e22292163c70713390976253865e84930f7c32b404f8ed6013a035c3231209019e033806a842b192c64741918322217a0a6c025295904e62428e82801b0794006412f891613d2085c04b025d035620e8e5480eb25f4027c0d500fe042c027891b029a0c4400b801b003a25ec3e59452809f035403a821504920df42cc8139060e471402783dd04b904e610a82490272107c9d7877115e5092609c821501aa01d400b801b083e0924472841306222cba124c21501aa01d40248413062225fa10ac0491552035403a83df0822035403a837314460ed44fd93bd12f106062388305053504e65318139029b035403a8412827321ec06a410b81aa0dfc03a804902162aa41ef84108217042c06ac1810112035403f8a510f96291c03a859881ab022403f8a510f96291c09c8a1706ca0c6c0248a550a7615642ae8a451386109c088808914a21c7c03f8abd0092295421184210eca45641f28c470cea1a2c06a8ad507a60944430834111f6235c9a1891314921c5452141398092022452a807f084610848db8a510dea1f2c5238139029a456450842118c96029a0a6c08900ea46dc52886f500fe1f2c523813908de118c38c8bf48273022403f804914aa107c08a8a4315a62c0c52281390db61c5c1818a4913860444224808914a201fc55e804914aa17c43108ad706de1cdc8ca89270a7623d437f87b2827329445698b03148a1c7c55e83230e52108c21092c122b21d2c515831d158217c459c86210c12292456b8ad50b3a0dbc1639438822b108407e8525029901d60448075022a293c09c91690c3a290209cc089022a01d409c8a47149e092410a821084930e14520861d0e91084650b8a4f002e00744c582111486041428a80e31e3908560448075022a04e4527846f08c614bc108c383148104e6044807505ee01d40448115095a290c2378463134e14dc28d8b6b134e290c00b801d131604043b04075822a012403a834d07be0f640b88a3f0e1a0e8c514407580ea04541bf840e80eb012443d8aa907fe04541bf80752696161203ac47116320bbc150804910f62aa408a846f002e006c234801d083e21d48b183e503a224fc58c816f060a0bfc10a807514c61834226411580fe04543e581e5009202241088abd14aa291c124876522c60f945708c470a76156434589c301aa291456a83d3022209441dc813916d6262a09cc71f06e204e441e91550daa45821dcc41f00ae13ea124c089042201fc08a87cb148e092417bc21b12c909260448a10842301fc08a87cb0092005c00d801d043a0844584891b28a61a1c1dc89f4842301fc3e5821d02ee11bc00e8211044a05bc4bf83a710ea258a10ec249043a08944ab4249802e006c00e89af0432514a09ac3d90f610456024808914a22ab41ef813506e6103c0448a5100fe045420a891a826b28940448a51076e26dc10c897a8093022403f879704922c2409a80490f7e294417b8415844a25ea17bc07f0f7e104c08ac31112f5012603f82490f2e2c24044846f08c6005c00e8a5305ee10540248115044a084410e809502de14dc4dc845b82022e5a08ac07f04921e5c09a8b090112294c08a845b237d045603f82490f2e2c2420a846f08c62fd2024c46f08d2088c02481150b311056124808914a601fc3cb8135082a116e188897c882b1e5c03f8249026a08f40448a5305ee1c640b88b0906e6116c20a417188e211bc1ab83d902e1116e112897c85ef01fc1248797026a107c17b8a670c42112217bc07f04921e5c09a841f07321dc45734249a36e01fc12482f70302005c5e78a63099e091217bcaa70f822a2a124c18102170dfc00b810a830302245278b551481022603f81810f2e1f0c277808916aa299a0c0c3ed00fe0604557845b157a2aac25e8a99049217c42f986e715a909260c08aaf00fe116c1f68aab06d612f454c86f704922c5437f424983022abc03f845b0f6a0fb4555836b097a2a645698b0314fe) (ReplayFast.packedGroup 6 0xc1c15581b512fd0c1e54d89dd14da06d423040fd81fa0c1a155d47b063a277a0dac3cd124e470c2a3879e82a301d427a822b00fe1f643f48423083e182c1198151151a2a445418a1d150a0dac2f9831d124e0e5c47a8a330c920a4c505415180ea08cc211841f0c16089c33182a309ea08ac03f87d90fd2054c06581b50ebe4cb4454829302a208b4379897b08d21084237856905160dac39a8927238625b44bf836b079a150c15587a114de19e450442ab8a86139c3d089cb0cf226f20dac2ab036a287c1cb8a34855728941cb8a3a836b06d40ffca21072e28da0dac6f706d61dac2f9859d063a249c49789292386238c43c85b7036a2854a0680db099a07fc517832b131106d620c83c7072e253c514875528ca06d43ce422b81960aac4b2822b12dd0c365b18a4e855701d4383827e82a70c340a9827f860625ba0a9c07f02a601d44bc87e912f5054e1868227019601d4238872f06c201fc25f8ca7163a20140dc81bd055609fc0a980db13ea291c548866306d60f34454879314661d2c150838d1686223454291a72306503418e8a1d04762a0a13fc30d06c201fc25f8ca700ea0aac4ae8227037a06e40a9830d06c201fc25f8ca701961cbc03a8b1d100a09fc237866311521e4c952874b07a2222c4b183c707190f461b5894312524ed41e88a3f079a1e7c29d8543097a28c21e8c943072e0f442a3946487a328a407e8a7684ff01d458e807f019611bc52a81b902a60aac4f6866311521e4c9528a2b0e960f441c6888b1286519429d84bd04fd0aae2918c9d1ca21b5c1558f988a470a9461e86d7054e3f4a1b0c72f019601d43db8361163a1f444e644bf80ea089c06584110c8225bc4b2807503da25844ac936d072e258a186c0750e0e0c344bd896f00fe032c3e88964861b089c18680750e262582186c075037a1c1c4bd80db0f7a1bcc25f4227819601d400b801d044e08bc18687bd0a461bcc38887070e2648a44598981135626dc4d180e3097d148e18680cb044e10441178ca700ea11bc2348b1d12de255c4bf845b0a8e48dc65c445b8846108431686f0861b25bc03f80cb044e08bc2088075002e007427a87d10a46040415787c9194e01d41868b1d087626ec53b878d08b5148e03f80750e220c0a27ac0cb12c9116e28b8eda86c3032c03a8b570f6d0c7637b85f30e650c36065807516c22cf43db43038196259403a87c912f22cf44bf422b8fa225ea113c0cb08de0074113880d23b625944ab822b058f0eac4b0422b803a005c00d945300ea11bc211842108d203ec389896b163a1bc428b897f246e151c6b84227844e032c03a822b244e258c4b2839b12ad09fe522854314a9089e2728956838b005c00e845b1355032e16381c500ea005c00d801d12d609fc0f280cb01f6462c1b9831d12aa036c4bf82270606103c4bd87f328a6151c41f84ef12d9089e163807501960dcc18e897f231607144b580fb04fe0d844ab8463002e0254237842108d2107c1aa83dd1a0a34dc113895909d2148c27a896c819701d40e2896b0e220b1c00b801b003a2cac29194530196195c1a28b0c8197007400b801b00ea07144b5871104fe2cac29194530a2225840f287bd0fba25fc2a380cb0619195e03a81c512d61c44163807f081e0d0c1bf8b1d12f61f144bf427f80ea07144b5871106c2255c1638463002e02542118421082618b432186f1068609fa321c34b06ae1032163c0750c860b1a316c46f003a1d7c3bf817309c90b1e16f8075048218b43888b1d12fe0b1c32b896e8e032d4454546d58e0e2c72345c075051f1084147465780ea1084147862c81ef03dc266462d838a25aa266c711060d0d8603a81c5084225ac388852d098d0c3603a807f248e1fb44bd4307884214b426642fba2aa244a124c42308422b7c2da872b04461c3c42142238846107c12d85e6838b0c3403a81c50492088c4bc42af8e0e25ea111c67500ea1d6439482610846108411e868b0de225cc38787070e260abc4b8897b12c2247c0ab933c838b25fc4bc807508460714387865d0b92184c4b441c58daa0b1c4b786ff12f60c3420f897112d217e40e2895f0446192432b8972844707144af86ff12f60c344b885f911fe23d4434892706c20bbc4ae8955060e18b20e2c6d50dfe25ec18689710bf21be403a82fb07b62344111896112aa0cac8ba81c48dff2d544b442c780fe01d43e2897b12f20b1c30e89688dab01d4321c7f112f1151e3218546861b256c36a897900ea0c343f889690c421b0a36ac95b00ea108c20f89790c161fc45834673955219e454e455d86b60d3c36b427f869a103203cca970bee2a4a03ac07512f209fc00b801b159a01e42ae861d12f5197e20f86578c12112230cc41f0d6a112203ac27f002e006c566807912f2107c3b884490be2182430c80750f7a25f437a9479125e219c1b78acd00ae25c49a889728c9f278c2f989dc8c8714ec2a184bd12d918f62108719098d187e23884630cd208ec337461984fe256a111c223220118561268ecc8bd700ac31e45858df612fa2aec27f169915665538a23075a293a1c2c3851571151e2a4895884b711c400b801b08d2007420f825b0ed21a7228dc079159907862118421064607821c2c3851101133e5528a7d132a288c2678a7089f72a9454e85f3152913d62a7885884ff09fc4bc425784ae)))) (q (q (ReplayFast.packedGroup 6 0x81e3ef86d5011103ee04a80cb14c60aac5208a5d14ca1f4403f87d914ce0b1c10383ad01f62862103ca6514ce29041b58a5d0fa211bc2318a570a5e14549da89271262455447483f314ae297403a8421083e161c29d84e114b251f47e6820713890b1e5328a4114ba1f4403f87d914ce1bd403a846f08c6005c210801b003a107c4c681f3095a24c447482c714ae14bc28a83b30b0e3f34201853b040213844e2854514b10b1e5208a5d14ca1f4403f87d914ce108c21083ad073a2864516871922b10aae5208a5d14d21f2403f82ab1002297453482ab14ca0dac3e4846f084211a420f83f3055e03dc52b93b5124e4554163864114320e5c516936d0ad2271427082f314b10b1e2378463002e006c00e84030a620eac1d7839b143227c451687130cc622a207bc0170036007407b80fb08060eac50c42af94ca0dac52e8a690f922634157871114d2297421084ef0996296406d85430d910abe4c68a6514d2297452b947709de249c52c91550a862c7a155c7c900fe1fa453383b1075a0e744f88a19145a08cc4ed82e30526281a145d46b00d214ec2a189c504ff12f452c426f802e006c00e81f103e6100ca15898c8197032c1378a6300ea005c11e8687163a1c3c389824684df032c04a8a5d14d2298c3f8807f0f8a51cc532418180ea0be40c040cb94ce013c06587e514c506060c080748197299c02787bd012a01d4534874d04de276c2778a5904fe29841458a6515de1bd439889272386032a13fc4ef14ce013c13f828b8fee298a13fca6914ba29642a18a670e9a013c3de8a650ffa0dbc5a1888f140e249c1ea88e684df299c534804f012a098453187f7031b10042778a650dea013c3de8a59031a25148c18731248e1e3c11c8a18831b1d3402787bd00ea032e21380cb140e02844e24095812a298a065c3d70a9e51a204ac09513b610041378a6501961ef43fd87ef0fc629045338a6906d61d3408ac0af084e045450340cb812a276c1378a6508021c8c11e807f009e299c0c680cb14be1e3c52086f706d61f1c53487db266a2c744e28a070e264cbc1e582511432296418d811110f909be3fa912a815f013c3de86f5015e251208ac0750842107ca35853b09c2028452c854f1389032e3f78075061e032a04ac075012a299408a82df04de09fc53387ef00fe0a2c0658a4085171f1c1718a69266a281a13fc09514ca297c2fc86f70e3e0984210841f009e1ef43fd87e328f62904534892705c61d3447a91c3140e51ac5a1853b0c522984270859d281229642698d5d103109be0c68a67009e1fec52082e504dd045604a8a65022a0634533804f0ff629041d8826f875a27c411d8a18842f108438a8330831b01d411e87ef0e1e01fc58e8a690f8e06345204115842e04541478a66822b005c00d801d009e1fec52083ad143204541d98402842f02545328a5f0bf21bdc1b78075002e006c00e8a57084a1cdc49391c3042e299c02787bd0ff61f8c5208a6907621d34a3583cd13e21e74184848b076640146598403012239aa10bc09514ca295c52f85f90fde01fc10b8a410f8e29a499a8b69140d085e3f78075031b0c44065c2250825025613080170fea1844303407592f21bfc04a807512d10256345809480eb25e420f84490896015c31085f109ea25ec4b5818d12b61be403a83ff05c609ba03ac07512f208f458e8713266a0254065841f0892005c00d844b287a085c27a8a03075626820c6c4f50196063403f42578cba184c2e4422f8846107c12b41af86461c4c37840cb80ea02543f78978812b032c4b2801700360074a29809500ea0c0c3e882ae812b025403a822f0a5a25ac211842100fe1e143bf81af12c20d7c1cb8963064a4db48ac86f112b225fc396872712da139c4bd422f812a01d4237846312ae14c4388827f00fe06bc16341b5875227aa0d7c075012a1dfc3c280cb0846108419186f106961a940da8411035e14b41178cb0835f13fc0d78cb0836b11bc2318641232d05462a18a7c812b01d400b846302a2025c04a846f0842006c234801d083e514c4bc866311ee46144bd87bd0fb206d44b08361248e1d7c9b68927110a25642b4915512d651f417841b582a225e403a8463002e025404b91850fb225fc065896511ee25ec3de8663003a006ca2987130c8203f43c9895512d61d2c0da947682a301d40a8828b0e0e09fc03f87e912f10a2e00e80170036514c065896505be01d4211897b0fa201fc145896106461c4c58e88050d721aec2e48971082a1bdc203428b819625944bd836b0fa201d49238933102a43ac1cb895912c64db41d589568233098400b8119048508b6454829e8457058436b4227852628e20a8c15112f1054e1bc824682a308ac03f8153044e01d4211841f0fd21f6427a81510c160c1c065807508de1084234836126da08b42b480f7051625ec4bf895912d60aac4b64361802e006c00e945312f625fc4b1854712c214349234307819601d4320822d04724db4183432b879a0f1c51f4307802e006c00e945312f625fc4b1854712e225cc37b85f30a0d05460a8807502a6089c0658471060e1904116936d053d0c1e0a894de85570dac273415180ea108c00b801b02a21c3c9cf82370c26146a0a8c075044e198c27a822b00fe1f643f48471002e05443a1824511521e4c150874b168603f44bd836b12de) (ReplayFast.packedGroup 6 0x1d400b801d03860414386861f065605c4206830b060a04220a7c9bb029e26e21a6c21902010d2e211841f09f63d3c2da432f803a005c08288dd1db203944d542919fa604b4790415588462ad2077ca4b073628da065c07106160a4203fc017012a0e7c065815501de01fc3db878b1b6a187430885dc81df055406580ef094a0924115c64b0455092612480948657108c30b85c885fb0c943af840681df025430c80ee80f301e42fc85f5153d095e387825682ab055403a832b05fa1fc4208432b82aa01d410c830b06f6029c209834d08190bf60aa807504320bf416f84130c860cac1a681730dad0cae03a815504320bf416f864301f20244a6f83b9035d0bf60aa80750432032c1cf80170482060420986430fda1b5c07c809105fa2d3c20642fd861a11bc2108469083e0d541ee856909d20d8480540ef83f203ba0aac09502aa092620f83ca82ab025400b815505162cc20aac15501960e7c12482fd00fe218c1ff878a85fb1c9c0aa846f0f0e1fb436b8241101a329c01089090ea109260aa80cb073e0c341bc807f0f0e0d340b986d70c861a5c13b89b482e70d0c12082df0819055604a8075083e02e422540ef883e113435d80a681970e7c04a846f0846005c00d801d083e12b40aa8713051e236c0658233065e1ef43f780ef02020ccc1a58347047606bc2da874b0ebe1dfc0b9835308960bf445385ef049207145cb867506560e344db435381de118c420801d01de055404a8713051e12b400b810106660d2c19787ef0646116c4da40ef80ea055446d80cb012214a410d832f0fde08cc1918017083e08ec2da80ef0dae350c07c40ef81de4bec65d8d3d1a1a24ec62f432f82aa025446d80cb051e12b41cf8075002e007403f832f0d4a040410d8889277a2b42197c07f02aa236c065839f00ea0dcc56883090cc6029a065c095073e0554065832f003a12b400b828f0202462c231809b0e2611bc568807f06660d2c0d7875f0efe05cc1ab432f802e1c4c12b829d84860a2e03a862115d1095e2118256849300742568017051e04048c587130646108420f87ef0fd629441248a4508620d241994249931604344d387bd00ea11c400b8469003a040452186f901c251dc25193330b8e249c0f2805722aa116c06284d92716034c63f40cb81961fbc3f98a4f01961fac3f781550e2614a403a821b02ee11c41168323012a01d42388463083e1b5c33685a92472170c11c844d049232ec2df83f3018233520aac095083e055422542218a52121a0aac1550a5201d404a84ad002e00740388b33020a121ca6f415587d20554110875f13460eac4d3422182aa1d7c1f484bd142e0e8451541558516025403a8017003a0a741a9823d044203fc6f0832f01ca31dc6368021041e0552197c23d136908860378221065d0d4e04a841f0896025403a807107d20e7c203835300fe2b448bb839886a70a2c04a807508e2005c234801d0fde0d4c9c592c10e221e140838b4900de26d45cb80e5097e02fc76c4353812a107c1a9835b0dae0f2e0fc844a86af2e5c4da4353883e02542258423083e17bc203835305160d5c33381f886af11c419d43538fde0bf404a429d85160e7c04a8471084611a420f8325080e0a7403f87ef21361a8c22a835706a64b042f7870f05fb01d420f8449089601c4312429d864a101c1f4839f00ea11c4568829d06120bf214ec39f064a101c1f48ad10f7a0a2c04a829d21362c9214ec0750526198c20a86c10c120a72145c01d00ea11bc0b7820f07d220340b9875f05160a4c273840707960e7c04a8075002e007406280f900de198c07f8ad100fe26d43c388b289cf11c46a4428b88de007403a816f08e20a2a203c7270e0e4b021f4c07508e208943f993bd05360be4209439f87d2101c3948759035e025400b84e70c36091a0dac39f145606d450a44e787d21ca43ac81af29bd104618891bc87d30fa4394875900ea029c16f83010482104225fc0e5032e3c7225ec3ab13460e6c50a43ab87560e5c4d243e9812a01d420f83e900e2112a256c07508c3107c037844a884b27cc4f480e313090fa63948759035e0fa420344158cc645ca203c7290eb2025403a8ae9080e10463a192c0880f005c0b0864b2a05100e2388b3e87ff1c9c383842308421bc43af85bb08250f5e03a8309061e1aec35c83d191e2537a1e5c46310810ee62388d00869b0d5c1a686d6875f0d340b843a990d224cc39c438d956e249c8e1879d15510de63808aa8861b0c34402807e86c30cc454883b913a10cc619889c90a86271a198c5490a9e29e218dc0ff09910c1e3398a0e8607031435a8c9685e711bc23484ef0ac506be2118421035d0bc6210881e81f71f9c0278aa6819701d410d9470812b025452e80cb1482298c07d826f14ca1f441b5807f01ee1f6453382f11136460c44742f1802e006c00e839d21d628b41d989c50eca4cb420142e594ce290400b801b003a07c40f68403138a0e7451682af8eca4cb2145c0a1053503de5208a5d04de29943e8807f002e006c00e880101ee07c40f681f3080627144c6864126da28641cb8a2c81ef29a41e68a5d14ca1f441b583fd1136460c9da8a5701ee0aba137ca41040e29a43e483cd00fe1fa4533828b07620eb44a489f114322054119826f13b60d9c1fe4207847a081a07dca63047a032c04a82ab01f6)) (q (ReplayFast.packedGroup 6 0x26440f6898a820304040a7804900a6163c531807508de1084234841f041e0bca124c0492079083e3f287df058e4f249ef414f80fe0404531804900a601d40a782490fc6083c81d89c50a9e29a2124c14f043a012481e82258092298c02986b5207e1abc241841f12a2127452e88c10a7a407c06a904083df1fdc10382aa829f04040f7814f043b012481d41ef94c6012402980750842107c3f787fb0436138453f89ad076629120a7ca630092014c0a7903d03c31abc82041818092014c82386af209505ce02480530d761acc82b41718092014c7fa86af1ff105be35a903c829f19d4531827f0092014c210841f09c20d843f291230fb22914518839d14fd04060248fa0812b0254527407f809240aa027c77f2581012603f846308e2013c0248669049103ee2118421079a0f1c5549159147103862408d2925d610da04ac2e3141d022654a8b051539012620f8095089201fc02480890d761ad4053405586d61ccc8c4946a809f05c402786130129013e0b88421009e1c5426580e101b6015403f8aa7009202243de841f012a201c55284ad1606112c37a899514fa015c2e340e182e201fc02480890ffe015630b8094809f013c11d80548137278430a8a9c80ab108c03f8049011205c404a86170ffe108402787170805013e03f8049011205c404a8617100e1ffc2568b03009e108c21091590de61ef420f844b00ae133a027c04900fe0e12024c41f009e02543b880e1012a12b4024807f00aa11bc2318535002e007404d831a80ab013c04a80e10516005ca2b8244809f01fc07d804f009201543fe83df01c201d42378463002e007404d81010e2a053c29a84c901fe1af418288ca829f01fc07081010e2a012404d80fb009e01543fe83df0d7a04de03a8219002e2194122410180fe0384024809b01f6013c02a87fd07be1ca4257807508de118c211842122b2131c265928b0a6a06cc0bb821902e624f496087a71cb23a8c722865b03820c1434283d280ab0124070807f00ea11c4237846308421c2c1bf83af098e14d410c8055081903ee02480e100fe005c07d8aab0e160dfc04a93490e8e026c9d040fb81c20254080828b01f60bc431e839881f701fc02480e10e5e0254080828b13ca11bc231853528ae289c07d9247267a2c242f885f70dce2a8207dc07f012a040414589e506de107c49788670892112c304861300ae2a849a88a9881f3108420f856109c1026e237846328ae14d431e4049809201d411283111945012607084b3154a01fc070809500ea12b420f84490be203ec02487bd089601c402b81010dea1cc449389312386204c09b814f00fe038404a8075095a107c225805700e211242f880fb020201243de86f50e62249c8e189291262204c09b88e1044a096438c863d0a2205bc04d877b0e96187c6b381e0813701d423180170c9608ec04d80bb01f105be1d7837300921ef403a92fb25821d2c3bd828d060a2e9a0a7c0170842007407f84cb0e2a091209bc0490f7a01d411294570a4a13242ca80db0a7604dc19b837106ca51a459141378b0a28a44c39469067e04da080c07f154d038603a81010302038411287e7082503860c08303029e05c42f8810107be1ca403f846f12360874197835305c205bc191837301c229d45398a6b131e26ac37a873103de24c447483a70b0e28bc29d87652246115420681cd25210386080814f030201fc23784630a5e0cbc1ef834d06a60b8478e89b501c226520b7c35302020f7c0c0832f069a01fc23784630a5e05bc7e68f1d097e0c2e1aa89aa82df0f7c1a6846f08c614bc03a801d041a05bc43a830b1e3a0d56072898101c6268a1a9c18100fe01d410c846308de14bc08083df065e0d34220840d06e60deca6f434d80ea005c00e834d02a50cbe0c0810107be232c03a421d812a01d400d8469043a01bc68a80b0843b2c9403f814f08de118c297818102020f7c03a835302a614ac220807f08de118c297832f06aa0874547899903de26e21aacf1d01ca26d21a9c46f00ea11c400e8219041a05bc43b430b94ea26ac1d38a2e8607040403a847100aa51420a7c171020201fc03a87e50d0e0c440278601009e17c403f847108c6025455586210c2619c43608691029d0b8610e8a751372145c547421d96fe2b644d541c580ea11c42318311060a19ba0e1cae900e905c656080948203107c04a8449020206040534153802e00742958104829f279453a8a1313fe1be41704101820201fc02487fb021311c42318b468203025403a8461083e11bc03a810900fe118c297801d002e0864080814f0895042603a807f009211bc231852f02121ff4188841f02a60c0c226415380fe11bc231852f0212070c0a9807500921ff4188828b22f202cc00b81710489070e03a80490ffa0c4400b801b08d20074082810106e6341c0e1840c82a701fc23784630a5e04240a9837300ea01243fe8311003611a420683dd038753fc058417180fe01d407c88b3037a19844dc89a3076a267a0a9c07f08de118c2978109083e01243fe87710e35042603f8049002e007420f8b49021204140a781530e7611220a9c07f00921fdc084815306fe0ebc206415380fe01d42388463002e0c143378152829f0fb403a846f003a02fc10c820d02de2e5c0e2821d1336053c4c0410980921fdc03a8017003a10ec080821906fe) (q (ReplayFast.packedGroup 6 0x12b402a4095883e112402a406d80aa107c03687710129026e024841f2062409477d93e51cf502562e5806d154a01fc4fd823b046e2b744f0824d1446012402987bd258a24bc4338927238623d41b285a9013609b416f805701f21dac32c890f0d2a04645278095072e089a08cc5cb0092014c3de83ed0fba0ba45548673084e1b342ea40f9944601d45538559076e26d410c8208816301d423784630a5e054c220406d80da045402480530f7a02c41468aa502322a52058c055083e112c02481711fde01d4024805302e201b4325807f083e01640a78631026e02c40b986810f2e20040b78a5304fa0fcc7cf80f9017e48447394173809201d448b89150d2a231c1de932101723e7a0b7c7790092014c20f902b207233e42c883f31f4103e60248053205a16447cf40b180aa0a2c036804900a619e407c87e301621de44f282e314a502c6160804900a62004024847108de118c00d846920720a8405882af0a6904de03a804900a611bc231841f07da1fec3f282f309de40ac81d827d19f20d843bc867907ba083481c8a010a5604dc29a414f829e01240f08052829f05c402a828b00ea0454325807f0b96012420f8ff502de40c422686bf0cea053c97383f301723e9a0b8c055083e05c405d844c80db045403f876b00da0b7c0e1818104fa05ca0b8c07f0b96012402980750d7627ec180862480db01b43b581150c9601fc2e580550092014c3de841f03ce070c14587d90fe205c40a7805919f212741f883ef1182231c8e491f30caa19641738633123e23d447d8927128e0c743ce8aac83cf0124029847108d240c467190350d5e1a743d286a113f61f7414981af104a293a036c76b00fe070c13e804900aa338c145823d0c62014c3a192c10efe40b4908806d1ce5070e08a807f0092014c3de8aa5152a27ec08cc59d0dee070c4f0811928f5070e37b804900a61ef41198a2302324b120c6c1c300a9013e024805308421c4402784c682db01246734157809211c4234938b19f9053e08a8157029e278a0abc04900a61ef40ab8a4902da27620abc2510092014c3de82e306d6277418e815712310606024805320621aec7f6416f8092014c3f2807506220fb4325847108d2107c81286bf20623fd435384810582512c24e40f993ce0b8c52a407f80aa005c151807f019603e40aa829d0dbd0556024903e81f301fc08a82a30196172c07c81550c4a05bc151804908e2005c1238281198a34040d7416f854601242388017048e0a1438983331d324c0c116415580fe0a8c02a8017053904669e185b8822b172c02a84fb00f20a2c32740f985460154024841f20aa0a9c7fa8cab0899032e024805308e2118c32586710cda058435586b50dae1ab467b407f85460154024805308e2118c03f80f900fe032c13082a300aa012402980170842095c3be8add13f2170c67b941881f31864337407f80fe0a8c0808aa480ff0a8c065826129be01fc126804900a61ef41b783a9054609841e88101009209ac5e482df15623a645078a4f15e20f6c29540cb8546032c07c810180aa0a2c30983d081f3015403a89e10c362ba2065c0cb05460154024805308e2118c07b866f13c2186c67a8cf70dad03de02a80490c32014a065c2a300aa0124029807f0c3202be2f8804900a611c4231842308422b74337870f047202bc12d87dd22b206d2057c04900a615742f8805500ea1ab436b83250686032c0da407f8be20a8c02a807507a201c4229405594c6012402980f700aa1fdc03f405594c6108c20f80af0c1601542f8843f01f219740aa40f9815e298c13080550846107c305843f14ca03dc53484010092014c3de8a6704721d3450c836501f21fec08a8a4081f302bc1308a6314ce03dc0c68a6881ef298c211841f015e182c02a804900a61f943ef87d9148210fc5338237076227c2057c0f700aa17c4531804900a61ef420f89db14ca2bbc1b785f914c2297c5a186e72846281c53486750d560f540aa8a67015e4cda07bca630092014c3fb820700ff1fd415580f680ab015403f406d8092338c11e84710e864b043af81e680ab01b408081e514c60124029807500aa031435d83d7061e04641c14055820201542bc8a630092014c03a8a5d0fde1fec5338a4107620ecc4f8809113510156531804900a601540b7903e80ab01540808a6300ea11bc23181ef01f2297410e857f030214d404882a713e10156531804900a603e410780f70fb20152107ca63009201d41888fee80ab03e452e810114c609bc172805483df1214531804900a6127446391f301f20874533820f03de299210eca630092014c3ec87f10555083e0808a630092014c3de80750dea1cc449391c307e60a9c1de8a4113e20b14343946914d103e6531804901f2014a0f6c2f51ce101b6036807f0202012410e903d0842107c2708a5914c6012402986bb03da3fba07cc7ef0fea1f8c07c41ed8092298c02982250ff60fcc520414f85c62942036c04914c6014c124853b020201b417987ef0fea03e63fd80558092014c3de805480db298c024805303ca08f403a846f08d21ca43f287df0fc61e9c3ec92c101f2159452e82c700da053c81581e98afe40e20a7ca630092014c357846f08c6108c20f852f0e2a13143148f1f29a503e6210841f01f24f240f4814f130501565348a6714ca290437a8054829f) (ReplayFast.packedGroup 6 0x2aa40a8903a802f015400b836706d20d7c039801d00de006a039c01b00aa188c30e89e080df516c4ea401d851601cc4ca4017803a006c1f6806d00821c1c00b945b1c060912036c04900a6006c3f587e90fae015403a847108d2183417984ef0d3a40ec820836101420c1a020c01b0e0e0bf439380550092014c195877d0cce06bc0da401d80360154020801d0c3a516a00ec0410646006c393870d25820154024805308e211bc231841f00da185c3068669203e3394674903f003a0a34820806f20761e9c36c830680df108420f853b09c20c8c00d87270e1a4b043a58a9d01f629f42e985d109a61352036d45b00350106020809480d3022481e40418036015400b8202803b0124029847108d232da00dc05508e2118c20f80410036007403486690c061122034c01d008201240298423083e1aac35a85e6803b010402a804900a61864057401b803601b400e8a4b00d20c8c19281fe80d301b400e8069150a010402480530f0611bc23486d7163a1cb491b8aa314f6150c679406980da007402480530fde2a7200ec041009201a4029401b80820124029801b003a01a6395822a803b0124029801b0fba01043f88075003a0be4183816d02ae1b5a00ec04900a6006c3ee806d154601043f9822b009201d423784690e5a48dc3218cf3041a0cc200dc0410092014c238846300d21f94337866900fe006c11b8ade803701a423184710082012402987e50cd2187c03c866f07be1f9c39481c500aa01d42378423002e006c00e841f0bce1da43d28359069e0d1c96081190a5e024417081531dee0394037821f028d0246048807480ff01a423184710082012402987e50cd2187c03c866f07be1f9c39481c500ea11bc211841f19ea01fc2f387a525820464297904705c2024610c886b016101fe036804900a601a43f28a9c80f301040368055084610842e0860322b22a8451083a3146d01a602a84ad0082192c024805308e2118c03480db012a17c435a866f0cd21ff430f80e301f101a6020804900a601a430f86b5012901a6020804900a611c423180170842007403480950d6a19a43fe8119042e049a034c017003a04140248ef48083015403f865f009201fc03a806d083e026c4fb830900823fac7f68481116212746e988bf115a10dc00080b325ca399a020c06d153e01e455086f500fe026c02a828b13be0dbc38f804900a61ef42378463083e032c1f687fb0fca2a145518069136214d428c9021205a33b4240849d118e22fc8f988ad05d210dc39a824b07aa010444340698092014c3f28aa30ff62a1455086f500ea026c4fb830900aa0a2c4ef836f0f7a108c00b80910432071c39a8927238601a44e583dd1a0e02c43768613228d032e0368079154201fc04d89f700aa0a2c4ef8a4b05c62834149839d146d01e603f806d013627dc54f80550516277c1b78953009240fc02987bd0832107c3b582570fb21fc43f78a9300f22a8c5258a850dee51ec1e68927125e24cc8e188e3102a032c4d883990c821c4c4c980fd03e616e453783fd0d9a03d402c879d0a264c4a065ca4b079a012402987bd03e20ff407782e30526283204dc0550516005c1518101048501fe036805500fe08bc54e407f80fe01b402a809b0c062a7204dc09b15e501fe04d804900a6108c20f818d07a216d403f80af19ee537c14685e704461e940d740af80da2a7204dc0492056015403a841f089602cc024841f203e0a8c036848101364efc21b409b890201240008cb31ce901fe024834b20a901b609b809b00da01fc02a804900a61ef42388463083e02bc15a89fd13fe032c33782390dea184c4e9844d049a0dbca3c805722f5026e03683230b9601240298137015e1b5c67b86b50b86032c119862480db04dc036809b029e04542e5804900a601d423884690f0603dc0b686d7163a4e2c67e84a502120c1a0a7c055002e007414784ad0209042610c82f90c85026e08a817700fe01240298075083e026c0488137015e042435a9031204a518c73d410980ea026c09b806d00aa11c42318423002e00743348109029e01bc0828715273d053e20f844f00a9026e09b805508e2118c337828b29bd01b608a817700aa01240298075026e02bc036828b0d6a026c04894de80db04dc057804900a611c4231806d18e2053c77d406d826e02bc08a806d0092014c03a847108de118c210816f0cd219bc0718807043211040e4852e81c7085c03a821b00aa12b402480530f7a038c5138a25130e286c25382ef1252463c4708173088201d2071c0750436012402987bd01c629cc53a86fb258a24a447084410092014c3de851118161dec1d6874b0e9a290c7818a7681c70154256804900a61ef438280e31332265c9628929231e23840b881738a221dec36784ba82e3121c03a416f822a01fc02a8075099a05bc2568221084905be08a84cd026e012402987830f0e01fc02a807502de02444f489f301c6084c4c2416f80ea11bc2118421003a06f40dd821904020c348ac8174826f0124036903e822b054c09b40af822a01fc2e58055015e0a2c3308ada815f0454057823715b9054e02a8017003a12b407f413780da012404a81371dfa0124231847100a61ad4638814f98e61b5c5a3413780da012481f80f98092014c21086b501f20394265811988e2118c38887150cd10396072830a81f3))))) (q (q (q (ReplayFast.packedGroup 6 0x30d46d482b520ea1eaa0dac053043a06d41178d4f0afe192c29d8481014e4bcc46092991826070c6e981c709e63d02117c1b5043a08bc06980bb1c3106d601f81b5043a192c2408053046e15fca6688c1117e230c94c88a3115a208491a8c13038613cc11c80d303423bfca468f5a8473029c76f948d1e8108de23380531a9e08ce32580a71fe20fcc153831719f108be32580a7207106d610e81b500a508963bc8651038506d61e0864b044a06d481c822f0466352c95981b6846712040dd41b5878206d42fd864b044a12041178c131dbd08be325822509021074a46822b1256304c7a0422b98263fe20dac64b044a00dc0da904b1fe24c8446391f3056638b415382611a7e1302112c0a7192e449a10ec21d00420894115422da0aa32946f4422ba0aa33dc10f422788f64122112c079207d088e94c923102ee05b4279862f0a3e1dac17f421d843a32a429d8021011208860f98c2b043f025c89d418d831a029a10ec53b011201e40f9421b837e1e5c2ab4217892e0432109c2df0341083e1c5809a8413140c04d42078b0615e475c420383fe3afa0bcceeb1e9605e480c4089804e022488341ff81a6029a0f9c1f9035e029a0f8c3f307ee404a0f7c76b29e9079e01f8481004e34a40708c31118222fc09688a3115a4ffc21584350e06495a0f0c0d31d5107263bc857f25e6230494c91c90ed9071e05d92b31fe507160fc905883871de493141bd8e461c9421941bb9826374a0dac0d3209506be0698e20834300fc0138c31294e01745f4842a831b034c86d41819186208401f802723aa230445f88a3115a10ac667843680e711ec15e80b700e632220bac5a902e711ec31f910882e3112c02980c51d4215fc57e859b0d6a2c020b7c12d186105b604192e082af18d4441405380a63ec2023c57d27a5005e00b804682ab005c2804123802e048a08bc017022d054e00b85a282a3005c72b414f802e35920a3c01718cd04de00b8f1880d7005c0354127802e142a033c01700cd046600b9458822b005ca51410d802e4a1a084c017241503c600b80f08137005c8864071802e11d200fc017003d014e029809b00e221b47d0410599323f82038c0710135028605082a301d10286697816480e33e8401580a11f25014e7d080530136041499f805300e104167e98105021200ac0508ed103321e02084c02b0042028464e8100820b00ac0508dbe8203005c02282b51b5250cc285409b81363962067c0cf17b503f6359849281f709a499040f9a56e18bc32940f7896e147207ac6e306750396a6587770afa3a1a057cd33053d026e6a7809b0c9602ba052c01708f2381424a84fd052a347a04dc09b194a07e47d4409b8136014c89d8dcc813f1ad48a7409b8166014c6e34097802e00dc6d493950d96029404f85a3003e1d9c255941880eb18fc2ec4073a3d6004c24b80b70d6209e404b84672715014e0298fb1007e03dc07280f700ea026c0298fb1090203e4039933f01e903e603a809b00a60b7c7d8864b01dd03de07b8053267e01cc7d540f780a63ec4069807501ee014c299886d267e398a07bc0531f6203dc00b85c300a60aec35b930f17a6443207bc06f01a63f52037c06f184d03d67f492cf1fc901d67d88053007e01d449180e581ca3e9a03ac28100ea4cfc0698faa80eb1204013807481df1204a63938f126e2b8c45891070b3a1c0c461824d10424c241b694a881cb348499f8faa8123009c04840e389fa4c12029c053015f029c7d04095825e30ea029cf9300a602bc7d840539f6202540298027004a1e247694053890224dc45f88ad26ba22c4391864b007e107431b910704c6038c01b82bf2606510479d808300a60d047d38edd0112531c9c784b909a618d42a640e38c9602c47d390f51f5502c6a63938f0e0613c204acfb1012a02c47c98fd3126e23044158f611cb102c67d880951f26242c058893711824724072802701c503960589107126e098446091c9114623f42d4842b01c73ea4065cc371f5502c62408fa3004e233a04acf931f620254057c09b0902206c72c40a1854a4b9204dc023004e394a04ac6d30c963ec401f8079012a026c0138fab1a423e9a04dc0911f563e3c1fc8fa68123120449b8c81012102567d18fdf1fb633747ca4091890224dc88394c7271e22c445f88c30e0612dc2ce88ad104216dc9ae94a911e604341b68cfe8113120449b94c7271e22c445f88c30e06167412688ad104216dc2788c87295223b408682fa80ff067c57c40798b861b2a03acafb298d01ce0698fb080e302ec5878dce80df125c35486390dde0b4c15d82810d460c4c3ac87dd113901b605c901c80d30684a404055817202a2029c31f06422022027c78708ee3214151826510e20126239853e80830a949d1401d814e3fca00dd2e90271005e20f805500362d4c00b86f30036015400e864b06562a54020804900da007400b85af19ea013a020caa7002e1bcc02a801b003a192c19586fd1529007600d80550092014c2388469003a01bc3eb946704b500760248423083e0104037806d0bce0074034406f808211c4231866902a9010602a80170de6006c231832b064e006c02480530fda0102027c01700361c9c37e8703154e013c538401d8036015403a841f00e2188c2274017802e006c02a804900a6025430e8a4f0ff21f8454582f309de) (ReplayFast.packedGroup 6 0x10747f889370c6e230445f88c311620044456882126ba016c09485a1049e020c20e81cb102e235447f85d50c62035439e84f909ad04ee03980eb209251fc03980eb1fe2001477b83410c8e411a075cd4f00e603ac09d816d1e8104ee039821f0276071a10fc21f01d6191c039847b057e04ec7028db0827724dc46080eb0902107409d421f81d601cc042842f00fa087c0b68f44843f05b40a781c789023d6424e88c12392242c61b8f5a82db120420e93990277212409d816c82df00942bf816e836f06dc6a540eb838e01cc0028ec5000a1074059913b1dfa03ec07541c7843e01cc0028da5263e071a10fc073000a3b140398085085e01f40a78005083a3bf407d81c792163bfa075d3531dfd01ce0428481085e03ac010807d038e087c110802d15c64b3c65480d300e508860028481017602dc6d6913b1f663caa10fc085085e03ac03e8ae3195203ac0e380a7227600846148096838f353c0e3421388f60f020e3cca9085e03ac029848125e62304451808500fa071c6908001085616a4640879b0afe001420e8d9f0446029a0e3cca9010a10bc075807d000a014c3cd848125e632044858dae80e7385c0398e1881d7169c07581c728fe42e20e3c14f014d00d623d803481d70014240814f01d62b3c76740eb800a03aa0a7c0b5227503ae0758f20800b524400241338f0e2d9c3a24035856e01d2002cd4f0266053c002842f1fe2071c0c68937118e47cc1098de5006a014c1de82c11a3e11b41194213a63e242c82541c7800a04cc6788cef043d04ce0028213083a071c1108ff7121604cc7fc80fb1e8108866628ccd043d071e240842f126e231c8f981a7038e00d40298c13207d071e0d38481038e304c10ecdeb12164c7c82c41c7885e071c02941a7a462069c098c64b01eb0584049c2bf2276025c31f80f4806b02cc01a81ad0dd24184098809284270214217821282b34cfc825414f800a08748234111835a0882002cca91a9e029c1a8800501c30214217807d15c6192c0b08c29043d001601a83a5010a10bc1a8807d00a6120497988c1253232042bf864b02c20874226923102ee069c0a7913b000a306404b400589024bcc45f88ad1182228c4249299190215fc20e84f321de53e40b682230a3e1d3c2d4842b0002001469080e1086a49dc0ac8c2d0b9a04420a7c17708f644ec15f814f09d6147c3b59329237a07c42cd8bde8457029c6e94131854604c2110c0bf20bd0876042842f0be2084e03e81c7835a02d482f41c39d1621020dac03f004a04b40da923481f303e40d0c479078103e6029807901f224da0abc0a7207d03e605388c1118e47248f981a10b520acc9818157014e40fc1de82a7058203e20d0c8c723e6029c15988fd2606098481f8e2d02ad01f60378053038601f448581a10eb639ea0d0c1c7294a07e473e406f838601f4485867500a601bc6cb8e7b299a230c41088bf115a2304451857f0342192c0b4406f80a601f448581c300de071e99f864b0902029c11d406f80fa242c0e3806f1d4d071e03e890b038e080e0538e7c838f467c03e41c380fa242c75041118222361a0d0d4cd1186208445f88ad1182228c2bf803f0342009c9ff94a70856017425a8c62836b20d4922418d814e41220b8c5fb1dcd055e76f85fb1ba501f602981b500fa063411c8053031a06d403e802103e616fc0ab817118be365c73d879b043905c6117879b294a30440e38d8482af06d403e81f300a60634240841d00ae533446088bf114622b49ae87251d52034c06281c309da134c0b88c5b1cf6113411b93ff12ce1c0c0ab41f3840639f20e3c039272a36a415a824707c2090c1ba8275009a049a0b8c057036a01f40b841c3811239e20c6c1b51d4201f6029818d00fa192c2bf8481038e034ca0381ff11824a640e141c79a9e192c24080a70455070ea018c131fe505a610980a680fb06340298021038601f40b4822d195208820b4c07903e640fa03ec0530afe1204010803f299a230445f88c3115a2084a53923502d244ec03e81c70d9616a411b8cf7012d08de0138c7c838f02248264169916e10740ff8efd209e13b40998f590aaa05b2099c2b3006e069c06881c7026501f62408053299a00fc4618821246a230494c80570afe107415f92310b8605dc111823702d21dac85882ff0d6a18bc2cb807d0896296a11bc0891eaa069c77c41c3838608dc89d80790166387a11bc1f320b1070e2bf94cd118222fc46188a3115a20840e182df016e068489d90588387533445f88ad294e08dc0e190570163009c2409107049a02c20e1c03f299a230c41092350b86070c7914237814e41620e1d4cd118215fc240841d2462088c0d38f80831b06343258053038607fc81c41c79082007c232809d2291070e869904b0af232a40538d291c320b7c46088bf046e230a0c6c053031a435c868913b0af202cc70a81e7208d063603c818d209106d602981c7038606d411cc64b090208e40ff800d0477304c73342398afe39fca6680a703f2230445f88c305be366c11bc8a3115a20840d041c7836a3a820e1c053036a3a840e181c71cfa39ec117d4a51b15071e02981b51d4200840f9879b038e317c6cb821d820238da0e3c1c701a652940b841c7a94a366a0e1c53b00ae00fca6688c3104248d40448e7f1cfa38ac01c80d31cf6170c6218021018a)) (q (ReplayFast.packedGroup 6 0x59e2248338827700940cc93e481d33bfc639853880fb0a940c9884480df1ebc012405780ae01bc035806480df0094050802b090210bc03580e90f024e3c1518193033212bc0298bd124363bba02bc16100660094240842f00ae014c90d81c500de412c67e9225017201148288c8d028a15c413991e1282e02a40938efe80df0094240806f00c6405a037c02522be01ac7778cd9020101ae562802480c70a94664405b814e415202bc025000a120402b8065031a24ec74c944680af0584012919f126e230441591e500ae33f40808efe80af00948f2893b1e5a35f40804025834201f403181e5000a009432580571cfe034c0da40578c9601f403181e5000a12040ff80a71d6e082c2bc94831f66059a012c1a100fa018c0f2800503e6009473f8e7900ae05c41174057800a01f473f806303ca034c6218057004239ec09d8d8b006601141099395056a18fc715801f23ce231471f839301ad009603e800500c606840b4807d000a018c0f281f300b617c403794a5004a05c4044405b800a016c75280050301016e002806303ca00841078033000a018c03781c1126e3a8c629857900b636a415a8e45048e0b5c03541c1800a16a437085be83430684325807d00c600140e0406f80fa01ba0e0c1690369068603e805700c60794002813703e505a60f281e082cf230445f88c3114622b4410816880fb4cfc8cf816680b7070446088c91092217495d95011c51015e0028ea1085e018c0f2807d000a016c98f8ea9267e125c031842f03ca01f424092f3117e22b49fc85cb0be2015c460857f000a079c2ca859b0f52071c31c86ab0d39016e03181e5000a072c105805b085e018c0f2807d040600142f8806303ca10bc10e8d9b1b52173c64881a0843b018c0f28021000a083a109cc430201083e62981008417034c07a4203800a018c71881911ce9079e22880c515f9071e0e38e6a83970014799919f00b7016c240806325e6230400281c7a3924a642bf88911d4d06ee022803329ca007c1f18bbe834303142268afe80c7068499f8062834306843258166836f009c07741a1800a06820dac0a71ce90686101919f00c506065718d9082f3191424b8bae82df13cc63c4063885e014c492806302cf029c0b74063800a3aa40b385f100c6192c0b88005011239d20b8c93700ae10bc22585f1000a120446088c7117e228c48a88ad27f24d7439184d3189a39d4013818127fe10ac35a87031d5618d48528d1882df001473a416780c60014752813b800a4c7c754406382760094a528062827700942178053085e17c409d80050172059c2e78ea882cf17c4217844915fd04ee05c8045028a00cca1185e71bfa1b7412286e9066503e69128e7881eb02ec6cd40eb81763842070c2df04823b04635831881ab083c94f40c9841623aa061d0bb0ae2430a060ccc10936230441592ff201101ce912904c80df0014754405585ae075402a4063800a3a9202dc0051cd500960028d9080230aa46594005800a11e4a758024800b021421780370022016c00282b901864b64060807d00c617c4224400580b600140378ca50319016e002806f00b601cc1098e1715c64122039c00502c200440378073227648c40d180e119e2025a039c00500de063202dc011010a10bc427807c800b01cc05d8085085e004403980c300fa17c4029806f000a02dc069844d00b62c047af86b303ba202c2cb8afc80b7016c2fd8e188187030c0d1902681271a24038407380e6024c0084073810a10bc064807d00de192c2f88053006e0014039890b0566016c35f84e30c8e38641538bca8193213c008406f80de03ac049c0370166011482f831502ce007a037cd4f000a0214240842f01920584049805300de15fc24d80d50322029c640913b182e025a06ac161043a44ec06a816f1842025a06ad13b000a31cc04b40c9810a1204217809300a601bc064816f2a0e06ea064c42f00a6533446091c925320014240857f182608942d88ede8127213c075407989da15c47439410804b004423c83c101263d1400881a1004a015c03c81e501260044002842f0bf6242c777931f01f23baa012c02503420042012c0250c96024c0088479056638141154079802210bc98a8052804b353c0498065194a009404980f51fee2b8c6ed4025802211e41e0809300ca44ec059802501260044288800500f23fd47758dd903ce06d40bc8583095e302c8094025885e014c00881b116ca024c23c800511a648c46ed8eed1fee009407740938902024c24e88c723e610bc06480530022035402b85fb027605b61338e2c8277192c21782df000a029c07c8efa81ab024c21780c900a6035424085f1093a231c8f9864b1c5a0ef413082c1056623f492485ff0535035600880c90126120424e88c723e60354094c47923450356325842f00a6035407c8e1f03fe37a206ad2bf0779024e06482df02ae008404940c9a62a0042039c1711bad016e6d6931f1e5900460758073000a02142178ef71ea60044029807d0bf6379402d89371182231c42489152576411424a8d1f058212249a9904a80b703ac03980051dee10bc00880530bf6379411381b68023120403980eb1ea6004402d849d117e10749129353208a2bdc825405b817e00bc96a9048802303ac0398de50276353c039800501d63bdc6f28025007e3d4c04180c90902) (q (ReplayFast.packedGroup 6 0x1ddc0db4065a1e6406a01fc065007e11dc04881e105be02a43cc87bd233e06944278855103a0f945ce83f517da04d41ec840f17ae0df403a8b2901be38ba03ad19f054a0ad40e54065807e016e23b8074807f078405483f500b602443cc87bd233e0194427803f0b260702032c79900ca071c74a40658ae651244a5929919b601941a882c880b702440f080a90f321ef48cf81e303d61ee48918c9b0f6646441a2805b0db60ccc0a841eb854a0ad45e641e387ea1e648cf81e322464e520f1c08500ca2e745f682191635078605490f3200902a63de919f03c21ee464d919128da02a40ea8d39269a112c5fb8bf90f9a2f8a0f0c0910aee1e6460081eb03c2078a0f5c57700a21244a0982c1280e02ae24880510aee122c3cc88c7117e1a0c48a88b70b963464222845d0155079e45f864c83c7112c5fd40a9817202a20f0c0b91635072e1e78bcc81531ee4a3681d5015107160e08c0107da46449a68756812306f40e2919f090615dc0488577090601040a78ea88083127c460882b008102461fa814f1cfe0a9424f88c1118e20ac8f9924125be0bb46f680911dfd071e05a806a838b467c879901082eb009c0ba94c68383300464d8be6837b467c84a40d5856203520b4c77702d101be2be806e836f15f40db804791be115c02341b7804600ac68180e51bd9045631f82b50cdd010e152804280d318fc0344075856a01d2080c1150201025e2d98096835f064c69640ef802a03ba0a5c477029502be23980ae80db0114036402d805a07aa0d0c72518750636152875c830b3e2c38e4181a33e479a0b8c0370ae905a60cf88de82cf014c7d741659ff615dc800415187ea0542077c4a901dd048e0c38f4c81df048c274406180c205940b385811f85018607780611f95059e2bd85731f8105962c18c990aee3f620acc1850af254220a8cbd917aa0e8c5f5413b8056344a08fc48f298a0fac1f386a282370ad41234105820a3a540ce8e2e820b067c0cc8f1080cb225c0328e94807f3a5401f8e9681e7120c2f640ef90160412075d0011dc223147a140cf832e06746d040b180a24ce48d080c4815b15fc72c40ab89a21542050c11b015902560f180aa8123098437440898ac21a9a037c19f27a501ae23d82b7006a068c04c4069856a349433540658316390a02dc1cf00d1010e0cf941e807f15cc74f40258d2602bc0384011a3e61e8c1fd920080034f8c0008025085e3d940218001004a3d94008803f085e016c0c981870332014c7a088551dbd016e0008025054a4902008c025042a000400882df036d010e0c98072802300940b2882b2746010c008800080870a94032400180de00940008043014e21b499f8925035d010e8798025007e0004217806b027606640c981871b46014c42a8db6807f00fc492804300b600fc069815880b700fc217805b090200949808073924a014a02dc0431e7200fa021c03f05be0094015886d01de010c01f802510da00041e44043807e0094436805b004a00fc0cf802510da00047078025010210742409357105224f441588c11a52144c43f88ad037a48e42588703085e24ec0298043057601cc08f80ea80e705c431a403f80020094240803f00e63fc46f28087854a16b2039c025033e009449c803f00df00046f1403f804a085401f813b004a00440cf818c80230094021801100b7009449d8090807f04ec0128001033e2b146eb4011807e009401580810902107424e938f29ae22c457188bf1e2e1c0c39180b10b3a22b4044809527b1000605d805b00de0a1c00886e9000101be008816900030004012842f00af064c0294001800200942408004802301bc01280570022066476f401180ae00040128481002200a477a406f80020094240800500b73fbc02bc211000100161548844800302ec037800500ca001405080570cea1afc0398033004a10bc02d8d21000201ac01d801f01720344a1a805280df0a1c002806f207d01ce03980051ada0092039c005027640fa000c675004a12042178d21293e000437584e2800b02eca52808702ee01cc002847700ae19d40b08033004a4c8446088c7114620446d49395056a18fc1f091e70b520bdc8d981511a420e4401d8261003e08fc06880f31a4a14da002d4a501420014039805702c200cc15a9433019e054667b8100819f18fc15a80251a4200ec00f85e3019d0016012802b00e60584002848119664e3ca6b82a3095e16a402280330c7e040412381510dc609dc68d833a8143015c012848102e204ec7fa82a5108901ce05d8025010e0664a52807300ae009424080a11dbe3bec69080011035028633a802501421e1c36180250056120465994d701d30a8c2d4929e810f529402b813b02e240f2039c073004a06640398087294a03a4012408780e6015c0128081090210742178d21264200ec00088c1117e228c4569209037a064c02980871dee31ec05c92f9271e0bdc79387030b560252043c19f004901ce02b8171004a10bc0b3805302760604014808710562304a529047282201ca0c0c13b02e2529477d4171804a3484990800125d1059e0128d79004a120409d8ef70afe4f4c00094a51a423bea09dc7810049015e05d805681d306642a5405781d2015a037c03300dd015e02b903e81d3029c02bd4a500ae05847f78025090210bc03e80530276059c0744169885e) (ReplayFast.packedGroup 6 0x10244868228826b0664778412987260e3c2c487bb173a2cd42a48b848043001c0948020823f3e849b88f50821b3e2c66f402181fe00d424180a7000e3a6408380210196127c46088c9105621740688e3f273a394a068c5bd0115008602280211d32000401984830a06032c24f88c1118e232441591f310ba04347c5811f035249ac0688d0503b2050c1e1411f8002043424881131ca638ac1de818f0469044e96f82f51da504360f68052820f029c07f80e78002057c80f40cb8af23e8203dc1871ea1010e160944a80130a1c03d400782ae029c81c80a701fe001c01a8009282223048e484831216010a001c2670005010e15381c90195002601a80ff014e001ca0888bf0ae2010c05a894d1616081482f40038c620024001805c8147000480f40438002213c05a80431e9a25dc089902880b7123c61f4043909e0322003c0ff000e00d4021805b00ff0004738405b85520004810857109da01fa021c0ff006a001c0548483005600040738752800f029c00380ff006a010c73b9411117e15c402d81bb1cfe18c42ca8a89150e19ea02dcc430c0a02e473f897500b5010e07f803520725044460882b287d001e0538e75006a03fc241847d000e010c2c580a31bc9010e15484830ae2511c3a980231b81001e81c8081090615c42768753000e008c26180431bd903fe053902a81eb000483740e9800241a2073c57120d1000e00180070cf502a60008e848147008c3a94079833a01e2030cf3d00c2041a03fc19f283601fa04ccbc7175215245e640759e7a007a030c41701fd016e31889772529012e87f8dfe808f011405c807680871244028864511d6010c086811f108d010e47582d90b122efc3d291a1072901060538e78806b029c81d401b8f7a00fc020804b0022011c00d80430069006e00d8fc2808f004404c804300b500460258041007e1ef40088fc31d2e401c1fd82a508260ad45de401b80c2011a008c041233e01d4000809900b6140c008801b014649cc74440118082012c03a8583007e1ef48cf905120363adc1fd802b0826064c1528af526ae4f4c0628831105e11fc022801080b7016c04c40a3832603a204cc03f0f7a165c03a85830152012e025809908ee0f02025c041211e0264020919f014601d400d90c301ce05dc0c9818f1c6a0344632926b037e16a424283f70b06000409c8e89119221740fd81250232365402580f48233009ca6340e7808201d48cf80990146006c08c90c280370fdc2c18e7920a2064c09c801b119200a442e8ef910a652aa051c041007e467c7e7858307ee028c0738119032605f472441199d4603a6015801a81cf3adc7c693cf000220bc84087a301ce52aa051ce7920a216f400d80230176379a04cc075007e1ef42cb806107ee2f9c31d8b0a80eb00fc0208fce80870adc0d5850308ee02648f487950146054a020c041007e010c87981bd0f7a07c43cc857b233e16640e04043807e3efc020c04300820b7c2bb803f00e903962cc80a881bf3e2c68e40478b2e02a2020c577007e014c02380408167364c3d9876300e1010601f804100860b7c24187bd233e3eac20983f515ea02cc0ba8dce8083010c01f919f00820b7c2bb80758f7a16643de80a880df159c0384041890615dc029806f0082011c731406f80a615dc7d58047811a501a021c03f0f7a467c021804700de037c08c807508ee120c2bb87bd233e03a206fd19f1cde120c2bb8001093e0234734406f9a9e00fc021804700de037c07287bd233e04663cc85990231037e8cf80df1cc504662bb87bd038903d608c938680df010c01f87bd233e166403740e983e20adc9818e051dde3774096818f0775039623b919f01ea31d411b40d3825a53c205bc1ab11a5011e0218577007e1ef48cf8597008e01d4054c41303e22f9a03ad19f01be3e6a023c5770f7a011c03a406f8aee1ef40378f8f1ff21e640f881c080df15dc3de804700de39fa03ac5771d5201be05b8b0a8087010c037857700e9023624880510f32120c2bb80a880eb120c01591d101d2531a037c4830aee467c0378ff90f32000424f8feb117e0144248808c80df120c2bb803f233e02ec037879901a6037c24f88c1117e20ac45b80e500a2124405580750d0503967a38dde81bf1e64241857700a60144248849f015322fc046c0ab0d0622dc03ac2c10b9634e49c0844480df3eac6f6802303264f4a032c4470bf9010e2bb803f0f7a467c2cb8043008f1e6460081c1224646445ee839d17fd010e01f919f2082120c2bb919f005606bc9e9403f807e423c0218047007e140c000809b092241aa023c05b008700fc032884f008e40bc84c8e970056067c8799007054a023441888951896010a023c065109e00fc8cf864b02c201bc0238ead18b23adca058e3522e211ac2328e0c808f467c01f806500de011c66b90f300c64052023c02b0afa1ddc0cf804680df213c73c9045033e01d47f9943f239a01ba03ac84f1cf202ec4908de71272408a032c03f00ca40bc7b78075038e3a5a03ad0990eee1ef48799007054a06248884065807e467c0328075038e3ab203ac0650152071c42c80751c9102a60a78eb68123062c03ac4f301c90196042885900ca0a94045882b118201bc01580dd218501bea0793172089019603a806500de43cc80a406f890a00ac0374075810a21647f990450176)))) (q (q (ReplayFast.packedGroup 6 0x40fc0068fa081df353405140e99202110c9e68349068e478a073c59108161aec028930b1202344439f912e81af121445740d3a1e642e2066c2071cba15dc732403f807e3fba064ce6f011a39b205fc19703163cea05cc08d0009022e0008dfa80ff00046f9407b9e7600346de40779b3200346c4406da33e3842035c57f1b8d019e3c1866a80cb43cc7534059801a01ca01fcd4f007d015624292f31f41011e8cf9040807f39d401f8de3033e076a01fd33f208100c63de86af0009005e9ca80330726005c06b83bf2369003e0188fef020e02e4007815f007e5294083403f806239ac083919f008e48940188449067200fc06480450172045423b87870b22530c0198077191a04f41398058808f4014018c0b9008a0514023803116ca00fc11e805500ca310c0338047017201148fb803116ca019473f80f902be39c46218033003e031c02a803f047a323435f8e7b04c20efc080863f056a4e5400b8181070e38fc0c185a909ee0e44481815c80cb015405c8045028a011c01f823d00ca00040868067244a011c05c815f00ca0004811810d008a00cc00f80ef00aa47dc0a28031007e08f40648c8d0d7e164413983bf272a478400b887504bd019602a80b9008a0514023803f047a338c0328067819a01b41438609027a212c0334065808e48948178ce30172057c0228033003e03bc02a91f7028a00c401f823d0192323435f859104e60efc15a939523c2005c43a82a51749011e05394a50062029c23b80b902be0114019803f019232342c8878704e6530c023813d00b302e4022814500aa18fc15a8d770675011e022943d0892011a018c031017e00bc96a803100b202fc0328031007e039c35f40598116028c01880bf005e4b5404580e90062016404580010222127446088a300d5018600090208063022c01880610002057c810406182be00c4912808b007e01840698e750002408c0798ef080c300c4045807f007e022c018921b0d7e4894a07807b00020434080403182be022c07480a7233e4894045803f01fe36ec0308857017225340e980450922357c11e812326723e2c9128031027e1ba4129867f02060b6c22241038c7e17a4372850f00e2199419d4061a44a029c8cf808b01fe36ec01f810301a61ad408280611d72502c71a41059d6e38e471d4103a44a029c8cf808b01fe36ec224833910ad03fe0af808b244a029c8cf88b500c5022e04580bf005e4b54846909301fe022c05f8287054e1de40888389099223f418a82b30b8a22a45e040ff807e1afc04580e7817e191418a92b720be0f840d681a308aa1b6c37285c902e1022e815803f01161ef406494a5014d034e02280b9006204fca1e40c98d8a467c361408ba05600fc04580a70d6a425a045ce93054a057c22483390712041409d4049854a1f4c0454029854a00a40cc9118807f03240249225007d03462d88c68819303240fc80e6819307e4815406ba28a3c12024d225000a012405f806a809303fc02440619d420a0c7184049809239d40688049000a467c030847701923aaa030cea31d563a84030941126f238c2068ce9300930014068811301a6404c7f7864b02c2040c2c8813302ee0124151863f0295040e8058045017240246c786271dc9034e002864b01a2058408981230002407c0688005233e192c0b08113024623bc06980010c960584091810920e5034e000864b02c2034c0814123808a02e42238f8b04f5040e02280b91ab641ac223827a81a700ac8cf80d3119a040a08ad00b0056307c2149137118640248088571280d044e05c815f0ced04262c8804e82073c8c6c790ba81a3034407fd4a50009034e02280b90c4d034600281bd233e0342030c045017200c409f83390d8e04242248f8b09224ce44a68a4d04a6074c5e1920f1006505408180611772371422240d1808a02e4848803302be3234224905b1bfa47d2064c787022902769ba93208133067c0c38f5280f7000481190210bda3bc202bd0011dc23ffc6508f4280931e1c23b8265009217aa021c5a900d100d646092992805001600280a71fdd00862bc8f9280333e4c6ea812d1dc9001e0008ffc800b029c81f80190042029c07f8035000e001402b8fa10af2520c464885d00f62304424800127ba05dc0d9804300a200dc00f80c724ee50bc762407ba73a36c202bc00529da001a021cef107e6034a01ec49700a2177c69c84450d3e0fac7ce4019800e4c54002c035014e008407f8019000e031474c803d000a034441588c129063e8201ec0011ca639c4a4183f300864ce2002c483000a2b9402b933905820a4c9458aed022620c48f9839b05d1006607f8035090600840538e99003237bc2d68e808033029c73a80070032029c07f80350042120c01e8177000900f6241803d0306001201ec03d00f62b1a01ec0c9000204342c88e99007200f4091849100a2007c04c81d5041a44bc79e93cd088a1834229409980720b340288d39024e10240a08228807b00e4040808b170a20a487b803d166a027400f80c724ea3d4201ec9b30a824e0c820401981fe00d42418021014e001c0d288550a06073c78380191bde3a047809163004606645ce87530a922cd200cc33d0032140c0d281cd1e0e073c42a803d1d3216441c9838f0b121eec04c82931a720004738810d039e0e4c1c7858902521eec09a849111f2) (q (ReplayFast.packedGroup 6 0x6c0054021a33e006c6bf80432471006e01388cc803307744a6401180220064010801b08f202da00dc03d0036002c01f804f0002363402980570115013e01f800b00220064077804e80af064c04e404f9c1e21b46c840218022353c010403da67e0042010c03f0eb600fc0058011003600640108001007a014c6d98d8d18c237da01ec41b01de01dc01e805910da388201ec0811b9e3cec6e68dcb090a18c427b91ed2711008600c81370022002c00d8077197e00fa00cc0210016382c00c801b0022002c01f875b007a43cc000807726d6013c48e833503ba38740068e1a809f022c0068df8807b3624029819f123a077402b40198016006c008803f007a353c02790f30031016603d800d18c2386a00cc01910da4d5c70b83351c35015e6c48dcb066a4d5a01ec0111a9e00f2027c0bf1b9205f46dc403d80360044005803f21e600f400ccd991b12003400c403d805621b470b8dbd1b9a13cc2bf931902d2121471180fd1c4100866a78010803724940084019a67e366a009d357105e443c21694d10a4100466ea800b801600fc05380110016467c02b8059009e11dc0008511007e009c20d80132026006c361849d271e046446388bf095e22e403980192002331c801805302ca1e640f8803d0faa07bc7a14019802600fc013800b233e015c02c901300364e3c257804f002204642d48477092200649fd815500e2140c01086630675008615b8d72803301bc009804f08ee015c8cf8011092202cc01f800b00b2404c00d86c3004e4e3c2578073093a232442e8019029216648058021164e1e6406a8f9a80e711dc0d880b5276e198c29b829724da001c12e832880270044005919f00ae01640278477000200fc0138787002601bc9c784af29ea01cc075805280e70044918803f0016013c02b8011002601bc03986b500320524229817f011e2aca039d19f00b201cc25793ff226e230c24d8021201501ce3c38477004e05cc2d4842b226e230c24d856f113214ba037c0110f12013a009c04f2932004600580070016015c0278073018a0044037800b018a467c02b8059009e00fc00c81491566114c35a80131cd500464a680510922467c80980110d860ca40908209012901be4a6805109223e2c02b804f04821e1c0378083012901be23b8503035201bc07640838922467c1ac81211be218fc9e684531756027a039c00b233e40440058057007e01cc8cf80591dca39ac9cd93ba80e7002c8cf805700b2013c01f802710aa01cc8099321011a23040648f491056061c9ab40738b221e1ca59823080af04dc027c00b007e013c053403d8e0622dc24280830e7a04bc2cf803c809f002c8048057009e002c01f807302b2009c8cf805909362304451842b015716a4365407380ae002c01f80731f2606447724073809e52340984065816a01ca02bc00b007e029c032804f001600fc00080b5109e0d4402b80738922051c4a64065809e000400593ed1ff90076241801c80bf00e46d4811b065a049a02cc4850906406a027c00b009e467c01f80591cd6067c9ab876f202101660059008809f00fc053800b9a9e43cc005403d918a06842a940138f0e013c2b7849b0e424742005c059007e09040058013000200f4074907f00be3a3201ec241007e01640058013007a3a9c860805fa9062304415819326ad00f6013824110da003401e806500be120ca4185791f6603fc4648e3705a621740968d39037e063c0fb405f801a21b47c581e51c6a3acc75b812d222a3ecc99580d105a6228445582a3019a34e487b88270d6606fc8dd805f1c9209840ec880f29b1019643680511d46120ca418579117e22dc07c82d30d62016c2ef8d3909a2086c34f403d8eb60034436802708363adca4188c1117e228c36884290d3212bc0c28e4e802701cc0098d4d1fa5004e013886d00263534032401390da03cc028841b0026106c24293210c6222fc01e8e5d18de3cea01ec675017a039c99c82c10079004e0098e630da2393c75b80e70d32079c070403d9d563a8c055864c80270b4c90986b10079002e01f80130002002c83780e9800221b4006933f1d1d002e009803f01d2040c082824104e2117c0f282911af648e49ab85a9105a208468593a500163c84483814c820b3a9c074c013007e21b400680e88207016462b810481f3003407c401380b200fc12082ad0026014c165891d05322444611401389fa02f40eb858d19f6040c97c8c35059e0b44009803b1ad20d742029311024a0ddc3d68d44820b0b2c15685271239040e05e94e081ff3afc9678eba81f7467c75440e9a67e3aa202ccd4f00b1034601380d081a713ac0a940659cbe0bac72e4059a67e016403290f301a6432c24293011fa60004837930b124203a4460882b181e3dfa074d411218101960328059807e03a4436800100b23a3a074c03f01d203e64368ea881d321b420d8631001a4c8445f80e901f63914079c9211cb103a672d930b12423ab439e8e46812f025c89d40d582ee07c40fe403f807e3fba057c63f1b5238040c0409b856a4e5404d80af071e46ca05cc0b9264100fe01f8de280ef01dc6cd403f9a9e4cfc01f82411cea035405180e9208103be248891d10a205ac04d40e9a1e603a4242849d118220ac7b281931c8103a633e845301d103560519041207203bc000810d09221adc06a40ef81de) (ReplayFast.packedGroup 6 0x1200ec00305be003c0298001204600740188060803b000c16f800f00a6520c464885d118e47cc2bc8001077a4e741608f4d0356070a002c023003a39d400182df001e001401b804920710016001802f05be00dc00286bf08f20acc95c86452882009201bc003006b0b7c01b401d8046000c73a803f0022003c0ac8ff31f1e00747f88035093d00fe7f78505000500c62bf8030804700440538023002200fc7f790390006003c024d21d00610106001800f1f2500fe0018037801e3e82011c021014a000a010c011036900664a08cad01b10016001800f000a1ef42c180e4802302ec001400b815a3a82001c00b1bc60044005803f05be00040108019000639c481282a904ce16b488d91af08fe120c160803b0142408a001c011001600fc00180230552006416f8491006e099c41b85ad2236115c2419215058234e468780b1037e3d541d98832806f002c01b4003803200840058e7b007e099c6208c4305be12440018041009239e4241849d11822124347923f05824ce469c80b1018a08040df8e3f03aa074c27b925b02f20e041c385e51a8e060c0ad404980320084005803f05be343c1e2868d0d360d8c062816280830064010800b007e0b7c008864b0d7e39fc02080b91cf1010600c8021001600fc00882df00a1000e24880190042002c73d803f04ce004416f8e77000639fc0208e79090650442b888c125321a3c91f82c1016205bc71f40418032002c73b8003009239fa001c0190042002c73d803f00220b7c32580030082014668783c50582172c426400389da002c01f8011090612744618821000622fa024c00b007e0b7c00c85e0806f008481e4031854e019a00cc90b003200443258021001600fc16f86bf00024094226902926422c0446380b523e605b40b3401980320144010845300924f3200cc0110c960084005803f05be1afc2298163279a110c05a85cb006e0a2400c884d058234e42ad921f17e100860108030809300dc1598054804301940248051006e01d40104049806201240328051006e0acc010805580ae007a024c065091a014402485df00aa016a033cc13032e10e202ac64505b202242c440498032012403293ed001600fc00880551182472461b4049801640e2018c00b0146002c73a8049001600fc00882df1ec20aa441891f300d2031499c82c105d200c44a6933900a212447b0883123e60aa416082e704c620ac460856b0be200042d6912d08b224b432986fd00ce41042ef805b1626157c04940698022002c01f82a900d247e42d6406980920044005803f05be343c1548f61106247cc16082e9105623042d684a1125a1f3c82085df021e410a033c2550bad01260058e750022002c01f82a9093100c67b0882b1182192c16f849d0942120ca07892d00621f3c8294011800201240088df28093004407a806700220124005803f090a000400880871ce1019e00580110002337c04b40658016028a008c0110016378a02cc0cb2075015e9819441023900860288491279a1114307860311f90046005903f00223e2c04b4011804200447534021801600fc028802105b2162492d82a502d6490410b882b118244b2010c00b007e0084008c01100ae002c73a405780ae002c01f919f00b1015e011800b007e467c16f8d0f0582233482b82a5223500460058011233e40fa008c00b007e015c027801100ca002c01f8ea701ae0a94920882b1182127c85c8571218101960088161001600fc02c8c431cfe39dc73c9321011a014474086b5056a170c858805f0ed601e4715405980460a94a078cb280230584008800b00ae00fa010c2a50041015e74c9059093239f2010c02301ba432a008c00b23e2004200cc00b20810046005803f05be0044062849d118220ac00c85c3056a18fc0dc84e51a4a01a40108acb0d6a39dc3bb8e8080231234008850922960744264923d27de0ad49ca85c30bb636a41c986f10256015c1f2856d09be1eaa02bc6b500cd004600585c300d21ad424e88c110560044010c0991ec9004673f8e771c7e0244740400b8016208c008400b8042002c03f402180ae124404d800b1c160084248806500b2069c010406580ca008202cc00b00d6033ca0388c1253236ac06980f68043008402bc00b00d900860058d91002200ac46640158c7e026c15a846b253634940d2833d039a005401e400b8042002c000919f00ae347404b4057890a02ac08c400b8042002c054404f8922026a013d2a903e90086248809b1f16002c8cf80270042025c7584021804e3e2c04b80511f16002c3258161233e36a4027805f1c76008441d8e62809f467c2e18e010789009e24281190b521b2c0138485271e002c00d8485023216a40288f8b0c96058402f40218016019407d401b9c6212dc750400b8016008400d80498002010e8cf9070807b0ad49ca8da9236a046c16a83e117850086248809b007a021400582df004203144a681bf00a2467c4f784e51eca20bc41587a311824c8400590bb1faa15fc4394021804200f60058027119a467c00590c301860a9424191d08043021400582df1a1e0b048cf8021078a0b749a386e5008600f4152911b218d00f601384dd01b90086042800b05be343c8cf8021007a010e8a5801b008500f6160919f003635fc02483f5219d0086005919f0d6a00848a5803d008742ec8af8f22807b))) (q (ReplayFast.packedGroup 5 0x21400580c5007e0064229826711260bdc02e8abf006a16a401d80f0801f0004002802100560094011800f008a00cc0178027272a36a41f0801f018e005c1618030801f001c002800b006e00142e1802f004e36a401e82c1003a0fcc0144001804200ac0128007004e006c007800b0002005415a85c3015e006422983f908860042000c0250082001c007800b004200ac00d80090002006422983f922be004400e803902fd000601080250082008c00484ed005e009c15a85c3007a000400e819b26fa004c35a8188808304dc00d80070042003c00581d7005600bc0138009008200641fc915f0022007469c83c51c0200f2020c009007f170c010802f004e00f48af801c807b00e402f804d007900de00c8267031900b601884b7005900060008388806b0004025403180023daa017c0011a4d009e0008d2a804b000484940238002423a010c001205500760008f0e8037000484a401980024242008c00120b5002e0008dfe80130004846400780024012002c0011f7d000e7498001800e002c00c8009000a467c00180bb0036000406f802b008a192c0b080230c5631a487c85a900be3cb2004c0110011006e001800f0039006600380188017001c002919f004e3aa2004c021000f1214004800700c6002a008c4910021002e003800300120b7c0078485004a00c4654800b2642230494c8001000632a40178045006600143258161272a36a408083e1003e006c00b935b1c4a53e471940318002001c0018ca900221244742402f9f163112012c00905be000c0078005194a3962008c09b0009001e00484850022009400381e9005e127a003c00900220094003802f805e2302003c025000a501c09b8006805f20ac15285a4804b000c01a80088023000c0028ca51ce90026242802500220024018802f00560302017c00500063294017403180220014000804f1ff900be0088e6a804f00146528002804b00440204023800a467c91040218002010c002401d800a467c7ea4019808e001600181f9207e00140fc8002800b00140048037003a028c00c8021195e0bd2010c03700060b7c00782a9243a40e402c8ef52082315c08f8f51106220bc0bd91f30f46000c16f800f00b2160c821921d2072038c019804507e6009c8ff843d02f10066001803701460b7c00791e510562304a41903b2082128406d8003243a160c81c9043113e038c0ef84db003100760028009006e121403e4009800602ec7f7400783ca0162002c003000a0084008800f001200740018011001e00840028009000d00760108003004607e400e4009805e0024143924902160ddc08b40078022001a002c00303f2) (q (ReplayFast.packedGroup 2 0xc0028007004a353c0064007a1e60002001c9250003001c0008003004e025a000c0010c96001e053802080030094000800f000a00840178027026e4e546d4800907c24dac414882d105e43dc685910f000e01140198101003e007400b802c800f001c0028021026e00249b5882d226e20840ca82b50056) (ReplayFast.packedGroup 0 0x48cf8021014e4cfc000c0010036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37542 : (runProg 6 (evenMask 217) (s37542,get4 s37542 0) p37542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [4, 32] 0 1 (by decide))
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
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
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
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h30 h36 h38 h44 h56 h71 h82 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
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
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s37542 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3313,Z7655,(R u1 Z3 1)⟩,⟨Z805,Z4368,Z805,Z805⟩,⟨Z1641,(R Z5849 u56 56),Z1641,Z1641⟩,⟨Z2675,(R Z6857 u104 104),Z2675,Z2675⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3575,Z7789,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u82 Z1028 82),Z4648,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u37 Z1959 37),Z6229,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2830 u56 56),(R Z7000 u98 98),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z507,Z3799,Z507,Z507⟩,⟨Z1239,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1239,Z1239⟩,⟨(R u101 Z2310 101),(R Z6570 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2953 57),(R Z7256 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z676,Z4052,Z676,Z676⟩,⟨(R u91 Z1428 91),Z5171,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2451,Z6672,Z2451,Z2451⟩,⟨Z3192,(R (R Z7381 u44 44) u108 108),Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z35,Z3353,(R Z7735 u98 98),Z35⟩,⟨Z821,Z4452,Z821,Z821⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5992 u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2692,Z6881,Z2692,Z2692⟩⟩,⟨⟨(R u71 Z334 71),Z3632,(R Z7807 u104 104),(R u71 Z334 71)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z4704,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6313,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2855,(R (R Z7016 u44 44) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u91 Z557 91),Z3839,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4980,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2354 u38 38),Z6599,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7275 u44 44) u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z698,Z4136,Z698,Z698⟩,⟨(R u30 Z1506 30),Z5191,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u57 Z2503 57),Z6749,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3236,(R (R (R Z7446 u44 44) u98 98) u108 108),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3434,(R (R (R Z7752 u44 44) u98 98) u108 108),(R u1 Z103 1)⟩,⟨(R u82 (R Z931 u81 81) 82),(R Z4516 u36 36),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1813,(R Z6062 u98 98),Z1813,Z1813⟩,⟨(R u101 Z2738 101),Z6923,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z391,Z3690,(R (R Z7824 u44 44) u108 108),Z391⟩,⟨Z1148,(R Z4759 u8 8),Z1148,Z1148⟩,⟨(R Z2143 u44 44),Z6343,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R Z2909 u104 104),Z7036,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z603,Z3881,Z603,Z603⟩,⟨(R u27 Z1377 27),Z5082,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2386,(R Z6618 u104 104),Z2386,Z2386⟩,⟨(R Z3099 u108 108),(R Z7333 u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z728,Z4208,Z728,Z728⟩,⟨(R u30 Z1525 30),Z5479,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2578,(R Z6783 u98 98),Z2578,Z2578⟩,⟨Z3267,(R Z7462 u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3486,(R Z7772 u104 104),(R (R Z167 u8 8) u36 36)⟩,⟨Z989,(R Z4572 u36 36),Z989,Z989⟩,⟨(R u101 Z1889 101),Z6090,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2792,Z6943,Z2792,Z2792⟩⟩,⟨⟨Z472,Z3750,Z472,Z472⟩,⟨Z1202,(R (R Z4795 u8 8) u56 56),Z1202,Z1202⟩,⟨(R Z2217 u108 108),(R (R Z6538 u98 98) u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2934 121),Z7229,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z645,(R Z4000 u8 8),Z645,Z645⟩,⟨(R u27 Z1396 27),Z5143,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2427,(R (R Z6639 u44 44) u108 108),Z2427,Z2427⟩,⟨(R u121 Z3142 121),Z7365,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u71 Z770 71),(R Z4300 u56 56),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u91 Z1590 91),(R Z5712 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2627,(R (R Z6840 u98 98) u104 104),Z2627,Z2627⟩,⟨Z3297,Z7478,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3317,(R (R Z7667 u44 44) u108 108),(R u1 Z8 1)⟩,⟨Z809,Z4388,Z809,Z809⟩,⟨Z1651,Z5878,Z1651,Z1651⟩,⟨Z2679,(R Z6862 u104 104),Z2679,Z2679⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3589,Z7795,(R (R Z270 u8 8) u38 38)⟩,⟨Z1032,(R Z4659 u56 56),Z1032,Z1032⟩,⟨(R u37 Z1970 37),(R Z6254 u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2836,Z7004,Z2836,Z2836⟩⟩,⟨⟨Z511,Z3813,Z511,Z511⟩,⟨Z1243,(R Z4882 u8 8),Z1243,Z1243⟩,⟨(R u101 Z2317 101),Z6578,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2974 121),Z7262,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z680,Z4076,Z680,Z680⟩,⟨(R u30 Z1450 30),Z5176,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2460 u44 44),Z6716,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3201,Z7385,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3372,(R Z7739 u98 98),(R u1 Z40 1)⟩,⟨Z826,Z4468,Z826,Z826⟩,⟨(R (R Z1734 u36 36) u38 38),Z6008,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2697,Z6905,Z2697,Z2697⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3639,(R Z7811 u104 104),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1111,(R Z4720 u56 56),Z1111,Z1111⟩,⟨(R u121 Z2106 121),(R Z6319 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2886,(R (R Z7020 u44 44) u108 108),Z2886,Z2886⟩⟩,⟨⟨Z567,Z3859,Z567,Z567⟩,⟨Z1307,(R Z5053 u56 56),Z1307,Z1307⟩,⟨Z2371,(R (R (R Z6603 u44 44) u104 104) u108 108),Z2371,Z2371⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7279,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z704,(R Z4152 u36 36),Z704,Z704⟩,⟨(R u30 Z1511 30),(R Z5218 u56 56),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2541,(R Z6756 u104 104),Z2541,Z2541⟩,⟨Z3245,(R Z7450 u98 98),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3443,(R Z7756 u98 98),(R u65 Z117 65)⟩,⟨Z936,Z4532,Z936,Z936⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z6071 u104 104),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6927,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u1 Z411 1),Z3696,(R (R Z7829 u44 44) u108 108),(R u1 Z411 1)⟩,⟨(R u85 Z1176 85),(R Z4765 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6461 u104 104),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2917 57),(R Z7180 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z613 u108 108),Z3886,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1381 91),(R Z5092 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2392,(R Z6622 u104 104),Z2392,Z2392⟩,⟨(R Z3103 u108 108),Z7338,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z749 u7 7),Z4228,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u27 Z1558 27),Z5493,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2588 u98 98),Z6787,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3274,(R Z7466 u104 104),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z181,Z3515,(R (R Z7776 u44 44) u108 108),Z181⟩,⟨(R Z1010 u18 18),(R Z4588 u36 36),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u101 Z1894 101),Z6095,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2800,Z6973,Z2800,Z2800⟩⟩,⟨⟨Z481,Z3762,Z481,Z481⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4840 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2222,(R (R (R Z6543 u44 44) u98 98) u108 108),Z2222,Z2222⟩,⟨(R u121 Z2941 121),Z7233,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z656,(R (R Z4012 u8 8) u36 36),Z656,Z656⟩,⟨(R u27 Z1400 27),(R Z5150 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2432,(R (R Z6645 u44 44) u108 108),Z2432,Z2432⟩,⟨Z3155,Z7369,Z3155,Z3155⟩⟩,⟨⟨Z783,Z4320,Z783,Z783⟩,⟨(R u91 Z1597 91),Z5745,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2642,(R Z6844 u98 98),Z2642,Z2642⟩,⟨Z3301,Z7486,Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3326,(R (R Z7671 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z813,Z4412,Z813,Z813⟩,⟨(R Z1655 u94 94),Z5956,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2684,(R (R Z6867 u44 44) u108 108),Z2684,Z2684⟩⟩,⟨⟨Z287,Z3599,(R (R (R Z7799 u44 44) u104 104) u108 108),Z287⟩,⟨Z1040,Z4672,Z1040,Z1040⟩,⟨(R u101 (R u71 Z1997 71) 101),Z6270,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨Z2841,Z7008,Z2841,Z2841⟩⟩,⟨⟨(R u27 Z531 27),Z3820,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1247,(R (R Z4890 u8 8) u56 56),Z1247,Z1247⟩,⟨Z2329,Z6590,Z2329,Z2329⟩,⟨(R u121 Z2978 121),(R Z7266 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z684,Z4096,Z684,Z684⟩,⟨(R u85 Z1488 85),Z5180,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2477,(R (R Z6724 u44 44) u108 108),Z2477,Z2477⟩,⟨(R Z3208 u94 94),(R Z7426 u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3378,(R (R Z7744 u98 98) u104 104),(R u65 Z63 65)⟩,⟨(R (R Z852 u18 18) u21 21),Z4484,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1782,Z6035,Z1782,Z1782⟩,⟨(R u37 Z2703 37),(R (R Z6910 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3645,(R Z7816 u104 104),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u85 Z1125 85),(R Z4733 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2122,(R (R Z6324 u44 44) u108 108),Z2122,Z2122⟩,⟨Z2892,Z7025,Z2892,Z2892⟩⟩,⟨⟨Z579,Z3863,Z579,Z579⟩,⟨(R u82 Z1353 82),Z5066,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2377,(R Z6607 u104 104),Z2377,Z2377⟩,⟨(R Z3073 u44 44),Z7289,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z712,Z4172,Z712,Z712⟩,⟨(R u30 Z1515 30),(R Z5377 u36 36),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2553,(R Z6769 u98 98),Z2553,Z2553⟩,⟨Z3257,(R (R Z7454 u44 44) u108 108),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3462,(R Z7761 u98 98),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z954 27),Z4544,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z6075 u44 44) u108 108),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6934,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3716,Z7833,(R u65 Z437 65)⟩,⟨(R u71 Z1182 71),(R Z4775 u8 8),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2170,Z6469,Z2170,Z2170⟩,⟨(R u57 Z2925 57),Z7190,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z617 u108 108),(R Z3934 u36 36),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1385 91),(R Z5128 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2403,(R Z6626 u104 104),Z2403,Z2403⟩,⟨(R u57 Z3111 57),(R (R (R Z7355 u44 44) u98 98) u108 108),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z754,Z4252,Z754,Z754⟩,⟨(R u27 Z1566 27),(R Z5568 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2606,Z6792,Z2606,Z2606⟩,⟨Z3283,(R (R Z7470 u44 44) u108 108),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z186,Z3547,(R (R Z7780 u44 44) u108 108),Z186⟩,⟨(R u82 Z1016 82),(R Z4608 u56 56),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 Z1899 101),(R Z6194 u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2804,(R Z6992 u98 98),Z2804,Z2804⟩⟩,⟨⟨Z491,Z3780,Z491,Z491⟩,⟨Z1231,(R Z4847 u8 8),Z1231,Z1231⟩,⟨(R u37 Z2284 37),(R Z6548 u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2945 121),(R Z7248 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4028 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1404 27),(R Z5154 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2437,Z6656,Z2437,Z2437⟩,⟨(R u30 Z3167 30),(R Z7373 u104 104),(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨Z793,(R Z4332 u36 36),Z793,Z793⟩,⟨(R u30 Z1617 30),(R (R Z5770 u36 36) u56 56),(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨Z2647,(R Z6848 u104 104),Z2647,Z2647⟩,⟨Z3305,(R Z7646 u98 98),Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,Z7678,(R u65 Z25 65)⟩,⟨Z817,(R Z4432 u36 36),Z817,Z817⟩,⟨Z1659,Z5968,Z1659,Z1659⟩,⟨Z2688,Z6872,Z2688,Z2688⟩⟩,⟨⟨(R Z297 u69 69),Z3613,(R Z7803 u104 104),(R Z297 u69 69)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4688,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6289,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2847,(R Z7012 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u91 Z548 91),Z3830,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1252,(R (R Z4899 u8 8) u56 56),Z1252,Z1252⟩,⟨Z2345,Z6594,Z2345,Z2345⟩,⟨(R u121 Z2982 121),(R Z7270 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u30 Z688 30),Z4116,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1502 30),(R Z5187 u56 56),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6728,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3219,Z7431,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3417,(R (R (R Z7748 u44 44) u98 98) u108 108),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z924 82),(R Z4500 u56 56),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R Z1789 u36 36),Z6042,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u101 Z2729 101),Z6914,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u71 Z384 71),Z3666,(R (R Z7820 u44 44) u108 108),(R u71 Z384 71)⟩,⟨(R u82 Z1133 82),(R Z4754 u8 8),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z2137,Z6332,Z2137,Z2137⟩,⟨Z2900,Z7030,Z2900,Z2900⟩⟩,⟨⟨(R Z590 u44 44),Z3871,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1367 27),Z5071,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2381,(R Z6612 u104 104),Z2381,Z2381⟩,⟨(R Z3077 u44 44),(R Z7299 u104 104),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R Z721 u94 94),Z4184,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u30 Z1520 30),(R Z5408 u56 56),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R Z2565 u18 18),Z6773,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3262,Z7458,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3472,(R Z7766 u98 98),(R Z162 u8 8)⟩,⟨(R u91 Z979 91),(R Z4560 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1880 37),Z6084,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6939 u44 44) u108 108),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z455,Z3743,Z7838,Z455⟩,⟨(R u85 (R u71 Z1190 71) 85),(R Z4782 u8 8),(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R Z2194 u44 44),Z6488,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2930 121),(R (R Z7195 u44 44) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z640,(R Z3984 u8 8),Z640,Z640⟩,⟨(R u91 Z1390 91),Z5135,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2414,(R (R Z6633 u44 44) u108 108),Z2414,Z2414⟩,⟨(R u121 Z3132 121),(R Z7359 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u71 Z761 71),Z4272,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u91 Z1580 91),(R Z5659 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2619,Z6825,Z2619,Z2619⟩,⟨Z3292,Z7474,Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z190,Z3564,Z7784,Z190⟩,⟨Z1022,Z4624,Z1022,Z1022⟩,⟨(R u101 Z1940 101),(R (R Z6205 u44 44) u108 108),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2824,(R Z6996 u98 98),Z2824,Z2824⟩⟩,⟨⟨Z499,Z3787,Z499,Z499⟩,⟨Z1235,(R Z4857 u8 8),Z1235,Z1235⟩,⟨(R u37 Z2294 37),(R Z6558 u98 98),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2949 57),(R Z7252 u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z672,(R (R Z4036 u8 8) u56 56),Z672,Z672⟩,⟨(R u91 Z1424 91),(R Z5161 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2444,Z6663,Z2444,Z2444⟩,⟨(R u30 Z3178 30),(R (R Z7377 u44 44) u108 108),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4353 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1623,(R (R Z5784 u36 36) u56 56),Z1623,Z1623⟩,⟨Z2662,Z6853,Z2662,Z2662⟩,⟨Z3309,(R Z7650 u98 98),Z3309,Z3309⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3314,Z7658,(R u1 Z4 1)⟩,⟨Z806,Z4372,Z806,Z806⟩,⟨Z1642,(R Z5853 u56 56),Z1642,Z1642⟩,⟨Z2676,(R Z6858 u104 104),Z2676,Z2676⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3577,Z7791,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u82 Z1029 82),Z4652,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u37 Z1960 37),Z6232,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2831 u56 56),(R Z7001 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z508,Z3800,Z508,Z508⟩,⟨Z1240,(R (R Z4865 u8 8) u36 36),Z1240,Z1240⟩,⟨(R u101 Z2311 101),(R Z6571 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2954 57),(R Z7257 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u30 Z677 30),Z4056,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1429 91),Z5172,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2455,Z6692,Z2455,Z2455⟩,⟨Z3195,(R (R Z7382 u44 44) u108 108),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3355,(R Z7736 u98 98),(R u1 Z36 1)⟩,⟨Z822,(R Z4456 u56 56),Z822,Z822⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5996,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2693,Z6882,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z335 71),Z3633,(R Z7808 u104 104),(R u71 Z335 71)⟩,⟨Z1095,Z4708,Z1095,Z1095⟩,⟨(R u57 Z2067 57),Z6315,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2856,(R (R Z7017 u44 44) u108 108),Z2856,Z2856⟩⟩,⟨⟨(R u91 Z558 91),Z3840,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4990,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2367,Z6600,Z2367,Z2367⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7276 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z699,Z4140,Z699,Z699⟩,⟨(R u30 Z1507 30),Z5192,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u121 Z2516 121),Z6752,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3237,(R Z7447 u98 98),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R Z113 u7 7),Z3437,(R (R (R Z7753 u44 44) u98 98) u108 108),(R Z113 u7 7)⟩,⟨(R u82 (R Z932 u81 81) 82),Z4520,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1814,(R Z6064 u98 98),Z1814,Z1814⟩,⟨(R u101 Z2740 101),(R Z6924 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z393,Z3691,(R (R Z7825 u44 44) u108 108),Z393⟩,⟨Z1155,(R Z4761 u8 8),Z1155,Z1155⟩,⟨Z2150,(R Z6454 u98 98),Z2150,Z2150⟩,⟨(R Z2910 u104 104),Z7176,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z605,Z3882,Z605,Z605⟩,⟨(R u91 Z1378 91),Z5083,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2388,(R Z6619 u104 104),Z2388,Z2388⟩,⟨Z3100,Z7334,Z3100,Z3100⟩⟩,⟨⟨Z731,Z4212,Z731,Z731⟩,⟨(R u30 Z1526 30),Z5481,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u82 Z2580 82),Z6784,(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3268,(R Z7463 u104 104),Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z172,Z3508,(R Z7773 u104 104),Z172⟩,⟨Z995,(R (R Z4576 u36 36) u56 56),Z995,Z995⟩,⟨(R u101 Z1890 101),Z6092,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2794,Z6944,Z2794,Z2794⟩⟩,⟨⟨Z475,Z3756,Z475,Z475⟩,⟨Z1206,(R Z4802 u8 8),Z1206,Z1206⟩,⟨(R Z2219 u108 108),(R (R Z6540 u98 98) u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2935 121),(R Z7230 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z647,(R Z4004 u8 8),Z647,Z647⟩,⟨(R u27 Z1397 27),(R Z5144 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2429,(R (R Z6640 u44 44) u108 108),Z2429,Z2429⟩,⟨(R u121 Z3143 121),Z7366,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z773,Z4304,Z773,Z773⟩,⟨(R u91 Z1591 91),(R (R Z5713 u36 36) u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2630,(R (R (R Z6841 u44 44) u98 98) u108 108),Z2630,Z2630⟩,⟨Z3298,Z7482,Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3319,(R (R Z7668 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z810,Z4396,Z810,Z810⟩,⟨Z1652,Z5953,Z1652,Z1652⟩,⟨Z2680,(R (R Z6863 u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3591,Z7796,(R (R Z271 u8 8) u38 38)⟩,⟨Z1033,(R Z4660 u56 56),Z1033,Z1033⟩,⟨(R u37 Z1972 37),(R Z6256 u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2837,Z7005,Z2837,Z2837⟩⟩,⟨⟨(R u27 Z518 27),Z3814,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1244,(R (R Z4885 u8 8) u56 56),Z1244,Z1244⟩,⟨(R u101 Z2320 101),Z6580,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2975 121),Z7263,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u30 Z681 30),Z4080,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u30 Z1457 30),Z5177,(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨Z2464,(R Z6721 u98 98),Z2464,Z2464⟩,⟨Z3205,Z7386,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3373,(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108),(R u1 Z42 1)⟩,⟨Z827,Z4472,Z827,Z827⟩,⟨(R (R Z1735 u36 36) u38 38),Z6016,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2698,(R Z6907 u98 98),Z2698,Z2698⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z3641,(R Z7812 u104 104),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u30 Z1115 30),Z4724,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u121 Z2109 121),(R Z6320 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2887,(R (R Z7021 u44 44) u108 108),Z2887,Z2887⟩⟩,⟨⟨Z570,Z3860,Z570,Z570⟩,⟨(R Z1331 u18 18),(R Z5063 u36 36),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨Z2373,(R (R (R Z6604 u44 44) u104 104) u108 108),Z2373,Z2373⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7280,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z706,Z4156,Z706,Z706⟩,⟨(R u30 Z1512 30),Z5221,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2544,(R (R Z6757 u44 44) u108 108),Z2544,Z2544⟩,⟨Z3246,(R Z7451 u98 98),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3446,(R Z7757 u98 98),(R u65 Z118 65)⟩,⟨(R u27 Z941 27),Z4536,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z6072 u104 104),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2753,Z6928,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z417 1),Z3708,(R (R Z7830 u44 44) u108 108),(R u1 Z417 1)⟩,⟨(R u85 (R u71 Z1177 71) 85),(R Z4766 u8 8),(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z6465 u44 44) u108 108),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2918 57),(R (R Z7181 u44 44) u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z614 u108 108),Z3888,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1382 91),Z5100,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2395,(R Z6623 u104 104),Z2395,Z2395⟩,⟨Z3105,Z7339,Z3105,Z3105⟩⟩,⟨⟨(R Z750 u7 7),Z4236,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u27 Z1559 27),(R Z5499 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2594,Z6788,Z2594,Z2594⟩,⟨Z3276,(R Z7467 u104 104),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z182,Z3539,(R (R Z7777 u44 44) u108 108),Z182⟩,⟨(R Z1011 u18 18),Z4596,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u101 Z1895 101),Z6100,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2801,(R (R Z6975 u44 44) u108 108),Z2801,Z2801⟩⟩,⟨⟨Z484,Z3763,Z484,Z484⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4842 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2276,(R (R (R Z6544 u44 44) u98 98) u108 108),Z2276,Z2276⟩,⟨(R u121 Z2942 121),Z7234,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z660,(R Z4016 u8 8),Z660,Z660⟩,⟨(R u27 Z1401 27),(R Z5151 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2433,(R (R Z6646 u44 44) u108 108),Z2433,Z2433⟩,⟨Z3158,(R (R (R Z7370 u44 44) u104 104) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z784,Z4324,Z784,Z784⟩,⟨(R u91 Z1598 91),(R Z5748 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2644,(R Z6845 u98 98),Z2644,Z2644⟩,⟨Z3302,(R Z7643 u98 98),Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3337,(R (R Z7672 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z814,Z4416,Z814,Z814⟩,⟨(R Z1656 u94 94),Z5961,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2685,Z6869,Z2685,Z2685⟩⟩,⟨⟨(R Z294 u69 69),Z3602,(R (R (R Z7800 u44 44) u104 104) u108 108),(R Z294 u69 69)⟩,⟨(R u85 Z1070 85),Z4676,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1998 101),Z6272,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2842,(R (R (R Z7009 u44 44) u104 104) u108 108),Z2842,Z2842⟩⟩,⟨⟨(R u91 Z541 91),Z3823,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1249,(R (R Z4894 u8 8) u56 56),Z1249,Z1249⟩,⟨Z2330,Z6591,Z2330,Z2330⟩,⟨(R u121 Z2979 121),(R Z7267 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u30 Z685 30),Z4104,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u85 Z1493 85),Z5182,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6725,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R Z3209 u94 94),(R (R Z7427 u44 44) u108 108),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3380,(R (R Z7745 u98 98) u104 104),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z920 82),Z4488,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1786 u36 36),Z6038,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u37 Z2708 37),Z6911,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u71 Z380 71),Z3651,(R Z7817 u104 104),(R u71 Z380 71)⟩,⟨(R u85 (R u82 Z1127 82) 85),(R (R Z4741 u8 8) u36 36),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨Z2126,Z6325,Z2126,Z2126⟩,⟨Z2894,Z7027,Z2894,Z2894⟩⟩,⟨⟨Z582,Z3864,Z582,Z582⟩,⟨(R Z1356 u94 94),Z5067,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2378,(R Z6609 u104 104),Z2378,Z2378⟩,⟨Z3074,Z7295,Z3074,Z3074⟩⟩,⟨⟨Z715,(R Z4175 u56 56),Z715,Z715⟩,⟨(R u30 Z1516 30),(R (R Z5378 u36 36) u56 56),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2558,Z6770,Z2558,Z2558⟩,⟨Z3258,Z7455,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3463,(R Z7762 u98 98),(R u65 Z129 65)⟩,⟨(R u91 Z967 91),Z4548,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R Z6076 u44 44) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6936 u98 98),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3718,Z7835,(R u65 Z441 65)⟩,⟨(R u71 Z1184 71),(R Z4776 u8 8),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2181,Z6473,Z2181,Z2181⟩,⟨(R u57 Z2926 57),(R Z7192 u98 98),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z618,Z3954,Z618,Z618⟩,⟨(R u91 Z1387 91),Z5131,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2404,(R Z6627 u104 104),Z2404,Z2404⟩,⟨(R u57 Z3112 57),(R Z7356 u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u71 Z755 71),Z4256,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u27 Z1570 27),Z5599,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2613,(R Z6819 u98 98),Z2613,Z2613⟩,⟨(R Z3286 u56 56),(R (R Z7471 u44 44) u108 108),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩,⟨⟨⟨Z187,Z3548,(R (R Z7781 u44 44) u108 108),Z187⟩,⟨(R u82 Z1018 82),Z4612,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1901 101),(R Z6196 u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2805,(R (R Z6993 u98 98) u104 104),Z2805,Z2805⟩⟩,⟨⟨Z495,Z3783,Z495,Z495⟩,⟨Z1232,(R Z4848 u8 8),Z1232,Z1232⟩,⟨(R u37 Z2285 37),(R Z6552 u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2946,(R (R Z7249 u98 98) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R Z669 u69 69),(R Z4032 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1421 91),(R Z5155 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2438,Z6657,Z2438,Z2438⟩,⟨Z3172,(R Z7374 u104 104),Z3172,Z3172⟩⟩,⟨⟨Z796,Z4336,Z796,Z796⟩,⟨(R u30 Z1620 30),(R (R Z5775 u36 36) u56 56),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2649,(R (R Z6849 u44 44) u108 108),Z2649,Z2649⟩,⟨Z3306,(R Z7647 u98 98),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3343,Z7680,(R u65 Z27 65)⟩,⟨Z818,Z4436,Z818,Z818⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5989 u98 98),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2689,Z6875,Z2689,Z2689⟩⟩,⟨⟨(R Z298 u69 69),Z3616,(R Z7804 u104 104),(R Z298 u69 69)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z4692,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6301,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2850,(R Z7013 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z550 91),Z3833,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4900 u8 8) u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2348,Z6595,Z2348,Z2348⟩,⟨Z2998,(R Z7271 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z689,Z4124,Z689,Z689⟩,⟨(R u30 Z1503 30),(R Z5188 u56 56),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6729,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3226,Z7432,Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z88,Z3420,(R (R (R Z7749 u44 44) u98 98) u108 108),Z88⟩,⟨(R u82 Z927 82),Z4504,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1798,Z6043,Z1798,Z1798⟩,⟨(R u101 Z2732 101),Z6915,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u71 Z385 71),Z3668,(R (R Z7821 u44 44) u108 108),(R u71 Z385 71)⟩,⟨(R u82 Z1134 82),(R Z4756 u8 8),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R Z2138 u44 44),Z6336,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2903,Z7032,Z2903,Z2903⟩⟩,⟨⟨Z592,Z3874,Z592,Z592⟩,⟨(R u27 Z1368 27),Z5072,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2382,(R Z6614 u104 104),Z2382,Z2382⟩,⟨Z3089,(R (R Z7300 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R Z722 u94 94),Z4188,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 Z1521 30),(R Z5412 u56 56),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2568,Z6774,Z2568,Z2568⟩,⟨Z3263,Z7459,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3473,(R (R (R Z7769 u44 44) u104 104) u108 108),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z980 91),(R Z4561 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1881 37),Z6085,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2781,Z6940,Z2781,Z2781⟩⟩,⟨⟨Z459,Z3746,Z7840,Z459⟩,⟨(R u71 Z1193 71),(R Z4783 u8 8),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2207,Z6489,Z2207,Z2207⟩,⟨(R u121 Z2931 121),Z7196,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z642,(R Z3988 u8 8),Z642,Z642⟩,⟨(R u91 Z1391 91),Z5137,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2415,(R (R Z6636 u44 44) u108 108),Z2415,Z2415⟩,⟨(R u121 Z3136 121),(R Z7360 u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u71 Z764 71),(R Z4276 u36 36),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u91 Z1584 91),(R (R Z5668 u36 36) u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2621,Z6826,Z2621,Z2621⟩,⟨Z3293,Z7475,Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z191,Z3566,Z7785,Z191⟩,⟨Z1025,Z4632,Z1025,Z1025⟩,⟨(R u101 Z1941 101),Z6209,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2827 u56 56),(R Z6997 u98 98),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z501,Z3789,Z501,Z501⟩,⟨Z1236,(R Z4858 u8 8),Z1236,Z1236⟩,⟨(R u37 Z2296 37),(R Z6562 u98 98),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2950 57),(R Z7253 u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z673,(R Z4040 u8 8),Z673,Z673⟩,⟨(R u91 Z1425 91),Z5162,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2445,Z6666,Z2445,Z2445⟩,⟨Z3179,(R (R Z7378 u44 44) u108 108),Z3179,Z3179⟩⟩,⟨⟨(R Z802 u8 8),(R Z4356 u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1626,(R (R Z5785 u36 36) u56 56),Z1626,Z1626⟩,⟨(R (R Z2668 u36 36) u56 56),Z6854,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3310,(R Z7652 u104 104),Z3310,Z3310⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3315,(R (R (R Z7660 u44 44) u104 104) u108 108),(R u1 Z5 1)⟩,⟨Z807,Z4380,Z807,Z807⟩,⟨Z1649,(R Z5857 u56 56),Z1649,Z1649⟩,⟨Z2677,(R Z6860 u104 104),Z2677,Z2677⟩⟩,⟨⟨Z247,Z3578,Z7793,Z247⟩,⟨(R u82 Z1030 82),Z4656,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u37 Z1961 37),Z6233,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2833,(R (R Z7002 u44 44) u108 108),Z2833,Z2833⟩⟩,⟨⟨Z509,Z3810,Z509,Z509⟩,⟨Z1241,(R Z4874 u8 8),Z1241,Z1241⟩,⟨(R u101 Z2313 101),(R Z6572 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2956 57),(R (R Z7258 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z678,Z4064,Z678,Z678⟩,⟨(R u91 Z1430 91),(R Z5174 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2456 u44 44),Z6714,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3196,Z7383,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3357,(R Z7737 u98 98),(R u1 Z37 1)⟩,⟨Z823,Z4460,Z823,Z823⟩,⟨Z1732,(R Z5998 u104 104),Z1732,Z1732⟩,⟨Z2695,Z6901,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z336 71),Z3635,(R Z7809 u104 104),(R u71 Z336 71)⟩,⟨(R u30 Z1109 30),(R Z4712 u56 56),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u121 Z2093 121),(R Z6317 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2857,(R (R Z7018 u44 44) u108 108),Z2857,Z2857⟩⟩,⟨⟨Z565,Z3854,Z565,Z565⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5003,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2368,(R (R (R Z6601 u44 44) u104 104) u108 108),Z2368,Z2368⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7277 u44 44) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z701,Z4144,Z701,Z701⟩,⟨(R u30 Z1509 30),Z5214,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u121 Z2525 121),(R Z6754 u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3239,(R Z7448 u98 98),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3439,(R Z7754 u98 98),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u82 (R Z933 u81 81) 82),Z4524,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1817,Z6068,Z1817,Z1817⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6925 u44 44) u108 108),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z405 u104 104),Z3692,(R (R Z7826 u44 44) u108 108),(R Z405 u104 104)⟩,⟨Z1157,(R Z4762 u8 8),Z1157,Z1157⟩,⟨Z2162,(R Z6456 u98 98),Z2162,Z2162⟩,⟨(R Z2911 u104 104),(R Z7178 u98 98),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z608,Z3883,Z608,Z608⟩,⟨(R u91 Z1379 91),(R Z5084 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2389,(R Z6620 u104 104),Z2389,Z2389⟩,⟨(R Z3101 u108 108),(R (R Z7336 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z734,(R Z4216 u36 36),Z734,Z734⟩,⟨Z1553,Z5487,Z1553,Z1553⟩,⟨(R u82 Z2582 82),(R Z6785 u104 104),(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3270,(R Z7464 u104 104),Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z175,Z3509,(R Z7774 u104 104),Z175⟩,⟨Z1006,(R Z4580 u36 36),Z1006,Z1006⟩,⟨(R u101 Z1891 101),Z6093,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2795,Z6945,Z2795,Z2795⟩⟩,⟨⟨Z478,Z3758,Z478,Z478⟩,⟨Z1212,(R (R Z4809 u8 8) u56 56),Z1212,Z1212⟩,⟨(R Z2220 u108 108),(R (R (R Z6541 u44 44) u98 98) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2939 121),(R (R Z7231 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z648,(R Z4008 u8 8),Z648,Z648⟩,⟨(R u27 Z1398 27),Z5146,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2430,(R (R Z6642 u44 44) u108 108),Z2430,Z2430⟩,⟨(R u121 Z3144 121),Z7367,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z777,Z4308,Z777,Z777⟩,⟨(R u91 Z1592 91),Z5730,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2639,(R Z6842 u98 98),Z2639,Z2639⟩,⟨Z3299,Z7484,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3321,(R (R Z7669 u44 44) u108 108),(R u1 Z11 1)⟩,⟨Z811,Z4404,Z811,Z811⟩,⟨(R Z1653 u94 94),Z5954,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2681,(R (R Z6865 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨(R Z272 u38 38),Z3593,(R (R (R Z7797 u44 44) u104 104) u108 108),(R Z272 u38 38)⟩,⟨Z1034,Z4664,Z1034,Z1034⟩,⟨(R u101 Z1995 101),(R Z6261 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2839,Z7006,Z2839,Z2839⟩⟩,⟨⟨(R u27 Z522 27),Z3816,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1245,(R Z4887 u8 8),Z1245,Z1245⟩,⟨(R u101 Z2322 101),Z6588,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2976 121),Z7264,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z682,(R Z4084 u36 36),Z682,Z682⟩,⟨(R Z1473 u21 21),Z5178,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2465,Z6722,Z2465,Z2465⟩,⟨(R Z3206 u94 94),Z7390,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3375,(R (R Z7742 u98 98) u104 104),(R u1 Z44 1)⟩,⟨Z828,(R Z4476 u36 36),Z828,Z828⟩,⟨(R Z1737 u38 38),Z6023,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2699,Z6908,Z2699,Z2699⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z3642,(R Z7814 u104 104),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u85 (R u82 Z1122 82) 85),Z4728,(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨Z2112,(R (R Z6321 u44 44) u108 108),Z2112,Z2112⟩,⟨Z2889,Z7022,Z2889,Z2889⟩⟩,⟨⟨Z576,Z3861,Z576,Z576⟩,⟨(R u82 Z1347 82),Z5064,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2374,(R Z6605 u104 104),Z2374,Z2374⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7281,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z708,Z4160,Z708,Z708⟩,⟨(R u30 Z1513 30),(R Z5264 u56 56),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2547,Z6758,Z2547,Z2547⟩,⟨Z3247,(R Z7452 u98 98),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3447,(R Z7759 u98 98),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z945 27),(R Z4539 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z6073 u44 44) u108 108),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2758,Z6929,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z424 1),Z3712,(R (R Z7831 u44 44) u108 108),(R u1 Z424 1)⟩,⟨(R u85 Z1178 85),(R Z4767 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2168 u98 98),(R (R Z6466 u44 44) u108 108),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2923 57),Z7182,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z615 u108 108),Z3891,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1383 91),(R Z5111 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2398,(R Z6624 u104 104),Z2398,Z2398⟩,⟨(R u57 Z3106 57),(R Z7353 u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z751,(R Z4240 u56 56),Z751,Z751⟩,⟨(R u27 Z1560 27),(R Z5505 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2597,Z6790,Z2597,Z2597⟩,⟨Z3277,(R (R Z7468 u44 44) u108 108),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z184,Z3545,(R (R Z7778 u44 44) u108 108),Z184⟩,⟨(R Z1013 u18 18),Z4600,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u101 Z1896 101),Z6170,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2802,Z6977,Z2802,Z2802⟩⟩,⟨⟨Z486,Z3775,Z486,Z486⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4845 u8 8) u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z2278 37),(R Z6545 u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2943 121),Z7235,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4020 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1402 27),(R Z5152 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2434,(R (R Z6647 u44 44) u108 108),Z2434,Z2434⟩,⟨Z3160,(R Z7371 u104 104),Z3160,Z3160⟩⟩,⟨⟨Z787,Z4328,Z787,Z787⟩,⟨Z1606,(R Z5749 u56 56),Z1606,Z1606⟩,⟨Z2645,(R Z6846 u98 98),Z2645,Z2645⟩,⟨Z3303,(R (R Z7644 u98 98) u104 104),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,Z7673,(R u65 Z21 65)⟩,⟨Z815,Z4424,Z815,Z815⟩,⟨Z1657,Z5962,Z1657,Z1657⟩,⟨Z2686,Z6870,Z2686,Z2686⟩⟩,⟨⟨(R Z295 u69 69),Z3603,(R (R (R Z7801 u44 44) u104 104) u108 108),(R Z295 u69 69)⟩,⟨(R u85 Z1072 85),(R Z4680 u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z6280,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2843,(R Z7010 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u91 Z544 91),Z3824,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1250,(R Z4896 u8 8),Z1250,Z1250⟩,⟨Z2341,Z6592,Z2341,Z2341⟩,⟨(R u121 Z2980 121),(R Z7268 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z686,(R Z4108 u56 56),Z686,Z686⟩,⟨(R Z1496 u94 94),(R Z5183 u56 56),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6726,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨(R Z3210 u94 94),Z7428,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3413,(R (R Z7746 u98 98) u104 104),(R u65 Z66 65)⟩,⟨(R u82 Z921 82),Z4492,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R Z1787 u36 36),Z6040,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u37 Z2712 37),Z6912,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u71 Z381 71),Z3661,(R (R Z7818 u44 44) u108 108),(R u71 Z381 71)⟩,⟨(R u85 (R u82 Z1128 82) 85),(R Z4751 u8 8),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨Z2134,Z6328,Z2134,Z2134⟩,⟨Z2896,Z7028,Z2896,Z2896⟩⟩,⟨⟨(R Z588 u44 44),Z3866,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1362 27),(R Z5069 u56 56),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2379,(R Z6610 u104 104),Z2379,Z2379⟩,⟨(R Z3075 u44 44),(R Z7297 u98 98),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4176 u56 56),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u30 Z1518 30),(R Z5399 u56 56),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2562,(R Z6771 u104 104),Z2562,Z2562⟩,⟨Z3259,Z7456,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3469,(R Z7763 u98 98),(R u65 Z130 65)⟩,⟨(R u91 Z970 91),Z4552,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1878 37),Z6080,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6937,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3721,Z7836,(R u65 Z443 65)⟩,⟨(R u85 (R u71 Z1186 71) 85),(R Z4777 u8 8),(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨Z2188,Z6480,Z2188,Z2188⟩,⟨(R u57 Z2928 57),Z7193,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z621,(R Z3976 u8 8),Z621,Z621⟩,⟨(R u91 Z1388 91),Z5132,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2406,(R Z6628 u104 104),Z2406,Z2406⟩,⟨(R u57 Z3118 57),(R Z7357 u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u71 Z758 71),Z4264,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u27 Z1571 27),(R Z5604 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2616,(R (R Z6822 u44 44) u108 108),Z2616,Z2616⟩,⟨(R Z3288 u56 56),(R (R Z7472 u44 44) u108 108),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨Z188,Z3550,Z7782,Z188⟩,⟨(R u82 Z1019 82),Z4616,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6201 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2806,(R (R (R Z6994 u44 44) u98 98) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z497,Z3784,Z497,Z497⟩,⟨Z1233,(R (R Z4855 u8 8) u56 56),Z1233,Z1233⟩,⟨(R u37 Z2290 37),(R Z6554 u98 98),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2947 57),(R (R (R Z7250 u44 44) u98 98) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4033 u8 8) u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1422 91),Z5158,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2439,Z6660,Z2439,Z2439⟩,⟨(R u30 Z3173 30),(R Z7375 u104 104),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R Z798 u8 8),Z4344,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u30 Z1621 30),(R (R Z5779 u36 36) u56 56),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2651,Z6850,Z2651,Z2651⟩,⟨Z3307,(R Z7648 u98 98),Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3351,(R (R Z7733 u98 98) u104 104),(R u65 Z32 65)⟩,⟨Z819,Z4444,Z819,Z819⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5990 u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2690,Z6876,Z2690,Z2690⟩⟩,⟨⟨(R u71 Z331 71),Z3619,(R Z7805 u104 104),(R u71 Z331 71)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4696 u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6304,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2853,(R Z7014 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u91 Z554 91),Z3835,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4903 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2351 u38 38),Z6596,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z2999,(R (R Z7272 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u30 Z690 30),Z4128,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u30 Z1504 30),(R Z5189 u56 56),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u57 Z2490 57),Z6730,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3233,(R Z7444 u98 98),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3432,(R (R (R Z7750 u44 44) u98 98) u108 108),(R u1 Z91 1)⟩,⟨(R u82 Z929 82),Z4508,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1799,Z6044,Z1799,Z1799⟩,⟨(R u101 Z2734 101),Z6917,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u71 Z387 71),Z3670,(R (R Z7822 u44 44) u108 108),(R u71 Z387 71)⟩,⟨Z1137,(R Z4757 u8 8),Z1137,Z1137⟩,⟨(R Z2139 u44 44),Z6340,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2907,Z7033,Z2907,Z2907⟩⟩,⟨⟨Z596,Z3875,Z596,Z596⟩,⟨(R u27 Z1369 27),(R Z5078 u36 36),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2383,(R Z6616 u104 104),Z2383,Z2383⟩,⟨Z3093,Z7301,Z3093,Z3093⟩⟩,⟨⟨(R Z723 u94 94),Z4200,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1522 30),(R Z5460 u56 56),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u82 Z2571 82),Z6776,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3264,Z7460,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3475,(R Z7770 u104 104),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z982 91),(R Z4564 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1885 37),Z6086,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2790,Z6941,Z2790,Z2790⟩⟩,⟨⟨Z463,Z3747,Z7844,Z463⟩,⟨(R u71 Z1194 71),(R Z4787 u8 8),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2211,(R Z6534 u98 98),Z2211,Z2211⟩,⟨(R u121 Z2932 121),Z7198,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z643,(R Z3992 u8 8),Z643,Z643⟩,⟨(R u91 Z1393 91),Z5139,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2418,(R (R Z6637 u44 44) u108 108),Z2418,Z2418⟩,⟨(R u121 Z3137 121),(R Z7362 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u71 Z765 71),Z4292,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u91 Z1585 91),(R Z5689 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2623,Z6827,Z2623,Z2623⟩,⟨Z3294,Z7476,Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z192,Z3572,Z7786,Z192⟩,⟨(R u82 Z1026 82),(R Z4636 u56 56),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R (R Z1957 u98 98) u104 104),Z6217,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R Z2828 u56 56),(R Z6998 u98 98),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨Z504,Z3791,Z504,Z504⟩,⟨Z1237,(R (R Z4861 u8 8) u36 36),Z1237,Z1237⟩,⟨(R u101 Z2304 101),(R Z6564 u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2951 57),(R Z7254 u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u30 Z674 30),(R Z4044 u8 8),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1426 91),Z5164,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2449,Z6668,Z2449,Z2449⟩,⟨Z3186,(R (R Z7379 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨(R Z803 u8 8),Z4360,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1631,(R Z5847 u56 56),Z1631,Z1631⟩,⟨(R (R Z2670 u36 36) u56 56),Z6855,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3311,(R (R Z7653 u44 44) u108 108),Z3311,Z3311⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3316,(R Z7662 u104 104),(R u1 Z7 1)⟩,⟨Z808,(R Z4384 u36 36),Z808,Z808⟩,⟨Z1650,(R Z5863 u56 56),Z1650,Z1650⟩,⟨Z2678,(R Z6861 u104 104),Z2678,Z2678⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3579,Z7794,(R (R Z269 u8 8) u38 38)⟩,⟨(R u82 Z1031 82),(R Z4657 u56 56),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u37 Z1969 37),Z6245,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2834,Z7003,Z2834,Z2834⟩⟩,⟨⟨Z510,Z3811,Z510,Z510⟩,⟨Z1242,(R Z4876 u8 8),Z1242,Z1242⟩,⟨(R u101 Z2316 101),(R (R Z6574 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2973 121),Z7260,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u30 Z679 30),Z4072,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1447,Z5175,Z1447,Z1447⟩,⟨(R Z2458 u44 44),Z6715,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3198,Z7384,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3359,(R Z7738 u98 98),(R u1 Z39 1)⟩,⟨Z825,Z4464,Z825,Z825⟩,⟨(R (R Z1733 u36 36) u38 38),Z6005,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2696,Z6902,Z2696,Z2696⟩⟩,⟨⟨(R u71 Z344 71),Z3637,(R Z7810 u104 104),(R u71 Z344 71)⟩,⟨(R u30 Z1110 30),(R Z4716 u56 56),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u121 Z2102 121),(R Z6318 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2858,(R (R Z7019 u44 44) u108 108),Z2858,Z2858⟩⟩,⟨⟨Z566,Z3858,Z566,Z566⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5041,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2370,(R (R (R Z6602 u44 44) u104 104) u108 108),Z2370,Z2370⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7278,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z702,Z4148,Z702,Z702⟩,⟨(R u30 Z1510 30),Z5215,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R Z2537 u81 81),Z6755,(R Z2537 u81 81),(R Z2537 u81 81)⟩,⟨Z3240,(R Z7449 u98 98),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3441,(R Z7755 u98 98),(R u65 Z116 65)⟩,⟨(R u82 (R Z934 u81 81) 82),Z4528,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨Z1854,(R Z6070 u104 104),Z1854,Z1854⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6926,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z406,Z3694,(R (R Z7828 u44 44) u108 108),Z406⟩,⟨(R (R Z1174 u7 7) u21 21),(R (R Z4764 u8 8) u56 56),(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6457,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2914 57),Z7179,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z612,Z3884,Z612,Z612⟩,⟨(R u91 Z1380 91),Z5085,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2390,(R Z6621 u104 104),Z2390,Z2390⟩,⟨(R Z3102 u108 108),Z7337,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z737,Z4224,Z737,Z737⟩,⟨(R u27 Z1554 27),(R Z5490 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u82 Z2585 82),(R (R Z6786 u44 44) u108 108),(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3271,(R Z7465 u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z176,Z3512,(R Z7775 u104 104),Z176⟩,⟨Z1008,(R Z4584 u36 36),Z1008,Z1008⟩,⟨(R u101 Z1892 101),Z6094,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2797,(R Z6972 u98 98),Z2797,Z2797⟩⟩,⟨⟨Z480,Z3760,Z480,Z480⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4834 u8 8) u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2221 u108 108),(R (R (R Z6542 u44 44) u98 98) u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2940 121),Z7232,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z650,(R (R Z4009 u8 8) u36 36),Z650,Z650⟩,⟨(R u27 Z1399 27),(R Z5148 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2431,(R (R Z6644 u44 44) u108 108),Z2431,Z2431⟩,⟨(R u121 Z3150 121),Z7368,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z781,Z4312,Z781,Z781⟩,⟨(R u91 Z1596 91),(R Z5734 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2641,(R Z6843 u98 98),Z2641,Z2641⟩,⟨Z3300,Z7485,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3322,(R (R Z7670 u44 44) u108 108),(R u1 Z16 1)⟩,⟨Z812,(R Z4408 u56 56),Z812,Z812⟩,⟨(R Z1654 u94 94),Z5955,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2683,(R (R Z6866 u44 44) u108 108),Z2683,Z2683⟩⟩,⟨⟨Z284,Z3598,(R (R (R Z7798 u44 44) u104 104) u108 108),Z284⟩,⟨Z1035,Z4668,Z1035,Z1035⟩,⟨(R u101 Z1996 101),Z6269,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2840,Z7007,Z2840,Z2840⟩⟩,⟨⟨(R u27 Z524 27),Z3817,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1246,(R Z4888 u8 8),Z1246,Z1246⟩,⟨Z2325,Z6589,Z2325,Z2325⟩,⟨(R u121 Z2977 121),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u30 Z683 30),Z4088,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u85 Z1487 85),(R Z5179 u56 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2471,(R Z6723 u104 104),Z2471,Z2471⟩,⟨(R Z3207 u94 94),(R Z7424 u98 98),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3376,(R (R Z7743 u98 98) u104 104),(R u65 Z62 65)⟩,⟨Z829,Z4480,Z829,Z829⟩,⟨Z1765,Z6033,Z1765,Z1765⟩,⟨Z2700,(R Z6909 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z3644,(R Z7815 u104 104),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u85 Z1124 85),Z4732,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2117,(R (R Z6322 u44 44) u108 108),Z2117,Z2117⟩,⟨Z2890,Z7023,Z2890,Z2890⟩⟩,⟨⟨Z577,Z3862,Z577,Z577⟩,⟨(R u82 Z1348 82),Z5065,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2376,(R Z6606 u104 104),Z2376,Z2376⟩,⟨Z3052,Z7286,Z3052,Z3052⟩⟩,⟨⟨Z710,Z4164,Z710,Z710⟩,⟨(R u30 Z1514 30),(R (R Z5273 u36 36) u56 56),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2552,Z6762,Z2552,Z2552⟩,⟨Z3251,(R Z7453 u104 104),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3449,(R Z7760 u98 98),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z951 27),(R Z4540 u56 56),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z6074 u44 44) u108 108),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2771,Z6930,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z434 65),Z3713,(R (R Z7832 u44 44) u108 108),(R u65 Z434 65)⟩,⟨(R u71 Z1180 71),(R Z4772 u8 8),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6468 u44 44) u108 108),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 Z2924 57),Z7185,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z616 u108 108),Z3922,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1384 91),Z5116,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2401,(R Z6625 u104 104),Z2401,Z2401⟩,⟨(R u57 Z3110 57),(R (R Z7354 u98 98) u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u71 Z752 71),Z4248,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u27 Z1564 27),(R Z5546 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2600,Z6791,Z2600,Z2600⟩,⟨Z3280,(R (R Z7469 u44 44) u108 108),Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z185,Z3546,(R (R Z7779 u44 44) u108 108),Z185⟩,⟨Z1014,Z4604,Z1014,Z1014⟩,⟨(R u101 Z1898 101),Z6185,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2803,Z6980,Z2803,Z2803⟩⟩,⟨⟨Z488,Z3776,Z488,Z488⟩,⟨Z1229,(R Z4846 u8 8),Z1229,Z1229⟩,⟨(R u37 Z2281 37),(R Z6546 u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2944 121),Z7236,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4024 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1403 27),(R (R Z5153 u36 36) u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2435,(R (R Z6650 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3166,(R Z7372 u104 104),Z3166,Z3166⟩⟩,⟨⟨Z790,(R Z4329 u36 36),Z790,Z790⟩,⟨(R u30 Z1608 30),(R (R Z5764 u36 36) u56 56),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2646,(R Z6847 u98 98),Z2646,Z2646⟩,⟨Z3304,(R (R (R Z7645 u44 44) u98 98) u108 108),Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3340,Z7676,(R u65 Z23 65)⟩,⟨Z816,Z4428,Z816,Z816⟩,⟨(R Z1658 u94 94),Z5964,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2687,Z6871,Z2687,Z2687⟩⟩,⟨⟨(R Z296 u69 69),Z3604,(R (R (R Z7802 u44 44) u104 104) u108 108),(R Z296 u69 69)⟩,⟨(R u85 Z1077 85),Z4684,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z6285,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2845,(R Z7011 u104 104),Z2845,Z2845⟩⟩,⟨⟨(R u91 Z546 91),Z3825,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1251,(R (R Z4898 u8 8) u56 56),Z1251,Z1251⟩,⟨Z2342,Z6593,Z2342,Z2342⟩,⟨(R u121 Z2981 121),(R Z7269 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u30 Z687 30),Z4112,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 Z1501 30),Z5184,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R Z2485 u104 104),Z6727,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3211,Z7429,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3415,(R (R Z7747 u98 98) u104 104),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z922 82),Z4496,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R Z1788 u36 36),Z6041,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u37 Z2714 37),Z6913,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u71 Z382 71),Z3663,(R (R Z7819 u44 44) u108 108),(R u71 Z382 71)⟩,⟨(R u85 Z1131 85),(R Z4752 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2135,Z6330,Z2135,Z2135⟩,⟨Z2898,Z7029,Z2898,Z2898⟩⟩,⟨⟨(R Z589 u44 44),Z3868,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1363 27),Z5070,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2380,(R Z6611 u104 104),Z2380,Z2380⟩,⟨(R Z3076 u44 44),Z7298,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R Z720 u94 94),Z4180,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u30 Z1519 30),(R Z5404 u56 56),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2563 u18 18),(R (R Z6772 u44 44) u108 108),(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3260,Z7457,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z141,Z3470,(R Z7764 u98 98),Z141⟩,⟨(R u91 Z971 91),(R Z4556 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1879 37),Z6082,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2778 u38 38),(R Z6938 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z450 65),Z3722,Z7837,(R u65 Z450 65)⟩,⟨(R u85 (R u71 Z1188 71) 85),(R Z4781 u8 8),(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R Z2193 u44 44),Z6485,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2929 57),(R Z7194 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z639,(R Z3980 u8 8),Z639,Z639⟩,⟨(R u91 Z1389 91),(R Z5134 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2407,(R (R Z6632 u44 44) u108 108),Z2407,Z2407⟩,⟨Z3129,(R Z7358 u98 98),Z3129,Z3129⟩⟩,⟨⟨(R u71 Z759 71),Z4268,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u27 Z1572 27),(R Z5649 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2618,Z6823,Z2618,Z2618⟩,⟨Z3291,(R (R Z7473 u44 44) u108 108),Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z189,Z3551,Z7783,Z189⟩,⟨Z1021,Z4620,Z1021,Z1021⟩,⟨(R u101 Z1939 101),(R Z6202 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2817,(R Z6995 u98 98),Z2817,Z2817⟩⟩,⟨⟨Z498,Z3786,Z498,Z498⟩,⟨Z1234,(R Z4856 u8 8),Z1234,Z1234⟩,⟨(R u37 Z2291 37),(R Z6556 u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2948 57),(R Z7251 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z671,(R (R Z4035 u8 8) u56 56),Z671,Z671⟩,⟨(R u91 Z1423 91),Z5159,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2443,Z6661,Z2443,Z2443⟩,⟨(R u30 Z3174 30),(R Z7376 u104 104),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨(R Z799 u8 8),Z4352,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u30 Z1622 30),(R (R Z5783 u36 36) u56 56),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2656,Z6851,Z2656,Z2656⟩,⟨Z3308,(R Z7649 u98 98),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3352,(R (R (R Z7734 u44 44) u98 98) u108 108),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z820,Z4448,Z820,Z820⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5991 u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2691,Z6879,Z2691,Z2691⟩⟩,⟨⟨(R u71 Z332 71),Z3620,(R Z7806 u104 104),(R u71 Z332 71)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z4700,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6310 u98 98),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2854,(R Z7015 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u91 Z555 91),Z3837,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4910,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2353 u38 38),Z6598,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7274 u44 44) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u30 Z691 30),Z4132,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u30 Z1505 30),Z5190,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u57 Z2493 57),Z6748,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3234,(R (R Z7445 u98 98) u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3433,(R (R (R Z7751 u44 44) u98 98) u108 108),(R u1 Z92 1)⟩,⟨(R u82 (R Z930 u81 81) 82),Z4512,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨Z1801,Z6056,Z1801,Z1801⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6922 u98 98),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z390,Z3689,(R (R Z7823 u44 44) u108 108),Z390⟩,⟨(R u82 Z1140 82),(R (R Z4758 u8 8) u36 36),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R Z2140 u44 44),Z6341,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R Z2908 u104 104),Z7034,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z602,Z3880,Z602,Z602⟩,⟨(R u27 Z1372 27),Z5081,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2385,(R Z6617 u104 104),Z2385,Z2385⟩,⟨Z3096,Z7303,Z3096,Z3096⟩⟩,⟨⟨Z724,Z4204,Z724,Z724⟩,⟨(R u30 Z1524 30),Z5462,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u82 Z2574 82),Z6781,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3265,(R (R (R Z7461 u44 44) u104 104) u108 108),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3483,(R Z7771 u104 104),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z985 u81 81),(R Z4568 u36 36),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6088,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2791,Z6942,Z2791,Z2791⟩⟩,⟨⟨Z471,Z3749,Z7846,Z471⟩,⟨Z1201,(R (R Z4789 u8 8) u36 36),Z1201,Z1201⟩,⟨Z2214,(R Z6536 u98 98),Z2214,Z2214⟩,⟨(R u121 Z2933 121),(R Z7228 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z644,(R Z3996 u8 8),Z644,Z644⟩,⟨(R u27 Z1395 27),Z5140,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2421,(R (R Z6638 u44 44) u108 108),Z2421,Z2421⟩,⟨(R u121 Z3138 121),Z7364,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u71 Z768 71),Z4296,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u91 Z1586 91),(R Z5710 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2626,(R Z6839 u98 98),Z2626,Z2626⟩,⟨Z3295,Z7477,Z3295,Z3295⟩⟩⟩,⟨⟨⟨Z193,Z3574,Z7788,Z193⟩,⟨(R u82 Z1027 82),Z4644,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1958,Z6228,Z1958,Z1958⟩,⟨(R Z2829 u56 56),(R Z6999 u98 98),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z506,Z3792,Z506,Z506⟩,⟨Z1238,(R (R Z4863 u8 8) u36 36),Z1238,Z1238⟩,⟨(R u101 Z2307 101),(R Z6569 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2952 57),(R Z7255 u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z675,(R Z4048 u8 8),Z675,Z675⟩,⟨(R u91 Z1427 91),Z5165,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2450,Z6669,Z2450,Z2450⟩,⟨Z3187,(R (R Z7380 u44 44) u108 108),Z3187,Z3187⟩⟩,⟨⟨Z804,Z4364,Z804,Z804⟩,⟨Z1640,(R Z5848 u56 56),Z1640,Z1640⟩,⟨Z2674,(R (R (R Z6856 u44 44) u104 104) u108 108),Z2674,Z2674⟩,⟨Z3312,Z7654,Z3312,Z3312⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37542 ok37542)
