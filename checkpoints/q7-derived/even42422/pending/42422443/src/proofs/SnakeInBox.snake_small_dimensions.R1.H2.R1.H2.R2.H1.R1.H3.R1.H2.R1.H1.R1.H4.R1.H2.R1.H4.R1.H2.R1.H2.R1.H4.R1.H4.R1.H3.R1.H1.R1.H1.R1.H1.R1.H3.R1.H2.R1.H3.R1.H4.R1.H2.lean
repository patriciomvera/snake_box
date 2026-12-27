import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s38228 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 9445881518900173848766) (lf 9445795918614033694780) (lf 155655)) (node (lf 3154436103) (lf 9150666008041444212760) (lf 3154436103) (lf 3154436103)) (node (lf 15638077641) (lf 1112518859460280328) (lf 15638077641) (lf 15638077641)) (node (lf 131407277777095) (lf 8781713103371979554824) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7600842271574514024582) (lf 3408193) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1071961176664227982) (lf 8264925058224903012382) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430150867) (lf 936836691409895456) (lf 14430150867) (lf 14430150867)) (node (lf 132507057823917) (lf 8560280120191559106574) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 405355854179819538) (lf 864777999202385950) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 4362543129) (lf 1135030262943416416) (lf 4362543129) (lf 4362543129)) (node (lf 53332555817045) (lf 990906273405468723) (lf 53332555817045) (lf 53332555817045)) (node (lf 17248952557) (lf 891800691847544864) (lf 17248952557) (lf 17248952557))) (node (node (lf 122606218043535) (lf 8855148807692109463576) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341791) (lf 1117018065336205412) (lf 4228341791) (lf 4228341791)) (node (lf 6510338081) (lf 9445426594857286320136) (lf 6510338081) (lf 6510338081)) (node (lf 8389615723) (lf 8707854084876131860516) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 729663413244969092) (lf 70926889394241) (lf 8781695123058330501190) (lf 729663413244969092)) (node (lf 57728185999369) (lf 8486258964412544385052) (lf 57728185999369) (lf 57728185999369)) (node (lf 1925339) (lf 891790799531458574) (lf 1925339) (lf 1925339)) (node (lf 62129454243881) (lf 6936696425724523053070) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10403111059) (lf 3359091) (lf 10403111059) (lf 10403111059)) (node (lf 1974465) (lf 1026930677478359080) (lf 1974465) (lf 1974465)) (node (lf 134155184283858) (lf 891811143516471332) (lf 134155184283858) (lf 134155184283858)) (node (lf 62129856700463) (lf 6936696432321592819738) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 4093878299) (lf 1026919680415924276) (lf 4093878299) (lf 4093878299)) (node (lf 34638710399019) (lf 8855274923874838855732) (lf 34638710399019) (lf 34638710399019)) (node (lf 139103322218709) (lf 1112519963803762768) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023603) (lf 8117459193125526880288) (lf 2023603) (lf 2023603))) (node (node (lf 53330676293657) (lf 1035922482496585752) (lf 53330676293657) (lf 53330676293657)) (node (lf 70922862534689) (lf 9150666047623862812768) (lf 70922862534689) (lf 70922862534689)) (node (lf 123710025212065) (lf 8117306057544056471560) (lf 123710025212065) (lf 123710025212065)) (node (lf 68727732019293) (lf 1153024867290284074) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 13355786375) (lf 9482770506747171700928) (lf 9445795929609149972560) (lf 13355786375)) (node (lf 15637881001) (lf 9297969746852769595420) (lf 15637881001) (lf 15637881001)) (node (lf 7449731143) (lf 1044913186862333966) (lf 7449731143) (lf 7449731143)) (node (lf 9150666052579048063144) (lf 8781388847497343172622) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10268893331) (lf 3408255) (lf 10268893331) (lf 10268893331)) (node (lf 64325524299813) (lf 8855473075661373751336) (lf 64325524299813) (lf 64325524299813)) (node (lf 5839167513) (lf 120958292295722) (lf 5839167513) (lf 5839167513)) (node (lf 9372026984762097385646) (lf 8117414153830718210074) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 121508719763613) (lf 136352864755832) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026781) (lf 8855301948771138011194) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690001951) (lf 1153043562411065438) (lf 53332690001951) (lf 53332690001951)) (node (lf 16712114389) (lf 9445723845626832846880) (lf 16712114389) (lf 16712114389))) (node (node (lf 15100813465) (lf 8855274908481676066840) (lf 15100813465) (lf 15100813465)) (node (lf 680003) (lf 127555362283624) (lf 680003) (lf 680003)) (node (lf 15369789603) (lf 7674692286165279014920) (lf 15369789603) (lf 15369789603)) (node (lf 141304224719085) (lf 1044957166320730154) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11342651529) (lf 3440943) (lf 9445804944504986124382) (lf 11342651529)) (node (lf 25841409253391) (lf 9150539909450900865052) (lf 25841409253391) (lf 25841409253391)) (node (lf 61579094270030) (lf 936833392875012122) (lf 61579094270030) (lf 61579094270030)) (node (lf 16040943843) (lf 8781496933888400261134) (lf 16040943843) (lf 16040943843))) (node (node (lf 204809) (lf 711654512359882780) (lf 204809) (lf 204809)) (node (lf 1515671) (lf 1116998272247857216) (lf 1515671) (lf 1515671)) (node (lf 6241869851) (lf 1071960077420576828) (lf 6241869851) (lf 6241869851)) (node (lf 13577380161132323209296) (lf 9445723842328297963546) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 52228882915343) (lf 6198808653873847435288) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021021) (lf 9298167925027583557696) (lf 139100906021021) (lf 139100906021021)) (node (lf 122610245099679) (lf 8190993954647226564616) (lf 122610245099679) (lf 122610245099679)) (node (lf 2039929) (lf 8707709969688055742500) (lf 2039929) (lf 2039929))) (node (node (lf 54979071377445) (lf 7896161310237346398232) (lf 54979071377445) (lf 54979071377445)) (node (lf 459414445757054982) (lf 891811141637423112) (lf 459414445757054982) (lf 459414445757054982)) (node (lf 15906709733) (lf 8560226073697495678984) (lf 15906709733) (lf 15906709733)) (node (lf 2089087) (lf 8191291220809935880252) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 548883) (lf 70927023841393) (lf 8560226107782356140102) (lf 548883)) (node (lf 11745419427) (lf 774706007795548188) (lf 11745419427) (lf 11745419427)) (node (lf 745551) (lf 1153019920025387016) (lf 745551) (lf 745551)) (node (lf 131407143526567) (lf 6051225688587089690638) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1712271) (lf 3522881) (lf 1712271) (lf 1712271)) (node (lf 16174669993) (lf 8855446048566051340318) (lf 16174669993) (lf 16174669993)) (node (lf 14430134419) (lf 999897534305124384) (lf 14430134419) (lf 14430134419)) (node (lf 139104127590573) (lf 8560289127390813863950) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 8043492070650799079562) (lf 1144001176099864606) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120639513) (lf 1144046258291196016) (lf 8120639513) (lf 8120639513)) (node (lf 558499136593936468) (lf 999913478498795600) (lf 558499136593936468) (lf 558499136593936468)) (node (lf 16175145169) (lf 1044923081459843104) (lf 16175145169) (lf 16175145169))) (node (node (lf 8191210140627843104918) (lf 8264898033328603856920) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575583) (lf 1144050658216755320) (lf 12953575583) (lf 12953575583)) (node (lf 6510321745) (lf 7305631303900850290696) (lf 6510321745) (lf 6510321745)) (node (lf 17114833147) (lf 8707863092075386617892) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1105927) (lf 70926084087873) (lf 8560280156475442823248) (lf 1105927)) (node (lf 10920940896786378424328) (lf 837764099160358940) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1712333) (lf 936826795805245454) (lf 1712333) (lf 1712333)) (node (lf 66527500738601) (lf 8191075022739054264334) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3557007385) (lf 3539315) (lf 3557007385) (lf 3557007385)) (node (lf 483379) (lf 7896161319033439420456) (lf 483379) (lf 483379)) (node (lf 6376054807) (lf 990890335318802468) (lf 6376054807) (lf 6376054807)) (node (lf 4649079464414407147566) (lf 8191075029336124031002) (lf 4649079464414407147566) (lf 4649079464414407147566))) (node (node (lf 4093911069) (lf 1026922978950807610) (lf 4093911069) (lf 4093911069)) (node (lf 94905178124558541550665770) (lf 1035937877538422836) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218653) (lf 1044956071842349148) (lf 139103322218653) (lf 139103322218653)) (node (lf 1859795) (lf 8781541979780278698016) (lf 1859795) (lf 1859795))) (node (node (lf 432380750814494748) (lf 1144008873553674264) (lf 432380750814494748) (lf 432380750814494748)) (node (lf 11806492703664705568800) (lf 9372063005305799114848) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 123709890896033) (lf 8781388844198808289288) (lf 123709890896033) (lf 123709890896033)) (node (lf 70926889361469) (lf 1044943972181000234) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 13355901063) (lf 9482761497348356702400) (lf 8781650099156684619868) (lf 13355901063)) (node (lf 58827831894059) (lf 8855274910680699322396) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731087) (lf 1071955127135223822) (lf 7449731087) (lf 7449731087)) (node (lf 9150666052578913616040) (lf 990869989521440782) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14429642899) (lf 702645114081869848) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447589) (lf 837768498280611892) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120967253) (lf 135805658841130) (lf 8120967253) (lf 8120967253)) (node (lf 70926084202605) (lf 8117459189826991996954) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 120958896808090) (lf 1026943869671735392) (lf 120958896808090) (lf 120958896808090)) (node (lf 68723570860061) (lf 9371954898024021098554) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364451359) (lf 1071986465699643500) (lf 69825364451359) (lf 69825364451359)) (node (lf 16980549813) (lf 9445732852826087604256) (lf 16980549813) (lf 16980549813))) (node (node (lf 6644080675) (lf 8412580072309605793816) (lf 6644080675) (lf 6644080675)) (node (lf 14295834757) (lf 1112467182413004808) (lf 14295834757) (lf 14295834757)) (node (lf 1053968771944571042) (lf 8707709954294892953608) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 141304224653501) (lf 1071984262045827114) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 7379454317793297612932) (lf 3391797) (lf 9445804952201567518828) (lf 7379454317793297612932)) (node (lf 61026049810447) (lf 9371909845535072895004) (lf 61026049810447) (lf 61026049810447)) (node (lf 61579094270030) (lf 999897533902471194) (lf 61579094270030) (lf 61579094270030)) (node (lf 68727060930667) (lf 8191246159524894654478) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 828750302635278472) (lf 810733699330375708) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1466519) (lf 125357748748388) (lf 1466519) (lf 1466519)) (node (lf 104576584825608357357961242) (lf 936857586157355078) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 132507192107217) (lf 9445777885523826507802) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 86441664369572614550798350) (lf 6862891440528599253016) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 139100905906333) (lf 9372026958916594040896) (lf 139100905906333) (lf 139100905906333)) (node (lf 8265145767599913156766) (lf 9445372551661757775880) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 113643749955258445950943288) (lf 8191246171619522560036) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 125905424130181) (lf 8265105198911463276568) (lf 125905424130181) (lf 125905424130181)) (node (lf 127008023044231) (lf 936847137911209992) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443613413) (lf 8191345235418162102280) (lf 16443613413) (lf 16443613413)) (node (lf 115457138711701987074490430) (lf 9445669817824467091516) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 1204357) (lf 70927023808577) (lf 8191345269503022563398) (lf 1204357)) (node (lf 8486285992611741450374) (lf 7895918118056491204636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 58280156708930) (lf 806232303759261710) (lf 58280156708930) (lf 58280156708930)) (node (lf 9076843046387410583718) (lf 8117261024846317568014) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1712289) (lf 3391845) (lf 1712289) (lf 1712289)) (node (lf 12953428137) (lf 1008900885806055464) (lf 12953428137) (lf 12953428137)) (node (lf 696403) (lf 1112516662047604768) (lf 696403) (lf 696403)) (node (lf 9298240007368015970476) (lf 8707908115977032499214) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1286173) (lf 102266125246522) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 8265006131814288850990) (lf 16711622837) (lf 16711622837)) (node (lf 558499136593887260) (lf 1044949470746050640) (lf 558499136593887260) (lf 558499136593887260)) (node (lf 111830139851395718072385586) (lf 7674692299359418548256) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1318945) (lf 810742501127651352) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 9150593983432754987092) (lf 17114325179) (lf 17114325179)) (node (lf 53332555735073) (lf 8560009900915381501960) (lf 53332555735073) (lf 53332555735073)) (node (lf 17114816747) (lf 8781695104366632828964) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4764803079) (lf 141304359002361) (lf 8560289163674697580624) (lf 4764803079)) (node (lf 11342766217) (lf 1135001674567352348) (lf 11342766217) (lf 11342766217)) (node (lf 1941709) (lf 990869991333789710) (lf 1941709) (lf 1941709)) (node (lf 128108608659657) (lf 9445453619753585475598) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 46182978224146) (lf 3473785) (lf 46182978224146) (lf 46182978224146)) (node (lf 1532083) (lf 9150548923247225389096) (lf 1532083) (lf 1532083)) (node (lf 118211661586583) (lf 1044925281490239524) (lf 118211661586583) (lf 118211661586583)) (node (lf 131407411994799) (lf 9445453626350655242266) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 51131384602653) (lf 1008911876090257472) (lf 51131384602653) (lf 51131384602653)) (node (lf 138001528610971) (lf 9298167918430513791028) (lf 138001528610971) (lf 138001528610971)) (node (lf 9298167940976811344076) (lf 1112519964609069148) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2007157) (lf 8560226086891635212320) (lf 2007157) (lf 2007157))) (node (node (lf 10805829785) (lf 9371729699350954491928) (lf 10805829785) (lf 10805829785)) (node (lf 12953559201) (lf 9150666049822886068324) (lf 12953559201) (lf 12953559201)) (node (lf 1153045214564941984) (lf 936823494652805128) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 114852675792889672658419772) (lf 1044949469739221034) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 22541666164743) (lf 3440927) (lf 9445777921807710224476) (lf 22541666164743)) (node (lf 58278008938530) (lf 8855301932278463594524) (lf 58278008938530) (lf 58278008938530)) (node (lf 14966972615) (lf 1153019920428040206) (lf 14966972615) (lf 14966972615)) (node (lf 8255283307) (lf 1071934784022069262) (lf 8255283307) (lf 8255283307))) (node (node (lf 1253401) (lf 837753102903230488) (lf 1253401) (lf 1253401)) (node (lf 1098981675520925874) (lf 1035926881885274164) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 52782330183704) (lf 936852088599216188) (lf 52782330183704) (lf 52782330183704)) (node (lf 70926084202577) (lf 8191291202118238208026) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 18144022454287) (lf 1080989264223535204) (lf 18144022454287) (lf 18144022454287)) (node (lf 288263915149099036) (lf 1117002671636545600) (lf 288263915149099036) (lf 288263915149099036)) (node (lf 4649011904371877330974) (lf 5682236760618164142088) (lf 4649011904371877330974) (lf 4649011904371877330974)) (node (lf 991351) (lf 8781713116566119088160) (lf 991351) (lf 991351))) (node (node (lf 1017911383462019235) (lf 963880281621315608) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 116561924391044) (lf 1112473779482869768) (lf 116561924391044) (lf 116561924391044)) (node (lf 13134568226422340206628) (lf 8117459179931387346952) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 139104664395965) (lf 7674737350748855124028) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 42882966872070) (lf 3506487) (lf 42882966872070) (lf 42882966872070)) (node (lf 11142328850567594819598) (lf 8486529180390187106332) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101206735) (lf 1153019921233346586) (lf 15101206735) (lf 15101206735)) (node (lf 68177238007914) (lf 9445624756539425865742) (lf 68177238007914) (lf 68177238007914))) (node (node (lf 828750302635278472) (lf 954848892238331932) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1368215) (lf 963886880033259604) (lf 1368215) (lf 1368215)) (node (lf 14832853147) (lf 990900781685899334) (lf 14832853147) (lf 14832853147)) (node (lf 16175194345) (lf 738678302637850656) (lf 16175194345) (lf 16175194345))) (node (node (lf 105014166282395) (lf 8264843990133075312664) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808194401632412) (lf 1080980472224153684) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9371950412022486253726) (lf 6936669400828223897608) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141303956185273) (lf 8117504231320823922724) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8412490009117514285188) (lf 8486511163792654336024) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575462789254) (lf 1112510063367127048) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1892455) (lf 9445723832432693313544) (lf 1892455) (lf 1892455)) (node (lf 141304358887615) (lf 9445723861019995635772) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1335431) (lf 70926889590897) (lf 9445723866517553774662) (lf 1335431)) (node (lf 57727112241161) (lf 9371657643955939688476) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679499) (lf 98415820488718) (lf 1679499) (lf 1679499)) (node (lf 62129454243941) (lf 8781343811501069385742) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 221203) (lf 3441009) (lf 221203) (lf 221203)) (node (lf 1974445) (lf 1144008874627416104) (lf 1974445) (lf 1974445)) (node (lf 958549) (lf 1071944680231256096) (lf 958549) (lf 958549)) (node (lf 69826572574823) (lf 9445795893325266255886) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 51129505521691) (lf 136350985707640) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622825) (lf 9298167915131978907694) (lf 16711622825) (lf 16711622825)) (node (lf 139103053766869) (lf 1112518864292118608) (lf 139103053766869) (lf 139103053766869)) (node (lf 2007251) (lf 8707709967489032486944) (lf 2007251) (lf 2007251))) (node (node (lf 35736342749209) (lf 954857689203769368) (lf 35736342749209) (lf 35736342749209)) (node (lf 1581121) (lf 8855464099248444571744) (lf 1581121) (lf 1581121)) (node (lf 8657838113) (lf 738665108498317320) (lf 8657838113) (lf 8657838113)) (node (lf 16846119099) (lf 9445804912619148918820) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4764917767) (lf 141304358969537) (lf 8707908152260916215888) (lf 4764917767)) (node (lf 15637749925) (lf 7822230220953321111580) (lf 15637749925) (lf 15637749925)) (node (lf 6376005711) (lf 999877190588547086) (lf 6376005711) (lf 6376005711)) (node (lf 136904835915945) (lf 8117306060842591354894) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1677910023) (lf 3416479) (lf 1677910023) (lf 1677910023)) (node (lf 33538930286629) (lf 9371954888128416448552) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108003719927611542) (lf 1153019921904435236) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372026984762366017742) (lf 8707601877799440515098) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6241624093) (lf 1135012668542779456) (lf 6241624093) (lf 6241624093)) (node (lf 1126003273486450842) (lf 9150666023434607001652) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9298154428528259072156) (lf 1044957167327445086) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8389566517) (lf 8191345248612301635616) (lf 8389566517) (lf 8389566517))) (node (node (lf 12953329821) (lf 8264952076524132401176) (lf 12953329821) (lf 12953329821)) (node (lf 141300197695649) (lf 9372081028500401651824) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913040483) (lf 1062924286098227208) (lf 6913040483) (lf 6913040483)) (node (lf 141304224768189) (lf 999920069864292394) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 2684551177) (lf 3424553) (lf 8781695136252470034526) (lf 2684551177)) (node (lf 15906349229) (lf 1026930676673052700) (lf 15906349229) (lf 15906349229)) (node (lf 14966972559) (lf 720660610760835098) (lf 14966972559) (lf 14966972559)) (node (lf 8255266859) (lf 8117414147233648443406) (lf 8255266859) (lf 8255266859))) (node (node (lf 1677910025) (lf 1026904287253135384) (lf 1677910025) (lf 1677910025)) (node (lf 93696104730989123072213014) (lf 1008908582655885370) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1794139) (lf 1112511166368432188) (lf 1794139) (lf 1794139)) (node (lf 70926084153425) (lf 9445669799132769419290) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 52229017165847) (lf 1117024658312331376) (lf 52229017165847) (lf 52229017165847)) (node (lf 106115557187741) (lf 8265105220901695832128) (lf 106115557187741) (lf 106115557187741)) (node (lf 123710025162911) (lf 6936615357632695353352) (lf 123710025162911) (lf 123710025162911)) (node (lf 2040055) (lf 1044925280483098660) (lf 2040055) (lf 2040055))) (node (node (lf 55528894308389) (lf 1080973871933161496) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 1112479277041090568) (lf 1630279) (lf 1630279)) (node (lf 128108474425509) (lf 8781541966586139164680) (lf 128108474425509) (lf 128108474425509)) (node (lf 9445872513900345000124) (lf 8707755018878469062716) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10671480967) (lf 3440955) (lf 10671480967) (lf 10671480967)) (node (lf 16040583343) (lf 9150620974244193681436) (lf 16040583343) (lf 16040583343)) (node (lf 16175079633) (lf 891811143248035872) (lf 16175079633) (lf 16175079633)) (node (lf 139104127639781) (lf 8707800029585975410702) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 50029859659795) (lf 1080949681804935196) (lf 50029859659795) (lf 50029859659795)) (node (lf 4362543157) (lf 1117010366875762774) (lf 4362543157) (lf 4362543157)) (node (lf 14698569883) (lf 1112516664597741638) (lf 14698569883) (lf 14698569883)) (node (lf 141303419347177) (lf 8191093047033168429088) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 122608365609119) (lf 9371648634557661675544) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592303) (lf 1117015866312949856) (lf 4362592303) (lf 4362592303)) (node (lf 70925010329693) (lf 8191047997842755108872) (lf 70925010329693) (lf 70925010329693)) (node (lf 1121531563521933496) (lf 8781587017975575740452) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1368103) (lf 9371954879332323426328) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 1112516660436992008) (lf 13490512009) (lf 13490512009)) (node (lf 61029808365639) (lf 9445732839631948070920) (lf 61029808365639) (lf 61029808365639)) (node (lf 140203773386943) (lf 9445732868219250393148) (lf 140203773386943) (lf 140203773386943)))))) (node (node (node (node (node (lf 286727) (lf 9408965512754617893054) (lf 9445804925813288452156) (lf 286727)) (node (lf 6912598055) (lf 9298239960631389061144) (lf 6912598055) (lf 6912598055)) (node (lf 14027399305) (lf 1071931485487259656) (lf 14027399305) (lf 14027399305)) (node (lf 131407277777063) (lf 9445795890026731372552) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10805698697) (lf 3440961) (lf 10805698697) (lf 10805698697)) (node (lf 12953444525) (lf 8264979101420431556638) (lf 12953444525) (lf 12953444525)) (node (lf 14698586323) (lf 1112503467907874848) (lf 14698586323) (lf 14698586323)) (node (lf 139104396091597) (lf 8707854072781503954958) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 87421711769747) (lf 963857191004717086) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120705081) (lf 1144037462198173792) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057755) (lf 990906279244038224) (lf 68725987057755) (lf 68725987057755)) (node (lf 16175177937) (lf 936836688792338464) (lf 16175177937) (lf 16175177937))) (node (node (lf 122608365592719) (lf 9150296712871999160344) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228243487) (lf 1080990367828803686) (lf 4228243487) (lf 4228243487)) (node (lf 70925010329681) (lf 6051252706886319079432) (lf 70925010329681) (lf 70925010329681)) (node (lf 8389615707) (lf 8781641061171104284708) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 11074084997) (lf 70926621089889) (lf 9445777909713082318918) (lf 11074084997)) (node (lf 10920940896786378440740) (lf 8855193845887406506012) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1794187) (lf 1112497969141694478) (lf 1794187) (lf 1794187)) (node (lf 66527500754985) (lf 7305631307199385174030) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14161240211) (lf 3391859) (lf 14161240211) (lf 14161240211)) (node (lf 1080969475363537064) (lf 1035937876733116456) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 1761367) (lf 936847139790258212) (lf 1761367) (lf 1761367)) (node (lf 69826438291503) (lf 7305631313796454940698) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 6241361947) (lf 864793392365174842) (lf 6241361947) (lf 6241361947)) (node (lf 33539064422427) (lf 8265006135112823734324) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709890928797) (lf 1153035865829670992) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056419) (lf 8191246169420499304480) (lf 2056419) (lf 2056419))) (node (node (lf 288248520107065368) (lf 1080958478770372632) (lf 288248520107065368) (lf 288248520107065368)) (node (lf 11806208975238779568160) (lf 9298240000213807661152) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 141302345490641) (lf 8191093033839028895752) (lf 141302345490641) (lf 141302345490641)) (node (lf 70926889558125) (lf 936857579513495594) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 10134610055) (lf 9482770506747171569856) (lf 9445804936808404729936) (lf 10134610055)) (node (lf 15637749897) (lf 9371756723147742019612) (lf 15637749897) (lf 15637749897)) (node (lf 5302181903) (lf 1112516660839645198) (lf 5302181903) (lf 5302181903)) (node (lf 8855486620552901755048) (lf 9445471634152094990350) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10671562903) (lf 3441023) (lf 10671562903) (lf 10671562903)) (node (lf 7852236853) (lf 9150620980841263448104) (lf 7852236853) (lf 7852236853)) (node (lf 8120967255) (lf 127555362160682) (lf 8120967255) (lf 8120967255)) (node (lf 9372022478413690945710) (lf 8560136011600552755226) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 103364831715482) (lf 1026937272601968724) (lf 103364831715482) (lf 103364831715482)) (node (lf 68723839311931) (lf 9150449853951027707962) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701855) (lf 1062977067421630568) (lf 69825498701855) (lf 69825498701855)) (node (lf 16712114357) (lf 8560289137286418513952) (lf 16712114357) (lf 16712114357))) (node (node (lf 8265006124671624773784) (lf 900825488791437336) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 811075) (lf 639585917299965960) (lf 811075) (lf 811075)) (node (lf 15772475619) (lf 8117414143935113560072) (lf 15772475619) (lf 15772475619)) (node (lf 141304224719069) (lf 1071978764487606314) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13490135177) (lf 3457327) (lf 8781713156148537688168) (lf 13490135177)) (node (lf 61026049810471) (lf 9371900838335818137628) (lf 61026049810471) (lf 61026049810471)) (node (lf 6443114574) (lf 1112503467505221658) (lf 6443114574) (lf 6443114574)) (node (lf 16846282987) (lf 9445579720543152078862) (lf 16846282987) (lf 16846282987))) (node (node (lf 466969) (lf 756690508633669660) (lf 466969) (lf 466969)) (node (lf 2023609) (lf 1135012670757371968) (lf 2023609) (lf 2023609)) (node (lf 6376087579) (lf 1153024870713393212) (lf 6376087579) (lf 6376087579)) (node (lf 13577380161132188991568) (lf 8781650062872800903194) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 52228882882575) (lf 774704908015468568) (lf 52228882882575) (lf 52228882882575)) (node (lf 139101174472885) (lf 9371954901322555981888) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202699612319) (lf 8559928836122088685576) (lf 140202699612319) (lf 140202699612319)) (node (lf 8121131113) (lf 9445579732637779984420) (lf 8121131113) (lf 8121131113))) (node (node (lf 125905424130211) (lf 8265096191712208519192) (lf 125905424130211) (lf 125905424130211)) (node (lf 3763523143490421145606) (lf 891787500996575240) (lf 3763523143490421145606) (lf 3763523143490421145606)) (node (lf 130307766132901) (lf 8707800026287440527368) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023726687) (lf 8560226102284798001212) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 36286165565446) (lf 70927023841345) (lf 8707800060372300988486) (lf 36286165565446)) (node (lf 15503515811) (lf 6862900449926877265948) (lf 15503515811) (lf 15503515811)) (node (lf 876623) (lf 1152996279988445192) (lf 876623) (lf 876623)) (node (lf 131407143297191) (lf 6936669404126758780942) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1319049) (lf 3547567) (lf 1319049) (lf 1319049)) (node (lf 1581231) (lf 783720904437121064) (lf 1581231) (lf 1581231)) (node (lf 981902380739747986) (lf 1044923081459916832) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9298240007368016167116) (lf 8707863079980758712334) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 8043618172539944263818) (lf 837761898996252712) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526453) (lf 1135043457082949752) (lf 12953526453) (lf 12953526453)) (node (lf 432396697558745116) (lf 1112511167710609488) (lf 432396697558745116) (lf 432396697558745116)) (node (lf 17248952529) (lf 1062937480237760544) (lf 17248952529) (lf 17248952529))) (node (node (lf 8191210140627843104910) (lf 8412471985918548705304) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114341567) (lf 8265105231896812109908) (lf 17114341567) (lf 17114341567)) (node (lf 8657838173) (lf 7674566185375712411656) (lf 8657838173) (lf 8657838173)) (node (lf 16980599019) (lf 8781650068370359042084) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1006706695) (lf 4759827492747887902816) (lf 8707854109065387671632) (lf 1006706695)) (node (lf 11342766245) (lf 864785696924631068) (lf 11342766245) (lf 11342766245)) (node (lf 14832771277) (lf 1112503466699915278) (lf 14832771277) (lf 14832771277)) (node (lf 66528037642281) (lf 8560009904213916385294) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5704687641) (lf 3408249) (lf 5704687641) (lf 5704687641)) (node (lf 417827) (lf 8265096200508301541416) (lf 417827) (lf 417827)) (node (lf 5839052823) (lf 999897534573559844) (lf 5839052823) (lf 5839052823)) (node (lf 132507192090855) (lf 8560009910810986151962) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 6241394717) (lf 1080966174479351866) (lf 6241394717) (lf 6241394717)) (node (lf 94905178124558541550665754) (lf 8265096207105371308084) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510330736797) (lf 1071977664975962163) (lf 121510330736797) (lf 121510330736797)) (node (lf 1859763) (lf 9445624766435030515744) (lf 1859763) (lf 1859763))) (node (node (lf 432380750814494744) (lf 900815593186639896) (lf 432380750814494744) (lf 432380750814494744)) (node (lf 12953575613) (lf 9372081019704308629600) (lf 12953575613) (lf 12953575613)) (node (lf 141302345474209) (lf 9445471630853560107016) (lf 141302345474209) (lf 141302345474209)) (node (lf 68727329366109) (lf 1071965570347876394) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 9445732885811436437596) (lf 13356032135)) (node (lf 31888924565538) (lf 9297996768450533867548) (lf 31888924565538) (lf 31888924565538)) (node (lf 14027448519) (lf 1071934784626606094) (lf 14027448519) (lf 14027448519)) (node (lf 1925227) (lf 999877188910399502) (lf 1925227) (lf 1925227))) (node (node (lf 14429708439) (lf 702645109250031640) (lf 14429708439) (lf 14429708439)) (node (lf 134702859460773) (lf 864790096044884020) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510256153) (lf 140749501890602) (lf 6510256153) (lf 6510256153)) (node (lf 62129856946257) (lf 8560181047596826542106) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 120958896832669) (lf 1117015862219309152) (lf 120958896832669) (lf 120958896832669)) (node (lf 35738221977629) (lf 954873085050912832) (lf 35738221977629) (lf 35738221977629)) (node (lf 52232641437727) (lf 1112519965682810988) (lf 52232641437727) (lf 52232641437727)) (node (lf 16443547861) (lf 8707908125872637149216) (lf 16443547861) (lf 16443547861))) (node (node (lf 2886000675) (lf 8855301930079440338968) (lf 2886000675) (lf 2886000675)) (node (lf 15369576581) (lf 693629112828510216) (lf 15369576581) (lf 15369576581)) (node (lf 1876069) (lf 8781496930589865377800) (lf 1876069) (lf 1876069)) (node (lf 141304224522429) (lf 1153049056546455594) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1171595) (lf 3359031) (lf 1171595) (lf 1171595)) (node (lf 61026049777679) (lf 8855446047466539712540) (lf 61026049777679) (lf 61026049777679)) (node (lf 7516979281) (lf 1044933530176258074) (lf 7516979281) (lf 7516979281)) (node (lf 68727060930661) (lf 8560181040999756775438) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 87971199107208) (lf 837755301926486044) (lf 87971199107208) (lf 87971199107208)) (node (lf 1564839) (lf 126457260376166) (lf 1564839) (lf 1564839)) (node (lf 14967087323) (lf 936857582130823238) (lf 14967087323) (lf 14967087323)) (node (lf 16175194349) (lf 8781713113267584204826) (lf 16175194349) (lf 16175194349))) (node (node (lf 86441664369572064459407374) (lf 7084252369413516525592) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 7084401006900703232156) (lf 9298276011418640646208) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9371954918371161194654) (lf 5903651732698609958920) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141303956283625) (lf 8560181053094384680996) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 125906229502117) (lf 9150548914451132366872) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575865450695) (lf 936823497270362120) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15906676901) (lf 8560280116893024223240) (lf 15906676901) (lf 15906676901)) (node (lf 141304358985967) (lf 8560280145480326545468) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1335429) (lf 70927023743073) (lf 8560280150977884684358) (lf 1335429)) (node (lf 1384489) (lf 8264852999531353325596) (lf 1384489) (lf 1384489)) (node (lf 1695949) (lf 720654013691068430) (lf 1695949) (lf 1695949)) (node (lf 9076870068535266164902) (lf 8191048001141289992206) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114359947870344) (lf 3408231) (lf 114359947870344) (lf 114359947870344)) (node (lf 1417385) (lf 1035922483570327592) (lf 1417385) (lf 1417385)) (node (lf 6241820755) (lf 1062947929088426016) (lf 6241820755) (lf 6241820755)) (node (lf 9298226494919463764140) (lf 8781695092272004923406) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2214830107) (lf 13423181891) (lf 2214830107) (lf 2214830107)) (node (lf 12953526425) (lf 1008916279371497518) (lf 12953526425) (lf 12953526425)) (node (lf 123709890978005) (lf 1112516665268830288) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023669) (lf 8117414157129253093408) (lf 2023669) (lf 2023669))) (node (node (lf 18144022470681) (lf 837764098891923480) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819226783) (lf 8855446079352376918102) (lf 12819226783) (lf 12819226783)) (node (lf 70925010313249) (lf 8707583853505326350344) (lf 70925010313249) (lf 70925010313249)) (node (lf 17114816731) (lf 9445777891021384646692) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1543626759) (lf 141304359002337) (lf 8707863116264642429008) (lf 1543626759)) (node (lf 15637749927) (lf 1144008873822109724) (lf 15637749927) (lf 15637749927)) (node (lf 15906611405) (lf 1112510063769780238) (lf 15906611405) (lf 15906611405)) (node (lf 128108608659625) (lf 738668407033200654) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 46182978256914) (lf 3539321) (lf 46182978256914) (lf 46182978256914)) (node (lf 1466531) (lf 8855446054063609479208) (lf 1466531) (lf 1466531)) (node (lf 122609976533143) (lf 1112516662316040228) (lf 122609976533143) (lf 122609976533143)) (node (lf 140203773485231) (lf 7674584209669826576410) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 499741) (lf 1026926277485690944) (lf 499741) (lf 499741)) (node (lf 855787295844221082) (lf 9371954894725486215220) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8265136760400524181660) (lf 1153042462899437660) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8389599349) (lf 8707800039481580060704) (lf 8389599349) (lf 8389599349))) (node (node (lf 15100813471) (lf 7084360455804573614104) (lf 15100813471) (lf 15100813471)) (node (lf 17248559293) (lf 9150666050922397696102) (lf 17248559293) (lf 17248559293)) (node (lf 9445746397716005126304) (lf 990866690986557448) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 114852675792889672658288700) (lf 1062963868517138474) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 21991843241990) (lf 3490079) (lf 8781713149551467921500) (lf 21991843241990)) (node (lf 477413449425838114) (lf 9150449837458353291292) (lf 477413449425838114) (lf 477413449425838114)) (node (lf 16040714439) (lf 1152999578523328526) (lf 16040714439) (lf 16040714439)) (node (lf 7315742763) (lf 1152999578522697742) (lf 7315742763) (lf 7315742763))) (node (node (lf 2214797335) (lf 864774700667502616) (lf 2214797335) (lf 2214797335)) (node (lf 1098979476296319140) (lf 1116991675178090548) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 540484737614643224) (lf 936852084572684348) (lf 540484737614643224) (lf 540484737614643224)) (node (lf 70926084186217) (lf 8560226083593100328986) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 34636831121435) (lf 1117018061242564708) (lf 34636831121435) (lf 34636831121435)) (node (lf 558481542260146204) (lf 1144024269400817728) (lf 558481542260146204) (lf 558481542260146204)) (node (lf 123710025195735) (lf 5903597689503081414664) (lf 123710025195735) (lf 123710025195735)) (node (lf 1040503) (lf 9445795903220870905888) (lf 1040503) (lf 1040503))) (node (node (lf 1351717) (lf 1008916277895102488) (lf 1351717) (lf 1351717)) (node (lf 125358017413252) (lf 806232303356608520) (lf 125358017413252) (lf 125358017413252)) (node (lf 13134604257418583777316) (lf 8191246156226359771144) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 139104127525053) (lf 8117459208518689669180) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 42884040613894) (lf 3522871) (lf 42884040613894) (lf 42884040613894)) (node (lf 11745419407) (lf 8855464061865049227292) (lf 11745419407) (lf 11745419407)) (node (lf 132506252353737) (lf 806234503990509600) (lf 132506252353737) (lf 132506252353737)) (node (lf 68177036656740) (lf 8117504219226196017166) (lf 68177036656740) (lf 68177036656740))) (node (node (lf 101165808427144) (lf 963856091493089308) (lf 101165808427144) (lf 101165808427144)) (node (lf 2023575) (lf 1008922876307046484) (lf 2023575) (lf 2023575)) (node (lf 14967070931) (lf 990900777659367494) (lf 14967070931) (lf 14967070931)) (node (lf 141303419363537) (lf 7305649331493499338784) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 122606352326811) (lf 8412417942723020161048) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298010295745849426076) (lf 1008923977697722454) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1843297) (lf 7305604282303086018568) (lf 1843297) (lf 1843297)) (node (lf 1153058410315284712) (lf 8191291207615796346916) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8412526037914533249156) (lf 8855446045267516456984) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575865442438) (lf 999897532694511624) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 57731273482311) (lf 8560289124092278980616) (lf 57731273482311) (lf 57731273482311)) (node (lf 141304358756543) (lf 8560289152679581302844) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 1204363) (lf 70926889590849) (lf 8560289158177139441734) (lf 1204363)) (node (lf 31338833158153) (lf 6862945485923151052828) (lf 31338833158153) (lf 31338833158153)) (node (lf 1794255) (lf 846775145766289422) (lf 1794255) (lf 1794255)) (node (lf 66527500755045) (lf 9445426598155821203470) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 679955) (lf 3457393) (lf 679955) (lf 679955)) (node (lf 1581225) (lf 8486313014205142695976) (lf 1581225) (lf 1581225)) (node (lf 7852499029) (lf 1112519960582537248) (lf 7852499029) (lf 7852499029)) (node (lf 62129856897071) (lf 9445804900524521013262) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 237595) (lf 1026916381881040942) (lf 237595) (lf 237595)) (node (lf 16711622809) (lf 9371954891426951331886) (lf 16711622809) (lf 16711622809)) (node (lf 121510733455517) (lf 1071971067906097203) (lf 121510733455517) (lf 121510733455517)) (node (lf 2007219) (lf 8781496943784004911136) (lf 2007219) (lf 2007219))) (node (node (lf 53328528793625) (lf 963864888458526744) (lf 53328528793625) (lf 53328528793625)) (node (lf 70922862583841) (lf 9371972933313251541088) (lf 70922862583841) (lf 70922862583841)) (node (lf 70925010214945) (lf 6936714436824497684488) (lf 70925010214945) (lf 70925010214945)) (node (lf 9372081034554964132026) (lf 936852081955274794) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 4765048839) (lf 141304224751841) (lf 8781695128555888640080) (lf 4765048839)) (node (lf 101716168319113) (lf 8264952078723155656732) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449747535) (lf 1112511163281424398) (lf 7449747535) (lf 7449747535)) (node (lf 136904835899561) (lf 8191093037137563779086) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5838675991) (lf 3441021) (lf 5838675991) (lf 5838675991)) (node (lf 4094107701) (lf 8486529186987256873000) (lf 4094107701) (lf 4094107701)) (node (lf 1108007568553853078) (lf 108863664209962) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372026984762366017710) (lf 8781388854094412939290) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 103914654638235) (lf 125357748478052) (lf 103914654638235) (lf 103914654638235)) (node (lf 1126004372998078618) (lf 9372026952319524274228) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298167940976408625308) (lf 1062971569863491678) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 7852564565) (lf 8560280130087163756576) (lf 7852564565) (lf 7852564565))) (node (node (lf 15100813469) (lf 8486313005409049673752) (lf 15100813469) (lf 15100813469)) (node (lf 17248559265) (lf 9372081032898448162936) (lf 17248559265) (lf 17248559265)) (node (lf 3911169165770642440226) (lf 1071931485487185928) (lf 3911169165770642440226) (lf 3911169165770642440226)) (node (lf 139105067180253) (lf 1044956066809085994) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 10268778631) (lf 3457321) (lf 9445777922907221852254) (lf 10268778631)) (node (lf 130304812884133) (lf 1080973872201596956) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040714383) (lf 1112477079225761818) (lf 16040714383) (lf 16040714383)) (node (lf 16040960235) (lf 8191201123528620867598) (lf 16040960235) (lf 16040960235))) (node (node (lf 2214797321) (lf 1080947482781679640) (lf 2214797321) (lf 2214797321)) (node (lf 1515699) (lf 1135009372222488634) (lf 1515699) (lf 1515699)) (node (lf 6376104027) (lf 1044938479656304700) (lf 6376104027) (lf 6376104027)) (node (lf 13577380161132323242088) (lf 8560280126788628873242) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 34636831121423) (lf 1135039056821846128) (lf 34636831121423) (lf 34636831121423)) (node (lf 139101174472891) (lf 8412724209487914467392) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862863) (lf 7305550239107557474312) (lf 140202833862863) (lf 140202833862863)) (node (lf 2089207) (lf 7674692301558441803812) (lf 2089207) (lf 2089207))) (node (node (lf 28589986979874) (lf 1117002668952191000) (lf 28589986979874) (lf 28589986979874)) (node (lf 459414446226858050) (lf 98415417835528) (lf 459414446226858050) (lf 459414446226858050)) (node (lf 15906676963) (lf 9445624753240890982408) (lf 15906676963) (lf 15906676963)) (node (lf 9445872513899808129212) (lf 8781541995173441486908) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11745222791) (lf 3506491) (lf 11745222791) (lf 11745222791)) (node (lf 16040452239) (lf 9150666010240467468316) (lf 16040452239) (lf 16040452239)) (node (lf 8855446076609906966728) (lf 1112497970349654048) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 130307900350637) (lf 8781587005880947834894) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 261225272941174802) (lf 1116978478823964700) (lf 261225272941174802) (lf 261225272941174802)) (node (lf 3825639465) (lf 1035951071141085280) (lf 3825639465) (lf 3825639465)) (node (lf 16846119067) (lf 1062958375723958342) (lf 16846119067) (lf 16846119067)) (node (lf 132507057856721) (lf 8560027928508030550048) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 87421577519247) (lf 774706007527112728) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592287) (lf 1144037464077221984) (lf 4362592287) (lf 4362592287)) (node (lf 53332690051105) (lf 8559982879317617229832) (lf 53332690051105) (lf 53332690051105)) (node (lf 1153058410315186360) (lf 9445669804630327558180) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3154452519) (lf 8855464059666025971736) (lf 3154452519) (lf 3154452519)) (node (lf 128107132035271) (lf 1062924286098300936) (lf 128107132035271) (lf 128107132035271)) (node (lf 108203214782563847118798886) (lf 8707908112678497615880) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 9445881521099734106334) (lf 8707908141265799938108) (lf 9445881521099734106334) (lf 9445881521099734106334)))))) (node (node (node (node (node (lf 548871) (lf 2105473) (lf 8117504250012521594950) (lf 548871)) (node (lf 11745435815) (lf 9372026936926361485336) (lf 11745435815) (lf 11745435815)) (node (lf 15638012041) (lf 1071955126732570632) (lf 15638012041) (lf 15638012041)) (node (lf 128108608413863) (lf 9445804897225986129928) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1171593) (lf 3473729) (lf 1171593) (lf 1171593)) (node (lf 1433773) (lf 8265006123018195828766) (lf 1433773) (lf 1433773)) (node (lf 14295916691) (lf 990890335050367008) (lf 14295916691) (lf 14295916691)) (node (lf 139104396091565) (lf 8781641049076476379150) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 102815008792731) (lf 1008893187278503966) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825541145) (lf 1080990365949755494) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057749) (lf 990906275217506384) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303419314385) (lf 990879885126090784) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7010483411371519295630) (lf 774711505085333528) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341871) (lf 1117019164847833190) (lf 8523341871) (lf 8523341871)) (node (lf 53332689952801) (lf 720650709988802568) (lf 53332689952801) (lf 53332689952801)) (node (lf 8389615675) (lf 9445723847825856102436) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1122437) (lf 70926621089857) (lf 8781713137456840015942) (lf 1122437)) (node (lf 10920940888539839889416) (lf 9150341751067296202780) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1925259) (lf 936826793187762190) (lf 1925259) (lf 1925259)) (node (lf 66528037642341) (lf 7674566188674247294990) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 945853788618670227) (lf 3424627) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1466419) (lf 1080973873006903336) (lf 1466419) (lf 1466419)) (node (lf 5839151175) (lf 936838890433151012) (lf 5839151175) (lf 5839151175)) (node (lf 4649083970763082219598) (lf 7674566195271317061658) (lf 4649083970763082219598) (lf 4649083970763082219598))) (node (node (lf 51131384569883) (lf 109963646165050) (lf 51131384569883) (lf 51131384569883)) (node (lf 67624059232299) (lf 8486367063997741006900) (lf 67624059232299) (lf 67624059232299)) (node (lf 139103322218701) (lf 1153057308252569680) (lf 139103322218701) (lf 139103322218701)) (node (lf 2056403) (lf 8560181050895361425440) (lf 2056403) (lf 2056403))) (node (node (lf 432363708182921240) (lf 1116987275789402136) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 11806492703664705601592) (lf 9372026976508780085344) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 141302345490593) (lf 8560027915313891016712) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926889492573) (lf 990900775847247914) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 11208351879) (lf 9482770506746634698944) (lf 8560289170271767347292) (lf 11208351879)) (node (lf 8560118005452542083208) (lf 7084387479601361141788) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7449862223) (lf 1062947927880466446) (lf 7449862223) (lf 7449862223)) (node (lf 9150634525732254580904) (lf 891790796242894862) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10268893319) (lf 3473791) (lf 10268893319) (lf 10268893319)) (node (lf 7852171301) (lf 9150666016837537234984) (lf 7852171301) (lf 7852171301)) (node (lf 6510272537) (lf 129754385449002) (lf 6510272537) (lf 6510272537)) (node (lf 1974385) (lf 8707709964190497603610) (lf 1974385) (lf 1974385))) (node (node (lf 120957017759898) (lf 1008923973604081750) (lf 120957017759898) (lf 120957017759898)) (node (lf 33539064504349) (lf 1008916280176803898) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364451415) (lf 1071984266676387944) (lf 69825364451415) (lf 69825364451415)) (node (lf 16980549861) (lf 8707863089876363362336) (lf 16980549861) (lf 16980549861))) (node (node (lf 1335331) (lf 7822284261949826400280) (lf 1335331) (lf 1335331)) (node (lf 15369609417) (lf 806222407751811080) (lf 15369609417) (lf 15369609417)) (node (lf 15504007331) (lf 8191201120230085984264) (lf 15504007331) (lf 15504007331)) (node (lf 141304224719037) (lf 1153043558988234794) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13490266249) (lf 3506479) (lf 9445795942803289505896) (lf 13490266249)) (node (lf 34637770743823) (lf 8265105201110486532124) (lf 34637770743823) (lf 34637770743823)) (node (lf 7516856398) (lf 990890334647713818) (lf 7516856398) (lf 7516856398)) (node (lf 1126030764565946594) (lf 7674737325460087685134) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 2214797321) (lf 94568470110236) (lf 2214797321) (lf 2214797321)) (node (lf 1564851) (lf 1144019870012129344) (lf 1564851) (lf 1564851)) (node (lf 6107586587) (lf 1153057306910392380) (lf 6107586587) (lf 6107586587)) (node (lf 132507192107241) (lf 8707908122574102265882) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86440483642843358226989070) (lf 6420169582758764707864) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 139100905971885) (lf 9150666030031676768320) (lf 139100905971885) (lf 139100905971885)) (node (lf 140202699579551) (lf 8707502788712033533960) (lf 140202699579551) (lf 140202699579551)) (node (lf 8658034793) (lf 7674737337554715590692) (lf 8658034793) (lf 8658034793))) (node (node (lf 125905692565667) (lf 8855392002071987912728) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023060679) (lf 1112497968739041288) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 8781587002582412951560) (lf 16443580645) (lf 16443580645)) (node (lf 115457138711704186634747966) (lf 8707800054874742849596) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1106053) (lf 70927023808625) (lf 8781587036667273412678) (lf 1106053)) (node (lf 15503581351) (lf 7084261378811794538524) (lf 15503581351) (lf 15503581351)) (node (lf 745539) (lf 1153057303420731400) (lf 745539) (lf 745539)) (node (lf 9076870068535266394310) (lf 7305604285601620901902) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14027071625) (lf 3490139) (lf 14027071625) (lf 14027071625)) (node (lf 16174817455) (lf 864785697729937448) (lf 16174817455) (lf 16174817455)) (node (lf 1744981) (lf 1044933530578911264) (lf 1744981) (lf 1744981)) (node (lf 9298240007368016167084) (lf 8781650056275731136526) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 8043618171440365453450) (lf 1026913083346157608) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416622761) (lf 1144050656337707128) (lf 12416622761) (lf 12416622761)) (node (lf 558499136593936412) (lf 1044949469739221043) (lf 558499136593936412) (lf 558499136593936412)) (node (lf 9445818464107210014928) (lf 1071944679626719264) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 8191210140627843072142) (lf 8855193843688383250456) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325103) (lf 9150548947436481200212) (lf 12819325103) (lf 12819325103)) (node (lf 6510321697) (lf 8117288043145546956808) (lf 6510321697) (lf 6510321697)) (node (lf 16980599003) (lf 9445732855025110859812) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1543577607) (lf 4759827490548327645248) (lf 8781641085360360095824) (lf 1543577607)) (node (lf 92919941079177) (lf 109962706780188) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906513101) (lf 990869989521514510) (lf 15906513101) (lf 15906513101)) (node (lf 132506789404901) (lf 8707583856803861233678) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 28589181566994) (lf 3424633) (lf 28589181566994) (lf 28589181566994)) (node (lf 417811) (lf 9150539916047970631720) (lf 417811) (lf 417811)) (node (lf 52232641470535) (lf 1044925280483172388) (lf 52232641470535) (lf 52232641470535)) (node (lf 140203907735787) (lf 8707583863400931000346) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 4093911069) (lf 1135009370007896122) (lf 4093911069) (lf 4093911069)) (node (lf 105016045559963) (lf 8855446060660679245876) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103053717661) (lf 1071977669606621276) (lf 139103053717661) (lf 139103053717661)) (node (lf 1728691) (lf 8117504229121800667168) (lf 1728691) (lf 1728691))) (node (node (lf 432380750814478360) (lf 8264925054926368129048) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 17248559295) (lf 8855473108646722584676) (lf 17248559295) (lf 17248559295)) (node (lf 141302345375905) (lf 846751500763217928) (lf 141302345375905) (lf 141302345375905)) (node (lf 68727329366077) (lf 990906273405468714) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 8707908158857985982556) (lf 7305658333200028598407)) (node (lf 58277203632162) (lf 7822284264148849655836) (lf 58277203632162) (lf 58277203632162)) (node (lf 14966989007) (lf 1112519959374577678) (lf 14966989007) (lf 14966989007)) (node (lf 7449976939) (lf 1044913185855193102) (lf 7449976939) (lf 7449976939))) (node (node (lf 14429642887) (lf 711652313336627224) (lf 14429642887) (lf 14429642887)) (node (lf 846777897163571364) (lf 954862088592457780) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8120868889) (lf 891816092325429308) (lf 8120868889) (lf 8120868889)) (node (lf 70926084202601) (lf 8781541976481743814682) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1302559) (lf 1144037459983581280) (lf 1302559) (lf 1302559)) (node (lf 68723839311925) (lf 1008916280579457088) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364418591) (lf 1153051258992459884) (lf 69825364418591) (lf 69825364418591)) (node (lf 16443547829) (lf 8781695102167609573408) (lf 16443547829) (lf 16443547829))) (node (node (lf 11208532131) (lf 9150449835259330035736) (lf 11208532131) (lf 11208532131)) (node (lf 15369674885) (lf 806229004821676040) (lf 15369674885) (lf 15369674885)) (node (lf 59930162520101) (lf 9445579717244617195528) (lf 59930162520101) (lf 59930162520101)) (node (lf 139104664527069) (lf 1153051255569743914) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1269899) (lf 3408183) (lf 1269899) (lf 1269899)) (node (lf 11142328850567594852390) (lf 9150593952646429409308) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 132505178595529) (lf 1062947928685772826) (lf 132505178595529) (lf 132505178595529)) (node (lf 558507933760831588) (lf 8707754993589701623822) (lf 558507933760831588) (lf 558507933760831588))) (node (node (lf 101165808427158) (lf 864776899690758172) (lf 101165808427158) (lf 101165808427158)) (node (lf 1564823) (lf 131954818515056) (lf 1564823) (lf 1564823)) (node (lf 14832853203) (lf 1112503470458011718) (lf 14832853203) (lf 14832853203)) (node (lf 141303419363561) (lf 9445795899922336022554) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 88521357615255) (lf 900805697581842456) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298023808194401697964) (lf 9372062987713613070400) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9371954918371161129118) (lf 6051225685288554807304) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141303956283577) (lf 8781541981979301953572) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6641602578041397330052) (lf 9371909843336049639448) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 963883583378350214) (lf 1112503466297262088) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16443547813) (lf 8707854069482969071624) (lf 16443547813) (lf 16443547813)) (node (lf 141304358985951) (lf 8707854098070271393852) (lf 141304358985951) (lf 141304358985951))))) (node (node (node (node (lf 1138823) (lf 70927023743041) (lf 8707854103567829532742) (lf 1138823)) (node (lf 22542605918217) (lf 9150296715071022415900) (lf 22542605918217) (lf 22542605918217)) (node (lf 1794253) (lf 1112477078420455438) (lf 1794253) (lf 1794253)) (node (lf 9076870067985174806694) (lf 8559982882616152113166) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1204243) (lf 3424615) (lf 1204243) (lf 1204243)) (node (lf 16174653609) (lf 1080958479844114472) (lf 16174653609) (lf 16174653609)) (node (lf 7852499029) (lf 1071944679626792992) (lf 7852499029) (lf 7852499029)) (node (lf 9298240007367613317292) (lf 9445777878926756741134) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2214830107) (lf 125355869429860) (lf 2214830107) (lf 2214830107)) (node (lf 16711688377) (lf 8855446057362144362542) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218715) (lf 1062963873282097232) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056437) (lf 8191201133424225517600) (lf 2056437) (lf 2056437))) (node (node (lf 35736342749213) (lf 864785696656195608) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114325167) (lf 9150593984532266614870) (lf 17114325167) (lf 17114325167)) (node (lf 8657838161) (lf 8781370829800298774536) (lf 8657838161) (lf 8657838161)) (node (lf 17114816699) (lf 8781713118765142343716) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2617368583) (lf 141304359002305) (lf 8781650092559614853200) (lf 2617368583)) (node (lf 12416524453) (lf 6862999529118679597084) (lf 12416524453) (lf 12416524453)) (node (lf 1695823) (lf 999877188910473230) (lf 1695823) (lf 1695823)) (node (lf 136905372803303) (lf 7305649321597894688782) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 46182978256920) (lf 3375485) (lf 46182978256920) (lf 46182978256920)) (node (lf 1466515) (lf 9150593959243499175976) (lf 1466515) (lf 1466515)) (node (lf 1108007568553951430) (lf 1062947929356861476) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140203773452463) (lf 8191093043734633545754) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 761885) (lf 1080969473014235200) (lf 761885) (lf 761885)) (node (lf 1126004373065261234) (lf 8855473082258443518004) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9298167940976811344028) (lf 1044957166320730163) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8121131061) (lf 8781587015776552484896) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805813401) (lf 900818891721572376) (lf 10805813401) (lf 10805813401)) (node (lf 141300197728417) (lf 9298276037806919712880) (lf 141300197728417) (lf 141300197728417)) (node (lf 1153045214564843680) (lf 999873890375516168) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304224768237) (lf 1071971067906097194) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1610686470) (lf 3375401) (lf 9445804943405474496604) (lf 1610686470)) (node (lf 12684992677) (lf 9298023790048298139676) (lf 12684992677) (lf 12684992677)) (node (lf 13893165199) (lf 720660606197432346) (lf 13893165199) (lf 13893165199)) (node (lf 7449960491) (lf 7305757407988951777294) (lf 7449960491) (lf 7449960491))) (node (node (lf 204823) (lf 109961364463640) (lf 204823) (lf 204823)) (node (lf 1098981675319574692) (lf 1135006073687605300) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 65977140822040) (lf 1112503469786923068) (lf 65977140822040) (lf 65977140822040)) (node (lf 62129722695761) (lf 8707800036183045177370) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 52229017165851) (lf 1135032459752079460) (lf 52229017165851) (lf 52229017165851)) (node (lf 558479892791328796) (lf 8265096213702441074752) (lf 558479892791328796) (lf 558479892791328796)) (node (lf 140202833862875) (lf 6051171642093026263048) (lf 140202833862875) (lf 140202833862875)) (node (lf 974951) (lf 9445804910420125663264) (lf 974951) (lf 974951))) (node (node (lf 55528088969251) (lf 1026930676404617240) (lf 55528088969251) (lf 55528088969251)) (node (lf 125358554284164) (lf 1112477078017802248) (lf 125358554284164) (lf 125358554284164)) (node (lf 130307766132963) (lf 8560181037701221892104) (lf 130307766132963) (lf 130307766132963)) (node (lf 9445872513900345131228) (lf 8191246184813662093372) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 42884040736783) (lf 3359035) (lf 42884040736783) (lf 42884040736783)) (node (lf 16040452263) (lf 9150611967044938924060) (lf 16040452263) (lf 16040452263)) (node (lf 15101206729) (lf 98417028448288) (lf 15101206729) (lf 15101206729)) (node (lf 132507057873125) (lf 8191291195521168441358) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1269787) (lf 1008892087766876188) (lf 1269787) (lf 1269787)) (node (lf 9076653869361316282518) (lf 1035944474071318612) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846151899) (lf 1112510067527876678) (lf 16846151899) (lf 16846151899)) (node (lf 17248952559) (lf 7674584212968361459744) (lf 17248952559) (lf 17248952559))) (node (node (lf 122606352326807) (lf 8855139800492854706200) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808193998979228) (lf 1080981571735781462) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510338141) (lf 7674539163777948139528) (lf 6510338141) (lf 6510338141)) (node (lf 9445854497302812360888) (lf 8560226089090658467876) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8412526040113556504708) (lf 9150593950447406153752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399367) (lf 1112511162878771208) (lf 14027399367) (lf 14027399367)) (node (lf 61029942616135) (lf 8707863076682223829000) (lf 61029942616135) (lf 61029942616135)) (node (lf 140204578824415) (lf 8707863105269526151228) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 1335435) (lf 70926889525345) (lf 8707863110767084290118) (lf 1335435)) (node (lf 57728185999397) (lf 900812294920142876) (lf 57728185999397) (lf 57728185999397)) (node (lf 1925327) (lf 891790796242968590) (lf 1925327) (lf 1925327)) (node (lf 57731273498665) (lf 6051252710184853962766) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812127763) (lf 3482023) (lf 1812127763) (lf 1812127763)) (node (lf 16174817449) (lf 8265006128515753967656) (lf 16174817449) (lf 16174817449)) (node (lf 14832804051) (lf 1153019921635999776) (lf 14832804051) (lf 14832804051)) (node (lf 69826572574799) (lf 6051252716781923729434) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 4093878299) (lf 837768496066019380) (lf 4093878299) (lf 4093878299)) (node (lf 9150449853405299277976) (lf 9372062977818008420398) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103053766813) (lf 1071971072536854608) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023651) (lf 9445579730438756728864) (lf 2023651) (lf 2023651))) (node (node (lf 53330676293663) (lf 1008900884732313624) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222010401) (lf 8855473106447699329120) (lf 35738222010401) (lf 35738222010401)) (node (lf 123710025212113) (lf 7305649318299359805448) (lf 123710025212113) (lf 123710025212113)) (node (lf 2072701) (lf 999902477677985834) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134560903) (lf 141304224751809) (lf 9445777915210640457808) (lf 10134560903)) (node (lf 128104447385737) (lf 8855247889082935050268) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465167) (lf 1044913185855266830) (lf 5436465167) (lf 5436465167)) (node (lf 136904835670185) (lf 8560027918612425900046) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 2080563219) (lf 3359103) (lf 2080563219) (lf 2080563219)) (node (lf 3825639461) (lf 8855464068462118993960) (lf 3825639461) (lf 3825639461)) (node (lf 6510272597) (lf 114361222430762) (lf 6510272597) (lf 6510272597)) (node (lf 8855513644349823500462) (lf 936833390257455130) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 121506840682651) (lf 126457260105830) (lf 121506840682651) (lf 121506840682651)) (node (lf 1548349) (lf 7896071256936496496698) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 1071978769118249054) (lf 1826911) (lf 1826911)) (node (lf 16980582645) (lf 8707854082677108604960) (lf 16980582645) (lf 16980582645))) (node (node (lf 123708011454621) (lf 9150395792063801491480) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933595545760) (lf 98415418466312) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15504023779) (lf 1152996279987814408) (lf 15504023779) (lf 15504023779)) (node (lf 139105067180221) (lf 1062970465587003434) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 110512261111943) (lf 3522857) (lf 8781713150650979549278) (lf 110512261111943)) (node (lf 129754989961380) (lf 1117002669220626460) (lf 129754989961380) (lf 129754989961380)) (node (lf 1712209) (lf 806234503587856410) (lf 1712209) (lf 1712209)) (node (lf 15906726115) (lf 8560136005003482988558) (lf 15906726115) (lf 15906726115))) (node (node (lf 3825475609) (lf 1080947480969371672) (lf 3825475609) (lf 3825475609)) (node (lf 1564857) (lf 109964049088576) (lf 1564857) (lf 1564857)) (node (lf 6241869907) (lf 1062952878165819452) (lf 6241869907) (lf 6241869907)) (node (lf 13577312605488510992464) (lf 8707854079378573721626) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 52229017165839) (lf 1135043454868357240) (lf 52229017165839) (lf 52229017165839)) (node (lf 103916399599773) (lf 8855446067257749012544) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202833862815) (lf 7674485120582419595272) (lf 140202833862815) (lf 140202833862815)) (node (lf 2023655) (lf 8191201135623248773156) (lf 2023655) (lf 2023655))) (node (node (lf 54978266046498) (lf 1135017067461705752) (lf 54978266046498) (lf 54978266046498)) (node (lf 387352453672615942) (lf 135798813179912) (lf 387352453672615942) (lf 387352453672615942)) (node (lf 15369789605) (lf 8117504215927661133832) (lf 15369789605) (lf 15369789605)) (node (lf 9335178535360133824700) (lf 9445624781828193304636) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11745353871) (lf 3522875) (lf 11745353871) (lf 11745353871)) (node (lf 131403384938639) (lf 9372026939125384740892) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 936836688792412192) (lf 5839167571) (lf 5839167571)) (node (lf 139104127639725) (lf 9445669792535699652622) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 405340461017030674) (lf 1134992876326379548) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 8120639541) (lf 1080987067414872160) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675162) (lf 1071965574978715718) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16175177961) (lf 8707601881097975398432) (lf 16175177961) (lf 16175177961))) (node (node (lf 105014032031887) (lf 900806797093486616) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523358271) (lf 1035953272043389028) (lf 8523358271) (lf 8523358271)) (node (lf 6510338129) (lf 8707556831907562078216) (lf 6510338129) (lf 6510338129)) (node (lf 2056315) (lf 8191345250811324891172) (lf 2056315) (lf 2056315))) (node (node (lf 6912548903) (lf 9371972893730832941080) (lf 6912548903) (lf 6912548903)) (node (lf 114912455614601) (lf 1062947927477813256) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407277777123) (lf 8781695088973470040072) (lf 131407277777123) (lf 131407277777123)) (node (lf 9445881521099734106302) (lf 9445777904215524180028) (lf 9445881521099734106302) (lf 9445881521099734106302)))))) (node (node (node (node (node (lf 286739) (lf 70927023841401) (lf 8191291226307494019142) (lf 286739)) (node (lf 15503532199) (lf 9372062965723380514840) (lf 15503532199) (lf 15503532199)) (node (lf 1044949476249747592) (lf 1112519958971924488) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407143526599) (lf 5903651735997144842254) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1319055) (lf 3506497) (lf 1319055) (lf 1319055)) (node (lf 1433769) (lf 1080973872335814686) (lf 1433769) (lf 1433769)) (node (lf 14698602707) (lf 1112510064977739808) (lf 14698602707) (lf 14698602707)) (node (lf 139104127590605) (lf 9445723835731228196878) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 6862900449933387776138) (lf 1026907585788018718) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639529) (lf 1117024660526923888) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057693) (lf 1112510068198965328) (lf 68725987057693) (lf 68725987057693)) (node (lf 17248952553) (lf 999887084515049504) (lf 17248952553) (lf 17248952553))) (node (node (lf 8191075032088930599054) (lf 900812294651707416) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575611) (lf 1117024662405972080) (lf 12953575611) (lf 12953575611)) (node (lf 70925010329633) (lf 6936696422425988169736) (lf 70925010329633) (lf 70925010329633)) (node (lf 8523833403) (lf 8560289139485441769508) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1351813) (lf 70926620958785) (lf 8191345275000580702288) (lf 1351813)) (node (lf 10920940896786378440712) (lf 810742501396086812) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1053962173398220938) (lf 936847138313863182) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 62129454227497) (lf 8117288046444081840142) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5704458259) (lf 3506547) (lf 5704458259) (lf 5704458259)) (node (lf 434227) (lf 1117002670025932840) (lf 434227) (lf 434227)) (node (lf 6376054855) (lf 1112503468176310308) (lf 6376054855) (lf 6376054855)) (node (lf 4132570630350539702318) (lf 8117288053041151606810) (lf 4132570630350539702318) (lf 4132570630350539702318))) (node (node (lf 270365) (lf 1008908580441292858) (lf 270365) (lf 270365)) (node (lf 34638576050203) (lf 1008916279774150708) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709890863261) (lf 999920075568562268) (lf 123709890863261) (lf 123709890863261)) (node (lf 2056371) (lf 8707755003485306273824) (lf 2056371) (lf 2056371))) (node (node (lf 3542063110672340975640) (lf 1135001674298916888) (lf 3542063110672340975640) (lf 3542063110672340975640)) (node (lf 96718788228421268288241696) (lf 9298276029010826690656) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 141302345474257) (lf 8707601867903835865096) (lf 141302345474257) (lf 141302345474257)) (node (lf 70926889492541) (lf 999907975236206634) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 13355835527) (lf 9482770504547611443392) (lf 8707863122861712195676) (lf 13355835527)) (node (lf 32438747488291) (lf 7822257242551085383708) (lf 32438747488291) (lf 32438747488291)) (node (lf 6375989263) (lf 1071934784022142990) (lf 6375989263) (lf 6375989263)) (node (lf 9150666052579047833768) (lf 936826793187688462) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14429659287) (lf 3539327) (lf 14429659287) (lf 14429659287)) (node (lf 93091568025198314593337380) (lf 9372062974519473537064) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120885273) (lf 130853897093162) (lf 8120885273) (lf 8120885273)) (node (lf 62129856946281) (lf 7674737332057157451802) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 990895282853224602) (lf 1144031962425442390) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570860085) (lf 9298167921729048674362) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232909938719) (lf 1153049059969204328) (lf 52232909938719) (lf 52232909938719)) (node (lf 16980549845) (lf 8781650066171335786528) (lf 16980549845) (lf 16980549845))) (node (node (lf 2885984291) (lf 8265006119719660945432) (lf 2885984291) (lf 2885984291)) (node (lf 15369674953) (lf 639585921863368712) (lf 15369674953) (lf 15369674953)) (node (lf 15772442787) (lf 8560136001704948105224) (lf 15772442787) (lf 15772442787)) (node (lf 141304224653533) (lf 1062977062656868394) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 110512261243017) (lf 3375413) (lf 9445804950002544263272) (lf 110512261243017)) (node (lf 61027123585067) (lf 9150548916650155622428) (lf 61027123585067) (lf 61027123585067)) (node (lf 61579094270030) (lf 1112510064575086618) (lf 61579094270030) (lf 61579094270030)) (node (lf 1941613) (lf 8117459183229922230286) (lf 1941613) (lf 1941613))) (node (node (lf 3825410057) (lf 810733704162213916) (lf 3825410057) (lf 3825410057)) (node (lf 1466535) (lf 117661167353942) (lf 1466535) (lf 1466535)) (node (lf 8255135771) (lf 936857579513495603) (lf 8255135771) (lf 8255135771)) (node (lf 141303419363565) (lf 8781695098869074690074) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 86441664369572614550798358) (lf 6641530511643681980440) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100905971869) (lf 9298239982621621616704) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918371161194702) (lf 8781289765007005958152) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8121032761) (lf 8117459195324550135844) (lf 8121032761) (lf 8121032761))) (node (node (lf 125906229469349) (lf 9150539907251877609496) (lf 125906229469349) (lf 125906229469349)) (node (lf 127007083520135) (lf 936823494652878856) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638241445) (lf 9445669789237164769288) (lf 15638241445) (lf 15638241445)) (node (lf 115457138711704186634616894) (lf 8781587031169715273788) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1138821) (lf 70927023808609) (lf 9445669823322025230406) (lf 1138821)) (node (lf 15503515783) (lf 900806797361922076) (lf 15503515783) (lf 15503515783)) (node (lf 876635) (lf 806229005224329230) (lf 876635) (lf 876635)) (node (lf 9076870068535266394278) (lf 7674539167076483022862) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1712265) (lf 3514795) (lf 1712265) (lf 1712265)) (node (lf 1974447) (lf 109962706878504) (lf 1974447) (lf 1974447)) (node (lf 6241820755) (lf 1044923082466983968) (lf 6241820755) (lf 6241820755)) (node (lf 8855504637150434525356) (lf 9445732842930482954254) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 8043618172539877081226) (lf 1116985075893731368) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416622745) (lf 1144052855360962684) (lf 12416622745) (lf 12416622745)) (node (lf 558497487125119004) (lf 1044949474772582480) (lf 558497487125119004) (lf 558497487125119004)) (node (lf 958563) (lf 7305757417884556427296) (lf 958563) (lf 958563))) (node (node (lf 8191210140077751713934) (lf 9150341748868272947224) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325087) (lf 8855446078252865290324) (lf 12819325087) (lf 12819325087)) (node (lf 70925010313297) (lf 8191075019440519381000) (lf 70925010313297) (lf 70925010313297)) (node (lf 16980598971) (lf 8707908128071660404772) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2617319431) (lf 4759818483349072904256) (lf 9445723872015111913552) (lf 2617319431)) (node (lf 128104447402149) (lf 1008900885000749084) (lf 128104447402149) (lf 128104447402149)) (node (lf 1810637) (lf 990890333842407438) (lf 1810637) (lf 1810637)) (node (lf 136904835916005) (lf 8781370833098833657870) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 46181367611410) (lf 3449251) (lf 46181367611410) (lf 46181367611410)) (node (lf 1482931) (lf 8265105207707556298792) (lf 1482931) (lf 1482931)) (node (lf 122609976631495) (lf 1044933530847346724) (lf 122609976631495) (lf 122609976631495)) (node (lf 140203907735759) (lf 8781370839695903424538) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 6241394717) (lf 1008911878976176192) (lf 6241394717) (lf 6241394717)) (node (lf 138001394393243) (lf 9150593965840568942644) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053652125) (lf 1071977665580089436) (lf 139103053652125) (lf 139103053652125)) (node (lf 9224480056518695862450) (lf 8191291205416773091360) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805829789) (lf 8412499007516312977432) (lf 10805829789) (lf 10805829789)) (node (lf 12953559225) (lf 9150621013826612281444) (lf 12953559225) (lf 12953559225)) (node (lf 1013431976714698912) (lf 891787497708011528) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 68726792364093) (lf 999913472794427434) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1122313) (lf 3359007) (lf 8781695135152958406748) (lf 1122313)) (node (lf 58278008963115) (lf 8265006121918684200988) (lf 58278008963115) (lf 58278008963115)) (node (lf 16040730831) (lf 1152999578522771470) (lf 16040730831) (lf 16040730831)) (node (lf 7315742819) (lf 1062927584633110542) (lf 7315742819) (lf 7315742819))) (node (node (lf 7895918115861830975622) (lf 94568201084952) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759972) (lf 1008905284121002036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120967193) (lf 936852081955274803) (lf 8120967193) (lf 8120967193)) (node (lf 62129856913489) (lf 8117504225823265783834) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 18144022454295) (lf 1144037459110920259) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570810909) (lf 1080973874617516096) (lf 68723570810909) (lf 68723570810909)) (node (lf 3542202753600629358622) (lf 1153052358504087662) (lf 3542202753600629358622) (lf 3542202753600629358622)) (node (lf 16443416757) (lf 9445777888822361391136) (lf 16443416757) (lf 16443416757))) (node (node (lf 15235063971) (lf 9371810764144247308312) (lf 15235063971) (lf 15235063971)) (node (lf 125358554317000) (lf 693629117391912968) (lf 125358554317000) (lf 125358554317000)) (node (lf 59930430971941) (lf 7674737322161552801800) (lf 59930430971941) (lf 59930430971941)) (node (lf 139104664527037) (lf 1153052355081388074) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1171471) (lf 3424567) (lf 1171471) (lf 1171471)) (node (lf 11142328850567594852366) (lf 9371954881531346681884) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 132506252353743) (lf 1071955127940530202) (lf 132506252353743) (lf 132506252353743)) (node (lf 61579966890084) (lf 8781541969884674048014) (lf 61579966890084) (lf 61579966890084))) (node (node (lf 101165338640520) (lf 109961632899100) (lf 101165338640520) (lf 101165338640520)) (node (lf 2023615) (lf 136352865026168) (lf 2023615) (lf 2023615)) (node (lf 16846135515) (lf 990900775847247923) (lf 16846135515) (lf 16846135515)) (node (lf 132507192074449) (lf 9445804907121590779930) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88521357615247) (lf 7895909108658213191704) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298023808194401697948) (lf 9372081002112122585152) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9371954918370892693662) (lf 693629112224530440) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 136905641238713) (lf 9445624768634053771300) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8412526040113757855906) (lf 8412724187497681911832) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035941177416278150) (lf 990890333439754248) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9003074085041039229092) (lf 8781641045777941495816) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304358887647) (lf 8781641074365243818044) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1204359) (lf 70927023611969) (lf 8781641079862801956934) (lf 1204359)) (node (lf 57727112241189) (lf 9297870667660967264284) (lf 57727112241189) (lf 57727112241189)) (node (lf 1925325) (lf 806234502782550030) (lf 1925325) (lf 1925325)) (node (lf 1908841) (lf 8707556835206096961550) (lf 1908841) (lf 1908841))) (node (node (lf 188435) (lf 3375473) (lf 188435) (lf 188435)) (node (lf 1581229) (lf 1116987276863143976) (lf 1581229) (lf 1581229)) (node (lf 761941) (lf 1071955128343183392) (lf 761941) (lf 761941)) (node (lf 1957999) (lf 8781713106670514438158) (lf 1957999) (lf 1957999))) (node (node (lf 33537319477275) (lf 131952939196528) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416524441) (lf 9150593962542034059310) (lf 12416524441) (lf 12416524441)) (node (lf 123709890977949) (lf 1062963869255565392) (lf 123709890977949) (lf 123709890977949)) (node (lf 2007267) (lf 8560136014899087638560) (lf 2007267) (lf 2007267))) (node (node (lf 53328528793629) (lf 109962706747416) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114325151) (lf 9371954913417183887446) (lf 17114325151) (lf 17114325151)) (node (lf 6510223393) (lf 9445453616455050592264) (lf 6510223393) (lf 6510223393)) (node (lf 16846250171) (lf 9445795905419894161444) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4764852231) (lf 141304358969569) (lf 9445732879214366670928) (lf 4764852231)) (node (lf 11342749833) (lf 7084360458003596869660) (lf 11342749833) (lf 11342749833)) (node (lf 5436465223) (lf 999897533097164814) (lf 5436465223) (lf 5436465223)) (node (lf 136904835915977) (lf 7674584203072756809742) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2080579607) (lf 3391869) (lf 2080579607) (lf 2080579607)) (node (lf 1482805) (lf 9298167911833444024360) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 1071955128611618852) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140203773255855) (lf 8560027925209495666714) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 6241624093) (lf 1116998270033264704) (lf 6241624093) (lf 6241624093)) (node (lf 9224227824150620029082) (lf 9150620987438333214772) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298167940976811278492) (lf 1044957171353976926) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8389566549) (lf 9445669802431304302624) (lf 8389566549) (lf 8389566549))) (node (node (lf 123705863938201) (lf 7822230218754297856024) (lf 123705863938201) (lf 123705863938201)) (node (lf 17248559289) (lf 9372063014101892137072) (lf 17248559289) (lf 17248559289)) (node (lf 1153045214430625952) (lf 1044909887320309768) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 141304224768221) (lf 1153035862406725674) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 2684428294) (lf 3408169) (lf 8707908159957497610334) (lf 2684428294)) (node (lf 15906218149) (lf 963880281889751068) (lf 15906218149) (lf 15906218149)) (node (lf 16040845519) (lf 806232304564568090) (lf 16040845519) (lf 16040845519)) (node (lf 7181459499) (lf 7674692289463813898254) (lf 7181459499) (lf 7181459499))) (node (node (lf 18143619768329) (lf 1008889888743620632) (lf 18143619768329) (lf 18143619768329)) (node (lf 466983) (lf 864793394579767354) (lf 466983) (lf 466983)) (node (lf 65977140805656) (lf 999902483382517820) (lf 65977140805656) (lf 65977140805656)) (node (lf 70926084186193) (lf 8781587012478017601562) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 18144022421519) (lf 1144039659006836836) (lf 18144022421519) (lf 18144022421519)) (node (lf 558481542260097052) (lf 9150539929242110165056) (lf 558481542260097052) (lf 558481542260097052)) (node (lf 140202833862871) (lf 639585916695986184) (lf 140202833862871) (lf 140202833862871)) (node (lf 974935) (lf 936838887815594020) (lf 974935) (lf 974935))) (node (node (lf 55528894275619) (lf 1035937875659374616) (lf 55528894275619) (lf 55528894275619)) (node (lf 125358554316932) (lf 806234502379896840) (lf 125358554316932) (lf 125358554316932)) (node (lf 15638241507) (lf 8707754990291166740488) (lf 15638241507) (lf 15638241507)) (node (lf 9445872513900345131196) (lf 8560181066288524214332) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 351306061715726342) (lf 3391803) (lf 351306061715726342) (lf 351306061715726342)) (node (lf 12819226767) (lf 8855473069064303984668) (lf 12819226767) (lf 12819226767)) (node (lf 16174948553) (lf 846775146974248992) (lf 16174948553) (lf 16174948553)) (node (lf 139104396091627) (lf 8560226076996030562318) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 32437673631771) (lf 1026906486276390940) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515577) (lf 1117009267364134996) (lf 1515577) (lf 1515577)) (node (lf 14967070875) (lf 1044943977214443590) (lf 14967070875) (lf 14967070875)) (node (lf 16175194321) (lf 8117306070738196004896) (lf 16175194321) (lf 16175194321))) (node (node (lf 122606352326799) (lf 9150287705672744402968) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592315) (lf 1117010368754810966) (lf 4362592315) (lf 4362592315)) (node (lf 53332690051153) (lf 8117261021547782684680) (lf 53332690051153) (lf 53332690051153)) (node (lf 1153058410315284664) (lf 8707800041680603316260) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8412526040113757855876) (lf 9298167903037351002136) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15638012103) (lf 1044933528968298504) (lf 15638012103) (lf 15638012103)) (node (lf 57731273252903) (lf 8781650052977196253192) (lf 57731273252903) (lf 57731273252903)) (node (lf 140204578824383) (lf 8781650081564498575420) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1335443) (lf 70926889525313) (lf 8781650087062056714310) (lf 1335443)) (node (lf 57727112224777) (lf 8412471988117571960860) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695883) (lf 891811142040076302) (lf 1695883) (lf 1695883)) (node (lf 66528037642343) (lf 720654008523685902) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5570256915) (lf 3539313) (lf 5570256915) (lf 5570256915)) (node (lf 1974441) (lf 1008916278968844328) (lf 1974441) (lf 1974441)) (node (lf 16443482325) (lf 98417296883748) (lf 16443482325) (lf 16443482325)) (node (lf 69826572574767) (lf 720660605593452570) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6241361947) (lf 963869285632622644) (lf 6241361947) (lf 6241361947)) (node (lf 1531963) (lf 8264979113515059462196) (lf 1531963) (lf 1531963)) (node (lf 123709890928845) (lf 1071971068510322768) (lf 123709890928845) (lf 123709890928845)) (node (lf 2023635) (lf 7674737335355692335136) (lf 2023635) (lf 2023635))) (node (node (lf 35736342732825) (lf 1026915283241828376) (lf 35736342732825) (lf 35736342732825)) (node (lf 70922862567457) (lf 9298194964217533874272) (lf 70922862567457) (lf 70922862567457)) (node (lf 141302345490653) (lf 7674584199774221926408) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889607261) (lf 1044938474622779434) (lf 70926889607261) (lf 70926889607261)))) (node (node (node (lf 11208302727) (lf 9482770506747171700960) (lf 8781713142954398154832) (lf 11208302727)) (node (lf 12416524425) (lf 9150395794262824747036) (lf 12416524425) (lf 12416524425)) (node (lf 6375989319) (lf 1044933529370951694) (lf 6375989319) (lf 6375989319)) (node (lf 9150666052579048063176) (lf 8707601871202370748430) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5838725143) (lf 3383707) (lf 5838725143) (lf 5838725143)) (node (lf 4094074917) (lf 9150611973642008690728) (lf 4094074917) (lf 4094074917)) (node (lf 8120885333) (lf 135803645329450) (lf 8120885333) (lf 8120885333)) (node (lf 9372026984762365821102) (lf 7674692296060883664922) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 121508719730843) (lf 131954818244720) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026805) (lf 8265006138411358617658) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701911) (lf 1071978765091717214) (lf 69825498701911) (lf 69825498701911)) (node (lf 16712114405) (lf 8781641058972081029152) (lf 16712114405) (lf 16712114405))) (node (node (lf 12953329817) (lf 7084387477402337886232) (lf 12953329817) (lf 12953329817)) (node (lf 581699) (lf 98415821119502) (lf 581699) (lf 581699)) (node (lf 15772459235) (lf 7305757404690416893960) (lf 15772459235) (lf 15772459235)) (node (lf 139105067049149) (lf 1071977664975962154) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 10268778629) (lf 3359023) (lf 9445795937305731367006) (lf 10268778629)) (node (lf 1433647) (lf 1135017067730141212) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 936847139119169562) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846266603) (lf 8707709957593427836942) (lf 16846266603) (lf 16846266603))) (node (node (lf 270361) (lf 1116976279800709144) (lf 270361) (lf 270361)) (node (lf 1515687) (lf 1008911881190768704) (lf 1515687) (lf 1515687)) (node (lf 8255152219) (lf 1112518862949941308) (lf 8255152219) (lf 8255152219)) (node (lf 13577380161132323242064) (lf 8781641055673546145818) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 52231030448159) (lf 5829873772398985314328) (lf 52231030448159) (lf 52231030448159)) (node (lf 139100906021037) (lf 9150593972437638709312) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699612375) (lf 8117206978352254140424) (lf 140202699612375) (lf 140202699612375)) (node (lf 2023639) (lf 8560136017098110894116) (lf 2023639) (lf 2023639))) (node (node (lf 54979071352866) (lf 1144024266716463128) (lf 54979071352866) (lf 54979071352866)) (node (lf 459410047710543878) (lf 846775145363636232) (lf 459410047710543878) (lf 459410047710543878)) (node (lf 134706081112293) (lf 8191291192222633558024) (lf 134706081112293) (lf 134706081112293)) (node (lf 9445872510601273245884) (lf 8117504244514963456060) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13892837519) (lf 3375425) (lf 13892837519) (lf 13892837519)) (node (lf 131404458745999) (lf 9372062967922403770396) (lf 131404458745999) (lf 131404458745999)) (node (lf 3320801289020732096530) (lf 936847139521822752) (lf 3320801289020732096530) (lf 3320801289020732096530)) (node (lf 139104396091621) (lf 8191345238716696985614) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 405355854314045467) (lf 837756401438113822) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 4362543145) (lf 1117015864433901664) (lf 4362543145) (lf 4362543145)) (node (lf 1810525) (lf 1112519963132674118) (lf 1810525) (lf 1810525)) (node (lf 141303419347153) (lf 8781388857392947822624) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 122606218076303) (lf 8264852997332330070040) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341807) (lf 1080989268317175908) (lf 4228341807) (lf 4228341807)) (node (lf 8657838175) (lf 8781343808202534502408) (lf 8657838175) (lf 8657838175)) (node (lf 8523849851) (lf 8560280132286187012132) (lf 8523849851) (lf 8523849851))) (node (node (lf 3154436131) (lf 8855473066865280729112) (lf 3154436131) (lf 3154436131)) (node (lf 128106595147913) (lf 1062924286836965384) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608643271) (lf 9445777875628221857800) (lf 128108608643271) (lf 128108608643271)) (node (lf 9445881521099733975230) (lf 8781713131959281877052) (lf 9445881521099733975230) (lf 9445881521099733975230)))))))
set_option maxRecDepth 524288 in
private def p38228 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13428a9c42f22a5455e21484010e09454e8a98530a2ab127c24e9148a2a7127c24e914aa1c31d7c870515181be02ba8a7c6ef08f512e62b3875f019612e28a6c0e100b10cd615883348e0b1c1423d50e989d643a28a5d149084d437e3af90dea293198c330872ea28f45148068445200d451621d8439203d450e04c80ac915713ac88b88ab0ad945060368426a2171694885513f8ff215b289ec6f322771fbc35f51398a3a109a89bc73d0fb944d63a3872ea2671e3c19a51318b0244be07281aca25b036c029512b8af21432894c4970a1d449e246850ea24b044c891c4091559448637687eb0d7d447e3af84b8a23b165c235511b8ae611aa88bc4eb0fde445a88cc4eb222f167c2b651158b3611aa889c7470fad44362ca846aa20b102c33851038ebe1d6c2b851018ebe1d6c2b350f785ce1cac3074177882e104c30086f10d7903ce2cb842f02ee10f422e80f3085e16240bb80870b2a3d023b7c76f0e5d117e15b81f282ef43dc22f8589085e10dc21d843d0ae6105420990171cce1fbc2b681770b2e3c825a7c1151559117e87b8415082615cc22f85670fde15a42178597169d117e2cb90f7220a10c421d843d08be1624217910322012d3e21d843d0b1244040bb8f3e88bf10bc21e8573082a104c3f7856d169e1624886812108bd44368868e2702fe3a9a886c17702e638425a7c5891cb205dc789445f8812104c20a85730fde15b40a6845f087a102c2c480ff064610bc889867106863c143f7910d07761bd41f28b4ea2273cf40bb8e82a2171fbc2b65105a1ee10ec21e8573082a104c2c4910522021fbc2b3875f095e165c2178e27185e0ed48868607221e442a888c02500d1443e3dc87c50e5d443620b84130dea1ae2884c04107f20fba882c57321ee105420991050fde44242b6510b8dea2112884c417082601f4883c6f50d7d441621d8589085e165c881c0871e7d44062178e84a1ff1ebc33850fd883243ee15a82b3004143de217843921ee43e62c485971e7143de2178087087210f42c48e7ea1eb18041fb83eea1e7118c204850aa1e343c4879857d0b12412a879d0f1205e15d481b50f18afe16542c59026a1df1644235456f804e0f5218bc31701e115ae2b7841b0ad51abe20e84210ad11ab635786ad084d43b606484b6a1971d6c1c890ca8fff1d6c3ff495d86be1e3c3eb477f8efe1d4c404869f0fc924de157830f05a1227644e893712ba207c4ac50eb838e0772874c5a10a6d436e01580548eef1d643bb463d8eb218f286cc02b00ad1dee3ac877a9203108c20f856d1202159a843c759210d24be18d9086920301b4035838901960612469c8d3125e436446b48d39202436c469490183422402873c0c301d90cae154832aa1cb01b403590e385c20b740c248bd917e22f2866d0cd074924b63ac83190ee92086271816101f91a16414882112561a144964aad813203f231ec63d1559438606590df890212e286ec2ff074921d645f8874a1b7067446650d98332068448250d78baa1cba864c7590632432286ac3950d79420611182d921022152869c39121a5256e3ad87890ff524e6476882511f124d6157836306161d24168489d913a206c40c8934913b256c412893890b7227442d50d380da0ac43ca833aa1a3220c456c8af115924060cd890085ab0abc16a48ab8f121f5a444c85b113a22c2434c2af06160b420c5c8691155061e0c382ed0315212e4258888a19f3b6c08a8f3a91431d643a183110ee9213642688a10e2142b62de861087470b6485683a2a19b2204434c8b910d1432e3ca87fe90d7213443582d890b322bc42c50c98e7a1dd244dc89d1135431e3c4872ea18b1d3416950c385621d6c3ca872e859f0abc16742d3855e0b4a194c2a9065143063298670a17f1e243fe50bd934a13244cc4211839a08423efc4f102110b3615782cc8fb71f7c38a87daa1770ac43c78338a1731d7c0638481096d42de3ac873f13cd42d639185ee86670ac419950a58eb24292859c7470fb942c61bc83a9215f0b64856d08110fd2aae3ac8aaaa1571d7410585c50c1d42a638a8725094103ce8548e870b1239f2075c0f305c203aa854c5950b1639ca853c4db0821429618c87410ef1428e5b18ba5104a2ea2850c2dd05d609125dacb65176a202c5db509f876e0eb417a4ab184e20b6443088af10dd2ab618c877a918b2ab417688008fd31d4c1c287e904e22314431c89d10c52abe3f785a30d7e10842b34aad8eb612dc39287fa93d7081c30949e786321de24f1c9e313ce27ac25e89f495570c6c3bc4aa995522ac455a84bd15592aa65548aaf097e2aaa554c4c309922aa24f1c9e113d212fc4f149e1898613244f0509d841a16f4307509b8e7e1dca84cc0cb0aca0e5c25b87250ffd425e3a2872ea12b087c02b5093885a007422790918cb6109a847c6e90cb61a3a846c4f7084d422e3d78672a11300c402b50878e7a1dda842c8b91145420e16c8867210322fc435507f81b6069283ec03700e541ee2fa8aeaa0f30e5c3c490788a0b141439b87b2a0f31d6c2ae88330ffd41de22b86c097670e443ca833683d3116c04041e383c607a40104313862606fc0784ac3a0ea2ecc3138ac2a0eb186430e8ac4a0e718645c35071840e183a837c0c7096d2d5e4e68b5709962d7a836c24104660bd2835c2f9067e0e922dcc5b90bf5) (ReplayFast.packedGroup 6 0x49bc83e807107ba09a40a6815d09463f9c7f0888b08ae3fa42b486d30a4619bc94cc5cb07ad4a5e01b91c722f63c428a3c453228d4a5632d91c0a4d31d0c9345293886217848765291894e4a32947c5ab0a6d4a3622085f507b54a2e32f92898cba1cba943c74f059d4a163a682d49043026408d8820a4fb49f47ad5283803e02540f682b701614a061ef825f0be21af293fc4a707b949f67cd91f78caa071c8fb527b815628fa93cc4330bc20f3c24e849f24ef465c397865f24eb10c42135273843e4222938c61d07bd498e2189262a3b7196c22986e523b549be27584f11fc23afc92bc44724ad49ae935872ea4db073c935c5ff0b9149a61888776a4cf087c86c5265803e07c2931c5eb230d498618882d0a4bf071c7cd525d89f21cba92dc4330d161f348cb8426a4b30e3445452298cb6095c914525782c201c292acdc11fa2494e01891a2a4a30f4c1e884270bb617a424184f50e5d493e219924d8f8e1a2a925c43107f217ac8765249861a1d3c16852478a3a13ac27785171006211289ac43107ee178421383ef07da0f3c34585ff09021e3489a5245804e17ac1eb52438be20f7a920c2b7016548fe4248847247b1e24401523b87221e5440150d78bbe435a91cc5bd0c1d48de89e923588160932919c8310fb148c62248269227948be209841d0d1d48b624084b6a457196c914c6eb0d1d489e32d86e50d1d489626d850aa427136c90952238dfa178c3475221886217a4349874707ad487e3a387d8a3f710c437e85e10d1d1bb637689e10fde47ea90ec7ef0acd486e0158dc0a4331e743395217838e093290ac60107d545fe068917ea42715d4285521188ae4232907c5cb07a548361e8920b8e9617ba0f0c1e10166172c24683d6a4130104010520788422782902c5cb24071b143375201a1720fb28ffc653082147f624683d0a3f7108435c51d3839e474a449c8a3112547e63b080d109a547de134824ca3eb17c425183e2a3e71154023825f010147c630385c8a3df103c28651ed8bba17b439744ad89ee278223fc493095a026c23f51eb8e7e18bc2de85eea3d31fbc42251e789c203f40048410a3cb125c28851e3813204028f0c5f507bd477e253913ea3bb114c8edc6010d7947662718aaca3af00ac03851d588a60fb28e9c5d923a317f42e451cf88aa011c04051cd8f2a0e4419a51cb82c220848bec00100e1451e30083eea28b011c4474231846208fc17a513f806e0f7289ec02b00e544ce03980030499448621790eca22f128c1ee48ab88ae22aa885c58908d543d621b8464955f115c557507588b645f2839c663224141ae22b913c93c3115c88548c588ae44fa45fc75b11891f9e26789e08b731d542dc45fb8eaa17ea3b4c7510ed11d4e3a987e68fcb1d4c3f243e3877e0f8a1edc3bf07b50f861df83e087bf0efc1ef48b98c3641d245bc61b20e50b1e15382c687bb0efc1ee48af86ee41aa454c2b12265229e8a384372289223e22990f49117115c88b487d911621f242ec88b10b921c6457887090df22bc43744e9911e13a2451c8b91145229645c88b6912322e44484877917221da42fc8bf10bd213e45f884e8e2322a4388488d914e1c42438c8a50e2113a644684e885b321c416c486f90de0b62436c86d05b143de036806b030d41f6221907ca1db00941e9492f8eb224ba3bfc3850efd42fe24490eca16f1d6c85f50ad8eba42b23efc06d0fbd42663ad9098a1371d6484d49e78eb2279a84ec75d213927ae3ae89ea821701b4085410780da041a086c06d0219043e036810e83d301ac0f4408180d602023fdc75b0ff50cee158833a86730ac419c48038eb6200a3fec75b0ff9042603681088ef31d643bc47758eb21dd23b9c7590ee520063ad8800814b0ad405242d1855e0b42308c75d0c2118563ae86148c1b1d7430650718eba41c2307c75d0c1d184e3ae861283a30acc0e8506f8ebe41ba25ac75f096912de3af84b689771d7c25d47218e4243da31dc63b216d47262468532a38f021c8e34aad82362ab28e3c08b237e395a8e2c5ff0e5d470e013842f093e17b41eb51c188a6109a8cbc4ef232d46fe6e091bd8056468a8ddc273042146e62eb85e50e5d46de21791b5880e0f4a8d9c6530cdd46c622d91af84f61af28d6c037077e015402b807100e60f7405d8383060b07ec18251ab807a00fc17a430580ae01541829080a353115c2b451a788ae13ac2d08568a34b1d945bc51a381c201528d0c7450fad467e3d7850ca33b03942c681aca10b00c48bd41f785b21c44842886c83df07dc00981eea3371d143ee519982f60bd28cbc4ed0e5d451e8a3843f088240d28cac12d02423a928c9c2bf1ef121ce16c888b10e544de4229137108d46468c8812502623a928c8cf2d022e3b3a8c7c76b10914636011823d03ed462e21483d0a313462408a812f1d81462678981231d41461e01383d297670ac45d9518589d614ca8c1c4cb0a1d46063c987fea2ff125c057517d8fe209fc35f517b81ca01528bcc12d027204847535177a23e15aa8bac5930a190cde1588336a2e71e9c3d78e86912b22bc44a517189021cba8b6c6ed22d945be3b882f4a2db1dc442048a391461c428b5cd75064636c28b4c01903e1214e4478852a2cf172c3375165892e142a8b1c58d0a1545860728058a2bf04548aec15522b7160483f51598946)) (q (ReplayFast.packedGroup 6 0x1b442304893912617ea9a4c79d0a614d1e18f824ea68b10743578567072e1ff29a1c4eb26214d06210868e912304f4278853290af224442b533f884214ca99ec4372677165c23150d18ed243441d253398b3e487299bc0950fbd4cd6278810ca43b115c90e53338eb21902944c6950d1e1e2c9445331838e002a996c11b01324cb2997c5e1244d4cb61ee92cf098a02ba995c0270bce0f5a22fc85302cd02c622f80b0a6474c8c23153298cbe197424f9327893a1cba991c03126454c9607080aea647015426283dca64313848ff531f8b22118a98ec6d52637194c98cc5cf0cdd4c5e3f7856aa62b1f1c29852bf8bd64afa8dbc5eb236d4c4e1ef86210c320772987c437261e43d2988c4590ad14c3e01883df0c424222986c5c10b7a00841f883ef08a242fa985c59f0a6d4c2622890b8a60f11441f7530589ee0632981c4d902194c0632d86bea5ff123426852fd8006015a19bc78f066d4bee1bf8ab0a5f313d427992d2a5eb00dc97a52f7889201c297ac44300e14a4e2029292a5e7153c25183eca5e3114c8a552ef8ca60932976c10f063e0942952c10d254a0422975c7a50b261442974c2fd0ed14b9e134907ca5c34b8405752e58fc625e2971c5370a661d1c3c5872ea5c3000402a52df8f2a0e443fe52dd829a069296dd0af07494b6624084a0a5af42a433252d589f613e4969c5db0bd21cba968c03123c14b3e25e83dca59b05448eb529d80564a7a92fc5e703e5171610585c503a1489610981daa2b3032c25d4fe78e8a17ba7f1d15907e53f8622284109fbf138c0aa854e9fa3007c04a81f31f370adc0564f5b89820692788c18103060bd272bc489223d078e2bd922482bf078c72b808502bd370600080ae99a31a4c28c842682bf078c72b91c71e2237040af8fdf025e42147e880e50b1a06940a68455008e02048bd80031f35057e6688f5b238e3c446e080e503c6395c093929d1fa21154023815f1fc2020492f8f9a9fc3471c788814d02fe06942c08fe082bf057c8e38f11024e03ac6e080e5028625b2668d1c71e22049c6684cd58e4a0cd2668c15f238e3c446e080e503c6395c0358cd119aa10bc01391c301d60f4c1e885e70bba25b424e8fe3232e148c4e985811fc23f9c92ac459084d3afe213810d0f2e0cd2669c4eb0a61057e6e091c71e2203940af925507ee3f8c667c21f00b1057e0f18e571eb64a747e884551b8201ac21783f71fc63afc278842709e23d6c8e18027085e471c78880e5199e334c093917b00b20004016802f044202bc056848d09320b1c1eb88671fce21ac051848b095e3f842c0815f03493afe0f18e5708aa3afa965c4af09153f9e32585eb1fca172c6688cd522923f9c964c6c70cdd3afe8e38f111d7e04546e080e50132050c964848d015d4b268e18027085e078c72b806b19a233541eb85eb0bba465c96484270a6614e47f0859f0f161f5a94ed1c7253a3c42964d1c71e224b1e0aa84e3169d21f643e8710a58b055427180fc9f37097c13d8fe71f364b0e32a824ca583010c02282f4a45310c491451e1888247828ccc17d23314afe12b81eea4df4a2c21341e3a57e078c7ef91c71e2204bc2c6849701be142c0d284d9029a49ba95fc1e31fbe471c7888ebf257b13840a88b4ea57713840a880fca4df471c7888fdf025e052c93752b9812a02ba95bc01903e54ad64358855044d4ace8a49210a553194c128527d8fde16da937c109243702548a8c49722a1078e8e38f11024e078a8dfc14d00e1078e90d92a919aa33440f18433243646fc87685e9004a0f4424e928b0bb6465c8e38f1124de3f4406f929f1fc2114493e9274a56301bc04952af804608dc03452ab80960bd294fc447253d448e0a8912300e149f6007806d07a23afc24690c3813202ba0f1d0c32436471c7888127255210bc9378fd100de23bc0f180931fc6010487691470bce49f47f350c3a436471c9378fd12186050a94fc15d00e1430e278806d238e3c4409392a9085e078c7f1917b1b82009402083d1228e123424e852301be3f9c0578449012a01c4010814d02ba043c876849f0b823f8486184510ad9078e8e38f11085e078c876929ea55310bc8e38f11000200ac6e080252551078e2e58617238e3c447f28127085e037c02a8dc1004a01041e8848d093e02bc04a80210b8217bc0f181e51f3644448d98aab151e18ac5775297871e0cd2937d26f24364a5c95552ad806e110c0a88070a55700dc22191c71e2210bc0938071029a054475f87df00220254954c3d1253712348a852979fca486c8e38143238e3c44221803700e205747f0814d09e210bc0888cd119aa4a6c94b83dd1fc63704251802521da0f442eb85e5091a127429180df0e5e15ac057879525330254087521ba4364a62953c65b242301b490852a5871e22a294cd2991fca49bc7e852298bd648a2937c037088610cc8e38f1120fa01c49378f9b04d205440ae8fe71d7e3f8432d845722814a6694c921b1fa14a8e18780f0a543039486d521b87f2486c8e38f1107f24a7e8bd8dc0a5334a647f191c71e22101494ed0851b814a6694e8f9b085e00dc22191c71e22334466a907d00e209a40a6815102ba3f9c75f8fe100da1f7c908888b0022028c7f491490da6127c94c91b2a53b4a5c6e0929b080a3f8a94dcf9b252e370401b8443238e3c443298025085e) (q (ReplayFast.packedGroup 6 0x2447bb49c5969627145a88a4d14a6293a4e2cb57138a2c8c5aa80ab138d2d4603181b501d52d2e5a88b4b09922d32234c59508d149ee07587e6a42b1c2432441bf837e018c07551c789d611442b34fe5810e397a529c4c914a5298e017886a938b133c26489c494c32bfc2668af2947f27cc14c899c80cb1d1c3a28525277e14a43a3874900ca14942b9805f0f9a1d143e187d10e7a28fc2d485a1069629840998a631bc63ddc070907894c7118c21c843d010e3a2a530d1c727163fd251fc5290a4a0d2c1e783d708ea003404985730f3a28fc0938fe514c625dc93d8a609fcb3f946f18f7701b641e615f896694c715cc2358463104a203421a921514c641e4040827b04ee42da531c9790156298a90aca3714860a2c83c8080947f3c6477e8f33057e04cc51f8357104a11aa7fdc12702663c627cbc04708aa0fb251cc4532429019639e87d10e8a1f3402f8a3900c93bb617682dd01e1291e1f6847108a216d251cc1c100c2018c51c8a470d8a11e488d8f32948f19245508f4a9473018c03080d10ae6291c0938a3902be11e43248aa11ff5291e09380d10ae628e404293bd1cbd28e61cf81ac92cb07641ab4065838203aa02fc0650fa21f343e1805f12c926f600692b692cb380c068896520023d4c0968e03137a410404490db1d3126f67a98e0308ba024c02a8029267610ec83489b784f607a40a689738b2e06924b2c0d121b6021c74c405f80ca1d1c3a2805e92c310bc1eb405f80be018c1ea48b1829a07a242dc43d267501963e687c30e8e1d14032852f10b603849df8e0290b7019408887cd0f86216c3e89001027a3bb404c80ad057e2592032c7d10f9a1f0c80081330f9a1f0c3a480650e8a22c44b0896712e607644b2d1c31f2d22c63e687c30e8e1d2403287d10e8a1c5445889bd01c2380a458c7490e8e1cf451c84cd147d216e3e887cd0f8640043a48f53136e04a442d80df12cd216e3e887cd0f8640047a987470e9226dc09480650e8a1cf438a8731057e0aec7cb81ef137a380c06d896112e625dc31487691162216c11181fb050a25924ded001057e3e5c01181f3003e26f4278810d252e04224decfcd20023bb419c8323148e02ac4b449b78f9a1f0c3e887490e8e1cf429491c31f2e400415f8f5301be26dc4de84c913714f1600f81f2a787161423140658f9a1f0c3a2873d00c94f0621793bf804a0f5a832c443227d01969cd8e0300ca090c149829f15aa41929dec43d08c54e6e070939aa77705848eb539b84260162983c42f079d2ba629087470fa92b6e1cb880095af447c98384b6959712dc3f34aa7a3da0d2e01383d6868b0d2c1a28a27067e28aa1a2c34b06820d145654aa3a7362a9c30f8aa295ab2bb4574862515dd2b2621c834f8afa118a1a4c2af069e2b6c56a8349144d0d2e5148ac906962b5a56dc34f068e0d14518434f85620abc56d8ac9069e28a29d7c2b1055e4eba8c7c7c3231d4ee60a0837090c7218c5718ad5067e2b6a431c86315ae0d1c565486386860d3456440c590c62212060c0c5018200829dbc43d22794ed60158031183d4ece60b802b17ad4ec60a087cb0a694ebe0a083b50f960dba8e5c44723954eb6373935a959b26442658acc8bab17548cb53ab819200829d4c60707e52dde3a782d289872ddc9d489d30986276a9d4c4c7098a2de25bbcb7313a2133c5bb53a783f642c29d2c037088601da9d1c57d274310e4234539f934e268c335899ea5d31cd4974539d915a226253bc62314ed4e6e315862117094e66210841b272b1d743ad86b8972b15f47454b8d80920fba5c5c42305d2278e02690fa8fcf278c3f38b8b098a13045c84b8b971a132c5ca47e7899a1f9c2638b8aa35746ac0344aa195424e545bf8629170d4e56313862b17012a865528aa70c4a2a829c6c44f0de611ea9c4c429085e3dd47bf93951df6164423584291eea4e5477d93891f0e4e342188f8f082e105420986c50dae1b2c7c98f910fde15b435f814d04be09ec71e9397887a01d29cac42f1efe10a47ba8589272a10bc7bf84311f1e10a47ba840909b613842338f871d6e1b5c36581731f2612b47c85395885e4e4e7bf9391892e4e02883c7ef220d4e369c6857308623e3c2148f75082e104c9c88f9327261b143658f910fde1afc12f827b1eb238f4329843d22654e4e214846b1ee94e469c88429085e20142db5391a71a10c47c784291eea16947c9938f8dae44329c6c57308523dd47c3938b8872118a9c4c42f1efe10a47ba8439263d4e1e0a68568a70b048c27080fca707136c2bb9381826a142a9bfc43d23ad14ee01b83de8a6b14d420a853aa6fb04f43ef537b89ee05cc2b45379892e484a182d13d00e2015c02a8383016e0c129bbc03107b91a562c484628d1b1a3420b8694a6eb13dc0854209804243ec10482f48f1b1e2c3c684268fcb0c6c0784385870a1f929b9c00d003207d29b8c15901a606929b7c3ff0082451a9b6c42f084d4dae31d90a507a94da642388450e7a279a9b3c78706554d967a58f4f0f4a3cea9b1c42921d90d9e1b38936a6c31d2449b535fa6be2a9c551861b15414d7e9af86290c462df29afcb850c3a2e029aec43d08c94d6e32d8690a6b31e243ff53578df64d56216847aa257136c895535389d6115c21351b7804e46da9a8c43b269f1b3c23250778fde41da9a6c58f2697) (ReplayFast.packedGroup 6 0x42dc35e8637127506c614b8933050a246c1bc8293121a07ec17f829912a203dc21284190f3a207c34581b1074a220c43f8881115a22f445287330efe254c4ab926921a62484a168929054e1ce412e878506de50640dd808b036a06bc4a488d9120e02dc4378507181506c6212829908321e74345829712660a4c48682ff12a20a1448d80f7067a0d0c1a689291242434c934895712a61dfc42a83a681ef20140d880f71252434c4ab8915285625541498297050a0a6448689331236254442082ff03f60df43bf88c3118e21644258753067a0974a2281d30c2e088a0d9c33b071a0a8a07bc0f712660a5c48a40f7922a03dc14c895081ef06c407b83850366220c42c824704ba074ca168293050a243448d82ff03f60e9c11189530c2e508a123c1b101ee0e140d9887f10ea0ddc44188ad10b21e1c4aa8785065222044528399063e20140368293050a243448d82ff03f6091c3998953106e252428289430e8220cc30b93ff12420dbc39c87b10f66141c36a84ff028a02440458beb13cd20ce42c8223044e141c39c81de8a0f01b43d984ff0a0e23dc0a281b501c22362399c7330c561da23c3c8051062254c18183a706ca2484974862b052624321d3c25d03a60a4c142890d123618ac0fd8222870b0cf41a1833f12aa2484419883126c22524a23895283670ddc402875281ef1b141bb880512ae0e14463884b01ee06cc47b83410ea506ce1bb8805036625241d3895506861d4e14983a505fe24321d3c3690a5251320d9c399036215cc422836904ba5134a16852d26c2250c26588d881ef20144ab8385118e212c46088770d8a0e6407b88f70376252442283690ea503de0c88377068203da0d8c805084a1064036870112a21a2c34787c921761f1c49481b312a650fc418883b1266255c4a48377289a06443a988f706820e1446088c710ee212c07bd367074e03dc1808907036223621c2c385050a246a3a9c19100da42ec494878706ee06d40d788d9120e0c042a18753118e212c1d441b380da109420c87010d161f2485d89290f8e512c499944d036623dc0dd81b5289106cea26806d068206cc09a8ec0836703dc48381b303625122a26c06d028e23dc1a09188a897109420c8701052e1a3aa24c949288f133c46c49e785520c7c49981910ef24ffc4f38aab05ee0dbc48688d9035e4e9c05b8906a88b01b4199833905ba1c543bc54438e6a0b1aa20c30b0e920b3aa1fc83d062a421aa1ec33f12421d2419f82d5124150ee46c84cd12855066494833d124201b44aa836f0e721e14a0c5439828250a2a1bc23703e150d639e8772870b1a7c40a87870709502e036940aa8671e141955431871a0ceaa17c38d0d7d50b600e800f03ea0a4c0f9542b80da0d7c85d424b849e092c2078007020150a63e58536a84f0c343a681e705a5509600e800f0bd607c2a11c74327fd5046a0880fca8430e241de541f832243dc46948d1924623440cc88fea83b123404c80b2a83714b485490b2a7ff0c443bc40b981724ffaa0cc14509fe1ecaa0bc3110e860b3aa0ac4432501504e090832306a924e649c88faa7ff02dc9ff9411881201c2a07c4250832503638087c90d21215645e8854a8170e3419948e1822a054447054098fa61a42a03c57308cd240e29f8543120550163a08aaaa8071fcc0bc856c8477008c164823b03d950063e8872ea7f713ac22693faa7ff027405b80fc94c700b453153fd808e00829fdc59d0ad94eee22393baa7f345249a953f78b22119a9fac39906d94fce075899ca7e304ac83f53ef81be06929f6c6550d4d4fae2cb8460a7d306641a840338066055c03853e7829a03440e15169801a45a29f2c01921560fba9f1c03723c14f8622583fd00820fba9efc5bd0c192e263f1876517114f761bc8ab0824b0c8c092810082db02840b68108a7b70c34166422d845a07340f653d98aee4e82079c46501e611aa9ebc269276d4d0620a9340a7ab00941ea53d38f5e4f463268670a79f10ec9e6c6cb08cd44fe221913ea30f10a48c353cb88761192940c037250201ca165c1f103de073c165872ea793138408c80fca78f04c42bd84db233d4e1e2ca8462a62b101487652fb88520fd41e752f389b615ec94f815d00524bca89fc037227e01c42519386a4f317fc93c52ab8bb617a494bd1970a613d86205866e972316644e94b57819612da5aac5e30d192d2e21483f507a12ce6097850c965713dc2578af38146122a569c42d0b461bfc23d4acd8e8e1282536c3af054529ae3e4868c94a713ac2cf9314949b04bc2854a3fa5f6094251dc3f7230d28be2ac89d2938b10cc98a452f80924aaa0dfc17f021d019636c846a80bf019402f87490f9a1d1c3a287d1037e10bc1a593bf1ec23724070852f0b2a16640af80911e3114be6e4852f01d6021c86d8e5e8a5f26e44f781d9133a0a4c4c441bf80ca017c3a487cd0e8e1d1439e8731026614bc4e2829705160a6c0f78a2f0b2a1664526842f079e0afc0df8acc945f28ec15d82bf085e0f3c9df81bf1b4e03844fa89ef135a26243b281fb0446215c2e9452f8266294c51d852f17222de453680ab16a227d2297c82515a6133451f8a2f0a5e2d441e74a2f945e0a645354ad395e60a645c74a3b965628ec5938b2f099a2d444dc4a53873e16544148827085e0d2c52682bf15a60a6459c4a4d9dfa)))) (q (q (ReplayFast.packedGroup 6 0xc8ca2354c1886e1a52a5fc1c7297b0afc0ed54bb839e1722458c0291161472627591c8a61713ac98554b9863e0d4aa5bc60107e552d62cf8530a9671fd43cd40a7814e002aa58c5590b69279e26d89e6a95f1fbc2cf8846911322243b454ad855e0acc0f954ab85e252a616f80eca94f0bac0c44fdf863e094a45dc4a71fbd1ece45d87b2a94b194c90b54a38daa4472a50c58521f147ce0a691f2a93f007c0f6549d830609fc8e7547388aa51caa4cc4e12931526e00380b2a933046428540c3818602843ef54978142043aa4ac12903590846301821090ef21dc436549389e2042aa48d2e3084d523e09f810aa91b04fc29a548b825a06a2a44c593073e06a2a43c11b024e04d4753526580224992a42c2af056607d2a41c12d02723cb2a40c4e102461432a3fc17f28fb07a4a3dc017021d51e66ed85831ba551de1d88374a8eb10542108690a8e71d743af804707e53c4e09a81331e2551c678d81391e7d502621d9408a8df0c8c93c546d89c2136c6bc546b887610e48245469887610dc6ec546787620eec3995465886e10e46e9546384b251863e9868ca8bf3d542c18f46a8bb15dc2c78f48a8b704d479d54598eba0fcaa2bc25924fd4b0e0e392c2a8ab10cc34584210a614b2620992c8a8a71c0422c827b0cb644eaa28cd75258e377aa27c4e3082151366d88ddf1bca3f8626d86551fc1512e06d917b000202b25aac6fd16a950ae11a942aa89310ec21b9016a88f138c0aa80fea88b0abc1588372a8870ad4158810ca09716142cd904aa883217c138543d88b205fc1428080a4bb13ec92e543b882a108434953a18b0a4e82a1bc43b0d294dce9b9874905a1501ea038530a8570b240f754258826107434942cf8e9a0b3aa0dc36d02760ceaa0cc75f01960bd2a07c36d020a0dd2999c75d266550263688464a807427c15153ff88661f4c9ebc14121d14f0e08d80faa74f0bfc9d3530d8e3a4c32891c11322454aee08c92baa76310fc7ef437d92b60df29d4c11b23c51bb621d934c88ff115c37642fd877e11fa0c5c2fd031504962708124a6cf1694a0151df8886477a5c5c2e71715488e12b92228b770f0c2dd4aaf8de62aba9b1c5c721a908b6011822c8a77110c29d536184b2503a569c44d15a54c8e22993a8a5d316ac9d844ad82e612b25bbc45903060e54040436386c65102187c30f16ed474e33091d2a17f1d7c85f4c479806311a964c41d0d2149fe2199408a4f319541285245887a4e1a8c4c7c7086614da8bcc4f1027a14da8a7c7d31b99153e26d854ea1e7053408750d58f2e1992868c69f0aa142ee86a86b8a16f008ca1b4c958b7a18cc8384c03a16e32548de808b180542de15682a7024e037c05650038ae6118a800c4eb0b4214ca7fec5e70add3fe636a84649fe30ab41538fe981b602b27eec3f921d93e8620193629ec7169c23d42ab855a0aac0054f1d89de4b4a731c2ad054e02b26e6c4f1027e14e2672c17309ee04ec0844ce38af6136c9c049e78b02129c21f854e8e671ccc6e689e7011e3fa2668c31b0eed279e4f38f1d0e66022c6e64c0b887a1a52547c43b2675279e3998dcd010a216c73149578b2e4fba4aac44b07d9254e22884268a2b14542134951887215dc231494988724f0a4a1c4a309a924ee014917a9267136c2864929909a22d43d94921889e453a48dc113218524563a087728eff1274289914a8e671ccc3bf815e921b10ec483c6cb08c91dfe3bf9001120e3f7448686cb0daa400c7fe888f0052468a486d35d08d6398c2cb80871e39241e39988f702bd236620088d891ef10dc99148d98bce461a463c3bf09b610fc20848c38b960f3a3bfc77f24a63f72460c40126ad22f621884010bc20f4a452c031074d215626d850e906f0384970477f8efe3fc4399815f1067162409a849721e51e1e27081230a151cce04880890e66398a3bfc4310efe112c1fa870308f616a42ce80891e3a3fe494e8e628eff057c3bf845508a6398c80193d71f411dfe3bf87870862339467188331ffa0fdc2f083d3001a003c93c83ee90673394671849f251610c48a68213043e3d8c2f58257284a33423bfc7530efe3d8c7fe87b1843e45323c3c4310e52127427687531ec61dfc7fe821f0f0e3fa422583f516964bec006800f07de4a5421390710cf62a3a3c3c49d0ea63d8c3bf8ffd09da10c49338e6300d64a549a890028eff0fdc2f093068ea710c49224735804a0fe41e84733a5423c72360c43d263d1aee24084b48d6f136c7f046378c9a4b22283c6d521e91416360841d0d75062ea21818b25d10e9e21f927e871b10c42f74385818e03b21bec80121960e2c1b843678d661adc21343658f0a1eca123c06d036345e48c440f7860e1da2054c91501ee0a5c49981b112aa50ac49480a9067a0cfc1a0943d124223dc12b92690e920d9ca0d943b12a502a614b8933050a246c1bc8293121a0bfc14c895101ee02a412389530c5620941d283651106199c42c83a6848f02a40d88955052e24cc149890d05fe0a644a88285123603dc00e800f0e7a49a43b981f30c2e09743338365102a091c4ab436586f201ac1d28fa11cc62214134889b0db502a60d88955052e24cc142891b06f20a644a88293121a03dc1b28369124223dc1948953125e02a446c432985fe18ac39a882521a1091e07b8425083e1cf4843877305ba) (q (ReplayFast.packedGroup 6 0xe6e2db899c82a702146f180851b160f6434b80eb01be054c12c83251bc2101c2fa89d727be183432e9596864b09642f0946082a7021427f8be717d6057c0a98db083af0c7c0a6929882a7195415f80df024e11041df841124f202d4aec8325093200041ef83a70bf2026a01dc0851b16049c5f38beb077e1934a6484d92c0213fc21780eb01be55bc0af95ff218614f46f386c927a21664337879d0f461e0c2e6809b015a02bc15e81d7091a12440058dcd0e2200ec01c8d7510e60e6c0a981a6aadf1104a978de701be5764000809907ba0e9c6ba84a31bbe05fcab7560189b202143268ddd0d6e13846ef8d7508b205fc6d8947b838e5294954825f063e51ec04050c38f96167c29894ff091a430c6ba55ff81be0f64a288ddf027e129c4b79159217e1f7aafec127057e576405a8007091a575cafdc5cb260d57e604c8ea4abef37746c5812702be052c15f80b303c6025404c8ddf1aea57d627b817f021157ce0ef834724f10466270811922e957c60e485baab831e9cae04223860e088a09bc1372bdf1ebc28855ed8f2219923a4c74905a957ae9459596abd31f2c6e655e7826a4de2af2c02521f5578e2df86650e2a17baaf0d33b1df5577e31381da94e712349e04a3d94e6288c0ec8a3cabbb1c943eb55db8b9e18daaecc129057e02b293cc1c724f1478e271811d0646478aaebc2bf03bd082603582770411561e011958688c3166c230534b8b364d2aaeac14b02113b0608d8ec09a9735246a582f4aab71b64aad53c381324f0aae9c6cf0db23e62ae8cb7113b213345c355cf8fa653faae6c35f0219572e2ac84b6ab9340e47ba94a51f61571e3e594fea8031efca00504b8b22412aae2c593204d2a9638b866494630d345184aa395462e1c5c18623154935c6099811b1ae103fe07d80ff000e570e2078250a9ef53dc762812d1d5957061cf8352ab7f4f2493255bd8db2380a9e4c23504560bd28bec15122fa4f22addd5bb025a04e479e55bb9e3204bc7f655b986b2043a4aac04107fa2552adbcac91d1156d621c8e7e80a3076c0008051015956ce3e385ab28a956c609381331b0d0a0616f828095bb0a641508adca74b05349d255af8246472aa98c44d0b3a54c2140c2dd050156b6015913d00e207ec1c1886aab5710242058101000e0942a37c1c728dd1f3e12c868d0f9e4a22ad4c1392b4f1ea48954b97894e15fc3f18b96ab4b307c611872eab47097c1254a6b84b229aaad0c4210a71567e21d8e8caa371954a8d41c3887a4ef40e18070ab3b097c90b559b8f5214428c2c59d230956661ff83ec838715cc0e155978fa610cc34955958dfa48ba54ecab31572205454e54618dfa5182ac9c15d25e9564687981a2a98b17c4a62558f8f6e2112ac6c38f02114a0622184572501560e13a9582ab171d743ac8646ab130bcc17180ecab0f0abc15981ecab0b053497a558384f20bd2ac0d07d0d3614eaabfc21f21d555f684387770e8214e2abdc31f2ae153d606d94f4aaf31f2c0a15577808e08ac30591baaaeb10f486d91d703364ef2a7ac05929ea512aab9c255027e49943ef5571838e4aa2ab7c59f268555b63839562aad704fc0844211808a0842ab4c1212acf0c8c954800701f5559641d9268aac70ecc15140c586f207ec17f8271018a0ea2aa5c6cb2a95558626c810eaabf2f6c5e6824b17bd3f267c894a51f915576402954b0da640eaa15c2552855556e2c18460aab31f8c2bf8b7aaaaf180451c8b8d0d7242ec25b87250ffd5556865810eaaa7111c20855518f4a4f42aa7c25f2265553612a82a2aa971b1c364903caa9301041f855478e4a1f529d2c25f27492fde5fc8bf705e914be29784b307e5551636a935caa8716a42158536aa831934363866caa7f04cc7f5553d8266057aa9dc75b0a0954e6239870caa6f046c70755358b1e5202a99c2af05620daaa98c4eb227d54be364864d2a5554b636b935caa571e9c33853d18d924f42a94c8a51ce9549e1f287e6aa4b0afc0af55238eb21d6c42355218c0e1cba055c0ab067e015400192a8a28f1c1c2298601228e2e34a86906caa3f1934365866eaa3b097c1515509908e191c3f09508aa371124a8cc2692265451e3839146aa2f172c3395515a4ba043aa89c8a9239a2112a88d3a706a1543e3009076a28f114c30091470c8e2e34025877105ea543613c87f10a09542e12e82a2838705340e1424b8646048412555098be21aa2a83c42b0b4e4e32a82c04707d9540e09791758f4a45d2a80c9d908f2274aa7fc4f1027e14da941c39903591c1621585a70e0933d6a398cf499a710ac2ce8cd29eb7004494144bd897a3d6a058c007038a02c2a7ec115034953ee2bd8932a91b1f2ca4654f98646092aa3fc4f728fd53de09081151e3153d610982b703dd53ce12f94a4a9e304f4a49435b870e0d6c45454ef8f4a19c2053c0a700a953b68048f31210a3782a75d199239d53a60938fd0a9cf073c01054e5828614d2a71c62914e55386278810ea9bf0b2418e409b8136026427454dd828214d2a6dc43920b95366222944ea9af038408f80aea9ab168427588c4a9a705bc9be54d18f962122a67d0bf07e5450e08b80db057e450aa66c129015d532e2b98568a9931934a63c4410821525606f9494911b0e2c40044e989d22232a62c25f0a094fe63e193f8a9871e5c19c5447822e) (ReplayFast.packedGroup 6 0xfdc22a950509460e6c6ee80df092e163428580b509a6144420687af0f4a58040c5439b810a00ec6e7804708aa0fdc1f785ff2a0a128c093864d0cce1a5c21788cf1b3e037cafe815f073613ac8618de70d92166433785cb25fe4c1a1cdc08500d65144278936d217e04fc86a810c86531c9433240ab81b600ec042806f024e0e6c07583290a7a02ac802858d092e46740d2850b0a2202d4057837b09c20d343d282f9012e05ac1d2854990a6221a055c39b010a03ac19484590076185c32680ab01b6049c0d2814d19d63fc48bd8059005200bc01689c289933e8c07dc5cb236502ae275842f08b2049c06d85730b32403c07d91190a9245ec970944b005212342648081291a14c4145815f10623e8c05589cc8a933b1c04c80af091a14cc1bbd5790a6103ee2cc8ceb024e3fc406d814d02fe068c763809901f602b41bb88af05f221fc531917a865300ec09380db0c9a1a5c4539007258e456c2c0937922623b1c80289810e0e0ca446e897513e6104409f85290a92057c5018a05068648ec4e04329824e401c898915b06f616049b88697114e33ac7f880db0c2e19348bd805928960004002802f082242042a395d9065213524e1c0812102097c90b8fa29303401c2c0900f0b6a0e7c4b8813f02bd1a760a6817f224a3b1a280c14d02fe479c763439b824e036c34b808508aa011c280844501d60e6c34e81a5029a020449ac28f050a268a34ec08501d61024023845507ee0fbc2ff86052a0a049c06d86670d3a166404280eb01b648fcb07870712ea052c0a283b302fe1a864e5819d13011a762cc89c30e0e40da1cdc08501b6049c28080eb088a1024023845507ee0fbc2ff86052a0a51cc34b806b0d8a1b24350869d126a06b40d28399029a020434d8277050a4b8c25984af2a120e6c9c88d032c16155c4ce55098cce10bc27595092bda109a49ac08501d6011c22a83f707de17fc3029505024e036c33389c3247e24d42b2817f028a25e291fc57301b601ac275936d2c22036c05a80af056e0254000809900a6581c10996090ada1fb433249c38ae611541fb9505008e42fc68490370b1a409c91f8ed1169e05340ce80810516270a91fc42f008e11541fb83ef0bfe1814a82947300d648fa280c04708aa0fdc09380db0c9a02148bd92e1000a104407596130a02276414c8996ac2706940a6893581021aa614289968a031b24362812707ee0214075896d008e11541f786052a0a51cc32685730a021aa42599611205e05146818934ac231234b0846a9891a011c22a83f707de1aa4813961189924c1c31789daac1f1634817560da05e15ec81b560b85ea1dc43248841063a179c2f2910f05a95426333842f09d644642138fb70cca52943c68f7b0bce4e7a49ad09f02fe24d4040869b0ee2097ca845609829a05fc0c181a318be50641cc87710639581e76c817f021e4b7c2b652e39f5e52944ce8f730b5e233e2f396028d53049c023845507ee0fbc2f8864d0b0206940a6808104be0a143548549119e104291fc4f126da48fc17684b102f64b8c040810f027e58161459512a47f011c22a9473213e24d43b8923f108e09dc1cb91cea10306b40d282ff06f64202a74c14d22b551360a69566926b466417a82770101177e0a6833f034517562ef85d48e2327ac9ef90ab03e11a9e999928a8883097c9614209883614e201dc71100760824a7480851bc20f642208ddd236e53b46f185cb0d8e5132220c0851bc224d46f180850c9a0efc22086b708b2377a220c6c70c9a17d422083bf29921adc35391e109c2377c12f80291aea57fe0bf8080926b021449a54ed880e580aa74c2090e220f6404292d129d951368d98db0841300ec11c8711077e0f6434b808524a62fb45f48d8b004e179c10481271bc65324a268961091a037c05780b50002026415b83a71aea07bc0f995ff1bbd513626c80851b16049c2f3802704721a5c6ee944d2aa213846f38d750e0e05fc07580df0b1a125ca748511021e04243ce814b06ba4e7ab01c027085e0f4aaffc01928794c4627b817f262152d638094b4abf30cbca8a5349885e470c01389610b961774336919726914996197810e8e231c44aff493587b257e2104c5e7004e08e404282570dfa1d4c95f8b5523f607c48b492650e9e24d4075865d251607341518615090201f410455ff80760f6404292532bfe24346c955ffa4c6101c3a9825717a62f545aa91fb0e8e4a2c419849d1b1957e62039262841319040678311041157de3e39454a9a30ecca68556f8866573a01dc085007655bcacbcef5210a367aab7c441010a23dc99d8d829e3b13b478e54b58f8e1a329e8c259132d2bae38385e114d500ee929803a8f471e8c781490781324cc23d1d5f926611e0e27594b48d370a1c0404153a32e10bc2cf8531108a12743f6872e807700ec0a980850e2220cc6c641538076054c38883d90d2e0214035869b04b20c946c884070bea4a446c7845909d649d432e860d15d51a6e04284411b0e50246cb87010f8e36140e392792586575c19185cb1ad61a34232869b07be0f6c01484a7287a363a388c4412675054e220808502a6124699d8d9282a71104483403b8076054c042803b1bc60f6424845f9863e043a24cc5e1079d12460428ddd1b1603ac06f84972bee09642488407132d124612c8ddd1b1616342f086fd14d6))) (q (ReplayFast.packedGroup 6 0x10ecad586c518920c8c32d945718353fc642d8ff098e7095c6394ff1985e16446178c1901ea02640a281252902306c3ce82592889324e48080e9192633f47f88c650d82303a7f8c127029a0ac415a8cf1021e052c27b8259218630bc61b94fb1fe24f62861c4d9024e10f40ae8d270b224fdc2868ff18f3a1b14a3a4cfd824e255a678c2e505d20ac415a8107260a510a649c0e912020ac415a8c93138613c4088810f029a255a666c2690caa44ca649c85b181d31d612b849898e70acc15785eb03e926de15882b518ca28bc693490181d2304463a89b7191a1c6c16d877918e6324c218843d26a22b249ae93bd270e325c64486c50ae6162464e865b0fde211c642890126a531ce4db9545191926de01292930486324c63b8c73199a26dc64b4ccd8e5a0ba49b78c79223e00dc97a83a7029a54b49de8c89193a15cc98b4c7785660abc92f4c7581d2275622e8092936f47dc63a4499846e561a074c0e9093126d60888135023632144e18c56893302145e98499008e26d224cc08517a60b6c17480f100d60acc15a8021004e31cc07088331fe232146468499136b23dc63c4499855e223c1fb8c97136a243415f8c93064a31da074c08500d60acc15a8949136e011c010802701d22f5c093859701be06940a691cf04be09ec5ed92c3180903a641980e8834f10c41fb849881d3021417482db00d60acc15a89b7008e0084074802708aa0abc66680e519e210c467e8ff10b2e430c88c83f713aa069c4da869b03b2261a88ccd2909d64a54231843b1a89430e21882b3056a008417385e1079634a41f784eb252a48e27f8c0270e360b9c16d86170ef2091410f8ff10796261a67ecca909d6165c94a8463087632da678c06b05660ad44db80470042039404282e905b603a4013872b0e360b9c6788779048a17bc67e8ff1294632d27f8c21f131e262c312898d0532261267ec71b199a0b6c678877908ba34a46a1859701ca049c23580ab0dae1b146a28d47250652ba678cccd010a0ba416d89b701d20fdc2cb80e5034e1aa635491ce999b01ac15982b5136e011c010802708ba349c65580db22f60004aec805919ae087c69b888f064a34f40558d3a936f01ac15982b51fe2430c09380db22f600a4000802100b2009c65095d9043e333467b8cf1136e33f2678c45d087602ac98f8cfb064a33c2861d0851fe3021499e8be09fc710cc94a4a9584f6116c32d86eb0d79295615982b5241129160a68a2f89ee043a4fdca55068e29124e6c13f1385272e29189c286cb1ce41b248758f0a21fc43a832b01ea05124e1c4f12885260621992890f9a1a324a1c0e5199d22be08a88ae8d3b1c1c25984af0bfe181434e493b85fe085496d49358b964864298484d808e1154a39822b046a213246ec5cb091a0f52457d4d900124b12433c1312bdd2136788869a8fe7053483f47d18bda2aaa35bc285239d1a8642488450ee21fcc17a469da13e167c8c7872f0fda563a2aec40707a113261fb88ce89370a3c8e740ab921a02aa194c3290149069e22a8a2f2a09062e2f8862312860fca055c0ab00761a5c042806b0316373c6f0812708aa011caed8d9f004e126c07580df034e377424b858d015e025401090ab1fc5069e04280df004e3784363845517d22fb432686670d2e01ac21784eb084e1a840a6817f1aea0264057848d269225842b9859f0aba172c0d38de70e1a281440595408937021401d8dcf1bc21b1c0428ddf01d6037c2c08493126a473a249c12725b9062e055864d00761a5c0c58ceb19ce402409386c726323d9401384c9200a4f4c0af82550e22124c8038459093624ec040869b051e3e8c8d98501960a187454a449b8d3a1402249c12701b61934671857b0d6e53ec249849b035a0f0c00280090f42213402980ad10ce0bfc16344c9a0121b1c04284c929d9062e0c580db0156021409387d101d622bc8e7825f051e0a1446e89809383125c9704981a0523ec424b80af000e4bba457c08501d602ac0a6817f034a051445786c712ea0a644b148af8b1a40a23e8c12701b6021407585af0fa206940a691cf050a26723e8c5810b1a409a350c04708aa473c34d8273051e0a2c4c6839b13fe1a8430e862313e627ec500859f2135062e06d80ab0cce02140938ff101d6062c0d2814d239e097c147828522f60164017802d13010e6e2e1860e8317115403580ab031613ac9b6808501d615cc1cd8573024e115406d86670d2e473c2b6825f051e0a2c14287910cca1a842df86c729ea57221cdc0ab031613ac34b866701b6049c217845500d605340bf81a3073201649708213091a14c4299878d02861f443e5807d0735062e04286970cce036c09380eb1fe2011c22a947322f60164970802f005a12340c583f30e4222bc0d2814d239e097c14782851303260446ec6c7134522be326857311ba1b1c98c93490b023dca0c5c6970cce02140c580eb09460f9445781a5029a473c12f828f13021b1c4ff862309a9260668895c903a64202457c455115e473c147828b0d421b1c46ec581206122be333869700d6032c25b87250e52121c443c66526d90e6e38687d706d20a8a0c5c04708aa0214035950507de4f9485f8021004e062c25b82e105e2032c12292390c1e473c38b825f051e1de455095c883171c6439484810bde4c1a055c03b010a185c0558dcf024e) (q (ReplayFast.packedGroup 6 0x5340b082a50fde11fc2b58601223d0a960bb8caa8387327c0bbc027047231da079c6f501d20eec06286670e4e0b9c17282db05660ba415793bd2a8a15cc6578cc3004e03cc69489511a6e1fbc89b8255093207b45fb821321b103ce06280e9124e4ebc6358cdb0266208469b944d111502ee06280e9244e03cc36286d70d9602ec21e81771a8e35146618653038e5294128825f038634a449393af0d0a31aa0e1c0e912a234dc66584570fde31ac35f812323ce10840a689e082ef4ef407481771a9e0eec0e193af0b1234b20e1c573018a199c07487270e3633840e182a50fba10bc4938c6f02660afc04c88210166472469e42a58ae603a439382e5108a200c2c48d2d085e43a20e1cce10ae603a439382e50222070c4228803199616246378d2d085e491c29882bf2839070e0888ce1018a199c07487270e361f744938c6f057e026405984cb015905de06281d30cce03a4393871b02ee0eec1d8946704ba1f5c0dc834882ef03149de843d02ee097c074866703a6022c15290db005601c40a690d9042603440e182a304ba05041f38369177e16246994bbfa77a15cc42287ef0b1231944108d26854b031407482a50ca6071c1288c090b122fbc49393af179a0c8c5ef42a581162f6a0bbd07d294a44f465d936f17b502ee07480bb01162f1205dc0c501e61b2c6248c19038e1b5c6289227187e44645df86c5054a0ba490b825104be0dfc7b08177276a307c02b83dd00aa086c10a80bb156105de1fb8a390c02223c0bb8505001a0f443f7922c9ec310e421b8c372a1e307a079d227018a4d7461f890d08ca43d46248c1f07ee223c7b080f3001a483a913d0fd018944663298c18a1fb1b5498c840b08c93526023845507dd247615f83231239350e12f93b6995332a44a88caa999713dc15882b52505328622b913a97af095c11c85e303dd2f063e994dc977b01ac15982b527f9298e6578d4523ee330a493c13d1385247e32d843326a51a161918cda86d70ac415783b104aa0daa0d7ca6310fd031606281af01d2022c8de8bfc87cf0ac415a90fc835f330421881af018a249c65a85e105ce0ba4037804d21f602a41eb90df0d0a0f9c01582af21b6015c0ec891f098a4ef2493c1af018a33041f38685005610f415289271782330c0e3923704d201c402b821b21b6119405b95ad12cb225c9c386da924f06bc0628cc10d0a499c1f3490b81320492342c3e7086201bc17382e90d0a32d402690fb084a488c47b8ca08d0b0f9c6398caf0d0a4c3c6504685805610f407482b1056a015c86d84650426034436286cf0db2259465b8cb900e601c432d84530776097c0a681c30d7e04443f78cab2396254462e94e119510f9e6398bd7086210f403782e705660ba415a8bdb038e446432d86eb0d0a0084014804d00e632d4229825f19961af45ef83e707a6172caeb468581d22f6c5de8191054a0ac40368bcd1a862f7caaf83230242094448888eb05260a5c20781bb1216248c08089270d0a02749d34d4385ce0b9416d82e904b24d848fd891718121b645fb4cc1811603a265ac4311969259615982af0bd607ca062c0e9010e06bc62280c518e6305a062c0e918320acc15a81c712ca306c0628021005233049498041187e307c21b8cc5a62643d2062cc1903220ac40368c0f06460484125891111d649e414982970376242c49189270d0a0312660cbc508620b9c1748029009a425461f8cb58bc2324e1fb83d292cb03a415882af192506be07482b1055e25ac4b281af188a324e12c83b119260db41b58c2f0f3a1f2409d8c512a6a303a0d7c96512d606bc662802512d625940d78bfd0056009c65a843d001a071c91b826900e242546a4814d1a86223c67d83bf20ca002c2318541013231b20d7c027004a03a439382e505620abc218925f04be33041348ccb0bc21bf412c83b12b2a29ac9a0922706d61ff40d7813b037631bc2b688211a79332e17382db048a332c0744cc184be10f407482e705b633041228ccba6ba1b1412c83b1054533062f084310dfa09641928a6b24563304665934d198d497e92f80250cb610c421e80e905620abc37582590762515c9ad836b0f3a044489e8bef0b12479292fc43d004e009489e911917ad25964b2896b004e009492f93b32345497e4b2896b24be306c97fc2bf02664b8e02891a2a50705cc08740518006014292fd1bd12cb25ac0138025001a0b9c17282db054a0ba45fe8bc517ae2ef45ef8431057e04cc88c865b0dd62f6c0e395d703b6172c345879d28260d544b28bcd06420bfc9088bf3247e2fdc4478be120fa4bd40fd8163256948fe313935ca2332f1460291f717b543f609d810699270ac415787d302820dca4b5c08701d1066e21885e10d15065e24788708327065c0cd8193149d065e4e3819712d52406207850e81d303a44808c9310b61cac396871b0e4e275487e95a5086e0efc62282e505d20ac415a80250a0e30fc1218c77182e43d436286d70d9631446248c190ca65294208825f09b24464607806d021e57940c680290fde48269218504a2330b9417480f5030a513c2708c37111630ba87ecc45008200941fc90fd21da30642e586530cde547c36a8c4926de30fa861c2b1056a5382636c2b1056a31b45178d3a9fe3071caeb41138226255a649c90101d2324c7f8885b022a165c60c846308d6) (ReplayFast.packedGroup 6 0x57c0158f8704ae0a1414c8f5d1f3a47dc84a8ff71fe6196c8ee8f6a9f1f1c043e3947514293e1e6e28da502be01bc049843d21b2084c89e846504be1b1415183bb0e663694922815e9eeb37146d2815f19b2335c7ba86d70daa1b2c3998ff31fee3dac7bfc3f7228d3dd66d2815f26ba11ac72d80870b2e3c52281c503279d3dae47b8fd49ec3223c0068cb49ebf1ca42f74efb8d7242ec8c045ad8b5a4e3275bd0ed004a172c1e88673091a240271ec41d0d1536960488f15011e371404492a11cb51c5e3948717094134b601b91a2996710044904cb1a2f63c52657c3eb195b2e349164c178ab248b25a9cb6717722d4a5efc1350a192eee3b286d3170d2ee63f98bb516d71fcc5dc4b6796d62ed43f98b6696d7203440a880916d52ee640f8bba8fe7209440887f296cf20344038b668fe7206c5dc43fd85d21cb425b43058b024fba135c3051efe09acaf38f86860b1fcc7ba83fd060a02346d24305860a1fcc7ba83fd0b522f7c71e826b1f0e305c9c48cb3195e00ac03893bb029a3adc9be94f100da04f42788011002e028caa1853307a61d1c3c7872f261a3dac253937687fb09ac7c38bdf1c7a3bec0ae8c1707fa475c6d243fd8fe6023c7ba430597be38f43f98f7504d63e1c6568cb11b4a0ff41824cb184d63e1c5ef8e3d253a3bea656c7f301223dd25efc7f317bd306e358820d07352f6e7ee83f900824c3460c4b7781be285e09381a48fe71fcc6d28c1701c2436c50b47f38fe6022c77d4a158f8e4a3a3f9cc1726750c168ef8f6a84d709ac71e8087010a3bec6d2917b04d638f450a8f8f0112021c77d80ab1f2209ec0428da51eea1164014803101023dac0bf8eb7022a165c3f9426b860a3694045826b1eea305caf0426b84d63dfc60b8cad196202440478efb1b4a04bc2c680e5005644f4019805303f64202182c02b182e32b4658830484d7306c7ba808f1b4a024477d8b7718363dd40478da501223bec072859d089a2f6c60b9389195a32c423d86f70e160a7c0758f911f26049c1358599131200cc8404c1b982e4cec77d808b18352f6e5ed8f751a5a3bec04593b71b4934b65ed885b1ee9336e01290ed07a21d2c2df85ee97b7305c047913d1b492dde1fa90851ed528565ed8a151d6e305c66d8e3d1a5a3bec9668b769a5b02445ed4cdb81122f6e5ed865b1f2210847ba8c17271232cc6578cdb1a5a3dfc9948a53079e3e4c33c86d1280d3d6632f841d00821cd43428d4789020fb2696cd2d1ee9336e5ed8f590cb63e4466d8f6b25ce38f469ec0870075336e5ed8f590cb63e447ba83f91b4a305c9188a1788c638f42cb8a1697b73dd460b8bdb1ed6114466d83f91b4a1a547bf84eb24ea01ac8de8e3c99b72f6c7b58451142a3adc60b9389196632bc66d83ed095e34b47bf84eb24ea01ac0078e3d07a617a42ed92d302364d743dd938710b623bc3628f931df606e40a94d2d982e1a5266dc00d002a49425edcc1719b638f45ed846499b7305c035845924ea13ac7bf931f142d2f6e362907d0a76560412f85f11f22115c35e4a15942a38f47ac9389254e546c7c84b77811e369250aca1517be2ddc7bf9389254e34b25bbcc1727121f4cae7813f21d216742cf8efb1eea3e4c953934b1f21285650a8f5919b6305c9c48f5f010e3bec04480851eea36945ed8b77033a118a699c14b26e92dde094845909ee01b406d81ad0ae615b48e6810f002e02545bb92a7084e533432f848d14a61ff250aca15142d34b6a1b8f90942b28547af81330112255c7ba4a15942a285e0438efa942b3d6466d9389024e34b47bf87d32b9e04fc9858dcd0ae6285c7c989150352206c50a4d2d97be164404293f11b49336e27b806d029a05fc71e8c17271201d497a82691ed64a547c8495389ee01b44a94ccba6524db2661c00d009648e41e94cbbab024d7265cc17326f932a60bf856c993f16948f44c77a2aa11fa62ec7c92759305e62e8c171c7a11247c884471f0e10f47ba843508124e2437b847b0ae616749c94c6f8b464e3262ecc171c7a110c7b5843d1eea0ff460dd1bd1b49305e60b8f8708722f7a3f9c27b0fe6473a60bc0871df602247ba843b1f22305c2cb808504f636948e780e5029a05fca7e8eb698333f749058734982f3dac21b8bdf81123dd25edc8331efd294e2198a52968347bc339477b8e824b6231ac6350ee61dec38b82df0c1d20a65a0882916be20545d44829902620a45b64bbf95c220a457f4b41904a208c4068b62964319742e449e18dae1cca342d2d31fb91556275921d21c2222a23fc42f26a50f9e093945a86d7008c95b80688693156c2aa8426854b17ac01381f08387122406480a481e71d043bb40bb81760314079890d189102ee05d80f326ba031436586d5196e05dc6a240f3817603cc0e1935d018a1b5c36a8cb902ee351a0e1c0c52232314460b86d70386306c3d386710189070e062866701d21c9c38d82b1055e0ec41b5825502821f541b640f3817603a406282b3055e0eec37a80f32232305c60c802702ee30fc36a81c3181e0a9460d825501f607d2152c2b1055e0c8c5a08b21069a19c20e1c0c501d202ec60b8177187e1b544938ccb185e4f6461b40f381e6070c0bb80e918ba249c6658ca88387031407480f3038610f49de8573054a01c4ab4800100564e140458bef275e2f7a152c72d05d2))))) (q (q (q (ReplayFast.packedGroup 6 0x32aa459cbe90e062ff214ac027270a0a54a424289a6e20a2414ecd1d01d2021c05d4289811e4dc43858d4f0e120b6c38d877505ca0ba417387031a96351439086c50e560acc15788b32a720a249af8cc70bdd0a269b887030e161c24459953905ca1c9c3fe82e705b61c8415882af05120a7414a824516fa2ba41b6886319c122ce9b88c05053e4dc43858d4f05ca0ba417382db0e06352c3848d450d8a0acc15788b3043e32dc663c02703da09546708cc72a5522ce9b8870b1a9e1c2416d871b0eea0a641508a9126c62a5a2a7c57b0a9d217607787e681ef217445980f6a6fb008ca564cc78ca6193466353718dee1bac9be86f10d8a1bd468a80bb1a1e32f4691865326324dc43385385804e52b29bec6f712d61bac68a86f10d8a343c65e86530dea4c643388d2326e3328c3d3802702be19bc12a85cb29094d8e4138a8ca6430efc2219320a6c3276c23989f4a69b0ac415a84d909c206fc62f51e9911e00341fb8a39082e198c1e883d3090246e2435c383016e21aa52ec5e923d1296e2af9180943b297450e862b14b549fe5d8927e96fb009c5be534b87161ffa38fc71f09413b7608d8edca19f10940104a71a19e29c40978eaa94e3048c8674a6588620f5a510c1350169186e30d8a6514e9186e5388a1f0c362882538c6230c5229c255dc4a714ad29a6278853094b32aec52c48b7916e29a2104c413041143e62be90f8a683073c397533f882610542b641cd839a07c2760c133026a3b02996c03b1b112ec620b95a0975f46540af4b8588260fba4f0c08313c2057a5c1d54907da114c8554b818eb21d6c41f4a798bc6192253bca7914ee288430f8a2294ef18ac53b4a79944a29ec3108a7896fb1d4c8c58b7d07a12dfe2038429069522de45b8b850c4a2e0a5bec70d0826105c3614ac3829653840a14abb943a18a452e4a6997022df430f8b7e94cb29e430e8a24928f251c5618bb115762eba50cc6cb209d28463d78b408a870e1c19a453f8a7e150c532854d14dd150e2a1854114d114fe5098a110a7e286298bc49729ad4c2e3318426a1a3057426d843d0b2201d486893f6a60b19a4a7d51578b46455a8c1c4e123065202979c58b0f4a520296cc7a522554b360bf91cea56f4cb4231528f8f8e16d2941c44725e5487622190651f22128c210921ca4df13c48f7525f8ee6426c39e868aa4a304bc0d65247a5ea41942a08462a48b456485f84b5090e043a921c7910ff548f6ace86bea46f1ba49aa522788761b3c9fb520fa3da2a9c397874f03e94246035845b2121480620b933ea16b0c54abe48bb8b0210fc45d4bad8e2a42d2598c5c103a12b06598833f16c12afe0b08d6b114a3a8a55ec6310a092aee3108abe928f2aec4a38abd0c362b024a3c6290c462eb23b4c9470ed12aee315861f0c4a2aea8f7c44b084d0fa685f802107d2033425d48ad8dc2226444a88ad0bf61c3c3b44fcb8e663ba41918fcaa3d34be493751e7a5f24d028eec43d22f9472697c867b24e946ee32d845724e946b635f86b9041a18428b2c4310e69455615f8732a27b036c09389c0a26b452423f49ff8bea27fa88cd13f08425052883c15d060943862ce9081889a11ea7ffc099023a02ba7fbc0df12353fd61e181c900153fce13f81e8976b13ec27c91b8929b1214241810c928f4e743704945855e0c3417a4395872a48f2484c8151755241620d841d0f35240e481894d128a153448249039206251c2a089088fe72d9c5da87f316d13fb616f82f101e13f962ed927697b700945ed468588621a127e8c02507f201040344b678fc22d9a50ac433142931ce0138c7286cb0d1c1b2422f832200ea115c22b2375084611782109f3b1b5caae4f9384b2518278cc1912941398e2c8945c9caf046c73142fd89b60bf24dac127136929ae3808a6a82f305e4a6a4b5584ae2d5260bc0cb182d03260648e5698ff03a463f4d15818a34523bfc4432359147e28f877e9d7f01b475f42cba95a0b2a762c0111fa1397e3c884269b9337040294cdf81be135a041c08302be3e7478c8089011e397c9508dc899bb16248b2408399be33740418f9d1e323f946e4802500823e4c2178735091a127c24e859701be049c50b814d123602bc762809500da13c4087802125e24d8c213895308aa32c40ae8e5e9fcb3e7478c80e50b2e020c86d894908c6397c658843b1ffe09ec8e7814d02fe53dc0d24fd98e6a3f747eac74b09413e767ce808b1b913e768de8fe481073f64041933d1e31020e0418f9390663fb2041cfd9010623dc6e440839fb210dc7c9813d1d8a118c99680370106397a7c9cfd9085e10dc23193870ae615f43998cb1010613ac72f8533197615547ff456ba39a15aa7c8c0370fde115c92186b89f0f10f41a74f75887e0d3a7b5c4470822001494f4f5d8b4632c278ac3bf2991396e091844902a2479a6d2c457220d32c66d2815f1eba396c21e8cb12676022c78a4f5d810a32c26e2c3f9008208f42f3911119b33f749ea8413240132c66d2815f1b8a3dac6588f5d1eea3fd46d2815f24c60fdc7f9935124523fda66bc607164132c67c38e5b00d63dd47fa8dc519b2335c658802900623f5422a8f911e2a3e4c109821f1fe60fdc0d385e10dfa19241f691350e8212049454f93a2c237127c8cf87010e396a658cdc51f0e396c0438cb09f0f3dd47fa8dc51b4a) (ReplayFast.packedGroup 6 0xad402e89470bde095424c43c9848a009439582db05d2295402083f90832022c60c80ed255d0b9604780851982309c01282e505d2057c1e48a5500da022c0c28c5f18fe050c47043c9811e330433382451a1e1c6c16d8779010a309c0c7872b05ce1cb4174911f19d2184401b853b074e342465e8653056a01744a388b9078e19bc33986d30c421ebc6918aa90b3e340a02eccc1011e0914687805d046e57942398ca2856b063c395871b154622dc11b85ee848b023c6608243080a0214613802505b60ba415882b5011631fc07689b51fa201a41228ce90052342497a9123148a317a122d1cb253e317c014806d2bc905de0bb824501120f2435187268eef168c23d4727880210a40c7871b0e5a1c9c22690e108f62fbc25080910b4604d424b83cf17a630242f092eb17f91c9e5e2840117e60ff4393877717c11c9e22583ed012200a4393477797e62f1401b80910e4f4a7c5e946a382ee02440bb82450792022417482e50d46063439387770b1a125c09782b1056a338c28584d909c2043c634477785d20b940c689b5130e430c3bb92a1186d1dde94e915d181d1c9e17482e5031a304464495e7190a430c4108c568d471004214818f05b60ba422690e108f6168c07886a30e4e30446968c788e4f4a848428c1e8d471c6c16d87770ae61a8c6088c8500561c9c62b84e127211c9e60882b1056a13dc087814d0ab228e497b8c968d4715cc0c782b1056a03943518c2f18a204bc92881a5029a1c84a40850d2ac2303a390c81f10362802351c0e50ae61a8c3908111022a33c4632472181ca15cc29e92dd136e05444be46a3805614f40c782b1056a04bc02981a5042605340a886490b9617846368b410f4a28bc63843c9811210a40c782e705ca0b6c17482b1056a30fc5fb83c908960fd423d80910ae632343518d3721c234a409780e5034a05340a88a2f18d51a8e94e8c8c87930b6c17382e905ca2fdc67b8091210a32320bbc24510ba25ac6878177194632f40e38be900d61cac39388b3010e31fc49e8c5f22be342422c83c91a0613ac9b6864b04a20c8c0af83250cca42148a28ce88793021c63f811502ee328c45986a307923454481848d22c50f26351808718fe063c1e495031a3a348c3f785050c021c8249ec08718fe06fc684893d120634541e486531a3a24fc03c888f0e4124fe0df8d09239e430c67488c71a0506fe15882b509ee06fa49ec48d19c6340c86189c3029a04448ad4903834e1c82459c25f04f64b0c68e4721a10a33a2341c4db0aee143233bc79d224d0a2604c9316848b1a0c45980930852185c0c7872b0e360b9c39689030c22112c1fa8245002a003c1f68b4b127a0ff2122c18f0e56185c17389030c22112c21483f508f61c8438d82db0ef20a241f690fb07fa154c0139295048a17bc5504289831e1cac30b82e712061844225842907ea11ec390871b0e5a00345a583d3051217bc94a851309410a26395861705ce240c308800d1696063c225842907ea11ec390871b05b61de4459893f05120a5c33b90e12a0e148439382e50ffe063c5a98c511812327494e8d40927f1cac30b82e7120618440068b4b031e112c21483f508f61c84393871b05ca1cb414d8293127e262c3ff85a70941262e0c7842908f61c6c16d86170ef219dc0c782b1055e541c29185212a660d145a98732930f30bc6428bef253a349a49fc71b0852063c396893da1c21282481c71b05b6185c3bc8429031e1cac39382e71206112c1fa8aa307d60fbc23d8287048a0ff400a855318e6155c21385050cc9240e38d82db0c2e1de448182e9116603c40c782e70e5a0abc88f804d21f6262c122942d130e24fc4a0861f1279262e38d82db0c2e1de417480f1031e251c5518987878e11d43f349038c2e063c17382db004e0a541228aa29167024442ec0bb17d246f461346a3a69a136c68446838e360b6c30b8779031e1cac17382e90112021c0748c7f01e22fa40728683177a184420389db13b2187c4eb468397d2185c0c782e705b6009c1228ca3043e261c4c7898d079618944c542958806100417382db004e0f2c12282948cef1cb438d84a088e7199c395871b0c2e173c2f780a888db2d9c5dc8b6e856710ac87042958c2e063c395871b05ce0b6c1fa87790c22251a146c4010bc2190a144c2b3055e009c0f6418f88da0a5468a8c73052a11b40628d150e02348c37e82db0e361dd4172872726e21ff4687872108e6057c12c818f010a22cc14482e7048a328c10f8a9315322a5c351881115160a345464473867a11b40c7806b05121c9c38d82b1055e0a641508089010e0d144318d15007619dc341870108e61f6422a913888e711b40628ce90e0633ea236c295031e0a241e4c087015631fa14ac089031f0a54047818e852b02ec613818f05121b1465e829523ee328a14ac65518ea08dc68a916726f9063e14480bb031e309ca8d8cbc831f063c14a85cb05120f24326920287931c2416d871b0e161dd4172872726e21ff43818d4d08ee2b741e48827102211e45bd43c985322bba0c7c2e70e120b6c12287030e361cac2f7870b0eea0b9439393710ffa1c840c783c926be298c61f43c985b61cb4174847307ea0f2488f885c831f10a438d872b0bde0b9c17282e907a60f5c239846d07ea437c0268b8b0ace43ec03680a9031e240c69b8d3b0b9e)) (q (ReplayFast.packedGroup 6 0x13ac5fb4bbd9afa35d45de849f093a10bc6bd86d517a22f346078d81122a16543b28c091af216845d08b7912961c349788406981f16aca144c099af635d46be8bfd8daa4e8a5decd7d085e35ec36a8bbd0a6616845fbd3a31af12ef62178bd1179a13b42778aa721fa35b252ac11b1779210e4018842884710bc39a849d093e3f7402083f9004a106c21184ef16de2954986872e97e7426c48a896097df0ed464f4be1885e0094202931507a2175c2f2849d232e500429b4bd3826a172408d8d77177b049c04582d89717175434545c9a37a17225bec49d16f7465ca484b6f8ebe1d741f54b579e3a50ea2e4c5c9024e046c16c8b53010e54da5a9c1270236024416c4ae18df6112c1fd93548b93049c08d82d9026a2b847608b530b9209642188b571dbe196c997940d1db61b647704b578d9e1b4476d8aeb1dc12d4e08d8ae1026a3b746338c651d82049c16c811116ae1b5c36586d51dc23b7c76d83b31efe021c7648e11086e118c2b98b5296af046c5708135024e0b642e4c08726ba384200cc42f09da13bc8dc83cf093e106c21091970bfe172400c83ee96a710f4587c02b21b64f9c0384b0b97522eac40d8b6283670964a2b94630cbe509c0d94ae98dd64d6a570c0e1024e046c16c813321b62b82572c60729752b8e8cb849d22924db2570c0871c1610bc5648e130b424ffc5228ae1271e386a570c0871c2d1a1e17082dd031919e633c8687084d2b7656e8ae3100e2b8256ec81110162c2a55fcb0f15ca206c5864aa38fa649fa54cc5cf152f087c549d2fd03b92a3697c91ba951713ac2cf85550a6121ee3c691128ac315845ab422383f6088a1c0c3f7093a4c1a0b3c3810656059c429887a94c710a41e74a5b8cb610b4374925e948b13aca1c4a2f89ee04224ebc64d087a5462461c48d1185270e27b95d487ff01041ff8068936f4ca492749b5814654524c7c13f2669262e25783f2927b11342798426922712bc2d848b987ea498a45bc42d211d182e24e8fe48097012c30583ee8a37116c28d485d8906128216cc2d91d4a22e4755885d1ad64a4c7568405004a0214703843d18b6315c489842f22420f442e5849d2a3e46e4757866326de1bc4751834f116d22e649e8e9d05b23a9487e8ead10ba35ac0428e07087a10c49a884651d5e3a7c0e388b904b23a8415f95d7247e076a45cc93d1d3a3a7c0e3865b05b23a9491588b90b96575c7504987818203b24b5c0d1144124f642e8d6b010a381c16c8ea5087a20cc753893d1d5a3fe4755893f880a233a49ec85d1ad6021470392932452492c7558eaf27c63a8a48ec58308c5240e32990fe91c30ecc420451b8a46146c2969152916f2384a0a485d92063ab445b8eab10ba3a74489832525fe3a8242ec9031d5a10c445b8eab05b23a9462d8c5724461d4c994885c9207240c8de8e0692270b6442e8ea492070b647528903121a3aba481c8b71d56240c8a28ea292070b6447b8ea4916f0b647528c5b18ae240c75193511d5e114c45b8ead0daa5514232846b1c0e10e4882857300d63aa43ce88331d4e13ac8a948b792063a8c16c8ea526a23abc2298c5b18ae196c37588b70c0e48a474e9095043e000c01581dd1c0e172c035925b10b9240e16c930f1d490d9e32d86eb28ad0b6649e83671d460b6422688a51d510b664818eab0e12022470383671d46244c62a8c59282a192c16c8e9e8a3f127c28f445f88523e842de8c1886cf247475683670dee3abc326845f1d3a1c2475586c526310d9e0448e0706ce244e757845f127d0d9e2258c5b18ae023c21483f51ad6240c75591470c0247a44478a390d7242ec35e801514b60d9a481c45f12063a7222fc91d1d5a25ac757844f0dee3a7c32989871d4610a41fa88d9230e022423d8eab0b96381c33786d31d6219cc2d38c6f1d4e3aa426d87af2aa63a8412a891285b3110c86d913301b2039c132826105b24bd48ef845e930f261c4b58eaf0dee113c04484751c0e50548ef8421227e3aa24c3c96b1d5e247475688d91d56023c21483d91d3e194c8c380890b96381c33786d31d6231bc97a8abf1d5125ae46c891d1d5a193475586c712d63a8c1fa9167230d25ae755808927c6381a49fce9d23ee3a7a48ec91d1d5e0224703951b1d3d2476227891d1d56230448e8eab08ea196c2278703085a22f48fd85e10336003c12c828505260f3c324878d0a2a1afc418921e927b023c6b5491da4523a740478d6b1207087c04490d91c0d238622b8ea891731b1436c86910f923ac2032c58f00c922de8d786bd1a86381a459c62121e921764198ea68e8710a420083d28e730284adf472d8cb616bc2db852588ae1b9c89d42a7854e0dec84182c68a2b149428a472b90624d62393c3150ee91c6e1c59180870f0ef4a10838702150b1e39c834d058d1a8e3a08cd082cb06ec0a540b7833202dc0b244998e864982239c74306220b4a066c0cd27550f262408ad6866f0d8419b43a7a486256c34842e58776327a15ac4db0aea1432158c79d0a190abe32a94c6848b08e40f7417782ee0176012818f0e5a0ac4157808f1982017468a843118ea32f4651824514aa3f64036842518be515c48e815e848b32f463a8ca3010a309c6748037077e071c00591f7074e026468e8d09254e317a02eccc1011e0914687871b05b61de40c7872b05ce199c17283c90c22) (q (ReplayFast.packedGroup 6 0x3a7e8fb8f089d3b15049bb4e079ea200ec9738e2c9ae33cec8f08f3e906b49f42b8438b871620d49ac4d6b9f0e3be246ac8f711a9353e7888bbc9a97017c3eb4d3b89da12745794a3f89d64ce24b3cc9b136e3d524a8c1c70ca628fca5248d591aa3bcc4b38f251a96254479088d51de6259c792821f1a76196c37594571e1e015c00194bc92a3235477989671e4a087c69d90fd1e4e1bac21891bd1c4609ec22d90912602015c014808112a2158c7914d4d886248ac574806b04f6116c54a9091151a1e3485692d305e20b7c17584f919e1352e793931d1e012f3e09c919e92cf34ec6a189671e4e4e3c7958ac91e46222c0a68bcf26fe388a5e7cd4311aa34ec4b38f27271e3cac2178ac91e462a2c3e5825d1a7623544b38f271de64e3c795827b0de22f3c97f8f0e979f4e6cab14967809e235469d8d430de23bcc32d827d0bc2066c192924f0f9a03ac78782d51e56038409982bf12ce16545e789b89a8720cc7904d4184be529478045c98cb6116c03584330b92496a69ec6cf26b934ee22e804f1e5234ec04948d5804e31ec02780e908ba03ac41980e11e4210bc8e18d41080e580c46a83d10bba024c24e8d3b1e52116c69e4d41809e117404980270bce258424e91c3085e31ec074806b1a763ca422d91d31a7b147c28d8b7a9a77117401d843b1a7a34ec34a8f209a7b4d4479285cb0bc2547c7934d3b88ba00ec69d890d1e4d34ee9a88f2508761bf47c98f0f0266118c070940925c212342b995f71e5534de042932d1b2934a60f881ef039e1d3c3974633a39a211a114c74f0451081e1038633215906762b98667018a1c043e385db0bd217845c08433232e14c424e92d3033a4ca4a2b83c70bd6165c2e5857d196234a47838ff11df134a61dd8849108a1de43f582e1011648b46948d371fe23e2a69bcd3726a237ca69bd351246223dc7448f97203534a67e193511f8106765c08153076e1fb43bc883e83331b6488a4195a41a43b20c9c193033a06640ca89709a4f1d2c8b8495592aa4f847d08abf192a42e47e84d2389c22d3a68ec48d27a9293e1cf8117149d34568028575200d3426291852106e9325e1fc8c9712a50c3636c8464859f4b7c48f90ca83cf0c340f382ce97ef1274299420f86f20bfc5fb420b8416083c0104d0385d6012c4014cfba302397c3ff4cf7877e429a678c1891779338630e853a916722cc29d4cc3889610a41fa83ed19860faa66ed20b07a5336e07192e099471fc435f4839850e1af218ac38b062a20e41de46238b2a162c7b84307818a328a113d19102bd07f63c4873d246503de18381fd0c4603dc1134cd18eb21d6c4204cc7a23e032c2b64cc18ed61cba65ec421268914be174852e98bf045462f4c0f8282303a111c62b04450b9637a82e4996f0964a064a458b3e291205bc37b016d0abe1df82ae851b1bec1464b8380822e0a5dcc39917712dae40a8b6a995711348ab45d98bb249b251dc5e7147532a62279236993f10ac8c2427d88624cba115c0450455084613e8210907b1cf441e4abf88062afa2b0c4870ac1012e229804a90eb0d1c43a46a1aa461a8264ec4431f210ab6229955681370ab404d4c97882e3d62297c2e10a5d2ee65b38bb896d71b145b54c8d825645422aac59f0aa902ae0c880aa991304c4a44416182c20b62642c1c10b6d08a618682d2844b08a416b8224858f0be41634c79864603fa639c74f05a931c600381da91130c1c4444c5f800e000c62f4a5d88b201ac525c4f5261528c62188a5c846308c4a014a2b808256624fdc9fb067e0d345254a27944e28c45154c6d882e336a635d1f71f6103be17482db01dd31a603684f11fc5319e38c95dc823f138408f8cdc98cb04ec0b9937498bf0544a084c5b896e254c88f4b0d8872556a583c60d089e083610690ad0d7120f641e872690272c1c4098b03101a2bfa409c81310462c32583cb071612203c57e4c59951a10c41e94c57a15648e40f946138c22184c2e187f908ae1afa51cc2791b4908061fb8a3883ff08040ff800a98ab1e3c3ee44cfa17a132c2678af6985f049c7894889911208a2608c0891a79302627b845919512fde40f83a497a7032cae54bcf86d22f3a5e8c68923352f3e2948164866f04141c78336979b0de41d24bcb89d614da5ded2c10101083635c820d0d7d2e2e21885eb0d1d2d4e21883d096170de40fd82ff25692b7632d86e50d711c3e2c9959a8ba7166c36c84668ba3174438785d2958f0bac0c64abf804a462a52acadd157d17262ea909088e714e45d88b8a84b7096c34641b384b657aa08dc43d08cd038e088812702360b642e48b5317a629546b88d7501c606cc3ce87d30f9636046b78d7d0dae43020d9c3b103662b1c1b793b904aa11cc6be8b0b1b021b5c21790e917ed2c765d08ba310362d72585c5ab0e0e2122563c42f07622b1c6c085ab181e1c1c42284ef07220cea563c31f1afa10bc874880521962b1c934947704aa35b4ab88d6e958f35f436b842f21d235e41d887f30de235fc3f18299157d06ce1d882590dfa51dc0d993b881c7172408d8b5314aa35d45e78bcb1ae22f4c09382d9026604446bd8bbd08661f4c9ff8d79076209641ba93b91f1e2ba445081b3219636046bf85830fc60a7c1478b0b03821d945038b6d158e2c7407180d506f207ec1d14bbd9af635d46be86d5177a) (ReplayFast.packedGroup 6 0x10dc7008df70dae4b3c2628e05148a372c906c2bf026602d25bed20d010e2df237cc5e10dfa05dc1dd95b30df2548c9944b7d82ee23dc5be522389e204f4952853696fb178494984371792118c7ba85951ac22df46b4520d810e23dc87a808b1aca243436b842f1eea359c6b48d61111612b4522814d1aa23564ab48d56a40f1f8498052038e9e12825becb7d14a547d64198da0a3a31f1c54551af886e1a546af44618dae11828d3c81f0359466e3f59326a3234cec0615185a67a030a8abc31f2551454622b803700e64bd412f814d0d7a47d48d351478dae160c08d513b863e0254ab045258cb6149289cd2071941449e2e58d1c882b105427991b92629448e21b84631a6e41942a08de8a22b0004aec511388b6146c32c8406a1f714840cd456b997216840b99375019215aa357ccb926a616840b980c90d5d4386051810ea1871fe435f50bd89f20432853d1cd0215423e0428e3e8cb3470c8e985e715c60f5a32bc6590cae07da841c0871c99078615f8ff10c4e078283bc5910185418616e82cc9fb3021c6af411782a20c8c08b80fe9f1f42547c14a4b88ae292a795c4f5084d3ca622c95fe9e4744fc83e853b0b6e097c2f88f218dea41da78ac0851bdd2f8617982ef030a440a482cbe128020cbc2da87eb12093c3e32d924c9e03165c9e74ef989d64952778c59b0b0a4182757c6d727ed3ab604a8c8c9d4f02147204ea3865e46e2703c0072bad35c613d8ea087b71d543ab83da9a8703ac06f89749a83115c9cc9100998b25447df4c9d86ba0a8a42ec5e910b931ee15f80b491ab037c05a470f82621c3a07cc5fd1641030e07c8c7b1e4e03e406186d511aa3624042935d1c4531ee64e80f9198a23546c480851c4610f432d86eb08c64e1c7538f2a86630afc47340c381f223546c480851c4631ec0748f250486327466286f11a863c9c0128405119e10bc8908ef307a217942eb849d0e5e3504a968f2b0aaa1edc83987eb1e46241428288210c0618bc16c883f10820cc429183b7213e030c8d54d4381f23c9446a92931b11331607c8f2901f223546c480851c46546c7804c9d81f2350a64dc2590d19324612f8ca092cf1bac4b348b3804a08dc70f4503865e241207cc0f90a06009404288b3046e324428380f90a0622cc0128085046e324464d9229193a33147c38f4508ae13ac9de8573227d33162838e06993b10dc7fc8e2c993732440748c9d27c6326c6b88e1f198935c69f18f20993b03a460a8e2f1f1e387c4868e2c992310dc7158f871e8632446058f3b25ea4e1c0a6888b1e9d324601b8c9101d23d346058d711c3e32747a54e1f885e095c3a985eb093a4ca434987bb1a5135ae12a9562993b275c78448b38a06021407c88b3193a35ac01b8ea31c3e3a8c2838efc9d473e1c87a8f430d8a34da64ec0f90a0622cc04286eb193a3ab401b8eaf066e34dc7514eaf8cb63e1c9408ef89d5b1bac32d84371d5e43d423186d91c623a9e0ce924e993b10dc71593871939387e19b90fd1e1535ae70e8e2b21fa38b24b3c2590f7a4d6a459c0851166259c87a95811e9a33162838f5092cf3a9c71648b3810a33146b5843701d222cc87a85cb0d8a4f04ac0938712cd35ae01b94c11ae133167178e2b0d9e43d2459cead116647dc9f18f0891673d3478688b321d5140e22e809311aa03e46c88fd9198a360c87e8d93086e01ac78a8463123e140a662d2290a0e364a19bc437038e331207cc0f90de20cdc20280851ad6179c46793150826105ca0a8f8e9c0f302c79e4d6b81f20cdc37880852526381c20282432b16009421b80e91de210bc89083d10b9612748dc8d6b1c3e4e1c7c38d371d463d2432987eb1e1d3f9604a93349c3f10dc70f86531fe24e1c3398e2108c638c43ce857307661fac4224d6b9c3a34dc6b54ef19d5e302c7c38d371e713abe21b86951c4d381e7168f871e8a34de22b843708c615cc88c49038dae3f9219bc8d5066e3612281c57d1b1d0cde46a80f9086e3c54231842f0ae616542be8d971b1e15544458a8b08ae13ac89f8a530a6605343e583371aa6364c0888d8704f651fcab382d882cf0c7c84140f99fb2101446a845d1a6e381c07c88cf02ce20cc75741679c5e387c2818e270d96240c3838e2104aa2bb207cce071d4e00dc2028025077e03a477880f9085e44841e885cb0bca175c24e951f25ea326c786872f038e4aa448395d71f0e1df400580bd02cd381e949845d1c0e3c2a757cf3f0ddb275c78245039c5e389c3768e3081f300dc21b83bf1d5e3bc42818f0d038e194c005825108224bd404a80f9063e13640a69083821e0b62778ceff13ae3bc27f2c58f08cd3f6646a845d1a6e024a322c75d0eb2191278ac4370d2a3632281c64d0d9619c42818f149f271fbc2d74f9189ee56e45174f419cc63d027c7c8331c4d3d660bf82d89e4320cc79f4f1d8866247c95388f9828623e2789d5df1fe13c3e90b94c50a753b862db85689dbb097c6d24eb184161842670cff119c2076a757cf3f1e0a47dc77b4ead9dfe4f8c1354c9d9e9e3e1c7a1865b0dce327219cc79906712df699486f98df2493a28dd1c3085e116c03583d307a2177428d851f16f93aae2f891b09d531f2c5454ea7921a38ba752c7b7254a127400f91490e5e46e48e84ea39f0e3c1a750c75d2a75172632d86fd08b62a549ca85fd0b91)))) (q (q (ReplayFast.packedGroup 6 0x144405984c500020f8265dc1770862196c05d83d90dd632dc12c935b11ee39f43ce8431026a44ac73a92a71c1e2df62c59480944b3bd495e8eb28cef19dc3454a1f825e458a50ccba108ea2e1a3ffc06d25aa109a312ca23143e18945124107a54e1ffc0be8ff3002e041a47bca95010e1d746a6475585d642b485d46598bd622da2b5c6d51431155603586f108b61962283c6d920d102ee47b80ba84db37f44eb8db6817709b4283842f0176155401b8f75086e0f6487a890d0dae38147c3933b256e37dc0618d7f148a15aa136c3d908ba09b47ba85070d4e02ec2aa8cbb1c01141e05d85551eea43d4ac08c0b1bdd02ee21b84630ae61d5487a86d70d8a141c13691132386155403780bb004e3dd488c8b7d20fa14ec5fa8df91be6097c2f885e723a614148cd8960a22710dc231857321ea1b142aa8f7522322df46058de88eab10dc231857304da48a47ba87551bda155497a814d16fa41946fa84a309d646a23aacc0b0aab3dd48898555252e24346b345558eaa444c13680271eea10dc1ec91af21ea118c28386d71ac635a42f389610aaa15f46b051af8eaa444c0bb826d1eea0f64035845b21ea141c362865917f211748c24659885e05dc01382390bce4ccc32c51139eea0f6422e826d235e1a9c6b2911307b211741368f750d4e3044700511380d63dd41ec845d04da1a9c600842f02ee444a353d1c302ee17ac8db8f2b04ae08e437e86a723f546be7ba843708c646bc2c48deca35f10dc2318f75235e49846af51af886e3dd41ec931f0186021c8d7425b8bd6096a94bc43707b249fe0439190a4c3021c22e83d9018600ec2c2859b24c237ba93ec5ab02e949b636b952a9eeb10dc1ec8f74a4ab04d4a9f5247825e04b47f7425b8fa6096a8a7c433229d483e278842f004e095409f95730fbe042c2ee801f01460cbc90751d189d610bc03692b318ee2bca8c2c06b085e444e0139112a247115c2758a3f0b3e1f2c3af9152a21b13dc8dd417582f20eeca918a3f111652bc0ba87712b0650643018f209e1f10cc3738f0ea11f470c013896129764c9a4dbc6e7136d3f163d480829f1304ec197810a9e5712743a94f1589d6332a753c0112789337e32f8f2a891f125424788a2890f121c25a47678db244323b1c49719bd07de3b3876303ed26de21987c71e1e16ac2f485db078e4a5a361c48d1fed1abe22b857108421b0a19bd585111509b619b930f04d90cde41986af1e2a196c37589b725023a9c19b843707b2368c7bac08b23213c564db8ea70d5e09b49f18037066e10dc7c192b704da4f8c19b8f8b086e0f6475d91911d734ffc2b5c13d0ad524ae191892a8d5f3a9c13689b727c600dc19b843707b23c542838f811f121abc95b8eb88d5f10bc03686af23213c5619b826d0a0e3e52753cf87136d2df621b9246936f0cdc136843707b22df4564912309d6141c7538433136e1be484884650db247447214ea7a11e369a4dbd35104d91be67538da8866f09b4939883304da0f6437c8337136e49b40458d3790b6030a4dbc9b70862196c1ec933d21ea3dd406186d91a6e021c7438e7f0a4a32dc953825f1cb2092c7084d379c9202146d949b7936e4f8c93e49b7886e4d3c78a43378df209b41ec89b7066e49548c243379f0e00dc19b86eb086e43d42318d370db233247e25255936e10dc87a84630db23324043808b1ad133263758431033a3c3a4dbc3d9230a43d436286cf0db2495401b83371f0e43f4062843708c63f3c7e18cc9136d495687a86d90d9e1b1487e80c5086e118c7ba8087189a3a6c4db8e8c907f021c6b343b9893a4b4c3f5883f108a0ee43bc46f984da43f41ec9255006e0cdc37c8db8a4ab0f648c2826d0116495293ec037066e3efa936c037066e36ca930cdf128a637a278acf151d09495687e924d810e35928facb570a71047604c811d0165446622b91189d4b16ac217813d09e2224429b8c0f1d493a7674e92f484db4cf413651239c7602146d14b7d9c7202146d0426d84da2df447b83d90186448c04591f4a2470f640618f87224613ac2d0913f1976115c0458da8a247022c6d14b7d87b2030c136808b11ee021c6aa426d84da2df499e883307b2030c04588f725ea43d465d86c5224637ba91fc1ad01a246aa7ecc31f2531353e2c786d702352df613688f70eab1d54419808507b24cf47ec80c28eab20cc3aa48958c5e1e74420475587b2357c37cd33d0db7022c06145fb88b208cc1208d4e8b731e742884541810e030a136c26d07b2461217dc7f50d7d09b62a08667086e0efc23184650df200dc65d853b20ca41f497a82ab0eaa080c05f83830b2a1b6c44c8897112a21bc42f85b90bf609b40e490eb05f6077a37cc43708ca1b1423185410df22df2918ce950da23a4a5bec1770afa16540438c431d123a544dbc19d136e294a2a0c6f911ee10dc23184650d8a2df497a90652b0215040458dfd1a6e37ca5bec43708c611941ec8b7d010e358a5bec573085e0214748890d0dae15f47498e951d1213ac4458555148a12b4299814d1cba3854088956721051be65be923111ee4a4c37e843708c611942b995810df24bd48328541246e34dc2ca8df8a46f1654702523196fa10bc01b843708c6119404588f70d8a560497a90650a8248c469b8df52a5a4b3c2628df9256e48346bc8cb1246713c46075231885e) (q (ReplayFast.packedGroup 6 0x47e733811f1c1926de809811f1d951b9e77486e702421cca373cee92396416a07fc2bf026603fa1dccf0f0dce26dc2d587c70bd20ee45a9467788ae10c432d86e70fde083433b8a649217196c9ca843124ea2a344854a15887210f473449dba83651da4dac76513b508fe09c81231c15079e11f81e7250e2992495ce13056a392a485c4f314ca2b343454907838e0afc78948eb892a065a471c43105aa1d3c2f493be91330afca4d95d690b31aec25a84ed0a711f0637387c917dd1e8e2e58a7287c3355c6a88d551ab20ad60e38148844b204453e41498646570c9d440ff98e202ca053d2290cb61bac07f9457014e041e12c827c81ff052405380ff00da05dc37580bb0cb6089415a84312526066c1f0827b08b62a548488ea126021e342fe84f9239a1cbc3e0814b020d0f861f08e24856b08940a480a701fe02ec043843125264a9ca948d5c844b052407f80bb02be04cc053865b0dd6066c3ce8431254e4a4c05d82251a5a377a112c0bb114a07f615a8ddc829303fc036865b086613c4213843521224d4c05d815f029208940fe8e751c4a38dc25380df222a0f720fec037017632ec0fe929f1dea3c0c15f81c71fe249c40ed4225829210cc07f84f1212202ec1128e2525260f868428d5c844b00dc07f806d0cb610cc2788427086a1bac2f0819b1e1e4bd483e814d04be0f7c2f88505059e524c087852d002229920f0c4f107a60f3c008852d2549052621980ff09e2424432d806d26a602ec0af86eb03c2052409980bb1cea13c409e8a1502da10cc1ec84bb24be23dc2538a6683c303fc21984f12122196c03693530176052473a88a5252635720a4c03709e204f450a806d0cb610cc21384350dd64bd483e814d04be53c4167920881ff02ec07f8149014e078416c82251c1e02148428d74844b1bac4da41e18dd602ec32d80871c1e4a049498d75114a3b420a4c0bb01fe3acc0bb86eb0cb6052416c83e11c1e02142e48d7524e63b4a0a4c0bb01fe1bac32d8ce1010e3a7470740ff83c2029c76082251132115c0a486170176057c37586670d2e1e8c42c827b010a4c045d980ff1eae3c0c8a18db08f4702ec1df8037255a1e8c77a489988ae02ec0af86eb0cb6021ca0a88599ce6242c723422583c23b040a480a70dd61a5c4838a3d04f6116c0429301010e2ecc30b80bb02be199c11280ff864653e407f8a4914520e0c36e8293112e286c42f81fb04e1089605d8f03210a36c20f0c65b086633c49a984eb08ae02ec0af86eb044a04840f08143194a23944738285052e4c0447690d3067e23aa0f0c17906664d4c007806b0176057c0908e9d1c6e39dc723809903c224aa112c65b086633c49a9806b09d602ec0af86eb0cce1a5c30b8f75232a050c78e8ca50dba024c4738899009e090c42c88e3057e08927baccf10cb610cc9a9806b0176057c37581211d3a38dc72380990646071cae181009d3b110c8a84cf182ee0f646788a3d1a9b1bac13d845b260210cc848806b0cb61314787868b19f614641cb8a65001a07a2678c1770b9228f2670c0bb010e28f476891df1c1d28f605d815f19c2241e01b80bb02be0efc09091cb147a241c7b94ce19cea478c7234ca588660b543a787cd0a7105860ae8160947b3ebc4108ebc944b00dc92b471b88361c6c35f48f79cee1d9473e479f8b261e7c2864357857e0d5a3c0c0cd09750bf60e394bd02bd092622d814d00fa481c2a840a78176029c81482491bba48a49398f708493029c05d80851ce61bac32d824901163cb2124c03701764a7c940902684333acc92b8f7282c7101c5a940a7814e00dc05d83bf2452058c10c826b1da602649988fb08433029c91488f70862092422b821914490926375865b2829058e47b80a7245210c401b844301760efc9538a25032204d403882ab20fa0864688826b2062058c46382fd02be0afcad382491f610bf632d8259196e2ba417e903c843341f401b83bf0556110c09a8071032202ec51e8163118e08649398beb0f02057c15f95a71b6209260e382492a22076a3c0c65b04b232dc5748de705fb1e74895421985fa231c2218037026a01c40b184db20fa0e0c1df82ab0176367c65290890a763a7411082190be614349c0886d0e6e1e044514a3d8176377c9398f72944b00dc05d8a25147a32ee798929f206128f605d92732b2d28966ef929f1b1523de04588f683fb3dcc0fe8fae91ef029c91486eb006e02ec1df88f7144a1e8c4dac65b07c34a041f048f7814e05dc01b844300e20534af38431254e02ec685907d04be0094375865b0a7650542f8841b0a0a23dc0a590a691ef10c4953865b04b232dc4b3922b2442432c96985db13690f8601b80bb253e4ab476841fd857e071c67040a78cb602ec1df83d9086205dc0fe8e770dd648a447b80852122131413582591bc213643458fb1006249543ce81c7014e143a0fed22907c207f405d8e3724e635720fec3e124521bac05d8cbb02be04e40bb84310cb60f6422d88f704f6424498084d9098a1a2c3ce81fd0a1e1234532800d010e02040a58293072e158c31291810f820b54acb9273147a36c43138ff0898b1bac22d827b0cb64e542188a9500d62a343ff8755215a0bc416f808719e10f8691486eb1976196c05d815f010a38dc012813908620afc72381c71fe2076c2e5861d14ca1a2c246879d241a) (ReplayFast.packedGroup 6 0x2b7429783f30fea41b4ac184af21ae190407c876e848f13ac229891f18d210cc32d8247087a00ac9ae93bd276e01c42b9825f029a15b429286bd0ad2473492f83e5128224944118fca848f38547268e5d0242092c191825f2b5614949c38e9483330d9c6588c690332087c86c892a8333199c34b8199087a00ac9ae93b721b2436c038825f03f6086c8ed8d391a6a21ac4b241999ec23a2208fc4530cb61bac9ca843300d62a54848860709da49dc2f4925a80cb01840538065033236746d08247023e368a123c431047e091a08fc11f048f302c6aa419980ca20cc0cc91bd1c71066603288330332021c4a48ef6833320cc0328f7d014e3d9c037824728a6021c7c281991ded01960308065106609241868ac91bd10c361a28431047e357c21e8349061a37c21a4c65b242235dc2928cb71b66097c1258dc2847f1bac229823e868b3d846f54249959220cc0328249005642541a293bd1ec2196c21892111db64a842ca8f3b20a214943e08fbb04be092c7f543459ec24112124c83304920192198d1452089092632d824704920d1419884312422165c70885951c4e3a1c3e085251cb2568c72443459cfe021c87c4249843e185c229865b0dd64e5433380c504920cc421883451d0e497c36c876512b22b14546829324550d162928e4904be051a198c6eb08a6196c035827b239e4c042b19274849339fc04391611e71091e375845308623d847409045047f09ec84891cf0ac64c02113c56507e5051e0e3923508c5047e26d857708721bac13d80b98492473a032c0b9014e019432d845b0dd609ec35f8cf500d6199c062843124ea2b24808811f010e514c546834909e63b24061901924561f3c2cd8fd3028e0a5c52740b980ca089c11f865b08b61bac03580b9010e030c2c8812f03cf49d40cd84d9056102e613d8667018a029c05c858f03cd08fe30b8667018a079c2c8854083cf1bac22d806b0cb610c493a84c509b2079c34542278872021c98f80c283cf1e745ef40b9a0361494811406580c2029c03288331ba2399c93390130dd600ac21e8ec919e633bc32d91fb033609643ce8fa51fa6153c12581210646436c231805706a602e42ca93a680cb2b24053811f08624a9c50a869480c302140f3806500c231a411f808b044d079e030866703ce091c183885c848f01841b381e7047e057c030891f00ca31a404588e302860cc20f3c06106ce01940308c6908660104045873507f212748ea814320de079a113c367175d0186113823f00ca4dbc229865b00c2343c689902908621cd4485848d1da606c62708a1e80c3091c030805d12cd018603284310e6a0fe49b7808b0362051c0f394050dd6018450e41e7847e057c032845307f22dbc02091d508623f742ed8735004a3f440f382930536017457483450f1e349a123c06508a6196c1234a3d857e125c396c0df144112f6097815d088e12f4671424780da010421895e5048e49d2113c08b047e3cb463f8c8300ca114c020865b08621cd47ee83f9121612342ed91d512ce089c16c8d2709c2142c287858b0f3a15d479b8f2f0a4a1fbc52584f528161e6a123cfdd07f22dbc96a423f847e0d9c1238065047e31a4219808b0e5a387416c8e210e6a3f74090848d0b9622624dbc12123952176032845318d2022c42e424790b6091a396c08b00ca08fc33380c512ce049c396485d89d62f8421987351fba127c24e85db0e5e1eec3fa86eb15d20a14980472d98d2108c3968fe2848f091c032823f18d2022c1b380e3123e31a4396c3f9028623ba123c065047e31a404582d926de091c7a1816123b1091e032823f18d2022c16c80e30866472c9de87671fba06747a4423f8cce0314032808b048e08fc4b3872c847f0194123885d0cce0314229808b0cb63054713890b004a0fe44b3823f028e23bc62c42478cce0314032808b12ce091a49ccca30461217642d89388e5b199c06285970e591ed68e68d328e5b114c020865b0862009439a8fdd07f2254c2ed91d516de06c40a38d2718b223d42db872d0f6a0a14574424790ba091c4db4a1b8ae6211249cc667018a259c0328a1b087a199c06284530116196c34a8c8708623f741fc890b151a06c449c4a1b8116302c5648f3892cf0194229804108621cd47ee83f90bb647545b789671a4d2176229865b08621cd47ee885d24e926de22980410862009439a83f9221247542e283e921723f4414f83f90cce0314229865b272a242c49cc14711dd242e21887ff1fb9239e09483048cef057450b4065a526019208fc06d221a4042032c08b014e28f408f836704b201947638f1f200a048c2c684e10a1a1e742e9c43115d10196061885b1cd638347338ac90246138403280251cd219dc738411f947a022c053811f1cca057c7638fa3022e3c7a2a7cec91fa6045c7d2411f8116030c0538a3d1436049c0a1817708620094471811f0a9e28548c8454f8dd6196c48f88e511ce0a1414b8da524be24e48aa411f824e1bac32d811f136e10f42a785d308ae242c47288e7050a36948aa4a3d947a0d9c036808b014e292478f90050b1a4e44af384d92376401a524c0c306ce029c32d8431242228542a7cf1908c512f625e854e947b029c045865b147a399478f953d086248448839006947b022c06180a70cb610c49088a15267528a62e58ff0943738d47b2885b1de5))) (q (ReplayFast.packedGroup 6 0x20043fd82dd0e2a1dd2372c9150ea51a562098e3c84ff116c13f90c28d1f51cca7542c1a9860b0232bc41b1df5189626f879e8c47108438d461f8b1a1d8a20ac4f50829184e63a88b28b933bc4a2f459ba48e51c215ac81f056906663ad81988b071d7c693457b94b6006a297c4510a5d13ce27992ca847f198c11f45698dea543221bc43714290b3e86982ce82a733440a945658c3e22b22b1c5bd160d0a9e17c82a68a9f0bac309401987ee006222fc45f27c1150638c8aca899704e428644c5803a07ca236d2031d4d102e0618f1e840f081c41c43b984ae1a321cbc4b50fcd0e4e530899c813b02741c983972b8a3cba04ec09d2c1a3cda1cbc5870af23cb21c9c59b1cc6160c79c4373914224b40f74353974a2e8c4058b5c86930ec41b683910f2a0ec44ed434591f623c426688c8861b21247c98840860f0044a4f42fd83860082160d1cd285e0cca15ccb1d05722e9c4128b608573207c40e881916bd0ad6404881d16c509264fd8a3514820d0c51b424796022b3c1a38ad8847f13d4a59421d82fa3fca10cc75f28b107f60f38ac1168d079e0f3834d068e2cfa0f3cb1f06862c8a0ddc48107e506e61cb83930d7d06663a390c6824b497408441239052428c5d0881116b9047e312811f0c56538a08fca7b0c4e29d2083c8fb11e6131c46440f996ce11b43f98b6b10322db2053cacf16020d3456f401ba452006a04ed04b1e8101961b9837106164312030c7990669006e00d8065014e3d9404e8c691d6601846cf8667060e1bac08f83671c6e057c7ab802b024253e41248218813b027400d80651ee2029c7b28453194e199c183865b04b210c49158cb715d21ffc7bd879d1d66048c27086230a1902e61cb9358813b006c0328f7102be01846cf809d237a38da04ec065003604e40308d9f014e3d94023827b010e07a477a814d19123deca29915b1ee5006e0538065003601846e78ce9013a02e42e491bd1cc902e6032801b013a018405c8107014e373c73280a7200a057c09c80f91d8e196c372819b0f3a460c86d40f98cb61b940cd879d0862029c802815f027248448038d15126502e600d8065013a029c80280871e3e04bc372845b00d6196c2c681e6813b0194030801b0dd6029c6e79009043e196c218809d02be096434785cb21d63e8a04ec0a71f46071c6e79009043e52f200dcf61013a0d9c05c806502be0274634845300c2196c3758177272a006c09280f9043e35746ba89b71bbd0496032809d18d2057c05c8453024a196c375939502ee006c0af812105fa391c8e58fae824b52fc75e40f99bc239dc76993bb206102e604e8177023d027e3d48b7c813b019403080f91bba02e46ae84311bc2114c32d86eb272a05dc0cc8ddf242235d4091823f0b962a340fe8217043a36c40e381df013a057c12c8c5d11ca245c6f3925f012606ec0dc862b177d02766d881c71aea2f9c5f582c122d604941258251013a027c1328656847f048c5f38beb0dd6196c915868b04b236c43ce815f024a092ca0983232902045c04e826105720d4c2c590b083fb172c8758db0833337740cc95af1ae906662188ddd08a6196c375939502ee1ffc915868b04b21e740af813903f902e621886eb08a6196c035804704f6424411f808703d24c0426c8ddf1b1605341cb8cfb025e15ec65b850d02be522c6d880b90686071c205825081f3019407c8431043e425400181dd03b6172c91582592a4903e681480f91cee00ac218845321b60664769812324ae40c495091831e621e741728ae9207a09643d4815e833310c432d86eb272a05dc03687ff254e49d4915868b2062136412c879d02be04e428684cb10a903e6218827b010e08fc8e78f3120620534097915a80cb01840538667018a019407c81991b3a091c2e491bd1c69091e05380f9033201941358667018a091c71a935d277a1b646648f6e8493097c1a441999ec2019407c819918d201846b68bd90cce03141b3811f1b363554090801b2396368a0ccc0f900ca114c32d86eb272a199c062811f04d6006c0cc935d277a1b646648ac91f1906661358c690cce03147048e3b22be2c3470e82491c8503e60328667018a03e40cc82b50b92029c03086e50cb6356c21e819b0f8e4e1c6ed42b580c203e4053819900ca0d9c6df8daf1baa0ad4a328463199251e215ac4330cb6247c908806b1ae6356c125935d04be1b642928dda80370d9c375865b003506667b0819900ca03e433380c500c21bac1b3830d15920ad2186c4530cb64e5400dc91f09d60d141a4801b281617a42ed830d0f7652ca15acd611be610f423284630db233246fc42499e1e17a42ed83b9232e003c7f1419980ca199c062811e81f32b2405380650332092433380c50b921b9433380c50cb60ad422b891f272a003c00e819b0bc21f343dd896101f24c9a15ad1bd1cd10926564819900ca10cc33380c5014e196c1b382470492484415a821f212a43640018e451caa052470642b5814e3ea47eb82b51d95092673492672035091e035891f1a9906660328ac90cce031408f86eb03320d142e58667018a066448f8015003a09241b386eb152e091a1a4c345123e006c229865b272a4c0435e87f50c0e17a41864345923e007400d84530cb64e54219868b0f9a1eec66b830d89d61cbc257849d09150926229865b0dd64e548ed860104f2) (q (ReplayFast.packedGroup 6 0x287e00b83f2942b4f3c6b249fb999a36e24f1c48d2481276e6b195191b6d259e5b789328f331e5c3cc431d85260a5c18e4933886217a4499496587ee3e5c0658d490c0a51cc0d386fd12b212041208f11096d25661fb81a70bc2253e3bd864880c30cd43cb8060928334f474f826a926b10ec9a78e90915305cc45447138dfa0fdc21881a7196a178412c8713001a56546a387ce92674a2c3ff474f805e00b41bd92da8c8b0a4c34645d984be52947d542459476105c2ec85e704720fdc3228ffd08260954122916921520fb43a7917091531694228870707ee13dc9bd93670ada12cc257906d0fda46e432488a90c850ab649982ac925f194c899825f237e24ba156c45307ee2dbc15649338de2115c1fb82010c022dbc25984af23d21ae485d87f520da46e432147399f12028c8f6825509ee04ec39c8ce4925f1bd489c42ad8de20fdc7bf82ac92071b5488547f38b1e1e943f98902925b1bc41fb86010bce08e4321492b9cde006c73649259c5a006c717491d89b63daa113c6f10c02089c282490b8f4250cc1e183c110f91e663cc8426921310bc52243c9885e48ca1dac3f900824424aa483c90769215e21c885690870c8c70b42cd85aa505c166830b0e2a210a480c2bf026602b247dcee710424162479d1731cb10dae202823d0bce3ff432492690d460daa478c13523c922ce09a87a5120253ba456c0bb1ccd0bf61f693e505f922a62ff8cc0914310bc49a89608f3f10c4012929307f21cd47ee80410bd21284240879f083e0fb244cd3df0c1a1c5c1eb4857887a567a42ac0e5142d20f60ae8b76905310bc2d5813d22f205b43db84b723720fc63ae83f0904f107c2de91088c67354c0aa8d5087ff08f41ff45438a8618ca173c2e905ce278a412c2b71fd1206622994b6902f0384409c0df1b251c7e2bb85851e791c4e389871e901f46f4722480d9ac6173c6aa42ada3d20ab23ecc4c716e91e7e020848509022e0c01043b588261cd2026c04d00410ad69d783b50b56548c15a436fa4760dba0b8c7191ebd04ee0b8832d02751e3e07089f28edf109c60d83f2825304a483c47278f3a45e2343c68721cd1c6e0998898845310141148fd10dca42e45159549082618bc98a46e5804a1cd41ea841323d64422114c041080a18ec31c8b85262901a6187822900d11a2607589f28ba34d2424692e08af34524572436387ee18042298cad04010d5e854858286a7381caec42b58f96470c013842f076a303c97485ab09de13b48cb884923da073c148d423214a07ca111c17704ae470c37241d98afe0ad4407835306ae1f34192815f0036201441385e12526185c333836304ae0b542bc87e3174a2e6c59986891752048c148828315722c6c0ec822310ae1742344d43f210e2d8c16e833f11522d222bcc8051bca3de407082bf13722ccc596892f101a2cba1b1c2b5101e0d4c1ab87cd064a05dc00d880508620d8c3f1881686c7057c218801b1a421b9457e91930f3d0d5e0bb85e103361a34a2a93290eb24ccc2bf829105710ad640290f1101e0d4c1ab87e30036201441385e1056a2e6c4a7857904b2095c0af868905220d8c55c8b3303b23dc47f08f568d1320140918b630e7a505c3ec8b330f1e0cfc5a44579901e006c40283570fc610c440b43578036579c81642b596aa1a3412c815f06ae1f8c5d28b9b17560ad440c87a905222ea47b88ab9282e0764599435780360d5c81643a78fc620921abc2592b52057a1a9c01b100a0d4c4ad880f0af20d5c3f1857f0fa6057c00d880512b620a436683a71e620e7c344885516c50e9e0bb876f010e22821abc57f0fa6057c3ce801b074e3cd41cf812d0e36095c1ab8f788e37204c41e8ade8dcb10c42f58f2b25110e9e1d3883d10a915e600d88050dca1f8c2bc86cd0e4d15e637287e3003620141a9895b101e40a42bc871a914339dc635826a8e37253c7f08fb08dcb006c402835312b6203c816871b09b622b400d902d0f3a1b9459c8f348dcb0e9c41e8812874f006c81d880502461b94864808b1ef22a7410f8de486a7006c1a987e3074e20962bf8828874f0e9c1a98177101e10c4402801b0d9a344c41243a786a61f8c402801b074e1c9e8788828874f0d4c3f1880f00361b3481484db0af222b42188805074e1a3415a8bab0bd220643938ba886a722842bf801b06a62bf2450c01b101e34840bb8431100a2284412c8b326522454348857f0572223441248b388624aaca2a48a1901e006c816871b09b62284456c2590996057a450c431100a006c1d3868d056a17a4393881290d700640d38455199521767b682bf1fb5215614b88128d13201437288a1219220f41358a9d164607645ad868915bd20e62f4868a905320145d2888d12b620a21a9c805052e0d4c414c6eb0571209e921895b0335209614b82b5856a24245b047c184b21f0240bc3a716051e4e92187fb0f26109a408c5b52add1e7e40283a70f3e2b3a407c43912391fce204850c8f830e9c584479f859a505c18588288f2b4e8c9e5935d1d19132e3d484ca899f4a2c9354393899e0e4a3bacba5151215345c941239052048c3ba8827102e2eda3bac12310522da44078b64827704ec085476f8fa6095c2f58753093a022c9178981236e1d8e171937304311c6e81685792069089653d822514a10ee62f583b880c301848a083328dd7) (ReplayFast.packedGroup 6 0x10bc12c87d3028247d20c5c027046a387a0c1c22b085e51cc22a806b010e13ac9b6818b19be1974994839d14a605340c1817f06521ff48e3857308c61024556885505b1062e22a806b09d64db4043804705a60f94831859701ca03ac50b846b029a141c8e7859f22c2306c0c543e5951e0b4e04382d31ea10ca62758328873b115403584eb26da51cc023849b239e0a1460d83f3095e28c44c04329895e156493b87cd0a610b4e9a88f4a845710bca39845500d60fdc264801910d635247cb936d0bfe08ac33287250e2a1e343cb84b705c2032c16991cf05160a141b6886301050bf64ef89ab0d3e2762115c45500d651cc00c936d07ee35242ff86051f2e21ac043842f0966038407586650f1a1e44152822b1ea241a42cb846b13ba20244ef422b81c208aa152c7070b3e427c350422b8876277c354807d13561a7c2324113848a05dc1ce8113010e2434115894929464162115cf4717fa3d32089c66708aa011c03584eb26da044c01382a5030205fc17e822b07e642ac2e18329004108ae0bf91c3004e13ac043842f28e61154023806b095e15641f281c30c8608aca7383c71e222deca158142854b044c486884d08aa01ac275936d0c96021c333842f28e6011c24d91cf04e609dc1458285183614bc1f982f50a0203ac152920f024e01840878095104a0c1a152d1c3004e13ac9b6842f0386539c332878d0f220a943b994df01f2050c0938a7720cd14062808f4c8227115403584eb26da021c48687130f2a05340bf94a302251e563258455008e126c8e7869b04be0a1460d8fc90a031b54280866e8227044c77347139dfe43f47a646d9a802050a321c42f154e1e34298439d82ee0e741fb8d490bfe1154035947300324db47cb84c90cce10bc33287250e2a1e343cb84b705c2032c16991cf05160a141b68863159232c21cec177010e1154a39801907ee35242ff86051f2e132425980eb121a01ac9b686670cca1e44217878d0e2a01bc1ce85730a622f2c2468111106d0e7629e817708d61b1436b82a51eaa3f3c7cc80db22f6051c4ef802f0fd10a9684f8152848b05dc12282a5010e51ac56242a5a8e61154023806b010e1b64426839d0c86009c2188cdf05491b66043839d0db23cfc7c18943209d1b660438a8f08764d3c79d439d810e0e74321d05308764cec79e42a584ae1d4c2f582a51a5242ac4c5439d87ee1bf47cb896512b20a1c8e74245921a34bc695806f02ee021c79f859701ca190c7c18fbf0ca645ec2358003005e00b42b5825125de09141bf8fef0b362ac41ce81ac8c87021c79f8d2f1a5601bc8bd9161005e00b410d8cc4869320cc22e83490c8646f436c80bb1cde39b43538e3526a239ac19292ff1ca91b668de80bb0f29190ea2480bb202e399c6668fa486930d24419845d02ee114432191bd0e26210c36c8c4d1d2e3a4c3d88e4112a2088c49286c522391b66421843b126a1194231819d0db1210e275845107ee13245b78a671d2e393c71f843b2676119471688fb121222a493c884301051c4e2288e851d0610ec3898ac108c91c4e724843107ee28ec65a87130dfa38e40068e59038e0fb415f922512b1254627585a122021d8a321d1bd0c862544264890d1d26312c6238e5101c20154001802f005a4bbc954914d06fe08845584951921a311c6258e411ca203848d18059005e00b410d8950943f12bc50f84f294e724241dd950a94cf10bc65a81a7001e4ca4213494182e653c23b1c0271c3e0a7c111434990660d2405d8763237a1e564868e6e8ec702ec3b18ac91cd11d8e3ca87630176117480e901f0d4e3da48fb8fa68f2b02ec5649010869320cc0bb8349237a1d8c4868e8c8ec7215c1a74643921a3a121a4c7950c861d8c1a443f18ebe0fc2283c6cf0a0d1d8e22e86c51282215c3b184630b2a15f482f476388ba1b144a0842f10ae1f2c1d98cd10ec600646078a9c92830964a2b9463083a29cc551814101250d261a48ac9208d0d2638986c510ae118c12c845d0ae643e487883b10f9221244229423069123ee74b86d11d31190e3ca8a9710ae190c23191bd17291d8e42b846314ce1b3c2be905c8dcf3a5c3678e908c871b1437383f7034e178453d849f093a1eec3218ab88dcf1b143b1885715b21b9c36c476384ae17ac11183b9245e1d8a373c02b159e118c2b9957500e205344a088fb0dce04f4a78835b161d25064a085c891f710bc8bc86e68db348c436786d91d351b9e01590950dce502447d4ad9833a118a567d5d304d52ae69178b6f130129ce5399328952f215c54b843110ae2ae451d84630afa41247be8e7f23ee3ee255cc85715722b1687c846295732b0422e8ab921e20eec01586c5276e436412f82130546095c56286cf1f1d2b167dd8269209d2b0674286cf1d012ae642b8462953b038486d933b1c592a5e8298a959d0633347de419d8ae61f1c380819d249e2e0499495f68c870a4c99991c50c850866349942504324a2a267c7bb099d29ee2f081a707ee066c34a8b6f265129d62be85971e8929ce1e38b6e8e3f1c7c8234a678afa415a165d1ed0595298659880208317062c4f84a5b9836533a528d0bf096e13e40844a4f84be053489c490b8f56242a524c0bb1bb12916af38d8e9027364c4098a1694834c1448e4a37a3ee36da51ad1f71b6928ae65b8a6b0bd24a2a319c1610c65)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x359487e8d54828f0cc421e845d0036051c0c5834f1be9062e15681472a8a10f41a78df2828f0ab40a3845d0036044c199819d03164d720cecdb71bf637fc6e3865324d9051e22e801b033a051caa28f871be9051e0ce845308ba006c2178df317f2051c2d588211af601b42789179112247043e1866115c5067622e801b033a55146d38db926ba062c48489070105067622e801b1b6e051c256888b121235ec071814d18f2371a0c5c6d52b79051e6fd952d1bfd004e0bb883300a20cc4009826d03160a94a398763036636540ce86f91b76037c0a391f3142d06cea39806b10d610ec0d9806b28e621ac22a842f09d60e7466f936d265219745298329200632f2152c26d054a0f946b1418b810e062a0d9c43b08c64d442be8df2831709b42178bc90692009c8e182570bd63cac0c5928b03660b4434981f50f764d021a4c26d054a358c6b386cf06920f869d18d6086932f2421785a127fe0f844a9932911210a9621783f70992178419286fd14f607841f0426d84da0a94700843b09210a96136845d054a0d2436a890d223a36521f2d3511acd0a9613684c907ca0a946ca86f90b2e037c50b814d239e53cc6dd42a588aa01aca39801926da0fdc6a485ff0c0a17c47cb845d08761b2c0558d850cca4fb4392878b04be473c06584b7054a11a46cb43e59ace354c2cb8a1484db4934486883e802705dc0288833066209b4009438193f63802009c43d00263804231819d833a48da009c43d002601bc9ae86cf1b6e19544ed401387ee27ec2f081a7196a1bf41c0849f001a004c53d83f1099d09b6037845d02ee01444198331012605dc1f2954504d90f9621783f7099213146038dbb1b52006432981c704a20c7c2ca8d7f027a0f944a093350dae004400b80a31c0a20a41e94595904205246fb8dcb121254b470244c5899210bc4eb864d0d962f746cc801907ca19c408d80e31ade1e742b980990a6214dc246814101660afc6d644358b9618da1f2c11b0ce215cc39343499bfa358c0558d9086630cc41a48d5f04f6021c8e78d8d029a33f21a4c45d003637b415695451bd50cc66f783311abe10ec043933b1b190cc66f7843b199a36ca02fc49f00be14e2169c21f131905e65c387d913b10146028817904f6021c16980c30b2e03948bd88b1142d0b4e22e8177106601440bc808704f6006c8e7814d05a60cc41a484390b923d121a4c45d003609ec8e783e5066305340bf86432676117400d9145066251cc0358f3d085e31dc52587b11dfa2a9c2578a3f08c616547a94331a6763d2a169c05102f209ec8e7814d28e6451402381771066021c22d806b05a60cc421a84390d3e1b5487e834909e217621a4c439029a13141a491c30bb21584991919686930d2475a44c58812131234fc5c91e8510d68a28ff926762b247a14331a1f206d487c938b06610b4e13d91cf029a05fc16984351ff2190e20485c909891766882879d2236454a21ac06b28e631dc13d91cf02fe05348a28435081213148e7814d0b93165c42a4349822a0d2221ad33b09d610bc23185730b2a14cc7a7912302850b4e13d91cf02fe05348a282d3081210d436a911d098b2ab416c44359e7629c41a4c59720fd0b4e7fc933b1e7506d636a846a82f31174049883300a205e405d845d003606d41698407237a39ac73690fd0daa38d4b0180fb1c890b4e419805102f206d40bb91bd08ba006c05d8e6d0de24e3c5648e7124fa39a20dac0bb1cce0b4c37880bb087a117400d901508c654b42be9019069240420bcc45d012611740bb82ad00360b4c0bc81b5237a2b2474541b5855a117400d81b5237a03846678e3f02261d9c74c4333a38613ac22985a1220210bc0a0900121d2127463b87bf280245248f6801d23e106d68de8e9082f305dc15682d3085e05e40da90fd0daa551419984350ca619c43ce866f08d6172c2b9834b22f212340708cda886b2b247254333959238ea0dac177055a46f4adb4179885e0ab422984eb0b4205e488084350daa131401391c302262fccaa281b50ca619c43ce90e922f2454c298866f02820ccc212849d0b9608fca90908e836b168472987650b2a03844a589f508fe31dc0da9200898b1b5487e935d1c66194c338879d05ca1d9c7214435855a10d408991bd271e3a5221ac26b08ba006c8de9083271e52940708e9504be016437a821314e50b4e22e801b05a646f47414349887a4edc52791d685a70b4c1a486d51ff24d74ada434995924112169c2d30daa0d24329935d0ce21e7417287671d0d0d269ae8e4885a73a047dd843d005624bca969050848b0afc4c8422b82860ebcaa64113a386009c27585a108a6440415686f505ca0eec51f87ef0f6e52bc257936923da508c262913480a320cc1a481130456021c061824508ba1a9c05d8051151e3db43d8902080a302ec1928a8f1eda049c42e805122f5091606180bb048a0b4c547902529464082169c42f0bce0d2c24680e5024e37048bd4245951e02ec22e90251eda165c0728463086a229c2ec917b005202040a6817f034a0454766422ba89249fa0c1c0db2419044e1a4883302ee0914089822b03060b4c04394730ec6190c34f8463033a172234fc43920b21ec47c546438876118c0ce84650da21b3c99d8f4e8a0f473c17894a68a030a6434542d3810e0b4c1f2ca7508c50b4e21d94da846b) (ReplayFast.packedGroup 6 0x2b04233433180264a4c19893a10d9e33347dd4331999a3ee20cec1e300260214074885703560674829871f06620d3c8264331802602147418dc51f0247dc7de41e381d2004c04281ab033a11740f18331124a3d1c2bb93bc8663004c042833122ca12343608ce31d190cc61fc8e9720ba338c246873508264a0a0f1c013010a03a442b81ab03c60cc41c4801322ca12349c18e288713004c8b2848d27063334783433183c6004c04280e910ae06ac0ce8330869f1b3c23343318026021413241e380260214074885703c64a4c8b2848d06624fdc3678ce31d110cc60099165091a4a4c67193f70d9e33347e041e3802602140748857035606740f183310dce4fda198c013010a215c9fb86cf21a2415a0f1c12f0b22004c04280e910ae06ac0ce804107f211746e28243222203443608e8b27ee1a0c36288fb0f3a06b40f18399091a1b942d7884884d3028c8dc40e9802602140d580e904d23cfc42d8e8484d303a400980850356067422e826918162492134c0130f3e004c04281ab033a03a43608e96847b333478240e981d2004c04281ab033a1e7c21d8a9481d3004c04281ab033a03a4925823d181638b211ec1ab002602140748389033a0a6412a924b2b760fe402092af01a210ec2c893f7034a489c0a6823d0dce3f1c1a7865504d24d1c699423d87f2010422883ed094608f2074c43b002602140d5819d01d2442c36783311c56333478443318876004c042929304cb38b46668f0a81d310ec00983f9008211441f684b3221206ac1988c95222203a4132434f8dce45f477240e980260fe40208451221210ec9fb8331192a44442f0801308a21b141fc804107da12cc04281ab033a03a41ce83498da210ec47d8ccd1f990cc69fb86c508a2004c02083f9004a43b420c833127ca0cce756802086630fe49ea804108a20fb4121894e84cb52a491c423185be261a0d5c08b002506760ce8013046209948248f3f03563e0c6e2856b274106ae118819d04ca412479f834f1d0a05742c28d2f0026311c42b804107f2013c08d86d50ad600cc94f93970486000c88880d1038606ac2e58b0b03b90996118819d069e09943768e2684cb1b2c9d08fb913ae39fa118c013069e067411882651b8a0cc47a686d506910cc613280131b8a0cca132cc4710ae004c1fc8041066238bc7a38c991dfe15dc26d8bcf023656bc36a8f4d048644440e185cb1e1a194c0e39133255247fc339826512150cc61988333825e43bc36a905914823a4a198c61700260fe40208243222203440e185cb0b2204bc62388570026013c8778b410cd206940d6833102ba05647288c4b0df243ac58594a48663311c7468d3f1f163f0c01990eb161644ca118c34f033a215c11893cd0aee38a44eb8f0684631b2c9fb41c380820fe466c419d80260fe4020845107da128c1a783310386067479f859704620e2414c823d1ff2413a118c33103863cfc0098597069e3a1407483f9008211441f684af0966128c884866707e2046ca9686c50ad641543028243213e444406882310c9217948dc87ed108e21042ac87b918aa166c69981a502a23b7a0e1c1c306620d3c1ff834f066243bc36a83330d823a4a199c5910bce0cca0e1c331069e070c1ffcc0b1c5d070e198834f21de1b541ff81c31dce477474941c3869e43bc1ff86c50b2204bc33381c284630fe43b086e5091a134a0e1c01307f20104121911108a244242e283ed096603a4012845d038605140768021046216dc47a43ff825e004c22891090b8a0104012806d07cb486c01043e188a244242e28041004a01b4010809507f2090c8bf9110873b03b4118c24308a244242ff860507f201041f684af09660fc416e82810ee208c4324825d2372443c3f688e08667004c1fc90ed08324f54020845107da12bc2519109004a08dc1c4846d0532008411e90aa86630d3c9e7833113ae0cca1c4c01307f2010422883ed096644240748237255e0d8c2de85e72952183a1b1c3f9008211441f684af07e200949ea90a91a510d3e0428012847b0fe4012823d0bce3ff41ff8649091a47e21a4d3d91e8d0cce2c485971e090cc62cb85891c4d0ca621784b70ac22fda100c20107fa044a188d0a909421994241842685a30c4417a42a58b22161473f4205840a2ef2136d51b1b65089e275845717c2167c51f888b0dea1fbc25984af030a4fe41c48844839b0734788419d887a10ec742417588b609ec0238227239d044e217888f04020fdc00680150ebe0f4463b836280a30504800401390660144009811302ee067422e801b0176375c0ba80c3017609b44a48dd284db05d406180bb024e165c4ab814d1116376c36b846a8367161441e4175810e02ec0ba418b8b9653b20bac17508ba006c0c58dd50daa43f46ce94ed01f636ba0bac0bb08ba006c0c58d5b02ea374c5f286f11042451c6b98ddb0b560eec8c78ea482eb1bc42d081752a5a376a0cec051002651a48c880510026021c52494690176356c6668dae831702ec6eb411381763742009c051106611740bb80130036044c13d8087239e05340ce82ad010e09ec8e7814d03161b5488e814d08ca102421c8aad1eb2363a0cecd930b2e204a0c5ccfd1b21044e08989d4828f31dc1e841138662051c1568d6308ba006c6b286d503160f846ab865302260ccc6b4952b1ab1062e6b1845d0036)) (q (ReplayFast.packedGroup 6 0x15a413a958323562cc406041b581f6045c009845d00ba01a40d581b5046e09541c483f900824dbc22991d507e23f44884801d0386181c7dd85cb0bda194c555866f0d8a1b5c82883b31ad6054e35a884702a60c321c4c013036a08dc0d580bb087a03ec08b806901860e24329839d20261bc41b5954f1ad50e760098237017603ec08b805d127e33e42cb80df142e05340a8920f1d950e267d4893f1f4906d60d580bb087a03ec009845d00d2006c012834f07f201049b7845323aa0cc40da8c6d22123cec32986070b8a44cc0ca825f08321184066802120a212241b1c6f5194212da0dacfbb06623ea207dc9032a8a004c03481b507f2010404586d5022e0174042839d046e0954957801d038603ec72441c386c6070a11dc15129f9007602083f923aa031c22991090c0e0fc421791c30e6a03b4571801d047506d636a80130116447406141178026021403481b526de045c1ff808b0876397471584390b220e2221dc45d07fe004c03481b526de006c1fc804108a6022c08b8423087a10e47cf8f170ca6164409790ef25061b144f08cb10fde45f4761843b255e03440d2814d1a660c7c9548463800e323221dcc6d247a09aa21cc01300d24dbc1fc81390f5e4c7c78486530ce616242e58d1d0a210ffe36a910b022f06d4211801300d24dbc04283ff022e3a02211c06900264dbc02083f908ba017400d833101160e14957411787fe01a40da801300820fe49b7805d087a022c21192af01a20e147dd8feb1e7604b408b84611db641444b9806d0ca64dbc79d823707f201041f891d5004a05340ae9045095e34cc18f92a9049e071412f80211b4a3b142f691488847004c22e8069003606d49b783f9009601048ea84532212181c04583ff087a0fc402e80250662097463681d118323eec79d84190ca644cc066825f08c2414437a893887ff004c03481b526de01041fc805d010a1b54aa2839d046e022c95783851c92194c042866f2182172c47993d50dea5014550439d8daa004c034936f010a117400d83311c724c6c724438580820fe48ea80c708a6442430383f1085e108c89091c30e6a03b42c18ae321720b7487286630fea01842b685210f3506d60098085036a02ec1c28e550116030c83b931f071310245e74385836a0dbe21e8013263e1b6a0dac1b50356030c05d8013010a216c73341b58356030c05d8013010a10bc1a78e551c8a165c0da8e6b127e4c545148e34869f06ac69b4349824e441a134c7ef0de2090cab68da51e42105c98a91eb11c20da4ae6422988ae101412186f12b1600946d28f2120e6105c2e2931504d2433a0a9d10f095e16ba074c31b1fa103169b7833080d301a4009808501d203140d580c301760e1208dc701249d03a603480e9002606ac05d834906de0d24009802501d2054c03481ab01760174042842f069e101498a83d1091a127408d8e2f1cde31340938597084646e406f8a17029a246c0578e19012a499208dc01301d210bc034802502a606ac05d8349069e4c5420283d1093a01741ce804107e246e41218fd101a2123408d8f510b2e246c50b83891dd5046e074806902a606ac0098025085e02ec1a4834f080a0f44246805d073a01041218fd101a24c54a96811b0d8a08a47aa86a3024e246c32380af1dde181404a806d14c1046e00980e9085e4c542e58069023646cc2cb8f0c873b03a40098025085e10141e8849d091a4c5403480c319fe46e42cb80df1236285c7668389829a04fc1979492870b216c7374153817606ac03480e900260d240a9836f927e08dc118902082a70d2403480bb0026017404280e9085e0094027834f080a090c98a85d707a2172c2f2848d093a0dbc02083f12372054c730871b0df1054e009806901760094074842f07a212341b78fd101a201041f881ab00ba10f41c28f1b0106049c2cb952d08ce285c39986c502ba06743db815319610e160098069004a03a421783d1091a06ac1c2871b1f290e16009802501d210bc1e8848d00ba10f403480e902661c6c77f85972a5a52544ab84671f320e640ae86c50f6e054c7c5436f9eda1c6c7ed4349835601a405d8013010a03a430b8349046e08c47379545204908c621787351fba3f442ee82308693185c034801301d20cc41a4434f866240821a4d02521fa3db214fc42f27824ca434941b3a50a0b5424f93c080d301a40d980c58cce031400980e9085e09961fc80410e6a0fc4994849d0d0a1eec7ee85db0e6a4a4c04582311fa20a7c149869084630fe4012834904620e1406382df0c1e0ed2118c0412a920fb491c841f046101a603481b3951e06ca034c013010a10ec074842f1fba172c04580692a3e0992034c013010a10ec0348f0127d610ec36786e7199a3f1a1a4d3e526122e0a198c42f1fba2f6c4138c1880d34f2c36586c5002603a42178735004a0fe4020893f00d23f7424e83f100ba46e4121808b010a0d243db82291ff6020c12e8597033a029c2918a26845310bc7ee8735093a0fe402083f123721edc012893f00d2175c24f83b302a608a4a6888e10a460dba152c5e7231903a60d580e9106651248c8423d817624aa0f1c48f10d906ce0d580c2833b0e641d683b7247d03a6009808501d2215c0d581e3033a389c11e8f3e833b078c009808501d2215c0ce9293054a0cc40d99048854b004c0428857054a) (q (ReplayFast.packedGroup 6 0x426c1a541f183e249240fa4a27a37a11b24a7c8d9129d13ee27d8f888e7313dc39c8ce4872b46f46c24355908e0e5442443518e1224348fd819b2152047612c921e81ff10c451540d58a1e4b3c28640778d9e125c09a88131012057c0a582bf2bce1be407f89df023a02cc06a82d9012a000427b810d145e0c7c0a6835506a201dc3d493a693c347dc9f1858e93bf22c463d815e931b26344ef91bd13c1285e90688c31201285636489fb8fc6242a4f0c091089233346c249df931a46f44eec449199a1652480ce071201276e04a809919721a0a4ebc54f23be1bb24eac2bf1202130405949ab8c9a1124a8c843a931b023c0458449199a15f2481c42b1205262eaed85d892e747dc2ca496b891a22824b2c42d0035255e227801a92a3269c4ca8343132504a606f8128848b037c122494f804e330c1fa8b4b095e3f548c349498eca13524a0c44b07de32bc0068b4a9273112c1fa9187004e330c5a585dd090212dc49ac2f10c1e2e32497c52f05e924ae8d080f910c61cca492c5a72b8d243620085e114c5242e46d87931409240e3858f6291f716745e548f7829a55aa009c01311ed23d6009916a8acb004c2b2476980261da2479c0132a6d22c6009953c915b004ca4148a980265142453c0132329223e0098c609113004c68f487980262f9a438c01317d121b60098d1690d7004c81f485d802640ea42dc0131a21215e0098bec90ab004c63148438026346241fc0131a0d057e009815e907b004c68248378026340241ac01319d520ce0098f349053004c61448278026346a412c01319cd204e0098c7c9013004c64047f5802634923f9c0131a411fb60098d0a8fb3004c64147d1802630aa370c0130dc11b7600986dc8dc7004c37146df80261b7a3e6c01320711efe0098de28f63004c7bb479b8026402a3cbc0131f651e5600990328f17004c820476780263cca3afc01320551cb600990288e4f004c817471f8026409a389c013206d1be60098f2e8ddb004c6ef46e7802640d2372c0131bc91b6e009902c8daf004c82146d580263b4a368c0131e6d1b3e0098f2c8d97004c65f46c180263af235ac0131c1d1aa60098ed48d43004c76b469f80263aca34ec0131da11a460098ece8d0b004c76c4683802635d2334c0131d8d191e0098de08c87004c81845d980263cc22e4c0132079166e0098d0c8b2f004c6894595802636c22c8c0131f59163e0098fa28b13004c7d7458580263ec22c1c0131f6d15f60098f028aef004c723456d80263ed22b5c0132019156600990068a9f004c6e744cf80263d92262c013201112460099004891f004c67644898026403a236c0131bb911ae0098de688d3004c6c5446780262faa232c0131ee511860098f7a88bb004c6cf443d80263bd221dc0131ead10e60098f70886f004c7bc44238026329a208c0131cf50ffe0098e248787004c73a43c1802639da1cec0131c6d0dbe0098e7286c7004c6134357802630921a9c0131cc90d3e0098d5c84f3004c73c4275802639f211ec45109d6109a0e7c71706ad070e0e79276836b1d943f18a7e8357034411d419588a20fbc34e83ec82a7037c1a94117892e04da074c2790a9e15a2066c3f9004a4dac07440c388b605fc41a9310818310bc9a98c770c96459c9e040bb885e3aa2034c26100e5004e41980c10026021422e806900361a5c0618e83017608f2061c0c103561174034801b069e030c05dc013017608dc7e881ab00ba01a4211801d84aa007205dc0c10026021422e80690036033474180bb018a39b2066c1ab01821174034801b00260d3c9b783310187216c79e40c18026045c060823704aa030c06684050bce3ff41529169091a03ee15b896b255d0336009806900ba045c0da80c10186022c27f8255046e03ec0428c431c5602ec8778e6b0dae0fe4020845323aa3f4474a910903861f440a940c3822e030412a8013046e06d407d805d010a01a404580c326de3f4400e8e808187004c07d81b501820214456893f017639aa060c1b501f6004c22e808500d2006c01280c107f201049b7845323aa0cc4045826b1c9a44247408e2b0ca6071c30385c5025e1fcc0ca8e950832093401080cd04be12241b140c1802602140da8117067a09d40d580c3025e02ec71a8c21183a391432981c7049a4aa41bf80c1086e39a426d868308221e841e180090f560f0443892c510f250ca060c013010a06d40d580c30176391471a81c70ca609d4126825f022e43bc36b8e71076603ec735840518461b1409784ff00d23694212841721da3adc3ce80c084eb004c04281b501f6009402781ab018622b421780bb1cd638d46108c1d1c8a165c20293150ca6071c1e885cb091a037c09390eb015e06b41268097161506d607d81170026117402e80690036013c21e81b509fe0dbc0e9823704aa09d41fc804126de114c8ea83f101163f4488481c30b9617b45558153190a0e7409785911d5e2d0457f8a910f5622221cec4ff1e9e4d942c783e71681054e303845d0dea0ecc0a995628713123415b872c86df06d407d801308ba01a400d802504ea0fe4020936f08a64754045826b2212181c2e28d4f032a106401080cd012a12241b794a504be0d8c6468f4e86c70fe49b78c6d00820d8c8ea436f991a3c2213ac36f0369030603487ef00260094121845d00ba0c348b6862f1e42) (ReplayFast.packedGroup 6 0xdc94f85c50d9610bc0a346cb8872037c46e43e1899e0f8424845c591ee11941f0c42f12250b8e03984370ad61b6c06f812725ea10bc0a683d1142e12340af80af027e4cda134c243080a01b4012807300820ab47e886db01a252ac093842f22421cd4598848d25720082114c243080a01cc27f82e302be0f842e286f12b1609a497a907d029a097c0cc8457082a17e400b80c904523b822fcc109021e3e4464e4199a5ea05340cc858d0b1211942f1d391191a194c0e3913b04a109a620282e302be04bc2c684cf0b1e579c24b9391191a52942ac92eb09b2025412f826909111716097858d00e615ac06f95e7092e4e4464692f520fa1b9c97584d9012a053412f86d7145e096cab643e1825e0ab4af383e10dcd16e627b858589fe115c791452f91ee124422b84f71e4506ae039858d255a15ac0d58fd088931b0433481c7236610ee22180372625106633491df0d390fa61fc8413008244241f68c6d0c0e171460c841900420fa404a92bb0d3e1b0436a8653294a4c6412f86d31b4a1a121aec6a1255a15aa177c14d0bf24aa2171c12d0b1a2844893886684b7323404a822d89fe16340a581a506ba43ca09bc58d026d06660ae89e681f7113484640738a5e10ec03980fb14f605dc217822d11b2112412b85eb0ea63cac381825b17160ee4a5a89810cba14840cc81f5181a0b8c1778aa2889329ec07d898d087614bc11684490b0a03ac40b93e31bae112c1fa890315ba380a2c2c449045a14bc21d80fb131a29eca8d86c701d6037c54b85810b3236d46de93e3089a36bc1fa89028adf1c2411c82570bc62f5c5aa842d14f25654ab2847a8a5f14bc1168449087601cc07d898d0d2e253c9f181271bae3744381858d092e16e41dc452f845a112421d80fb131a29eca8d86c71b6613f62c680eb01be2a5a224c073087603ec11688d90e0d08b621d822c80e701cc21dd2a113190ed650b8cb0871303942c69250870316642c6872684db1c2c3bb40fb809e03ec039422daa3601cc2ca80fb811e2634136858d045a11249498389080a179c2b7848d046e0e04152916901f50e0612a886702bd08b611683b50702161497384c4876b11249258389999a1e5a1c0c22d131a09b411b93e30f364afc1c48752845b09b411b8023131a1a5c326951b0b0a1b2c36390ff02be095406f84972bce28842c482b727c608b462b858f0a5e0ed2136c26d127e28d2136c9fb146a08dc53d869704624f8ca8d858e80e701cc4c684fd0876023c13687070e12163409784490d2e546c6cc891d07021784486848d0a2228f43ce8c9b1b5924763269551123a36f46558db48e0f546c6db419d825e125caf38da319564bac6d54073887613f44ee89fb00e6546c949879680e72634224864d146a04bc72d891d2aa226aca8d86c10b12160c38386cb0b1a090c0bb8405004a10540ce858d01be323446e81a5012a00040a68a2f021e01cc1ae951c946b546c2c848f78922564c38f48dd82be277c46e8152887710ec47b808f0e121004159898d2a360d246da48f7887613f4135808f146d10ee27e89fb13ba10ec020824314f610bc98a80250e6a3f4424680d129562cc44c6951b024e3fdc05786c1012a01b4010443b887610bc98a8405004a172c2eb85e507a212340bb898d2a361b2c2c79197255a049c06f8153015e4bd4360815f012a23da4fdd51b0b0925ce6e992ad1af1244e06f8a168aa7023c6bd92ad1ba910eea8d843a89fb13f44c68a7b0d2e154c4b989fb08621c0c22583f508f6185c6618177039e049c00683ef15924bec2f48c952472427416f8779143a052c0a2825912ce558c48949fb8aa613f4218870312e6112c1fa847b0c2e1a5c6618b6f011e05dc4c68a7b12060acc075894113f62ae42ed85e9192a48e484e919705e20b7c175922d2316003c8f786790cf62ec415183bd027e28d48fb88211add2ae61fa844b16de10c41e783d32652144c00791ee93f71a5c06f8da31b561b344fd49738aa6023ca8d93e31b5d154e27e855315721e7c4b9845c957329ec037869713c3024c132c43102ee09922a9c9e127c6133a27ec617131a29ec34b8177157210a4560845f08960fd466180eb01be2b140e7800d001e0fbc56f847b15924bec0b895e3175a48e48f782f10aa6316c27e4ac98c2e0f3438b877b20e22a82562c61712062b642cc86cd0eca2b8c4fa847914012b0655c808f27c62b3a55cc61714f61a5c560802515720cc41fc84132212107c7e894ab24722b2220fd071192a2b12209c413083e2f6a55cd3e315712b7e34b870b15b216643b28ade839f0fd42148b4b039e0f4a571d09b122a4c1a56fc63526c12b762cc86cd2a012b6670195db1b552b3e6eb95db1b392b263078ac58e2e0f52560c7bf2bb6117255cc4cf2bb61e6a551c3bd02452a760038fdf021d2a5e54a89d908ea27ca54ac6c508ee5402548cf5d0e65253e46c894f12712a3e2d4842b08f50e9e34b83a694ff173cabf4a7b8322263202fc42f00bd29d60908c7892830fd44a041d98a7a076232bc4210cad196632c801a94e7255c980452f85da14ba538c96526b529864b29294949f13e45794a4b8112006a45bc8b700352926654801a948325949534a2ba126006a374c6e900351d4603680e283ef1d440fb4a29893e2b8a3ffc4310ffd078621781e08a37009c28d41f5922a)))) (q (q (ReplayFast.packedGroup 6 0x6762c6812f034a053403684972722323428884d9012a1e742138109045a4e7c330920b1331031e04d8401018e0cf406f8429080204bc2c684ff034a05340ad81ad03a231bc950819d092e323428892eb144202540038dbd057a28bc954887507490746097858d034a05349508da30bc636d2063c12f09fe052c12e8a2c805705dc04d807301be03ac063802b03a20b1409f8127220e0aac4b642c580e6436c6f741d1824e07442c0815d0349074603981d105560b0e12e899685570fd486d8dd92a6237da0e8c0731f0637bc933904e8057037c01585810ced00ae03980df0e12100415580eb03a20acc09f8fc31bee3e2c0e3812700564aa4465831f1fca4cc20e8c70908020aac214806d00e6049c0668d312092112c07d90810ae60694118814d03a2298a155c42900e6049c11f82b3220e0a9e1da8f8a847f3e0c50b8fee818f01cc06f842901d601b427f858d025e12f40d2814d018e08fc27b80fb2bc608c41eb8011254228bc6d48dfd045a173c4cf42698b860cbc332423f80e646f46fb40c789fe12f4214806d0802031c0eb844d09ee03ec88181d114c608c638b92d683af01cc9508df683a31004214806d0bae17945da8311084e462c33280112bf1031e097858d092e031a07bc177055903366f79085202d031e97588670e6632ac65840c18bbe043a04dc17700e64ac404d886b108621b406081d30f2e01a43af91c3003a1e6c8ef8443006e1e541ee92ad094647443544069824e037c2c68497272228842048033191a06940d68511000201a415340c180e621ac06086a902a24ab4691879b018a1d7a060c7b1004a210c039886b00da02c43af842f018a1e6c01b929f0f2a11fc63b866127820f442028fe70bde37343a6815f04ba0f82058c7b1024e037c2c693910f2e103c26c81c7191a06940eb8250813703dc9588177013606640118073046e02c4063893f085e037c093835d220e033495692f510aa1a7436086d5029a222c29d868503ea1b4c3b291b30182187448740cd84d219a2063c691255a1242058c23700e601bc1fc80411fa20b1c11891d5018e03b406690e3003a049c34881450e5a054450e82991411007611b8fd1003a0e1204dc0f7256205dc0e8807301be049c883823f059602c427891c3058a01b401182fb077e110c01b92f50556053419883db0a7641942f885f30946129469d809b08ae440c8e8409b885e470c11b80f50b121fb432991ff241e45240af82e3277e423c246877d015e02d4161809a8663165c321911723a10bee247858f0ab21314060865318ee1b4c450859f091102c6278842f058a08dc07a802300e6300c42e87f3111215ac1df844325ea14ec832814d0be6128c252920f1a76057c2b6865323fe0b8c9df8ec5091a043c058915685c7172c8f686730efa1eb427442cb80e614bc36d42c580e624fc2f386db0e3e124498a86f120fa105c648836a847f08dc036802307f201041f88fd1058e08c48ea80c701da033411f91c3085e13c4162423f8e5a1c7c2c884af0ca60b8c0a5825528560b2c2e5832f243208fa171ca59240a2872118c2310db50b1e49f892d0db50b161fc804108a60fb439a848125e1074607b819983a604bc2c680df092e28840d681a5022e4bac28882f9058e056c86641479fb24cc207bd2b1004a05dc0a381d101ee066416292ad0daa1a7c2e78448858b049c88380df0cd21244134c55902a23fdc11d84eb169e12342b981ab881e22820ccc331082610e4348872d106e20f488481510b9e037c2f88b4f18be103c27284e702a6077c11d86732be20b142cc892881ef05dc958814703a2013c2c6819901ee06ac9569391083213642c24199804a0fe4209910907d213fc012841f033107460128073080a090c0e8826906ba1bc4ac58127220e0b8c956907d0d221a7412f842f2242115c1e885d70bca1274397914905f50b8e33484911fee10bc8fe4269855a1b6c350842f0d861cd20e8c2430c2e013c27f858d025e05140cc936f0de206ac1df8443006e4ab483e82ab0066223c34f80df092e32340d68511000e2c2c0ee866b144506ae95e8668833301cc0d586a0828f4ac40bb806d028e06640e8826905c614bc21784f1027e0ccc97a814d0fbe025405180df024e02bc24693c11b9a14cc7f387450f961c7489a85b48667133c262858f0b9e049c88386530cde156436980bb09110b8e0a381d104d201b40af8333006e4bd494f814d0a5e06cc1718c6d04ba0f84211826b08ca030444586d308c10f86031824485c711fc23282e30c850cce26784c505c7173c0a9426980e6217421b856b0db6037c2e792f5029a24040af813f0ada08a6abd949283a301cc1fc833118da049c36d84390e5a173c883871f0b2252948d9825f0da63694393419982ee4ac40a3804f03a203dc11485b9033108a6097858d099e163c06f8497015e4e4432981c704a2069404a84d9063e43ca07bc12f0b1a01cc42e84370ad6037c24b80af016a173c97584d7000e0b1429d80f703b90746097806d004a0fe42098041221208a4025860703a20cca114d3e507c9051e0368025080a090c114826905c61bc4ac583e1028e0efc01b92f520fa053412f86cb085e448409f83d12926127475146cb84861014ac584390b2223dc99884150b8b02542fc41478922049c883842f028e15621f0c15f07c2) (q (ReplayFast.packedGroup 6 0x21042d8935483ef01d40a980df03ee0a7614e803700e64a7c8bd8df6853b01cc86d8dd883ef13c403a8153036600ac22583f516de07dc570890d1396299a0fbc02b00ea054c0d983f524c610c4107865f08962dbc03980df01d601bc66183fd26522d4c8a79307001a0a9c969867b07de0574258897b158e0e6a0d9c0730dca4a743734153805601d40a981b3011e4a4c0398c030fe60a7442e86db065e15ac0adc58d2722419497a84df09ba12ac0ad853b0c3e17dc2f981f68367054c0158075011e01cc37386db23be338c2b5848d22c9054e015843100da0c440a98fa1080603ec33a82b282a701d4039802b06221fcc0d9833102a6184c21b415382be049c06f82bf02a61e8c05a4331853a1fccab787d3229e156c24e850325a6096414f41b3853a1fcc278802500da4db4994875316a629948a784372392057c0d983e0865f10c464b431180ea023c01580730dce477c132856a85f701cc95086e485c72b3441c84a080eb00ac32d801b085a01b4227842709b201d42c6939080eb00ac32d801b085a01b4227842709e2136452082c500ea4a846f44075805616040ae84470dd201d42a8825f0fc229ca165cfa1157e17a425042c780560b16047801a834304bc0d2419f81a206840cf42ab82a2057477142618856249212dd2bd0d4108ee01a8fc4833f25fc542819f1425089e2428483129a563475f420f80da49ba0ebc5810b1a1c7a0dcc59d09d612e49fd419d88c64bba065d1bd0dc9031622b8a3f1116032c0c281b901d2109420b8226817710bc05d401d803a031205dc6f5147e02ec4458a8b0196061488f80e918cd055e3698a96818f009c450409b939a113c036842b09e2109c33083f516de28a46e68b4b260e5004013817080e32c0414b8b6080d308dc22b8025080a1bc47fe84150bce0dac98a86490fde105c3bd8771147215c487391aa806b1ebc3d28a908057026c047802b006a01c495092ad1bad00d60348071013600ac01a86f7089e05dc9508d7d1802375c03684f123be4db46fa86630b3a0cdc1638d4b22a501c6034809b00560fd440b80710dee0acc8de83491be901c603990db1c0101a604d808f00d205440158071013600ac1fa811501ea03ac40b814512d901c6063858d00e1031e6f690150886475a038d2ad033a375a034c09b011e01c401581d7018e074c9508ded17fe01a46dc40c78056026c0ab80eb102e031c2218037254237b46fd8da71b7216340e39313152d055e015809b024e00d422786f708520fd423d857302ae205c075896d2722136412d899680e3026c047809b11b200ac01a80f70c2e031c0388157a54237b2038c02b102e03ac01b8443013601cc2c692a1152e2fec5ff8da70dba125c9c88a211b72227c038840f057a44cc130815b02ae21ca0ebd2a11af9031e9508dd6806b01cc9508e008057026c047802a80674dbc22f402b813600ac06381d702a204540bb806f0dee4a841558033004e00d41fa80df06922d3c4b9840f09b216744b5891a806b009c214844f056611ec8c581870a46283a019c44f08521bdc9508151022a0b1411d847b07ea037c72b8b4f255a154c204840f17c636742e78c5f00e201d4019931902a619cc9e181df03ba068c01a837f041e0af485742c58dee0ab420082b3069225ca155c4290dee4a8416283f505550b160a88d23255a3742155c44f08f608ee2b980df0475075e0eb86f725420d246bc82b307ea54c46b941d781d60514a4392a11aee1634af3849701be25c46bc85a325d636020cec0e5047506669508d78828f1d2c22784290dee11ec0bb80f716de482c8a485bd0d7225042ab83ea818f00ac04d808f013601cc0a380df069206641148151224a475c6fb80c707ea4ab46ec41998692075c2268073033204540a8912523ae06941558599120638120ccc34903ae01cc15582b30e1206720a3c07301d6037c0a2824500e6049c2c692bd12e2579c0a384970b460662122d2a11bdd08a603992a11afd06760398d7f1d76499c7734199a5d63bba0a3c07320924af4771402b8056023c04d402b813600ac0a380eb013605dc950819901be0d2437b88d9004e113c036819d07ea08a48e184f126da192c33082450b3a350451488a0848b2fd46e9914920ca128c69d42299bd637a46e884f7227e15cc2d18a970da637c20cec1270852009c8c3918b08f617b42ee848d0ae602bc0d28095000e05341148bf1033a36ca114c5230fbd06768ab9514828f01cc0cc92a11bde0d246fb80c707ea54c46ec40c7a30e0acc2e586c5236636ea015c02b0692031c0bb809b01be051c37b842901d601b4950819d07ea08a412280fb0c960b14163c06d027e167464f8d4118ed0b166f58db31b42374498c81c7087509166f48df31b46374c6da813f024e110c01b81c7262625d2114c3f501d60974ad889a312c611d40a582291a8231dca9883931b3a36fca118244845337cc6588da3120e36d20cec44f00da11ec2b98127034a06b40a6819d045203ec15985a30c9637ac6d08df105871b4c98c419d84ba268c4b1814b0a52541c2ce819d134d051e06f8429080224842b982ad0dee0b0c950812725ba08a427b82b31b6636846e881c725520efc01b8146845337a46d18db5027e08a2161c0eb0585067640f8df8818f026caf380c701be1bdc227842901d606720e8c5a32439) (ReplayFast.packedGroup 6 0x59e00e802b237a36320b0c7a50da619b2083c08f00d101de26c9585038e47fc00592a909c202540b34069805601a48de846880d300ac00e86cf020e006c3b387d918fe058415680690de2090c20a840b087a110c83e92f500ee097c0a6857d006e0efc99093310b8a0b620ccc6d31165058601585d9003a1b3c09a810708ae006c3b387d918fe15f4329815d0da21bd43f78161081601041fc910907da012c30384af0966427c0cc843d18da3b7490b4199846e4abc076831b143a2104887814a82c300ac2be8107003a1b3c00d8767077e110c8ff84d9006e110c22b801b0ece15f432983df20ca17c4251815d0da21fbc79093a50ae1057636994ee820f00ac00e86cf2bce1be200ec073005600740838125a37a3652083c07300560074037c08f106500760bb806f003a46f4217802b17aa11a46c8844f0dde100408989212a0e0acc6c48d8f088600dc253882105b201b4278907d25ea0f8c28f825f029a17c41e8850500225552037d1bd00de00ac00e846901760fd4a988d8881371b4ca95406f803a46f4015806f1b1e026c16c8187020e364c1b389b71b0d041e04d816100560b6401584690dee28946c483f52a0e2a1c3698d96813700ac234844f17aa185c0bb842f00da017c3308a290136477c6c4409b885e11a4227805f0cb6364c32583f501364beca838d870b96365c3d3867281771bdc1594075852e248a00ec02b003a24fc9b78075011e0b6421e840b01320efc01b93310af901d6012842f080a0f4424e848d262a17942eb85cb127e01b40478c7f0fb210f489a872f14521c6c0af813f120900760478107005601d437c802b00361d9c22b842f09d615f432985d918fe0094037801d081602ec3688bf30eca1b4c98c843d25ea41f4832853b046e053412f84a30be21abca6587e1105a20ac1cc87a702be0954aa689190d5901d60158074820f023c162806d085e00ac63f87d90bb21d9c0838c770afa1cd42058125066e1b42092c42f277e172c36991b2820f00ac37c8075858a31fc00e91df0815017e03684f1084d00ae083805f00ea00ac0a281430fa6049417d815d0366334c1e381938e06518a0aec07500be049417d807301be03ac0378187055605741fa897c824b023c092415d80e60d2477192ad203d049603a8107028a017c015807304ca0d72083c05f024a01d4093810702ba4af4114415d80e60912092c07500be049c083808f00e6096c36d410780e6017c09280df01d6041c0158075119205dc0ae844d09d607dc93a415d80de061c155895e824b041c01584311f42100c0ae81270249057647d867f0565049602f807500e601bc0c382ab141d041e02f8075005601cc03789e106b9017e015807500be0514a43815b024a0574075818d0af6041c2bd8192820f006c21686e90cb60b8c24081071279064e0bb865b0036113c3749395085a0d142138a8d23ce298c142847514e6157c3f3418d8036113c374865b0a4a2b4c3f783f50d72158c14288b682bb006c216865b0596100c477893c82b7006c22786e90cb6100413e85e11182066c149921510760d42092c06f00ea061c02f9487028a00ac16280eb024a037c4af41518326257c0cf8a0c824b05440ae819880bf00ac32d801b089e1ba49ca842d00ea199c16380eb045a054c2bd812509d6247c2ce81b314560fd4a2b922902ee050c6528bcb193e017c3dd849d078e06e439788b70ff22c8414b831d0c12234ca0c818c824b00ac0a9806f00ea0b1c11680eb030e08fc0a1812482a7006c22786e90cb6243487d88c0824b006c227842d0dd2196c2bd81250f76054c0078283052a22dc1eb815b0a42507a14ac20d0eaa4d62141c01b07ea2d2c2908a4882a7006c227865b26da14540a984ed0a320e5a092c1770cb6006c22786e9272a10b4538868b0bb617a41609197084e14e41e3829705262344092889d1f961ccc1a08a1c847f0d9c015422d80361ba432d8f0f0f8e169ca8383c728ae53920c6c0e3020d056e374934b050629ca0a9c01b089e10b4374865b084e145432b85192a4e2922092c75111d903363a888ee80eb0a5409284f700e601d40a9802b01d6037c0c6844d024e0a9c06686fb117a100446c890d0bc24d5c008848d0ae6056c0d28511029a1e74517822d0d19056e21893d1047d033606692a100e6300c6fe815b1bb1033603980cc854f01d40a98125052a063422680df01d600ac21883f516de0a9c37d88bd15c21784008800d07da05dc2578bd30f9e270a153c3f515a601b421880fb089a01cc66184af054e46f460242a79986128c1fa8b6f00e6049c32e81cf12ce4a2c00692fb0e820fbc2469071054e163426981ad0a22206c8de8e04854f413c82a8aa1053b166454a4295824a13dc039807502a600ac218806d00de03ac0c6844d01f6167446081b307ea07dc6a2829505cd07de226859d220223049948cd314a619f4a1a839283671c0c159418d82a64ac2092c07502a6037c14e815300ea037c0fb81b3005601bc0c68cc307fa04920c6c3f5129e00ac218807315c224342d8848d15d608fc67182a6824b0fd42258b6f0862330c0e7800d07de049421084f925aa316c97d82f10e2e183a092c44b07ea330c0e7800d07de42fc5b7843100da47bc32f865d07360bc416f82eb1a0612dc0c6871909020494087877925f6052c1ac83610cea))) (q (ReplayFast.packedGroup 6 0x125c09a850f09c21ad40b984d9069e4c9404a8007021e05168ab8576824b05140708124828b0dbc0a286b5026a125c4ef839d04ae009c3a985eb0aee07c432a9379003e07141e184f702e64bb20a2c289024b022c1a740b181621b6c0928c1109210496042846d107e1b6c0bb804708aa0384092808701d61b3c055875f086205140af81bb04b21b3c2d781d713390516042846d010e1b3c09380e1008e0cf40a58963287a1adc38f814d0609049636d81250ebe02ac04386ce824b0214236869101c6038422a806b0862021c0a280eb0b2204940af825912c5049619e8323024a25a2121c86b00761e6a058c087048a02c40b4c23b047e42142b580ab0f3502c622a8047048a021c04280eb02d2163409780df034a053435b91cf0d36097c12180b1015606742b640b18b1a21ac0588797092e4e446468f5b0caa136454e4243825e05144b14169810a021c0758245106604d4121816902fe4de437c41698ece090c07a808508d2038409a8455008e1adc24d91cf0d360a2c4c2937912f626544d182ff06f61b241d4854902d1090e042824308d1096e04287bf01561b92122c087048a08fc89e823a83773ca44a982770375091622a8047048a0214141812f01be096c37284970b2a19549bc86ed02fe3ca434d825f14420adc95f921708b9096e042828301be04bc2c6808701d651cc22a8047048a05dc0358389034a05341bd86b70936473c34d825b04ee0a5419e82a724ea06ee15585b715d603fc60d81bb16550aae03584550862337ca399311181212bc07f87fc854f199c2d789f3131249d432f880313f2205486e888511361b7c37186990c2e306c4f842958296258a141c455008e09140438085106611a424b813501c215f432a93790df205fc794869b04be288415b92bf242e10f212dc4d9056251d2122c087048a08ec06a823f810a08fa06ad08501a909160439487028a021412284690d0606c624b81b0848b021407582430b1a03940d2814d0d6e258a121c28905b108fe372803b0a9d08ee419803b081508be37c86e7045e1562116c58d20fd070e0e181f0845313ac00d802723862284455840f0ca6053455686c0844f163c2448491005613120b0c65b272a1ffa0aec12d2b81032e8ba840f02c101ce2e58035824e194c8d98673103a469a015c65302b9007601a8073003a00ac065420d8f4a23c20e8c01b089e10b4374865b0bc208343aa8cfa803b007401a801a824b530c19c8426820f2294267406f8f4e1ebc3934037885232ca00ec01d012200dc00e91bd01161efa01bc12500de46f401b40d5851219a201bc0f7003a022c2a78443006e041c23680d5033e11aa06ac4ad05ca1a0c071879d09c20352083c08b01ee153c1df885708ae10bc2d0810701c6276c2ca933108ba002c01385e704724cac0e289e303e506ce38c9546833f1e940ccc58b11e1059e0b981770e7104968de8124828f1ebc338840f179d049600e806f02ce04940cc814701161a0c979846a8333059c09282e501161e74236868301c61384894416788ae13ac21785a12202022c2ca81070c8e1a0c329816708d61b4c338952b0f3a4f5c0af41679212222c0af814d14e9051e045846c824b12b4045864708da11ac24b819880df46f401a806f00561efa089c6011281041e4938068813f245484d92fa80ef2eec025c479009501be00e809100de007404591bd0dd901beaf3801d012201bc0158a2680df46f400e806f011605dc08989d680df46f40bb806f00561bb403b86ed003a027c8ef854e813f13c409e806d08d6191c3698857085e114c8e080690a3e192c5d8879d0ce101be00e85ab0dea0eeca91817700561bb4037807790421a0a037c6ed0b5610bc09e83c900d222440af84530d7604cc2a78407157501a6217806d1122017c3308a28809715fc8d2403581220072015c08b003b01cc015801d024a01cc015806f003b00d4025801d02b600ac0838d911e76579c14481b31e85012e8de81070056007403480350c2e012c6c486e90cb6113ca0a404b9b1a1ba4214844f07ea11ec2b9804b1b2e16c452082d9013e52046c3879d04b229c2025c18d148900d601a81070056012c6c98d2d1e4d012e015804b006a041c00e91bd1b1a36146c18d89077e110c01b807723fd012e01a810700d200ac0e988d900963c946c88c8f19161dfa025c0690dee00d408380690056059c116804b237a051a0b2c7650da628020a3cd931b12194c0ae81d11b2d012e0b3802b237a291201ac03500d2007401583f50852113c37b80f708f63cec1f38573092e579c7a18c6f26ca144201ac06907ea10a4227801d006a298c1e9800d07da1dec37b8aa105262b5201ac0690dee185c01a81710056067c03483f5020e10a40a38497237a579c5b88d931b1e1b4c025403580d21bdc0cf86170069012e6378d96806b041c075802b00d210a41fa8177003a009c0e78b4b0bda1284854844f08f6012c29e8c6f21361f54113825502ca30bc01a8a5e844f2b9c1148996809701a422783f5085205dc00e8027039e0fac5a5848307da005421386b1009211ec5b7804b0b62427c113422d80560e52113c10701d601a4214844f08f615cc246801d045a052c61782270a1646f4a36422d804e0954aa68ae7132e4dac114c4c715dd00d611d80351ea507de0708d968367290416c419f820e) (q (ReplayFast.packedGroup 6 0xd1600e8e428687007471a4341803a38e219cc01d1d310cde00e8d688663007471d432b803a0dba193c01d18810c6e00e8bc4853f00746194279803a304a13ac01d18a5099600e8c4c8493007461d4237803a305210bc01d185907ce00e836283d700741ab41df803a0d4a0eec01d1839072e00e8c3c833b00741a74197803a09e20c4c01d187d052600e8c50828b007413a40dd803a313a069c01d1891032e00e8bc281671664a4a40af8ae64fba054c5ed078a452a033c06713362be42668af080cf019c4cc84c715ed019e26084bf1349018e1bb920080b71f2c6e68783031100fe22c806b09d6109c9a185710b3e1acc15687fc807b02140114025803a15da011c01d004609e400d9293022e09941b1802502be09643e887d3053e4f7c19880df078210441a985f51342018c83d4025803a0cc406f802304f24a4c1e0801b0822045c13283530bea1f44309839d004a0cf415f88e3007a2994246920c807b4a4c2f493df165226ec568806715561a0454d8b370c562cd2011c01d01960e740a28237066200f42e5803f004626f415b88d48047007401f80cb073a00f42e5857706620ccc0a282370322008c00f81c504a20c7c06e891b016a1ad415b81ef04aa057c1a3833f00b60dbc278959080b713fc287814b260500fe00e803d0b9612349e0849706dd008e00e80cb073a00f42e58577066205140118237216e07cc12a82b702be00fc010806d0d6a0264191956727d202b201fc01d066200f42e580cb073a051411b80df1d8900f600e8333028a0cc43378673007a09d440f881d01ba06b201ec01d0aee007419981450cde19cc0cb80b302be0dbc1988191007a007c0e2814904a21ad418f8343266a2b0c0a680dd034500f600e80cb073a0ccc3378673032e02cc1b7879d0d8a034c01e829701ba057c198879d0d8a0ccc0a2803f00b6094400380ad069a26fc0d691cd1435016e1a18347136500fe00e83310d8a032c1ce81450046064401f80a9012a026435a806d00b60082054c01d0636057c198879d01960e740a28023032202b4057834d091a06b42b98535028601b44c3403f82be1e744208849239a167c12486871586025485f80ad015e0d1c1a68b3d097e2d0a01ec01d01960e7419981450cde1b14339879d032e02cc069815f004608dc3e88363056e07ac05480dd015a3b14003802104a200fc01e8343213e016c4e440dd81be0cc2069c15f004608dc19890b703da1d3424c893710d221048e680df12a102ce00e836f100a0cc43ce86c501960e741998145004608dc4148357067a09546b583b304be15dc977824f000e07140e5831f0f0a07b41b882b7027e02b405986b501a6037439b832710de1eca0cbc01d066619cc33787af02be15dc00e86c501960e7411b8d6b04be06741984145824e0cc2065c01d03ba0cc401280cb06de448421785cb07a2037c093848d0e36057c48d80af0d6a0254003813f028a4cd2065c01d03ba0cc409780cb02be1ebc9e38eb70786105c0cb841103be09d43879175091a103ca8b93d483bf00746d294f30aed065e00e84ff0d2e045a065c01d09fe045c00e8577003a032c1e0936f06a60cf4198812f03ba20a41ab8653038e4bbc46392a904be0f0c1bf819704ea1e9408c91750c4a4bac339832b09ba1cec2e6887c832f1bc41d98da51e421fbc20b90ed112a3ada065c01d066207740e986670c2e31b42bb8653003a173c09786730f421eac33795db0822032c13a882906ae071c87592ef2552085c310825f06fe09c42dd8da510c20f0c0cb8ce283bb007419884050782173c1998577038e077c33781dd0c56187a0efc01d0aee071c20283c10666173c19b86730cde077c0ee92a925de1b4c1b2821706fe510445a4337803a1014aed83c08667007432985768663007404583fe865f1a8401d8668863b02ac2b543118df202ac37342ef88da0bbcaf386ec85df007408b846d003a0c442358135092e006c3df834f010e09ec2348da50b2a163406f8c8d08421e1c0d28095000e0bbc34143118036067c3df43059406201c50042fb8a2e109a172c01d05c60214047836e85c7007423680891abd0b2e00e93191c710b161628426858f196c21686e90d1629241e38294858b32f4156856685631c9427a82ad198e159a156c4f51cbd0aae394866512790a9e47e874911d10a96576847515f9073e30b8cc3095e0fd40bb81cf001a12cc56b800f08962dbc3818a3115924bea14ac42b0a610a0e381870920990916326908a83e3050c46441bb8c9e1944449419990ba087c21b4173a652515a0b3c01d1d21045e058836f0822125c08b816702e60ffc06f819904f206ec1ce8255046e04d405a82b7054a07bc21a83c08377125c2c680df29320cf409a882906ae23c464680b5012e0af42bb94a524f2098c133887728650666058836f092e05cc1ff858d02ce009408b841108621e7c949835311320f042fa825915f62bd483d85b7078e29aa0b9c08b02cf02c404980b1022e0dbc09a87d1082205cc35a81672bce0f0c632831f24f215da0b9c289069d059e1ce816726f20f0a092c79d0331045e058836f0822057c09283ff0b1a05cc08b827882e702c41b78497082204941ff80df13be0e7409a814b012608dc01382570bd61e7c94992bf0e220f0424c861a824b0494045836f02be09e4af383c30f5e) (ReplayFast.packedGroup 6 0x131c366842d0322511c2ad806d0f2603ac06f8a0488af022419b8359098e1b34028840f073e16643b2845705ca119e2ce823f1741115e3d4882e871f017c69d932912662582129c1c72be502d603680fa812f1e3484b400781ea037c24b858d191a02d40d281ad012a001c04b82f906f6043c0b5831f10a2094c131886e833b008c0ce42c589fe014414481cf839e045a144d13d06ed067e214908081171fbc379906b155e1414212866101923ac2028c091010e022c236808700a213fc08b801b095a065c0cf81448117022c043819d051201460488177058a01442d280870966119c0cb890902be04cc1c783e308ae01a44458025289a11b21c7c08708ce065c1628051011606741c7890902be04cc21784b302ee169432686c72bb619c41a8879d269245e4246830908d9119e04382c50b42119a1c7c08b01220b140288087033a0d94484815f01c20e3c1fb925303bd0e3e2178a17119e0d42162c087058901460438051058b024419541b98856113427582c505620aac0dc405181220142114c42b089a0b3c030838f27f5014604380510452065c2d0c087004a07cc25985a10b7611b22d0c4330b4201b475c8891265208f22ddc08727fe057c2dcc32303e612cc3b1927906a108a6043802500a205142d084eb0d9210bca97815f0282149429b4051810e119c1f1819708ae021c045819d03e612cc2d084eb01c210bc034846d09ea02640569325091a14c4028822902be0afc1a841b9a23e06e417687fc861302649924205840a0bd2181c30316be0c244e3430386020c0c4fa45978112045a2aed32b0ab9164632994ee8b0b218c1b6815e8af31cf43ea4577831e11443558a1f2291159e19b83a90fc6131a01ec03d0125158e2898c170edd07de02780e503ed0e561ca80890e2511ae235803901161b422afd2c70751156e2418555811200e22a9c48d242511a60c881271a85103e2348089081d153e01e86ec8a77172c7d0850a80cf019c23444d788aa51cc6654493a8620cec1c78080860b0c14502447785ce4b4a233c01b07c5117627e840e857b16042cc8394851b1b1c364835684b711dc23c8b78848312d425d871905c21de211fc915286a334a0ffc70908021784486828d0c7e090407940af81c2135a039ca29085e198402f4039807a0674057825b04f600e411f91cf029a1bb42c08b76807300e40ce80af00ce057c177825b04f601ac438912300e611ac2038599239e037c249403985de067405787bf04b6155422e80f7047e16540e3854f077e09ec055846710f2037c09394a525520c7c1bf947f0d060264056933103fe0af401c84e6847f153c177819100ce057c21786ed0b02129c9d88683027e037c075812712de258c922835f10b101ce033815f05de067405787bf04b6037c035885710e2448c63b846b260e01cc2ca41c38e96182a057c85700ce057c177819d0036064411f804708aa096437284330fa601ac438832516ae4db432393290a6202bc23586cd01be03ac3b289a3134a126c31a94b107e502be177843300ce057c3e9825910e2215c5ab819d00d6006c0c8823f08aa4db49948dcd14a622a2033c03d10ae21c4177806708ba06740e19185007a070c00d87bf00ce11742ca865305de10bc0ce812d04f6215c43891c3004e146c1eb85dd232e473c0a680af1141146e28d845b238601ac24e8a29078e15e48c241c380ce00f422e802705de470c0ce806b10ae21c419e8191047e096c22a87531e5617ac12b81c2891f51cc247406780ce00f41774067807a019a128c06b1df1019e29d87bf0b2a071c329806711ea0942033c4f10b2a14ec3df819d03a60cf40c880df01d60afc12d825d08b62644a0b82d518e6019c1c9871917a651ea29dc19d03a60cf40c8801b086614ec278823f08aa011c02f80df01d6165415f85530dda50f47948991051609dc3a4806112a1154e3258549838e0cf40c882512bb2239c18f8095029a2b0c085453b8d06165400d946f0dc914be191802481830c7c06045258f3a4302287d14f02bd02ce0af80b1873e02ca00ec01d0161045e00e81168a1700744064503803a4f72009c01d002502de00e80b689f30074ad244f5803a23ca274c01d0fd1139e00e8ab089cb007462244e1803a30d226cc01d186d134e00e8e1a899b00746b244c7803a359a260c01d1d0512f600e8c388973007441444b3803a1f420b5c01d02d509c600e82708963007473644ab803a38b2252c01d1861128600e8e6e893300747304485803a3862241c01d1aa111fe00e8e0c88db007435a4463803a385222fc01d1885112600e8e5884df00741374447803a307a221c01d1ab510ee00e8e66886300746104423803a308a20fc01d1abd106600e8d58882b00745e34413803a2f22208c01d1aa9103e00e8d52881300747184405803a385a1ffc01d1d010fe600e8e8687e3007474643e9803a3a6a1f3c01d1c5d0f9600e8e8487c7007420843e1803a39521eec01d1cb90f6e00e8e26878b00741ff43c3803a39a21e0c01d1c510eee00e83c2876b007474443a9803a35821cec01d1cfd0e5e00e8e8a872b00747474385803a39aa1bbc01d1c450dbe00e8e7086d7007474b4365803a0f021b1c01d1aad0d7600e8e9286b300746b14357803a3a521a9c01d1c550d4600e839c869f00747204349803a38fa1a3c01d1c39))))) (q (q (q (ReplayFast.packedGroup 6 0x113c21483a908f60fd4221843f094e33dc9d8841f0906098402f80eb01be198c4f482410a864912086c337021a107c3d280cb06b21b4c8608362821b032c045819d021a024419b83590eca120c1d4819d081e061c31988bb0886027c07580df13050436045819d066e043437b8567098e01b421580cb06b20ea42bf87650232103c0b0846f0f26037c07581272a5e25e409f841882c3037c07589f50dd627e2086c0cb06b2067411484f100da067421586d308d204fc20c809b2a5e192c263844f084d032e04583a90636104c0ce8709019606140b0841f0856024420788d90822049c963855b00da13c4130813f025a071c954831f031a0434227807300220f420c6c40f07520cdc2c384c70ace1114364818d09e204fc53e923b15b6523a0c6c40f0ab618cc2718550830b10040ce41618116579c1d4411981220672065c08b07521064065841f09b604e42ba919e81970674114819d0856032c20884190802244a065c8d90339022e04580cb098e058419b81192aa2107a08cc0cb02c20cdc028840f007210a4096808b089a16742cc811908f60a6406f93f282330144207803907ea04620b0c051081e00e421480cb0116131c18d8413089a001c38585a304da32ac1fa835908861b1c2fa95db0822058420f84eb030a01b448b80e304aa23e20c2c0270852113421382b10556199455391ed0b86171c1488b050526251a0b0c0cb0116131c028840f007232ac1ac95db08221b1c38585a30c9a163487f8afd04aa106208cc051081e0cdc2cc84c70072001c20083590eca046420f859d047e252c0dc411986b21b1c2c840e98f320cea045c051081e00e40448051081e00e4214808b100a014420780390dee03a42cc80b50ab6058420083590da61d9408c8467083d0586028840f007202ec08c841e81d30144207808b0b32108432584250636104c01c800701be03ac106841f0b3a26742ce844d18ee454c64f88a106d2009c12e408b8d2e01442078039089a14f406583370fde05841368cab07ea03a48358f210116198401383cb0c22142c06f80eb03f227f427489ae81d3014420780390dee11341368cab07ea03a42d187ef06360a141458847108a1cf4a118aab0ef20b840c28425031a107c89180df083201844c98995067e26420c6c7ef00a2103c01c85a3108a1e742c688f0830b113402880b5235a0614394917682c3014420784290071032e02880ca825b16540448362823b198430840fb84b62862003c00704ae0582033c17f0f6a3022003c067081e00e4003811d025a063407d83a9025a107c033840f025e154c3a9418d80ce103c01c80892452063419b84c700ce103c01c8703085a236445c802706b2226407580df08861b344ff418d80ce103c20f858d00721c0c2168ad30b46100432c82c10bd6009c22e8359113203ac06f89ef0c3227c20b0c00700ce103c08e8038825b019c2078039011204b20a9c3b90a421d4a096c067081e00e438180070826088c208411d8112104207dc067019715542074067812204b2003c007007204b4207400780ce04740488089121a05dc20783630196104c20a84c7091a195409380fb083a108499488c1083e15cc06f95e70f0e06842ad814d000d03ee03388bd001e047404484c706c6024420785e108021bec216819b23f61e7412c80fb056607842af855a81f7106415f840f024e074c20f814b054e51bc7f0855b01f60ea208ec06700361ba432d896512ae058445e890d02a6066c13e800f0f1a04720b0c06702c2006c2d3815a82c300dc00d406782c2063437f8067011210643e4825914d60d8c2e985cb098e43ac10984412ac506360c98337036a063434b856706b21b34033841902c210b438187c0831b06d40c9833706b21b340338419031a0b8c0b08051081e164c3818259054906d60b08229031a019c0c98419083e0cdc26382590ba61e742c9812f225612b20c9c08902c106360b0808900ce10640c68367098d063603384190fa60d6418d8413031a103c0b0870303260964a2b92c928ea109407580df13461b340e183370b4e0a520c6c09102c3019c0ce82ef10ae00e4438815f00d610cc207816101c605bca6984f1229e13ec00880a309ae4b4c8da41618072103c033815f05de006c372864710e2215c12c80510a9e1f4c0a0843300362d5c607853908d60df448a81b480eb4184166406780ea019c096c087033901d6216808900ea1bfc1298091081e06341d4812d0ab618cc8ec412d825a255c32d831b02c2017c345841f0f3a53ea129c0750dfe02241ac84c704a6014420785a3025a0b04221928d23c200044ea42538112131c03a83a90122103c09682d505ca136c67194fb091a0d8c12982af0b964bec22142d58752131c37f83590b4e0b0494884428583112c1fa935480eb01d4114c091081d01d6044833700ea11341d48587073e113cad482e506b2131c22584430bea1b342b3841b067a074c15f8229058231cc9428749052a11bc34a42c1966611bc59d42298ff6223438a872305aa1834592407581120cdc21684570dd2196c048840f025a0e7c2d0841f00be156c03a83a9030e161c319805f067a0d8c16083231506282c47f82fa80eb0cf448f822906c60c8c03a89108b4356a42c987a9095b0ea452094810ab5115e04487030122103c1b18089066e115c1d4856706b2) (ReplayFast.packedGroup 6 0x2d60a880b50e06001c02c811925a2108c1bb82230335054605a87030072243419285e10d7610040758161083a11c49178695249e0a5c4ad81e10a5a061c071853f02a20f020b0c90d093a127c2f081770e0610b49aa890303fe1484345875d251504660c68384816b1c0c01c8059000e112c1fa817705822dbc48180eb157225042f085e90bb6427464a909b0c1e330c8cb893505be0bac45f922d1696003c93a86790cf62ec415183bd027e574405a835308c64b1c1da40b58d9a07dc17e4039816a002c02c8007023200e4968843a8073002c028811907b6037422680b50c2e01640b084c10c9a1b1c165842907ea09b48c383f9213600e20b0c119039e02d208cc18502c202d402c80070232001c02c8051016a03742ce84eb089a44040c281b90e06088c968819b92860d0a01cc6cd007105860bb80b500b20374003818525a205820c2c0b5000e0374226861700a20fd407582b312060a6411f818508121d94577418581ca265a0b0d5db0d8e1934226859d09d6440402883770686039409385d0816b02d406ec051007902d6028800b000e03740b0859d016a0d4c0b38703058206c20b0c1770852113402884c105060a7c1ed83ff0bc222f448688d9080200342468341030611243e78481210a0fb421d40dd889a01440058059000e193405e83db07fe03943848cab080202d41fc86c9210a19c421d879d0cde172c3a18a63001a0fb407585570ef60c1205ec00700a2167405a835301ca037415980eb053a02f206ec051036a0d4a05ac7090802067a005c059016a579c00580dd2aa2069a06ec00b2bce12f402882790972058402c400babce001c02c800b01ba061419883bb0c2e24e496883c2830b002c06e95e700a2066c0c28007078a016427f894f03734b441bb419b89fe045c02c800b01ba01440b0c0b50d8e13f206ed5e702c2014406e8185078a23641a940dd89fe045c00395e701ba058405e819b06ae168c0cf81b587ea06c684283848337579c06e88d9033505861dd833111b20ed206ec0592aa202d2005c059016a554405a80592bb6579c05a800700b2037400582450b9a03740b0812f0b1a08b48b0917b07122f3c433837b042a086c01684df03c503760f584e101ba32ac0e5400b800e579c0b080b500160e2206bc42908f5002e0b0800b042a00bc896400b82c204bc005837b045902f6385870906ad002e09780d7035e014c10d83a511062204437858d034a02f400587a109be1432005cff5025e002c4758a4c8017103426e800b0392075445187ab168105860d88161077506c602883c5081232ac1a941af800606bc10d82f903b506be0d783a481af0c0406b92da834f12e425e827519560c9a0cdc35106620d14655826a832704bc1164185866201441a340f3a1d6009205ad5e7016a03cc096d253000d03ce09684ff000e0614028819303be0ddc37d80e507121634655890d03fe0dbc07587170c2a23c416f80f30e41064e27f811700a213fc1fd8ad303262b841fd86fb0bc222f40d3800d2152291c90f864512b1064e1fd8ad308a22dbc57086fb085a01440bb85e1117a069c3e7800d0902291a0c2c12d07760f0c04883bb15c20fec27f83c10b6215bc1988aeb147a32c2096c00700b213fc08b812d030a064c842816083270144968818da10a0d4a0c2c3c3058a0e12096c4ff022e112c1ec842d000e1c0c0c2812d02ee0b041fa8cc316de02440c682c50b46155c257835306ae027c1c4839f17720f743de92d30f9d06361da89430781061627f88b9022d058604883c0825b0cc4162826a816b001c02c8197016a0d24096839700a21134255816102ce4b44258842907ea330c13684a30672162c072894882c323640cb412d832e236429e819702ce24e408cd2d1096102d605a8118824b065c66183f502ce0e5c19c809f117e2e2208cd5e7072d02d60038051095602d4069d085096102d60038051095602d44a18166816b065c214844d07ea09b419c80510956001c09781970852467407287090b2613fc24b81b101d61444202881f016a08c44f24059800e034c09683e701ca01641f283e3024e03ac84284a108960fd448183e90b3206b40d2839f029a126454a83e307ea0f9c21582b307e22504963848509e2083c134948e81a7001c09683e701ca0f8c02c83e508560994069870304460d3c08c84990fa605cc669914f07e24b1c242411987c6468c50b803107ea128202cc00700b20dac08c812d07cd04661f18429210a128422583f5092e04bc1f192eb24260fa413683f080b30f8c003842d024a126409683e700b203941ae8401023104b604883e2824b09641f18703025a0d742f08aeb0d1a04941f4412d87c6001c048805987c60f9c0729085051222e402c821f069d046646c8a17069d04366e6813f280234ec05191590fbd03ee093897081971c54552408b82fe438201cc5990eca03ea003c0070072133404487be8073022c0658039010e103a065c0890117032c0ce808b0752160411440cb833a043438580cb06b210a408c84c70d8e0584221812d0bea107c2d38b9d27be27ac8558b99156614ec314802706960a445d041618232131c0ce80cb06b2022c49c95db082104b604583a909b604642638445025a110c1df91fe823306740968653021a1c2c065808b0752024408c85a72bce107a08cc40f033a)) (q (ReplayFast.packedGroup 6 0x13b4277868b02ee4b4a00ac00907ea0064012844f0dd22a3c52480132a0e027c2158015001e01641f68b4b245a14841768185052e29c2012c049004a00241fa91870bba009c5a580130032541c04f844f16de00cc5148041031e0524272818901de0ff4369817880930024012802716960fd402480658a46033202cc06d00260162024c0230031009600483f500260064227842b004a01241f780330c0e003c66e4049801a01241e9922d2416181c1f5403396de0fb41f783fd0c0e28a2012c009085600641fa80132a0e027c9838171089e462c00683ed07de181c7f3800f096e0bb467d809300460b848628bad0dee00946e680e900660a5c07c8058806715cc00480190066001c1fa9507002610ac032836d0222145c1cc91c10c960164897834706a60b0c255405988120e5496384d2804b09741de80611255008e004844f0dee035a00cc009002602ec4aa809301d602f400380e507ea112c02c8019016a240c30b8009057a2a5c36381248033002400980bb12aa024c05a8009002602ec4aa809301d602f400380e507ea112c02c842b1206006419c8167072e1f8c46c8127258e0d242028a1700da020c3c980248033004c04980bb017a00244aa800701ca03ac0bb83f50896240c5b780590856193401188d900321c2423d8573128217fc0628395024e1b244858671101606b2062c0090176112c21583f508f615cc0098093017a255400380e501d6240c02c8a15068a049c9638a17034a134c399814d041e04fc86a810a80470024215801300b202ec05e8955000e039404980eb07ea112c48183b506ae0a3401187e308f2242a05ec009002602ec4aa800707ea112c02c809308560f0407580e1018a0d4c05e8705095610243f186c90e12242a062c00912aa185c49c83472bb602d425540bb8126004c0a880bb078200f41bb40bb82a2001c02c8093002602ec07280eb25a200241e18581152e1b1c05a84b0817705440038093023205440039085017502f604980b5001102ee0a8809301d6001c07280590026049c00488d906860f0c200800701761d0c5318011091a4b1c0c1847f07c2263c09f826121964b941b740bb801223641a184010856172c2f084b10c9a22bc50b866f08fe0f84364826106dd01660498013001201641f383f112aa2afc20184a10d76129c2c0812716e6148c52b40938122002201ec8a5000d009609f89788047049c004842b06ba059c1da83570b0e4b1c3f1952f08c60f7409f94ff12b629ba009c023002600242ce84eb00a20094201800701d6039401e891f14820b1c3e9812703e100f60098009004a100c00380e500a203ac1fa859d004600dc37b8177007a01b446d88d7018a08fc46f8823210a0dba01ec009004a100c009800707ea034c0048023089a13ac21584270c96004c0128403000e03941fa8697017a0154018880f03ba10c40cd4025801202ec011c1510071004e0288009011e001c01c80bb07ea494c1bb400981ba00240c3832b03e612cc3b1819d01c2008c1f183bb004a05143f18013001200f40c3832b01260ec40a082590fa60dd41be830f1351024e1a8819d01c2004c24689de804b004c0c3832b001210cc01e802307c607cc25987c70b5645e423680250b72127407f815e8027061c1958009086600f41dd8013178222440af846d23c60092009c10100260d440c3832b001210cc01e802307c60eec2d581450fc6024c12c815f004a0afc8f1846d09e204f429c8ca512b6290a049c02307c60eec0c3832b007a16ac0a287e3020206740708009086603cc04941018012061c19584f50266143a079c5ab028206dc0de852902be26a41678950812728cc47280f280271d4c004c02307c6065c009815f01260024a9781448013061c195842f007a16ac448846d00460f8c09083bb09c61114326944f001214bc080409380460f8c0af8187065610bc01e819d091a54bc09980e1028a16ac9928fff012a488c2364013830e0cac01e819d00260f24974818d08d9004e0c3832b085e008c1f18197028a1b240498025002614946e64013833a00f40c3832b01c2008c278813b100200940a0816d07c60eec0a287e307620cf4217819103d612e491680132afa1a8c17b82811362273c4f6826304ce12a41d14013830e0cac278803d028205b4916819d01c2008c09d8801077605142bf83e3033e004c0d38521172e55641fb81de834f00f41d88a55053203e20cfc02307c600f41dd87e3140e07045d44093833a11b4049818d891a13d418440f38f26256c104409380460f8c0ce83bb032e22940ef81450d92061c195803d02820ec421784f501260d44995825503ea1c341be8224812719340c3832b2bb60d9433783f72bf501a62e78a928047008c0c683648047006c0cb819d00460d4453f80248047008c049801b032e01a40a286d3030e0cac8e183332a56057c1d8825502821b4c30b866f0ce2172c3ce837306e2432c52a4069830e0cac0cf85ab031a0eec0f984b3033a1bd407982b5004a057c8f1846d00d2114c45281de81e706341b283510036065c2e7819d043e03ca0cfc18d078a067400d819706ca1a5c0f584b9066600940cdd17b22c2000c017802d04424aa4126837f09cd06361dd8187065608040ef88a50339061e011809300a2579c1dd418581f2227467d41618e7a1de20a8c08f0045) (q (ReplayFast.packedGroup 6 0x15f201bc009091e00ec6b887f28067123c01d87f2804b090c00440238262051c84486271421007e1aa952322dd00660758aca802b0d8492c4013801213dc0bf845900a2021400a8013002e00340238043021e003c00e827b0186447c86f8725003e101c378802307220062011c6bf0a0a105c31883d6803f002400a80130086011c028800f09ee0074061911f0e521c6486f845902fe09ec00b810f008a00a40069103037e007c3088f210b6e30244628bbd0012007413d8f210ee60214003845907a20f5402b8055082e0e3410980d10d7a0a84a6f91cc803f002400a80130086011c028800f09ee0074061911f0e4a09ec86f8017001a1bc41e8841704fe0066004817f09ee043c22c9103037e17ec2fc8334802b0024044800900160064042845909ee05fc88181bf003e02048e78017001a0054203810f04a21e641e983d10b7e31dc78a8664803f002c0048019010a0144075845909ee05fc88181bf04ee0a14147801f08663c548a78061011624cc4c0401f80160024042800704f6038422c84f726da10bc13b817f050e0a14145828f0046044409f8061021e004400f8095004a3e6c0f6402582be578c4b0852d12a1008e005800908b213dc9b6842f010a001c0bf9103037e01449ba8061241e578c0708023273e268c4c287cb2a960662011c767024e258a00cc0090016116427b817f220606fc00c8f2904ee008c08493750022028c217803f0f3203248dc8c928047002400780191e520a2c13b943d027e057c004800b08b213dc0bf9103037e10bc030803f0116043ca4b911f00220fdc26483d307a231cc2eb809710c50066004845909ee05fc88181bf002e003402380432bea043c09f807b002a0064005800908b21e64128813f09ee05fc8e68c090ae2148c88f83d70e521784332401980161bc403991cd07ae2af41e840158012005cafa813f02fe13dc08791cd0a4e4cfa009c0091e5209ec2cb400f81120022005c06b0013003c009800b00a20f6c0a88007002a003c009801907fe0544003800b00a203ac004842907b6036c01c83f518de0fe404f89b48033002c0a88039000e003c028801307b603dc00ad0850875004e004808f026a001c07089c08017003c004800b073a10a400a82e501c2229421d83f5129e0d0450b801307fe00241ce88a50876112c0708217094a1c24048847b07b616c4093915b226220141bd8159035e24ec029401380260b9200ac009004a003c005839d002a229421d4015801e002c070804f002a1304004844f073a0fd408983ff00320f6c075858122f62a544ec802907da128c8a6862b09a900661ff800907ea10a42d683f9013e01da00ac00f001600240ad83ff011e48a400380138682087c004808f229a001a005c00f00160544003801302b6125c07081352452579c1da8331043e3722009c151000e002400983f52bce494c1e14013802a125c009401582a2001c07084970012113c214800f097a13841cb86f7012211ec2d883c1100a04ac09b822d071245ec51082f90e9d002e0a8800a8027136c01185732701003e0098019002a003c0048401006e16a446c811300662afc98380070bae05dc02083c3210a0f02020c009157e001c070842b114a108c1bb8343142e4b1c1f0810d08fd00ce004844f093a127c289936d0cc6198427c8033114a0092019c4d904921cba007c0090032005401b8401001e01948c5401580120054012c08f000d0056929804f001203840488015004a01b423f8013078603ac87b837702aa2332012c01500320024012803300823e84003804b0ae6169c024804d09620dbc07081568097002400c803300823e8400a8025000e024c011801301d601341e1844709620ddc02580e10b022dfc4f785cf06850136004803300823e84096404b8012113c21183c306ee01cc963847e8067005400480190026012c046803280970ed422f81890012113c1a992c708c601cc55f8119000d00ce01980068083009400a8019001201042d485a70092013455f800700ba426c00a80270796004c004808307860dbc0258058810700c48bd9095068d017600480150082013423a918a80b30dbc25880e102c901360048019002601242d4844f093a127c35d83c70a260f349b686630cc213e4026851f049208dc25380df13a1013602e82e6809316a422780eb157e562428f82e905b603b2020c04100121bdc00c4041804a005400980190012113c06b8403078e0f2c173804108421984900829516a23f9c02480a905e61d6456540498032010433080250012113c06b83c708420a547f3801324022d441e580150092002400c844f01ae0f2c1e380130fce1e040f2839280933f9c31d8bf3284620c4120816109160b7c1838611050a1412020c0090032113c06b8403002a0f2c17383c7085600949ca805f26da13b42778aa7040e010439f85ef0ef2170417082df014a0132020c013003200542438009089e035c1e3804116a21f9a020c0090032113c06b83c70a6a3f9c2de80e314ed009600a80090032113c009865b0dd24e5493a84ed09de00942018007006601041e58476808300242158019089e196c02f86e9116e3c3c345857b0a3a038c149811e806700540098385114a0ed2012c44f0cb649d4a838a4903a2144c531401580120064227842b07ea2dbc012865b0dd2292400a8a610a2a) (ReplayFast.packedGroup 6 0x164016801b0d2e16bc40280f500b624c45ac8b1116ba02fc1c186e1112e213c42f816b04de129c2a3854b23fe1e6a02dc009010a0dec02d8b150dc2225c44f884f109602dc1d280691359016e004837b010a015c02d827110ca217c429887f016e2f344f9806985ee03c202dc00906f6021416b81fb074a2acc43f8317109e02dc4f940458012007c1d9833d001e004c02c8003005a045c37a827b0d2e16bc4028a89150a2a041bc804500af1b8444b889f10be212c13882d717990116004800f0006045c13d801f239e0ecc0098059005a1bd400d861700b6011200fc009010a001c00780590006053402b803702fa045c009802d02ee1bd413d8ea108b6013400d805b2ac64f2400f405b801202140038255003d015e004805b0f8a1ee40be800f02ee000c08b86f504f63a8422d804d20da55b402b835f06d2028c85e405b8766003c00181170dea016400985af061a21143f5805b0012003c00181170dea09ec75081770ed6015c02c80850ec2004c8a2802d22b2293c24680af000d016e004800f00b2000c1d981170dea0c340a68013005a006c04280072846503c12a8055803e00de39681930bb100b60eb86cf0aea1be200fc01f0afa10f453f8766803f03948b081a1043e10e2001c00b0012003c001801f09e201640098177010a001c075802d00aa1c040a9805b006e148c26b817318e608bc0af8129020d0156004800f010a00b406f805901d610bc001801f09e2004c0bb800700864214093848f004a01541d9813f0f9657a4a74948f239e126c35b87df24760cb41398d0901420b444704055885e00242b9815f010a001c4589085034a06b40a68399004a1adc02a852912c50096004831d0049016e278842f0f8e14e4088914f003e1c040a98009001e057c042802d01be0164075842f0006007c2b984f10026001c84281a5035a05341cc8055045e163c26785490caa15aa02ac00908aa1adc8e7895104ee0182016c009001e000c00f8059002608ec419802d00aa0024005857d04be13c422a936d0c96011c21792c3049a10f40e2932b004e296c01040558afa0024005852304be13c422a936d0c96011c21792c3049e10f418f84c90ac6524a016c00b001213c402c8003001e08ec22a936d0c96021400380e100261be44198445008e1f6400f857302ee01348e7817d005a123426b922d0ece0fcc7cb85f107ee15f402a85d9000a1b1c8ff86a50a8a1342016c009010a001c22a87d9085e05dc02d815f116200b43b3870114ce088c032c57d0bb210f4017c2bf038e087c0ed402d80d24cac1a584350bb1000e005800909e20164009800f02ee0214003869708b6006c13d86f51d420134217807326da192c035881310121d9c2be80e100da011c8e7821d00b6057c458805500060004017802d25520934056832100c901b60058009000e038400d84f1085e1be422d936d0cc203ac03984bb230a102c086825d094e266a035c00b0012116c278936d0cc210bc0428059001e03ac0bb86f504f63a84039804d0036007c2b9801301be01ac25d9185021a34ec12e815f116245243e189a7035a0e641a682a327b62642035c009008e473c10e814d00b622c40d2401f801600240078177003e1bd413d8ea108b6013400d84f100b2004c0428007085e01cc8a9936d01d6523429987c30c9645240888d3b014612ec0239145239e08740a6810500d6037c005800f02be05dc0d1839900da0d2c01393c900420794151406d8e9209744c980c1132101ae3b3857d0bb229fc063843c803f002400584f100b2004c0078177003e01ac3ec823b08aa011c217936d0a6e14cc3e587b70f86127439785c3299e4a92035c00f00260164278801f2312010c2c0805d8012021400380e501d603ea021c00906221e5200fc00909e2004c021801f00fe017425b922d0e4a1ca44e2800b110d01a621e82bf25c50176004800b001e004c02c84f10222007c0a6805d00f201fc0818085000e0fcc7cb806926da0fdc1cd85d90416453410f8027087901a60058009001e004c02c84f10222007c0a6805d02ee01a42c083110f2a10cc3e384d714d101a60048085000e039400f814d0222069202ec009010a001c11d915b045d007e0048043001e04fc0af808500b203ac278801302ee001c034810f0022005c85f801f047608bc02e80e50b021d6c4f484a70ad602ac012870108661f1c353838f259227dc03a829703cd007e004800b02ee115424d91cf07e609dc139828b003e0e6c9b64069801248ec02e849b239e09dcb02405d8012021400384bb047608bc072858112fe27e42a689e88087002409f808500b203ac278801305c20bb4178804302f60284067804900ba335425a40658576139a02ec00902ee126cb02868e80b3021c004405780121cbc8a485fd2361012e004804b0f99013e8ff857c809b002417082ed02f62ef2025c0ab10b90126004817b292d00c6004800f00360214003804b00121a5c0078085000e012402684650872133c4638031087e0f7c3258eaa809b087c10a85d90e5a166c42d8643098a04bc67194fb118e00c421f83df26ee1eac23e81ba80971f343cd92730f610116004827b001e006c04280070546084c02280498012003c04280072112131403484ce808b42243cd4041801246645de403f80120bac83a811d0ad100e62ec843d14fe)))) (q (q (ReplayFast.packedGroup 6 0x1c00a800300564214113879a80571b442ec86cf0afa00ac3b340498012005c13d800f0036000c0428007008e473c794814d00aa015c004800f000602742d9808501d6012436886cf041a1d9a02bc09d0222015c3af93f10ecd015e04e907f0da21be496c86ce80ab005c09f8009001613c413d80471e5251cc007845b000605dc2da842f00e614ca024c00301be01241ca81270b020692024c0df0b3203ea00bc009002a000c0078049027e004c00b816f00aa1c3400c8043003e16d42bf83a700ba20ca02ac009001e005c0b780490026000c40840178012012400b8455010e004c001800f0b6a55bc02040178012012409f87df0142005c001801309e2523c8658015001e0204043828f0b6a2944ab780190086007c2bf87748093003c08b401f9f3a21ac36687cc802b00240438055002a007c37e80418012003c0b4401f8012015400a800f0476000c0428007002616d41179085003d00b60048003001e010436b40198012000c00786d1005a1b5a00ac009002a0fdc7cb401580120064001800f002616d400a86fd093605ec25b922d0e321c9403487d7027e0ca200ac009002642fc22a801900ae09dc024806900fa13c408780150fbd012600490bf09e248b40bd80490fbe04fc295806080d3000c00780130b6a01b202bc009002642fc001800f0b6a115402a8033003205dc02691cf096e48b40be906d00d21814347806b00ae01b62178a6880d7002400c800f08aa015401984f102ee299a02bc7250e32000c3eb805714d901a600483f71a91015e39287190fae25744c740558012000c13d86f100aa011c30091cf1032426428240558012002c007817704f61bc4750845b009a006400d84f100060214003801300ae01ac28286bf0c06105c036807500aa466425d85b500d203ac1d7887b0fcd01d6004806d0de209ec001801909e2004c02b806b001e0214003835b00d316d4091806880db0024378827b08b6000c00c84f10026015c03586bf0cc6105c2828ea1001e006c0bb873d0c7245243eb80a3027e263c85a895d054501ae86580b900a901a6368805ba10a122202bc0090de209ec00180130032003c75085b50012002c22d84f102ee454a02ad47d001100660098018808b0024095817f02be34cc1cf87a929710066004800f00320072019c033001100fe09c919f09961e2a00cc0090032003c001809d0b6605dc22d801b04f61bc4750804d0c4600fc28286bf0c06105c02a829700890156001817705ea0eac0a58386808b000c00782dd075e0c2c3ed815f00c2091a01fc009001e09ec3788ea100064d2c865838b007e0ebc185815f052e091a020c03b091100fe004879102ee116c8d887f70c060102016c0ab0f15007e004800f0476000c24481d900490066004800f000602742d9861702ee021408b869708b6006c13d86f11d42013400c9269007e007c3f2802c803f0024001800f022e006c13d86f1003200fc04285b3013a05dc750845b009a49a400f8697000e039406c881310121b3c36887670f4a2c645b0850303f6080c55b8639173d00b64f989ad138e26e401689f6807f002422d85790f120112016c379069a207c02b401f800e0bdc07380f1138e0be44dc40198012003c0bb81170de209ec750845b009a006c001809d0b66185c0428007003e1b44072802d00320bdc0788302805b002437880850d11007e15c812303664d643c484b71dda1f543a387e680330024007811704f6006c34b8003013a16cc04280070e4e1b441ca878b0dc2136c072889710be00643b487ab092a142200cc009010a27d45af8b17062e0de455a81fb04e1000e004800f02ee201400980590006045c2d7869708b6006c13d86f51d420134016801f003200c402a861700b6427c89b87f120da010415182f70ee200fc42484bb21661f74554873100d22d7c58b8ba106f207ec370827110be225a034c769172612fc5c7405b801209ec00d8697010a001c0fc82331fda180c12e850505462bf44ce8afb062a039c2b28afe80ab00240078003022e09ec37a80310032007c0af801300b200b40bb8ea108b6013400d85af010a001c02d831721420a4c14d806905be01541024069809a01044a28319014e42cc2a087dc80b7003c00181170032007c00d8059002600b412e80090dea09ec750801b08b605dc042800705460eb41db8bbd00ab053402a40318012116c3f5804480330024007801f02be004c02c8003005a05dc08b86f504f63a8422d804d003616bc0188047239e55dc10e9199213e4f24a8982a3007e0064a11876d03fa1f7439580458cc61afa00cc0090dea021442488470fd642cc3ee8719003100fe004845b20e618043b8864117a22122018c009001e000c08b86f504f63a840bb801f00260164016845b009a006c2d78085097600c48398211213e44dc3f880410ee22124859927a806300240af86f504f63a8434b8177010a00fc20393c916262a7c5b9875700620edc18982970986508c3bc873f03dd00c600481fb010a001ca898b4d168a0de417f82a9067e139c59380d92546274a00fc009001e05dc00181170dea09ec750845b009a0ecc00f91cf0062553411c803f279100c6004800f0006045c13d801f239e1bd402c8013008a016c30b803080b700240078003022e116c13d801f002605dc37a8ea1009a473c25d83b3067a) (q (ReplayFast.packedGroup 6 0x45c8f1801d02be08ec0a082591459006600180110d3e1b5402c801d05b1005e34286d1288e160a009c0130012001452592c7047500460058009000a292c08b843302ee021435387531e5617ac8e18257008e135c28c8218801f00240028a4b0dce1fb4001869d022e05dc0428007001e190c2c480e301324c94246875308ca51bc00e815f046a1be2007c009000a1bf452586e70fda000c34e8117064a088c0af858928de1192002c009010e0024002800f02ee006c0018019091e004416c840b0df2011c00b827b228a52740f485d9029a0604012843d2aee21342be82f50ca629d4011815e802f0024007801b010a001c00880190816011c00286f900060b642478177022e20cc217801707ee038c0ca857d01321b4436491b311864c9200bc011001e005c21e88331316006a00bc0090036003c0088833022e10bc00c840b147617643638017239e00240a68019001e004420580050df205dc426801b004e000c16c848f0afa18dc53a85cb02be0954a1581cc802f0024005800f003600442178019081628ec22a80050df213ac9b6800305b2123c0bb825f04ee09cc60d857d01d224bc12590c102be1e7412a83af05921612008c00b0012003c00c848f000a006c04280070156007c00881170622005c413888909d611649b6842f0c9600a412f856d0336485c0258a3b086d00a60058009001e045c22c84eb26da192c0238085000e039400d8115015605dc8e7814d034a166436b8029086e009402583f7032900a6004800f022e10bc00d80ab1112209c04280071476012c0cd856c80470ebca1592052a9900460058009001e021400d827b000e007c08a80ab0032123c002817701ca00442ac8835104a008c248842f230a4d4c267864b0b1e071c90b92a90646057c89184890b3206940d6814d029e0e840f48503005207ec02940238012003c042800700060352008c009010a001c072800f003609ec00f8115228a473c0a6822d034a068c2b983990022075c1c080370dea00c43f7802526d244dc6b5843880230024005801b010a001c00f811501ca09ec8e7814d034a15cc007914508b600642478177000610bc011802d09d64d4c63b802b22a614cc330801109e61b62016c005001e006c321802508c900ae005842f09d64d4c63b864b1141008e004842f022a006c042800701ca06942b9800f02ee009c28d91c3069645ec2ee8001232e06ac07e401f8012002c00d800f01560064247800502ee000c34e86a10cd209ec0ba91cf0daa0534012869f004e1b0401186530ae6163434884eb18ee228200cc009010a04b2002c009010a001c4528059000a007c00792c70815001600480870012003c015801f258e20cc2228085000e138c00c8005234500ae004827b008e07a40a691d9003d009600480851532001a00fc009001e006c001801f0cd2011c02c82d901561604350827b03d20534011c00900060b64042800701ca038c0d2401f8012021401e401b80120224004808700061aa43b3811501324a6c004800b010a03ac00d8023022e10bc3b380250f2a08f400380e500061aa408a817728e61154015878b003e16641fb8f971a920f3c06584af0bfe18b4317872f012e57441568b6b035900ae27580030b3e018a00fc009010a001c3e680eb0ece03940118117085e1e2c386801f0eca276450081f50c7a0b4c3d840258012000c3548115010a457400340238012000c35480870ece008c96387948047002c00480030d52006c0438767022a0214003827b008e07a40a6822d0ebe10bc07291450f9a05dca39823d293a060463b8a5d003a1ec4abb93c923862a9c78880eb0aee12bc51f878b03ea1d941158976803b00240428943000d006e0048085000e003c3cd9085010e1d9a00cc04f0ecd005e00480250475005600484370076133a009c009065e000e00480870012000c0078177010a007400c801b0046010400a80130fe900568c280088027002400e842f0032006c00780170082116c02f864b02be005400985d901361d9a009c009001e006c042801d0032008c21780270aba00240428019002a003c00e801b004653b400183c7002616d407580df1721008e0048015001e0214003802300721d9a011c009001e00540018085006a015200dc0090032003c00b815f003608ec058802c8033002c004801d09e2003c00b815f002a000c0bb8085000e006426b8753004602cc03240238b92160c0178460803300240058047003209ec794800f02ee51cc22a804d003a01cc2788017002a000c04285b501d6454c63394351595006600480150006003c04280070e1a006400f80130b6a03ac021857f0f1d0076004800f0046006c00e40238012003c00b8003004615cc033809c80470024007801702be00540018085000e00fc01580ab008a1c9c2e486d7179e008c13d84db09124b3438940458006005c01f87db001e005c0af8003002a00ac1cf806f115a05740d4831f029a34cc2d98070807f003c00b815f00061d9c3c5875f007e136c022879480571b442ec86cf0da6051a00bc009010e005c024802b00ae0024007801b002a05dc04280070fb21d9c8c2803880af00240158049002e003c04280150006015400d8035800e036c02d90850b1e1e6c53f80350316133a02ac009010a001c00a800f210a1312015c0090092005c007801b010a) (ReplayFast.packedGroup 4 0x14525803308b2045c0bb8f15086609442758003000e0cf445381430a72038433e8962801f00240438009000a005437e8a4b022e10cc0bb8033001e10842ea80170d15003e0058009000a003c5258117086600642138455002500660048005149600cc08b8177002e4ca400c40178012001400a86fd001e292c08b80030fa61f1c0af85b503b2005a00cc009000a292c01980150dfa045c219817708e6002400a80051496045c001832502850056004800b002200145258117086605dc001801508aa011c02c8019217e007493a84d70cbe006c2498d49003e050c12c87d30a6216d453583b307960db401090c505be2cc200fc009001600540028a4b022e05dc02c8019003a135c22a9275086614e49479200803b0024a3980051496045c0bb856109de13b435b849b25a6260200cc00b001201640028a4b022e0054a39804708aa10cc0bb83f3003649d427784ed00324b4c28c85010d25006e00480051496000c1cd8c1b0a0d0066004801508aa011c1f9808500b203aca3980051496045c2198177084213bc27692d3023616d43f3863524bd00560048011000a292c00c808700290066004800f010a001c00c88a509890066004800f000a292c0428007003222942b54019801202142038019001e001c968858f0012000c07180051496))) (q (ReplayFast.packedGroup 2 0x240028a4b022e004c0af832504b20214007805101d600cc22c81771e2a294c00880070bb210f4368821f0eca265c4c2863d134900560058009000a292c042800701c2045c0078051006611640bb8f1509d610cc009815f0fa614c42b982590006038c05681ad056e4fd2009c00b00120214007805101d6) (q (ReplayFast.packedGroup 1 0x11640bb8f1509d610cc009815f0fa614c42b983250006038c66f8011034a053400080152862124c8e7800d02c500060048085000e00048d140118016) (ReplayFast.packedGroup 0 0x1202240058009000a292c042800701c2045c00780510066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38228 : (runProg 6 (evenMask 217) (s38228,get4 s38228 0) p38228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [24, 58] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [24, 58] 1 0 (by decide))
  have Z5939 := (m.poolC false [51] [24, 58] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h22 h24 h36 h38 h44 h72 h74 h85 h88 h98 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u6 (R u1 Z40 1) 6) 10)
  have u70 := (R u6 Z247 6)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u134 := (R (R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u22 22) u38 38)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u199 := (R u134 Z3376 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u163 := (R Z3651 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u169 := (R Z3706 u204 204)
  have u172 := (R Z3732 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u177 := (R Z3773 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3415 u197 197)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3491 u197 197)
  have u149 := (R Z3517 u193 193)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s38228 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3262,Z7731,(R u1 Z9 1)⟩,⟨(R u27 Z953 27),Z5051,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u98 Z1856 98),Z6020,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2626,Z6881,Z2626,Z2626⟩⟩,⟨⟨Z352,Z3615,Z352,Z352⟩,⟨(R Z1200 u85 85),Z5228,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2093 121),Z6319,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2792,Z7159,Z2792,Z2792⟩⟩,⟨⟨(R (R Z643 u5 5) u141 141),Z4210,(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨(R u27 Z1400 27),(R Z5492 u22 22),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2330,Z6605,Z2330,Z2330⟩,⟨(R u88 Z2900 88),(R Z7414 u85 85),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z768,Z4933,Z768,Z768⟩,⟨(R u27 Z1565 27),(R Z5776 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u44 Z2442 44),Z6778,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u57 Z3110 57),Z7554,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3280,Z7792,(R (R u65 Z34 65) u97 97)⟩,⟨Z1009,Z5083,Z1009,Z1009⟩,⟨(R u101 Z1901 101),Z6135,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2654,Z7071,Z2654,Z2654⟩⟩,⟨⟨(R u65 Z443 65),Z3833,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u88 (R u72 Z1247 72) 88),(R Z5376 u36 36),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6366,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2816,Z7296,Z2816,Z2816⟩⟩,⟨⟨(R u6 Z679 6),Z4446,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1449,Z5594,Z1449,Z1449⟩,⟨Z2367,Z6624,Z2367,Z2367⟩,⟨(R u121 Z2938 121),Z7455,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z796,(R Z4961 u22 22),Z796,Z796⟩,⟨Z1625,Z5847,Z1625,Z1625⟩,⟨Z2465,Z6800,Z2465,Z2465⟩,⟨Z3166,(R Z7587 u85 85),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3312,Z7816,(R u65 Z118 65)⟩,⟨(R u88 Z1033 88),Z5125,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u37 Z1970 37),Z6155,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2695,Z7093,Z2695,Z2695⟩⟩,⟨⟨(R u91 Z541 91),Z3882,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1325,Z5408,Z1325,Z1325⟩,⟨(R u44 Z2227 44),(R Z6426 u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2857,Z7347,Z2857,Z2857⟩⟩,⟨⟨Z713,(R Z4578 u36 36),Z713,Z713⟩,⟨Z1503,Z5659,Z1503,Z1503⟩,⟨Z2389,Z6686,Z2389,Z2389⟩,⟨(R u121 Z2975 121),Z7478,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u72 Z821 72),Z4998,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5939,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u121 Z2523 121),Z6831,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3195,(R Z7623 u85 85),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3539,Z7848,(R u72 Z184 72)⟩,⟨Z1160,Z5162,Z1160,Z1160⟩,⟨(R (R (R Z2032 u36 36) u38 38) u168 168),Z6263,(R (R (R Z2032 u36 36) u38 38) u168 168),(R (R (R Z2032 u36 36) u38 38) u168 168)⟩,⟨(R u101 Z2738 101),Z7126,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4122,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1381 91),(R Z5461 u22 22),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2285 37),Z6526,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z2884 u24 24),Z7387,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z739,Z4905,Z739,Z739⟩,⟨Z1536,Z5736,Z1536,Z1536⟩,⟨Z2421,Z6743,Z2421,Z2421⟩,⟨Z3052,Z7519,Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z909 u2 2) u22 22) u146 146),Z5021,(R (R (R Z909 u2 2) u22 22) u146 146),(R (R (R Z909 u2 2) u22 22) u146 146)⟩,⟨(R (R Z1789 u36 36) u163 163),Z5994,(R (R Z1789 u36 36) u163 163),(R (R Z1789 u36 36) u163 163)⟩,⟨(R u98 Z2579 98),Z6859,(R u98 Z2579 98),(R u98 Z2579 98)⟩,⟨Z3211,Z7707,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3266,Z7772,(R u1 Z16 1)⟩,⟨(R u91 Z973 91),(R Z5058 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1879 37),Z6026,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2633,Z7054,Z2633,Z2633⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3619,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u88 Z1234 88),Z5294,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u121 Z2106 121),Z6330,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2797,Z7163,Z2797,Z2797⟩⟩,⟨⟨Z666,Z4250,Z666,Z666⟩,⟨(R u27 Z1404 27),(R Z5505 u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2350 u38 38) u174 174),Z6610,(R (R Z2350 u38 38) u174 174),(R (R Z2350 u38 38) u174 174)⟩,⟨(R u88 Z2904 88),(R Z7419 u85 85),(R u88 Z2904 88),(R u88 Z2904 88)⟩⟩,⟨⟨Z773,Z4945,Z773,Z773⟩,⟨(R u91 Z1585 91),(R Z5787 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u44 Z2446 44),Z6784,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u121 Z3132 121),Z7558,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨Z88,Z3284,Z7804,Z88⟩,⟨(R Z1015 u24 24),(R Z5090 u22 22),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u101 (R u98 Z1932 98) 101),Z6139,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,⟨Z2662,Z7077,Z2662,Z2662⟩⟩,⟨⟨(R u10 Z471 10),Z3841,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5382,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2177 44),Z6378,(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R Z2832 u183 183),Z7302,(R Z2832 u183 183),(R Z2832 u183 183)⟩⟩,⟨⟨(R u10 Z683 10),Z4490,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1469,(R Z5612 u36 36),Z1469,Z1469⟩,⟨Z2371,Z6658,Z2371,Z2371⟩,⟨(R u121 Z2942 121),Z7459,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z801 u8 8) u144 144),(R Z4965 u22 22),(R (R Z801 u8 8) u144 144),(R (R Z801 u8 8) u144 144)⟩,⟨(R Z1631 u24 24),Z5851,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2476,Z6804,Z2476,Z2476⟩,⟨Z3174,(R Z7601 u85 85),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3316,Z7835,(R u65 Z129 65)⟩,⟨Z1057,Z5134,Z1057,Z1057⟩,⟨(R u37 Z1974 37),Z6162,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2699,(R Z7101 u85 85),Z2699,Z2699⟩⟩,⟨⟨(R u91 Z554 91),Z4050,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1344,(R Z5431 u22 22),Z1344,Z1344⟩,⟨(R u44 Z2235 44),(R Z6444 u85 85),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2861,Z7364,Z2861,Z2861⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z4650,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z1510,Z5692,Z1510,Z1510⟩,⟨Z2398,Z6702,Z2398,Z2398⟩,⟨(R u121 Z2979 121),Z7482,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z840 1),Z5006,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u98 Z1753 98),Z5960,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R Z2537 u97 97),Z6836,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3199,(R Z7628 u85 85),Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z191,Z3564,Z7852,Z191⟩,⟨Z1164,Z5171,Z1164,Z1164⟩,⟨(R (R (R Z2036 u8 8) u36 36) u168 168),Z6274,(R (R (R Z2036 u8 8) u36 36) u168 168),(R (R (R Z2036 u8 8) u36 36) u168 168)⟩,⟨Z2755,Z7140,Z2755,Z2755⟩⟩,⟨⟨(R Z612 u74 74),Z4139,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1385 91),(R (R Z5467 u22 22) u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2299,Z6570,Z2299,Z2299⟩,⟨Z2888,Z7394,Z2888,Z2888⟩⟩,⟨⟨Z748,Z4909,Z748,Z748⟩,⟨Z1546,Z5749,Z1546,Z1546⟩,⟨Z2430,Z6747,Z2430,Z2430⟩,⟨Z3074,Z7534,Z3074,Z3074⟩⟩,⟨⟨Z925,Z5029,Z925,Z925⟩,⟨Z1811,Z5998,Z1811,Z1811⟩,⟨(R u98 Z2584 98),Z6869,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3236,Z7711,Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3271,Z7782,(R u65 Z21 65)⟩,⟨Z985,Z5065,Z985,Z985⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),Z6110,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165)⟩,⟨Z2644,Z7062,Z2644,Z2644⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z3776,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨(R u88 Z1238 88),(R Z5320 u22 22),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u44 (R u10 Z2121 10) 44),Z6336,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨Z2803,Z7167,Z2803,Z2803⟩⟩,⟨⟨Z671,(R Z4322 u22 22),Z671,Z671⟩,⟨(R u91 Z1424 91),Z5535,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2355 u38 38) u174 174),Z6615,(R (R Z2355 u38 38) u174 174),(R (R Z2355 u38 38) u174 174)⟩,⟨(R u57 Z2929 57),Z7436,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z777,(R Z4953 u22 22),Z777,Z777⟩,⟨(R u91 Z1592 91),Z5799,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2450,Z6789,Z2450,Z2450⟩,⟨(R u121 Z3142 121),Z7562,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3291,Z7808,(R u1 Z92 1)⟩,⟨(R u88 Z1021 88),(R Z5100 u22 22),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u101 (R u98 Z1937 98) 101),Z6147,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨Z2676,Z7081,Z2676,Z2676⟩⟩,⟨⟨(R (R u10 (R Z483 u2 2) 10) u138 138),Z3862,(R (R u10 (R Z483 u2 2) 10) u138 138),(R (R u10 (R Z483 u2 2) 10) u138 138)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5394,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2211,Z6387,Z2211,Z2211⟩,⟨Z2845,Z7306,Z2845,Z2845⟩⟩,⟨⟨Z687,Z4527,Z687,Z687⟩,⟨Z1489,Z5636,Z1489,Z1489⟩,⟨Z2376,Z6668,Z2376,Z2376⟩,⟨Z2946,Z7464,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z808 72),Z4978,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u88 Z1646 88),Z5857,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R Z2484 u108 108),(R Z6810 u85 85),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3180,(R Z7608 u85 85),Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z149,Z3463,Z7839,Z149⟩,⟨(R (R (R Z1067 u5 5) u22 22) u149 149),Z5144,(R (R (R Z1067 u5 5) u22 22) u149 149),(R (R (R Z1067 u5 5) u22 22) u149 149)⟩,⟨(R u101 Z1995 101),Z6166,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u37 Z2708 37),(R Z7105 u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z565,Z4074,Z565,Z565⟩,⟨(R Z1356 u74 74),(R Z5438 u22 22),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u172 172),Z6502,(R (R u44 (R Z2245 u36 36) 44) u172 172),(R (R u44 (R Z2245 u36 36) 44) u172 172)⟩,⟨Z2867,Z7372,Z2867,Z2867⟩⟩,⟨⟨Z726,Z4678,Z726,Z726⟩,⟨(R (R Z1521 u22 22) u158 158),(R Z5714 u36 36),(R (R Z1521 u22 22) u158 158),(R (R Z1521 u22 22) u158 158)⟩,⟨(R Z2406 u175 175),Z6732,(R Z2406 u175 175),(R Z2406 u175 175)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7486,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z878 u85 85),(R Z5013 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5968,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R Z2564 u34 34),Z6850,(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3203,Z7697,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),Z3578,(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨(R Z1173 u24 24),Z5178,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u72 Z2046 72),Z6290,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u182 182),Z7144,(R (R (R Z2777 u22 22) u38 38) u182 182),(R (R (R Z2777 u22 22) u38 38) u182 182)⟩⟩,⟨⟨(R Z616 u108 108),Z4154,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1390 91),(R Z5473 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2311 101),Z6578,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u88 Z2892 88),(R Z7398 u85 85),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z753,Z4914,Z753,Z753⟩,⟨Z1550,(R Z5757 u36 36),Z1550,Z1550⟩,⟨Z2434,Z6768,Z2434,Z2434⟩,⟨Z3096,Z7540,Z3096,Z3096⟩⟩,⟨⟨Z932,Z5037,Z932,Z932⟩,⟨(R Z1815 u97 97),Z6008,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2594,Z6873,Z2594,Z2594⟩,⟨Z3246,Z7722,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3275,Z7786,(R u65 Z26 65)⟩,⟨Z999,Z5072,Z999,Z999⟩,⟨(R u101 Z1893 101),(R Z6118 u85 85),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2648,Z7066,Z2648,Z2648⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3828,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u88 (R u72 Z1243 72) 88),(R Z5326 u22 22),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u44 (R u10 Z2133 10) 44),Z6343,(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,⟨Z2811,Z7171,Z2811,Z2811⟩⟩,⟨⟨Z675,(R Z4358 u22 22),Z675,Z675⟩,⟨(R u91 Z1429 91),Z5570,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2361,Z6620,Z2361,Z2361⟩,⟨(R u121 Z2933 121),Z7441,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z783,(R Z4957 u22 22),Z783,Z783⟩,⟨Z1606,Z5839,Z1606,Z1606⟩,⟨(R u44 Z2454 44),(R Z6793 u85 85),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R u121 Z3150 121),Z7566,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3297,Z7812,(R u1 Z103 1)⟩,⟨(R u88 Z1028 88),Z5118,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u37 Z1960 37),Z6151,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2682,Z7089,Z2682,Z2682⟩⟩,⟨⟨(R u27 Z520 27),Z3875,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1318,Z5402,Z1318,Z1318⟩,⟨(R Z2220 u108 108),Z6398,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2853,Z7317,Z2853,Z2853⟩⟩,⟨⟨(R u6 Z691 6),Z4546,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R Z1498 u85 85),Z5647,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2380,Z6675,Z2380,Z2380⟩,⟨(R u57 Z2953 57),Z7474,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u72 Z817 72),Z4984,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1651,Z5871,Z1651,Z1651⟩,⟨(R u57 Z2490 57),(R Z6815 u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3188,(R Z7618 u85 85),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),Z3510,Z7844,(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u88 Z1136 88),(R Z5151 u36 36),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u101 Z1999 101),Z6235,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u37 Z2720 37),Z7122,(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R u44 Z574 44),Z4098,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1377 27),(R Z5447 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2276,Z6516,Z2276,Z2276⟩,⟨Z2876,Z7376,Z2876,Z2876⟩⟩,⟨⟨Z731,Z4710,Z731,Z731⟩,⟨Z1529,Z5725,Z1529,Z1529⟩,⟨Z2415,Z6737,Z2415,Z2415⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7497 u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z898,(R Z5017 u36 36),Z898,Z898⟩,⟨Z1765,Z5976,Z1765,Z1765⟩,⟨Z2571,Z6854,Z2571,Z2571⟩,⟨Z3207,Z7702,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u72 Z331 72),Z3593,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u88 Z1183 88),Z5184,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u72 Z2057 72),Z6314,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2784,Z7149,Z2784,Z2784⟩⟩,⟨⟨Z631,Z4174,Z631,Z631⟩,⟨(R u27 Z1395 27),(R Z5485 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2320 101),Z6588,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2896,Z7406,Z2896,Z2896⟩⟩,⟨⟨Z760,Z4920,Z760,Z760⟩,⟨(R u27 Z1558 27),(R Z5771 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2438,Z6774,Z2438,Z2438⟩,⟨(R Z3102 u108 108),Z7544,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z936,Z5041,Z936,Z936⟩,⟨(R u98 Z1848 98),Z6016,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2606,Z6877,Z2606,Z2606⟩,⟨Z3257,Z7726,Z3257,Z3257⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3263,Z7732,(R u1 Z10 1)⟩,⟨(R u27 Z954 27),Z5052,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u98 Z1857 98),Z6021,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2627,Z6882,Z2627,Z2627⟩⟩,⟨⟨(R u72 Z384 72),Z3616,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u88 Z1229 88),Z5251,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u121 Z2096 121),Z6320,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2793,Z7160,Z2793,Z2793⟩⟩,⟨⟨Z645,Z4222,Z645,Z645⟩,⟨(R u27 Z1401 27),(R Z5493 u22 22),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2332,Z6606,Z2332,Z2332⟩,⟨(R u88 Z2901 88),(R Z7415 u85 85),(R u88 Z2901 88),(R u88 Z2901 88)⟩⟩,⟨⟨Z770,Z4934,Z770,Z770⟩,⟨(R u27 Z1570 27),(R Z5779 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2443,Z6779,Z2443,Z2443⟩,⟨(R u57 Z3111 57),Z7555,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3281,Z7793,(R u65 Z64 65)⟩,⟨(R Z1011 u24 24),Z5084,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u101 Z1902 101),Z6136,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2656,Z7073,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z450 65),Z3835,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u88 Z1249 88),(R Z5377 u36 36),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z2170,Z6370,Z2170,Z2170⟩,⟨Z2824,Z7298,Z2824,Z2824⟩⟩,⟨⟨(R u6 Z680 6),Z4470,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1455,Z5601,Z1455,Z1455⟩,⟨Z2368,Z6626,Z2368,Z2368⟩,⟨(R u121 Z2939 121),Z7456,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z798 u8 8) u144 144),(R Z4962 u22 22),(R (R Z798 u8 8) u144 144),(R (R Z798 u8 8) u144 144)⟩,⟨(R Z1627 u24 24),Z5848,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2469,Z6801,Z2469,Z2469⟩,⟨Z3169,(R Z7597 u85 85),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3313,Z7817,(R u65 Z125 65)⟩,⟨(R u88 Z1034 88),Z5126,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u37 Z1971 37),Z6156,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2696,Z7094,Z2696,Z2696⟩⟩,⟨⟨(R u91 Z544 91),Z3883,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u10 Z1326 10),Z5409,(R u10 Z1326 10),(R u10 Z1326 10)⟩,⟨(R u44 Z2229 44),(R Z6434 u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2858,Z7349,Z2858,Z2858⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z4598,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1504,Z5660,Z1504,Z1504⟩,⟨Z2392,Z6690,Z2392,Z2392⟩,⟨(R u121 Z2976 121),Z7479,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z826,(R Z5002 u36 36),Z826,Z826⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5957,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u121 Z2525 121),Z6833,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3196,(R Z7625 u85 85),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3540,Z7849,(R u72 Z185 72)⟩,⟨Z1161,Z5164,Z1161,Z1161⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),Z6264,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R u101 Z2740 101),Z7127,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u44 (R u10 Z581 10) 44),Z4126,(R u44 (R u10 Z581 10) 44),(R u44 (R u10 Z581 10) 44)⟩,⟨(R u91 Z1382 91),(R Z5462 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2291 37),Z6530,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z2885 u24 24),Z7390,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z742,(R Z4906 u22 22),Z742,Z742⟩,⟨Z1539,Z5737,Z1539,Z1539⟩,⟨Z2424,Z6744,Z2424,Z2424⟩,⟨(R u44 Z3066 44),Z7521,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z913,Z5022,Z913,Z913⟩,⟨(R Z1791 u163 163),Z5995,(R Z1791 u163 163),(R Z1791 u163 163)⟩,⟨Z2580,Z6860,Z2580,Z2580⟩,⟨Z3219,Z7708,Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),Z3268,Z7773,(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129)⟩,⟨(R u91 Z977 91),Z5061,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1880 37),Z6027,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2639,Z7057,Z2639,Z2639⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z3620,(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R Z5313 u22 22),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R Z2112 u97 97),Z6333,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2800,Z7164,Z2800,Z2800⟩⟩,⟨⟨Z668,Z4266,Z668,Z668⟩,⟨(R u91 Z1421 91),(R Z5506 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2351 u38 38) u174 174),Z6612,(R (R Z2351 u38 38) u174 174),(R (R Z2351 u38 38) u174 174)⟩,⟨(R u88 Z2905 88),(R Z7420 u85 85),(R u88 Z2905 88),(R u88 Z2905 88)⟩⟩,⟨⟨Z774,Z4946,Z774,Z774⟩,⟨(R u91 Z1586 91),Z5789,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u44 Z2447 44),Z6785,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R u121 Z3136 121),Z7559,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3285 u192 192),Z7805,(R u1 Z89 1)⟩,⟨(R u88 Z1016 88),(R Z5091 u22 22),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u101 Z1933 101),Z6140,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2665,Z7078,Z2665,Z2665⟩⟩,⟨⟨(R u10 Z475 10),Z3859,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5383,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2179 44),Z6382,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2833,Z7303,Z2833,Z2833⟩⟩,⟨⟨(R u10 Z684 10),Z4498,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1470,Z5618,Z1470,Z1470⟩,⟨Z2373,Z6665,Z2373,Z2373⟩,⟨(R u121 Z2943 121),Z7460,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z802 u8 8) u144 144),(R Z4969 u36 36),(R (R Z802 u8 8) u144 144),(R (R Z802 u8 8) u144 144)⟩,⟨(R u88 Z1634 88),Z5852,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2477,Z6805,Z2477,Z2477⟩,⟨Z3175,(R Z7603 u85 85),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3339,Z7836,(R u65 Z130 65)⟩,⟨(R (R (R Z1063 u5 5) u22 22) u149 149),Z5136,(R (R (R Z1063 u5 5) u22 22) u149 149),(R (R (R Z1063 u5 5) u22 22) u149 149)⟩,⟨(R u101 Z1985 101),Z6163,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2700,(R Z7102 u85 85),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z557 91),Z4051,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1351,(R Z5432 u22 22),Z1351,Z1351⟩,⟨(R u44 Z2236 44),(R Z6446 u85 85),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2862,Z7366,Z2862,Z2862⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4662,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1512,(R Z5708 u36 36),Z1512,Z1512⟩,⟨Z2400,Z6704,Z2400,Z2400⟩,⟨(R u121 Z2980 121),Z7483,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u1 Z842 1),Z5008,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u98 Z1754 98),Z5965,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2541,Z6837,Z2541,Z2541⟩,⟨Z3200,(R Z7629 u85 85),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3572,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1167,Z5174,Z1167,Z1167⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),Z6278,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168)⟩,⟨Z2764,Z7141,Z2764,Z2764⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4142,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1387 91),(R (R Z5468 u22 22) u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2304 101),Z6571,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u88 Z2889 88),Z7395,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z750,Z4910,Z750,Z750⟩,⟨Z1547,Z5750,Z1547,Z1547⟩,⟨Z2431,Z6764,Z2431,Z2431⟩,⟨Z3089,Z7535,Z3089,Z3089⟩⟩,⟨⟨Z927,Z5033,Z927,Z927⟩,⟨(R Z1812 u97 97),Z5999,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u98 Z2586 98),Z6870,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3239,Z7719,Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3272,Z7783,(R u65 Z22 65)⟩,⟨Z989,Z5066,Z989,Z989⟩,⟨(R u101 Z1889 101),Z6111,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2645,Z7063,Z2645,Z2645⟩⟩,⟨⟨(R u72 (R Z401 u70 70) 72),Z3786,(R u72 (R Z401 u70 70) 72),(R u72 (R Z401 u70 70) 72)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R Z5322 u22 22),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u10 Z2124 10),Z6338,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨Z2804,Z7168,Z2804,Z2804⟩⟩,⟨⟨(R u10 Z672 10),(R (R Z4331 u22 22) u36 36),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1426 91),(R Z5544 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2356,Z6616,Z2356,Z2356⟩,⟨(R u121 Z2930 121),Z7438,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z778,(R Z4954 u22 22),Z778,Z778⟩,⟨(R u91 Z1596 91),Z5819,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2451,Z6790,Z2451,Z2451⟩,⟨(R u121 Z3143 121),Z7563,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3293,Z7809,(R u1 Z99 1)⟩,⟨(R u88 Z1022 88),(R Z5101 u22 22),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u101 Z1939 101),Z6148,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2677,(R Z7082 u85 85),Z2677,Z2677⟩⟩,⟨⟨(R (R u10 (R Z484 u2 2) 10) u138 138),Z3864,(R (R u10 (R Z484 u2 2) 10) u138 138),(R (R u10 (R Z484 u2 2) 10) u138 138)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5399,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2214,Z6388,Z2214,Z2214⟩,⟨Z2847,Z7312,Z2847,Z2847⟩⟩,⟨⟨(R u10 (R u6 Z688 6) 10),Z4530,(R u10 (R u6 Z688 6) 10),(R u10 (R u6 Z688 6) 10)⟩,⟨(R Z1494 u85 85),Z5637,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2377,Z6670,Z2377,Z2377⟩,⟨(R u57 Z2947 57),Z7465,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u72 Z812 72),Z4980,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u88 Z1647 88),Z5863,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2485,(R Z6812 u85 85),Z2485,Z2485⟩,⟨Z3181,(R Z7609 u85 85),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z3465,Z7840,(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R (R Z1068 u5 5) u149 149),Z5145,(R (R Z1068 u5 5) u149 149),(R (R Z1068 u5 5) u149 149)⟩,⟨(R u101 Z1996 101),Z6167,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u37 Z2710 37),(R Z7106 u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u10 Z566 10),Z4078,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R Z1357 u74 74),(R Z5440 u22 22),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R (R u44 Z2246 44) u172 172),Z6503,(R (R u44 Z2246 44) u172 172),(R (R u44 Z2246 44) u172 172)⟩,⟨Z2870,Z7373,Z2870,Z2870⟩⟩,⟨⟨Z727,Z4682,Z727,Z727⟩,⟨(R (R Z1524 u22 22) u158 158),(R Z5716 u36 36),(R (R Z1524 u22 22) u158 158),(R (R Z1524 u22 22) u158 158)⟩,⟨Z2409,Z6733,Z2409,Z2409⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7487,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z883,(R Z5014 u36 36),Z883,Z883⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5970,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R Z2567 u34 34),Z6851,(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨Z3204,Z7699,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),Z3579,(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨(R u88 Z1180 88),Z5179,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2054,Z6294,Z2054,Z2054⟩,⟨(R (R (R Z2778 u22 22) u38 38) u182 182),Z7146,(R (R (R Z2778 u22 22) u38 38) u182 182),(R (R (R Z2778 u22 22) u38 38) u182 182)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4158,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1392 91),(R Z5474 u22 22),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2313 101),Z6579,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2893,Z7402,Z2893,Z2893⟩⟩,⟨⟨Z754,Z4915,Z754,Z754⟩,⟨Z1551,(R Z5761 u36 36),Z1551,Z1551⟩,⟨Z2435,Z6770,Z2435,Z2435⟩,⟨(R Z3099 u108 108),Z7541,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z933,Z5038,Z933,Z933⟩,⟨(R Z1817 u97 97),Z6010,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2597,Z6874,Z2597,Z2597⟩,⟨Z3247,Z7723,Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3277,Z7787,(R u65 Z28 65)⟩,⟨Z1003,Z5076,Z1003,Z1003⟩,⟨(R u101 Z1895 101),Z6126,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2649,Z7067,Z2649,Z2649⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3829,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z5347,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u10 Z2136 10),Z6344,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨Z2813,Z7172,Z2813,Z2813⟩⟩,⟨⟨(R u10 (R u6 Z676 6) 10),Z4398,(R u10 (R u6 Z676 6) 10),(R u10 (R u6 Z676 6) 10)⟩,⟨(R u91 Z1430 91),Z5571,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2362,Z6621,Z2362,Z2362⟩,⟨(R u121 Z2934 121),Z7442,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z784,(R Z4958 u22 22),Z784,Z784⟩,⟨Z1616,Z5842,Z1616,Z1616⟩,⟨Z2455,Z6795,Z2455,Z2455⟩,⟨Z3155,(R Z7580 u85 85),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3302,Z7813,(R u1 Z104 1)⟩,⟨Z1029,Z5120,Z1029,Z1029⟩,⟨(R u37 Z1961 37),Z6152,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2688,Z7090,Z2688,Z2688⟩⟩,⟨⟨(R u27 Z522 27),Z3876,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u10 Z1319 10),Z5403,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R Z2221 u108 108),(R Z6414 u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2854,Z7318,Z2854,Z2854⟩⟩,⟨⟨Z700,(R Z4566 u36 36),Z700,Z700⟩,⟨(R Z1499 u85 85),Z5649,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2381,Z6678,Z2381,Z2381⟩,⟨(R u57 Z2954 57),Z7475,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u72 Z818 72),Z4986,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u88 Z1652 88),Z5872,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R Z2511 u177 177),(R Z6816 u85 85),(R Z2511 u177 177),(R Z2511 u177 177)⟩,⟨Z3192,(R Z7619 u85 85),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3512,Z7845,(R u72 Z172 72)⟩,⟨Z1139,(R Z5153 u36 36),Z1139,Z1139⟩,⟨(R u101 Z2000 101),Z6236,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u101 Z2729 101),Z7123,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u10 Z576 10),Z4106,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1378 91),(R Z5452 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2278 37),Z6518,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z2881 u24 24),Z7384,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z732,Z4714,Z732,Z732⟩,⟨Z1530,Z5732,Z1530,Z1530⟩,⟨Z2416,Z6739,Z2416,Z2416⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7514,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R (R Z904 u2 2) u22 22) u146 146),(R Z5018 u36 36),(R (R (R Z904 u2 2) u22 22) u146 146),(R (R (R Z904 u2 2) u22 22) u146 146)⟩,⟨(R (R Z1786 u36 36) u163 163),(R Z5978 u85 85),(R (R Z1786 u36 36) u163 163),(R (R Z1786 u36 36) u163 163)⟩,⟨(R u98 Z2573 98),Z6855,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3208,Z7703,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u72 Z332 72),Z3595,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u88 Z1184 88),Z5187,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2058,Z6316,Z2058,Z2058⟩,⟨Z2786,Z7150,Z2786,Z2786⟩⟩,⟨⟨(R (R Z639 u5 5) u141 141),Z4178,(R (R Z639 u5 5) u141 141),(R (R Z639 u5 5) u141 141)⟩,⟨(R u27 Z1396 27),(R Z5489 u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2322 101),Z6590,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2897,Z7407,Z2897,Z2897⟩⟩,⟨⟨Z761,(R Z4922 u22 22),Z761,Z761⟩,⟨(R u27 Z1559 27),(R Z5773 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2439,Z6775,Z2439,Z2439⟩,⟨(R Z3103 u108 108),Z7545,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u27 Z941 27),Z5043,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1850,Z6017,Z1850,Z1850⟩,⟨Z2616,Z6878,Z2616,Z2616⟩,⟨Z3258,Z7727,Z3258,Z3258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3264,Z7770,(R u1 Z11 1)⟩,⟨(R u91 Z967 91),Z5053,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u98 Z1860 98),Z6022,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2630,Z6883,Z2630,Z2630⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3617,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z5261,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u121 Z2100 121),Z6326,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2794,Z7161,Z2794,Z2794⟩⟩,⟨⟨Z647,Z4226,Z647,Z647⟩,⟨(R u27 Z1402 27),(R Z5499 u22 22),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2341,Z6607,Z2341,Z2341⟩,⟨Z2902,(R Z7417 u85 85),Z2902,Z2902⟩⟩,⟨⟨Z771,(R Z4937 u22 22),Z771,Z771⟩,⟨(R u27 Z1571 27),(R Z5780 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2444,(R Z6780 u85 85),Z2444,Z2444⟩,⟨(R u57 Z3112 57),Z7556,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3282,Z7794,(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1012 u24 24),Z5085,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u101 Z1903 101),Z6137,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2658,Z7074,Z2658,Z2658⟩⟩,⟨⟨(R Z455 u74 74),Z3837,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1254,(R Z5378 u36 36),Z1254,Z1254⟩,⟨(R u44 Z2172 44),Z6371,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R Z2827 u183 183),Z7299,(R Z2827 u183 183),(R Z2827 u183 183)⟩⟩,⟨⟨Z681,(R Z4474 u36 36),Z681,Z681⟩,⟨Z1456,Z5603,Z1456,Z1456⟩,⟨Z2369,Z6628,Z2369,Z2369⟩,⟨(R u121 Z2940 121),Z7457,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z799 u8 8) u144 144),(R Z4963 u22 22),(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨(R Z1628 u24 24),Z5849,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2471,Z6802,Z2471,Z2471⟩,⟨Z3172,(R Z7599 u85 85),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3314,Z7833,(R u65 Z126 65)⟩,⟨Z1039,Z5127,Z1039,Z1039⟩,⟨(R u37 Z1972 37),Z6158,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2697,(R Z7098 u85 85),Z2697,Z2697⟩⟩,⟨⟨(R u91 Z546 91),Z3884,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u10 Z1327 10),Z5412,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u44 Z2230 44),(R Z6438 u85 85),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2859,Z7350,Z2859,Z2859⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4622,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1506,(R Z5665 u36 36),Z1506,Z1506⟩,⟨Z2394,Z6694,Z2394,Z2394⟩,⟨(R u121 Z2977 121),Z7480,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z830,Z5003,Z830,Z830⟩,⟨(R u98 Z1750 98),Z5958,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u121 Z2529 121),Z6834,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3197,(R Z7626 u85 85),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3542,Z7850,(R u72 Z186 72)⟩,⟨Z1162,Z5165,Z1162,Z1162⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),Z6270,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R Z2748 u85 85),Z7137,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4130 u22 22),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1383 91),(R Z5463 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2294 37),Z6532,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z2886,Z7392,Z2886,Z2886⟩⟩,⟨⟨Z745,Z4907,Z745,Z745⟩,⟨Z1544,Z5747,Z1544,Z1544⟩,⟨Z2427,Z6745,Z2427,Z2427⟩,⟨(R u44 Z3069 44),Z7531,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z916,Z5025,Z916,Z916⟩,⟨Z1799,Z5996,Z1799,Z1799⟩,⟨(R u98 Z2581 98),Z6861,(R u98 Z2581 98),(R u98 Z2581 98)⟩,⟨Z3233,Z7709,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3269,Z7774,(R u65 Z19 65)⟩,⟨(R u91 Z980 91),Z5062,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1882 37),Z6028,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2641,Z7059,Z2641,Z2641⟩⟩,⟨⟨(R u72 Z397 72),Z3739,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u88 Z1236 88),(R Z5316 u22 22),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2117,Z6334,Z2117,Z2117⟩,⟨Z2801,Z7165,Z2801,Z2801⟩⟩,⟨⟨Z669,Z4290,Z669,Z669⟩,⟨(R u91 Z1422 91),(R Z5507 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2353 u38 38) u174 174),Z6613,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,⟨Z2906,(R Z7421 u85 85),Z2906,Z2906⟩⟩,⟨⟨Z775,Z4948,Z775,Z775⟩,⟨(R u91 Z1590 91),Z5793,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u44 Z2448 44),Z6787,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R u121 Z3137 121),Z7560,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3289 u192 192),Z7806,(R u1 Z90 1)⟩,⟨Z1018,(R (R Z5092 u22 22) u36 36),Z1018,Z1018⟩,⟨(R u101 Z1934 101),Z6145,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2674,Z7079,Z2674,Z2674⟩⟩,⟨⟨(R (R u10 (R Z480 u2 2) 10) u138 138),Z3860,(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R u10 (R Z480 u2 2) 10) u138 138)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5387,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2181,Z6385,Z2181,Z2181⟩,⟨Z2834,Z7304,Z2834,Z2834⟩⟩,⟨⟨(R u6 Z685 6),Z4506,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1476,Z5634,Z1476,Z1476⟩,⟨Z2374,Z6666,Z2374,Z2374⟩,⟨(R u121 Z2944 121),Z7462,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z803 u8 8) u144 144),Z4972,(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨(R u88 Z1641 88),Z5853,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2481,(R Z6807 u85 85),Z2481,Z2481⟩,⟨Z3176,(R Z7606 u85 85),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z139,Z3341,Z7837,Z139⟩,⟨(R (R (R Z1065 u5 5) u22 22) u149 149),Z5139,(R (R (R Z1065 u5 5) u22 22) u149 149),(R (R (R Z1065 u5 5) u22 22) u149 149)⟩,⟨(R u101 Z1986 101),Z6164,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u37 Z2703 37),(R Z7103 u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z558 91),Z4054,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1354 u74 74),(R Z5434 u22 22),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u44 Z2239 44),Z6498,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2864,Z7368,Z2864,Z2864⟩⟩,⟨⟨Z724,Z4670,Z724,Z724⟩,⟨Z1513,(R Z5710 u36 36),Z1513,Z1513⟩,⟨Z2401,Z6706,Z2401,Z2401⟩,⟨(R u121 Z2981 121),Z7484,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z859 65),Z5009,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u98 Z1758 98),Z5966,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2548,Z6838,Z2548,Z2548⟩,⟨Z3201,(R Z7631 u85 85),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3574,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1170 u24 24),Z5175,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2043,Z6282,Z2043,Z2043⟩,⟨(R (R Z2774 u38 38) u182 182),Z7142,(R (R Z2774 u38 38) u182 182),(R (R Z2774 u38 38) u182 182)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4146,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1388 91),(R (R Z5469 u22 22) u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2307 101),Z6572,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2890,Z7396,Z2890,Z2890⟩⟩,⟨⟨Z751,(R Z4911 u36 36),Z751,Z751⟩,⟨Z1548,Z5751,Z1548,Z1548⟩,⟨Z2432,Z6765,Z2432,Z2432⟩,⟨Z3091,Z7537,Z3091,Z3091⟩⟩,⟨⟨Z930,Z5035,Z930,Z930⟩,⟨(R Z1813 u97 97),Z6000,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u98 Z2587 98),Z6871,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3240,Z7720,Z3240,Z3240⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3273,Z7784,(R u65 Z24 65)⟩,⟨Z992,Z5070,Z992,Z992⟩,⟨(R u101 Z1891 101),Z6112,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2646,Z7064,Z2646,Z2646⟩⟩,⟨⟨Z406,Z3787,Z406,Z406⟩,⟨(R u88 Z1240 88),(R Z5323 u22 22),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u44 Z2129 44),Z6341,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2805,Z7169,Z2805,Z2805⟩⟩,⟨⟨(R u6 Z673 6),(R Z4346 u22 22),(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u91 Z1427 91),Z5568,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2358,Z6618,Z2358,Z2358⟩,⟨(R u121 Z2931 121),Z7439,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z780,(R Z4955 u22 22),Z780,Z780⟩,⟨(R u91 Z1597 91),Z5820,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u44 Z2452 44),Z6791,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R u121 Z3144 121),Z7564,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3294,Z7810,(R u1 Z100 1)⟩,⟨(R u88 Z1026 88),Z5115,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1958,Z6149,Z1958,Z1958⟩,⟨Z2678,Z7086,Z2678,Z2678⟩⟩,⟨⟨(R (R u10 (R Z485 u2 2) 10) u138 138),Z3873,(R (R u10 (R Z485 u2 2) 10) u138 138),(R (R u10 (R Z485 u2 2) 10) u138 138)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5400,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2217 u108 108),Z6390,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2850,Z7315,Z2850,Z2850⟩⟩,⟨⟨(R u10 (R u6 Z689 6) 10),Z4538,(R u10 (R u6 Z689 6) 10),(R u10 (R u6 Z689 6) 10)⟩,⟨(R Z1495 u85 85),Z5643,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2378,Z6673,Z2378,Z2378⟩,⟨(R u57 Z2950 57),Z7466,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u72 Z814 72),(R Z4981 u36 36),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1648,Z5869,Z1648,Z1648⟩,⟨(R Z2486 u108 108),(R Z6813 u85 85),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3186,(R Z7610 u85 85),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),Z3508,Z7842,(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u88 Z1132 88),Z5146,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u101 Z1997 101),Z6233,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u37 Z2716 37),Z7119,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u44 (R u10 Z569 10) 44),(R Z4082 u36 36),(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R Z1358 u74 74),(R Z5441 u22 22),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u172 172),Z6504,(R (R u44 (R Z2248 u36 36) 44) u172 172),(R (R u44 (R Z2248 u36 36) 44) u172 172)⟩,⟨Z2871,Z7374,Z2871,Z2871⟩⟩,⟨⟨Z728,Z4686,Z728,Z728⟩,⟨(R (R Z1525 u22 22) u158 158),Z5718,(R (R Z1525 u22 22) u158 158),(R (R Z1525 u22 22) u158 158)⟩,⟨Z2411,Z6734,Z2411,Z2411⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7488,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z887,(R Z5015 u36 36),Z887,Z887⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5972,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2568,Z6852,Z2568,Z2568⟩,⟨Z3205,Z7700,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),Z3589,(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨(R u88 Z1181 88),Z5180,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u72 Z2055 72),(R Z6298 u85 85),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2780,Z7147,Z2780,Z2780⟩⟩,⟨⟨Z618,Z4162,Z618,Z618⟩,⟨(R u91 Z1393 91),(R Z5476 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2316 101),Z6580,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u88 Z2894 88),Z7403,(R u88 Z2894 88),(R u88 Z2894 88)⟩⟩,⟨⟨Z757,Z4917,Z757,Z757⟩,⟨Z1552,(R Z5764 u36 36),Z1552,Z1552⟩,⟨(R u44 Z2436 44),Z6771,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3100,Z7542,Z3100,Z3100⟩⟩,⟨⟨Z934,Z5039,Z934,Z934⟩,⟨(R u98 Z1845 98),Z6012,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2600,Z6875,Z2600,Z2600⟩,⟨Z3251,Z7724,Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3278,Z7788,(R u65 Z29 65)⟩,⟨Z1004,(R Z5078 u36 36),Z1004,Z1004⟩,⟨(R u101 Z1896 101),Z6133,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2651,Z7068,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z417 1),Z3830,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u88 Z1245 88),Z5366,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u98 Z2148 98),Z6346,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2814,Z7293,Z2814,Z2814⟩⟩,⟨⟨(R u10 Z677 10),Z4422,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1446,Z5585,Z1446,Z1446⟩,⟨Z2365,Z6622,Z2365,Z2365⟩,⟨(R u121 Z2936 121),Z7443,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z787,(R Z4959 u22 22),Z787,Z787⟩,⟨Z1618,Z5843,Z1618,Z1618⟩,⟨Z2463,Z6797,Z2463,Z2463⟩,⟨Z3158,(R Z7583 u85 85),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3303,Z7814,(R u65 Z116 65)⟩,⟨Z1031,Z5123,Z1031,Z1031⟩,⟨(R u37 Z1962 37),Z6153,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2693,Z7091,Z2693,Z2693⟩⟩,⟨⟨(R u27 Z524 27),Z3880,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u10 Z1321 10),Z5404,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u44 Z2224 44),(R Z6418 u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2855,(R Z7324 u85 85),Z2855,Z2855⟩⟩,⟨⟨Z701,(R Z4570 u36 36),Z701,Z701⟩,⟨Z1500,Z5655,Z1500,Z1500⟩,⟨Z2382,Z6682,Z2382,Z2382⟩,⟨(R u121 Z2973 121),Z7476,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z819,Z4988,Z819,Z819⟩,⟨Z1655,Z5875,Z1655,Z1655⟩,⟨(R u121 Z2516 121),(R Z6817 u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3193,(R Z7620 u85 85),Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z177,Z3515,Z7846,Z177⟩,⟨(R (R Z1146 u70 70) u85 85),(R Z5154 u36 36),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z2011,Z6238,Z2011,Z2011⟩,⟨(R u101 Z2732 101),Z7124,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u10 Z577 10),Z4107,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u91 Z1379 91),(R (R Z5454 u22 22) u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2281 37),Z6522,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z2882 u24 24),Z7385,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z733,Z4722,Z733,Z733⟩,⟨Z1534,Z5734,Z1534,Z1534⟩,⟨Z2418,Z6740,Z2418,Z2418⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7517,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u22 22) u146 146),(R Z5019 u36 36),(R (R (R Z906 u2 2) u22 22) u146 146),(R (R (R Z906 u2 2) u22 22) u146 146)⟩,⟨(R (R Z1787 u36 36) u163 163),(R Z5980 u85 85),(R (R Z1787 u36 36) u163 163),(R (R Z1787 u36 36) u163 163)⟩,⟨(R u98 Z2577 98),Z6857,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3209,Z7704,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u72 Z334 72),Z3596,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1193,Z5189,Z1193,Z1193⟩,⟨(R u57 Z2067 57),Z6317,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2788,Z7151,Z2788,Z2788⟩⟩,⟨⟨(R (R Z640 u5 5) u141 141),Z4183,(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨(R u27 Z1398 27),(R Z5490 u22 22),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2325,Z6594,Z2325,Z2325⟩,⟨(R u88 Z2898 88),Z7408,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z764,(R Z4927 u36 36),Z764,Z764⟩,⟨(R u27 Z1560 27),(R Z5774 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u44 Z2440 44),Z6776,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3105,Z7552,Z3105,Z3105⟩⟩,⟨⟨(R u27 Z945 27),Z5046,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1851,Z6018,Z1851,Z1851⟩,⟨Z2621,Z6879,Z2621,Z2621⟩,⟨Z3259,Z7729,Z3259,Z3259⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3265,Z7771,(R u1 Z15 1)⟩,⟨(R u91 Z971 91),Z5055,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1869 u108 108),Z6024,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2632,Z7053,Z2632,Z2632⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z3618,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨(R u88 (R u72 Z1233 72) 88),(R Z5273 u36 36),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u121 Z2102 121),Z6328,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2796,Z7162,Z2796,Z2796⟩⟩,⟨⟨Z665,Z4230,Z665,Z665⟩,⟨(R u27 Z1403 27),(R Z5503 u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2345,Z6608,Z2345,Z2345⟩,⟨(R u88 Z2903 88),(R Z7418 u85 85),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z772,(R Z4942 u36 36),Z772,Z772⟩,⟨(R u91 Z1580 91),(R Z5783 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2445,Z6782,Z2445,Z2445⟩,⟨(R u57 Z3118 57),Z7557,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3283,Z7803,(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1014 u24 24),(R Z5089 u22 22),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u101 (R Z1904 u97 97) 101),Z6138,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨Z2660,Z7076,Z2660,Z2660⟩⟩,⟨⟨(R u10 Z463 10),Z3840,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5379 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2175 44),Z6372,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R Z2829 u183 183),Z7301,(R Z2829 u183 183),(R Z2829 u183 183)⟩⟩,⟨⟨(R u10 (R u6 Z682 6) 10),Z4486,(R u10 (R u6 Z682 6) 10),(R u10 (R u6 Z682 6) 10)⟩,⟨Z1461,(R Z5610 u36 36),Z1461,Z1461⟩,⟨Z2370,Z6654,Z2370,Z2370⟩,⟨(R u121 Z2941 121),Z7458,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z800 u144 144),(R Z4964 u22 22),(R Z800 u144 144),(R Z800 u144 144)⟩,⟨Z1629,Z5850,Z1629,Z1629⟩,⟨Z2475,Z6803,Z2475,Z2475⟩,⟨Z3173,(R Z7600 u85 85),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3315,Z7834,(R u65 Z127 65)⟩,⟨Z1053,Z5129,Z1053,Z1053⟩,⟨(R u37 Z1973 37),Z6161,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2698,(R Z7099 u85 85),Z2698,Z2698⟩⟩,⟨⟨(R u91 Z548 91),Z3886,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1329,Z5416,Z1329,Z1329⟩,⟨(R u44 Z2233 44),(R Z6442 u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2860,Z7362,Z2860,Z2860⟩⟩,⟨⟨(R Z721 u70 70),Z4646,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1507,Z5691,Z1507,Z1507⟩,⟨Z2395,Z6698,Z2395,Z2395⟩,⟨(R u121 Z2978 121),Z7481,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u1 Z836 1),Z5005,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u98 Z1752 98),Z5959,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u121 Z2532 121),Z6835,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3198,(R Z7627 u85 85),Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z187,Z3563,Z7851,Z187⟩,⟨Z1163,Z5169,Z1163,Z1163⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),Z6272,(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,⟨Z2753,Z7139,Z2753,Z2753⟩⟩,⟨⟨(R u44 Z585 44),Z4138,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1384 91),(R (R Z5465 u22 22) u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2296 37),Z6569,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2887,Z7393,Z2887,Z2887⟩⟩,⟨⟨Z747,Z4908,Z747,Z747⟩,⟨Z1545,Z5748,Z1545,Z1545⟩,⟨Z2429,Z6746,Z2429,Z2429⟩,⟨(R u44 Z3072 44),Z7533,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z924,Z5026,Z924,Z924⟩,⟨Z1801,Z5997,Z1801,Z1801⟩,⟨(R u98 Z2583 98),Z6862,(R u98 Z2583 98),(R u98 Z2583 98)⟩,⟨Z3234,Z7710,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3270,Z7775,(R u65 Z20 65)⟩,⟨(R u91 Z982 91),(R Z5063 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1885 37),Z6106,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2642,Z7060,Z2642,Z2642⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3763,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u88 (R u72 Z1237 72) 88),(R (R Z5317 u22 22) u36 36),(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u44 Z2118 44),Z6335,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2802,Z7166,Z2802,Z2802⟩⟩,⟨⟨Z670,Z4302,Z670,Z670⟩,⟨(R u91 Z1423 91),(R Z5508 u22 22),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2354 u38 38) u174 174),Z6614,(R (R Z2354 u38 38) u174 174),(R (R Z2354 u38 38) u174 174)⟩,⟨(R u57 Z2916 57),Z7435,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z776,Z4949,Z776,Z776⟩,⟨(R u91 Z1591 91),Z5798,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2449,Z6788,Z2449,Z2449⟩,⟨(R u121 Z3138 121),Z7561,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3290 u192 192),Z7807,(R u1 Z91 1)⟩,⟨Z1019,(R Z5095 u22 22),Z1019,Z1019⟩,⟨(R u101 (R u98 Z1936 98) 101),Z6146,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨Z2675,Z7080,Z2675,Z2675⟩⟩,⟨⟨(R (R u10 (R Z481 u2 2) 10) u138 138),Z3861,(R (R u10 (R Z481 u2 2) 10) u138 138),(R (R u10 (R Z481 u2 2) 10) u138 138)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5390,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2207,Z6386,Z2207,Z2207⟩,⟨Z2840,Z7305,Z2840,Z2840⟩⟩,⟨⟨(R u6 Z686 6),Z4526,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨Z1483,Z5635,Z1483,Z1483⟩,⟨Z2375,Z6667,Z2375,Z2375⟩,⟨(R u121 Z2945 121),Z7463,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u72 Z805 72),Z4973,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u88 Z1643 88),Z5854,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2483 u108 108),(R Z6809 u85 85),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3178,(R Z7607 u85 85),Z3178,Z3178⟩⟩⟩,⟨⟨⟨Z141,Z3460,Z7838,Z141⟩,⟨(R (R (R Z1066 u5 5) u22 22) u149 149),Z5141,(R (R (R Z1066 u5 5) u22 22) u149 149),(R (R (R Z1066 u5 5) u22 22) u149 149)⟩,⟨(R u101 Z1987 101),Z6165,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u37 Z2706 37),(R Z7104 u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z560,(R Z4063 u22 22),Z560,Z560⟩,⟨Z1355,(R Z5436 u22 22),Z1355,Z1355⟩,⟨(R u44 Z2242 44),Z6501,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2865,Z7371,Z2865,Z2865⟩⟩,⟨⟨Z725,Z4671,Z725,Z725⟩,⟨Z1519,(R Z5713 u36 36),Z1519,Z1519⟩,⟨(R Z2404 u175 175),Z6710,(R Z2404 u175 175),(R Z2404 u175 175)⟩,⟨(R u121 Z2982 121),Z7485,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z866 65),Z5011,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5967,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2554,Z6848,Z2554,Z2554⟩,⟨Z3202,(R Z7632 u85 85),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z300,Z3575,Z300,Z300⟩,⟨(R Z1172 u24 24),Z5177,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2045,Z6286,Z2045,Z2045⟩,⟨(R (R (R Z2776 u22 22) u38 38) u182 182),Z7143,(R (R (R Z2776 u22 22) u38 38) u182 182),(R (R (R Z2776 u22 22) u38 38) u182 182)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4150 u36 36),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1389 91),(R (R Z5470 u22 22) u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2310 101),Z6577,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2891,Z7397,Z2891,Z2891⟩⟩,⟨⟨Z752,Z4913,Z752,Z752⟩,⟨Z1549,Z5752,Z1549,Z1549⟩,⟨Z2433,(R Z6766 u85 85),Z2433,Z2433⟩,⟨Z3093,Z7538,Z3093,Z3093⟩⟩,⟨⟨Z931,Z5036,Z931,Z931⟩,⟨(R Z1814 u97 97),Z6006,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2589,Z6872,Z2589,Z2589⟩,⟨Z3245,Z7721,Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3274,Z7785,(R u65 Z25 65)⟩,⟨Z993,Z5071,Z993,Z993⟩,⟨(R u101 Z1892 101),Z6114,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2647,Z7065,Z2647,Z2647⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3826,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R Z5324 u22 22),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6342,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨Z2806,Z7170,Z2806,Z2806⟩⟩,⟨⟨Z674,(R Z4354 u22 22),Z674,Z674⟩,⟨(R u91 Z1428 91),Z5569,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2359,Z6619,Z2359,Z2359⟩,⟨(R u121 Z2932 121),Z7440,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z781,(R (R Z4956 u22 22) u36 36),Z781,Z781⟩,⟨(R u91 Z1598 91),Z5822,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u44 Z2453 44),Z6792,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨(R u121 Z3149 121),Z7565,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3296,Z7811,(R u1 Z101 1)⟩,⟨(R u88 Z1027 88),Z5116,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u37 Z1959 37),Z6150,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2681,Z7087,Z2681,Z2681⟩⟩,⟨⟨(R u27 Z518 27),Z3874,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1307,Z5401,Z1307,Z1307⟩,⟨(R Z2219 u108 108),Z6394,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2852,Z7316,Z2852,Z2852⟩⟩,⟨⟨(R u10 Z690 10),Z4542,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1496,Z5644,Z1496,Z1496⟩,⟨Z2379,Z6674,Z2379,Z2379⟩,⟨(R u57 Z2952 57),Z7467,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z816,Z4982,Z816,Z816⟩,⟨(R u88 Z1650 88),Z5870,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2487 u108 108),(R Z6814 u85 85),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3187,(R Z7611 u85 85),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),Z3509,Z7843,(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u88 Z1134 88),(R Z5149 u36 36),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u101 Z1998 101),Z6234,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u37 Z2719 37),Z7120,(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨Z570,Z4094,Z570,Z570⟩,⟨(R u27 Z1364 27),(R Z5443 u22 22),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u172 172),Z6514,(R (R u44 (R Z2249 u36 36) 44) u172 172),(R (R u44 (R Z2249 u36 36) 44) u172 172)⟩,⟨Z2873,Z7375,Z2873,Z2873⟩⟩,⟨⟨Z729,Z4690,Z729,Z729⟩,⟨(R (R Z1526 u22 22) u158 158),Z5722,(R (R Z1526 u22 22) u158 158),(R (R Z1526 u22 22) u158 158)⟩,⟨Z2414,(R Z6735 u85 85),Z2414,Z2414⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7493 u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z892,(R Z5016 u36 36),Z892,Z892⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5974,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u98 Z2570 98),Z6853,(R u98 Z2570 98),(R u98 Z2570 98)⟩,⟨Z3206,Z7701,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u135 135),Z3591,(R (R Z326 u5 5) u135 135),(R (R Z326 u5 5) u135 135)⟩,⟨(R u88 Z1182 88),Z5183,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u72 Z2056 72),Z6306,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2781,Z7148,Z2781,Z2781⟩⟩,⟨⟨Z621,Z4166,Z621,Z621⟩,⟨Z1394,(R Z5478 u22 22),Z1394,Z1394⟩,⟨(R u101 Z2317 101),Z6586,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u88 Z2895 88),Z7405,(R u88 Z2895 88),(R u88 Z2895 88)⟩⟩,⟨⟨Z759,Z4918,Z759,Z759⟩,⟨(R u27 Z1554 27),(R Z5765 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2437,Z6773,Z2437,Z2437⟩,⟨(R Z3101 u108 108),Z7543,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z935,Z5040,Z935,Z935⟩,⟨(R u98 Z1847 98),Z6014,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2604,Z6876,Z2604,Z2604⟩,⟨Z3252,Z7725,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3279,Z7789,(R u65 Z31 65)⟩,⟨Z1005,Z5082,Z1005,Z1005⟩,⟨(R u101 Z1897 101),Z6134,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2652,(R Z7069 u85 85),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z424 1),Z3832,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u88 (R u72 Z1246 72) 88),(R Z5375 u36 36),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u98 Z2160 98),(R Z6350 u85 85),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2815,(R Z7294 u85 85),Z2815,Z2815⟩⟩,⟨⟨(R u10 Z678 10),Z4438,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1447,Z5591,Z1447,Z1447⟩,⟨Z2366,Z6623,Z2366,Z2366⟩,⟨(R u121 Z2937 121),Z7453,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z789,(R Z4960 u22 22),Z789,Z789⟩,⟨Z1622,Z5845,Z1622,Z1622⟩,⟨Z2464,Z6798,Z2464,Z2464⟩,⟨Z3161,(R Z7584 u85 85),Z3161,Z3161⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3311,Z7815,(R u65 Z117 65)⟩,⟨(R u88 Z1032 88),Z5124,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u37 Z1969 37),Z6154,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2694,Z7092,Z2694,Z2694⟩⟩,⟨⟨(R u27 Z531 27),Z3881,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u10 Z1324 10),Z5405,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u44 Z2226 44),(R Z6420 u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2856,Z7345,Z2856,Z2856⟩⟩,⟨⟨Z707,(R Z4574 u36 36),Z707,Z707⟩,⟨Z1501,Z5656,Z1501,Z1501⟩,⟨Z2388,Z6683,Z2388,Z2388⟩,⟨(R u121 Z2974 121),Z7477,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u72 Z820 72),Z4991,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5883,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2519 121),Z6830,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3194,(R Z7621 u85 85),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3536,Z7847,(R u72 Z178 72)⟩,⟨Z1148,(R Z5155 u36 36),Z1148,Z1148⟩,⟨Z2019,Z6262,Z2019,Z2019⟩,⟨(R u101 Z2734 101),Z7125,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4110,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1380 91),(R Z5457 u22 22),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2284 37),Z6524,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z2883 u24 24),Z7386,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z734,Z4904,Z734,Z734⟩,⟨Z1535,Z5735,Z1535,Z1535⟩,⟨Z2420,Z6742,Z2420,Z2420⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7518,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u22 22) u146 146),(R Z5020 u36 36),(R (R (R Z908 u2 2) u22 22) u146 146),(R (R (R Z908 u2 2) u22 22) u146 146)⟩,⟨(R (R Z1788 u36 36) u163 163),Z5986,(R (R Z1788 u36 36) u163 163),(R (R Z1788 u36 36) u163 163)⟩,⟨Z2578,Z6858,Z2578,Z2578⟩,⟨Z3210,Z7706,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u72 Z335 72),Z3614,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1194,Z5191,Z1194,Z1194⟩,⟨(R Z2086 u169 169),Z6318,(R Z2086 u169 169),(R Z2086 u169 169)⟩,⟨Z2790,Z7158,Z2790,Z2790⟩⟩,⟨⟨(R (R Z642 u5 5) u141 141),Z4206,(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,⟨(R u27 Z1399 27),(R Z5491 u22 22),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2329,Z6596,Z2329,Z2329⟩,⟨Z2899,Z7409,Z2899,Z2899⟩⟩,⟨⟨Z765,Z4930,Z765,Z765⟩,⟨(R u27 Z1564 27),(R Z5775 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u44 Z2441 44),Z6777,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u57 Z3106 57),Z7553,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u27 Z947 27),Z5047,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1854,Z6019,Z1854,Z1854⟩,⟨Z2623,Z6880,Z2623,Z2623⟩,⟨Z3260,Z7730,Z3260,Z3260⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38228 ok38228)
