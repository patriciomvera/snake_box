import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s30833 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408231) (lf 57349) (lf 57349)) (node (lf 1384489) (lf 1035937875927810076) (lf 1384489) (lf 1384489)) (node (lf 15570903238) (lf 130853897093228) (lf 15570903238) (lf 15570903238)) (node (lf 140203773452463) (lf 8191345248612301635616) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7379454317793767399556) (lf 963877533110681628) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1071961176731410598) (lf 1008923977697722454) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6510272597) (lf 8191246156226359771144) (lf 6510272597) (lf 6510272597)) (node (lf 16980549861) (lf 891809487940780080) (lf 16980549861) (lf 16980549861))) (node (node (lf 88520954929289) (lf 1035944475614822484) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362543129) (lf 999897532962947084) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862815) (lf 846753703007846412) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457138711704186634747966) (lf 120952453726276) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 14966579355) (lf 125357748519012) (lf 14966579355) (lf 14966579355)) (node (lf 4228341807) (lf 1112497971423395888) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563847118798886) (lf 846761399589240858) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211553))) (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 128104447402121) (lf 9298275991627431346204) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925327) (lf 9445363544462503018504) (lf 1925327) (lf 1925327)) (node (lf 7449747505) (lf 8117360116132747804708) (lf 7449747505) (lf 7449747505))) (node (node (lf 113261375897744) (lf 1026927928699289640) (lf 113261375897744) (lf 113261375897744)) (node (lf 105564995960976) (lf 9298185950421209350228) (lf 105564995960976) (lf 105564995960976)) (node (lf 6376104027) (lf 6936669403027247153164) (lf 6376104027) (lf 6376104027)) (node (lf 113643749955258445950943288) (lf 1044931877553176624) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 981886983818403986) (lf 1144039662764933220) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1531963) (lf 846775146571595802) (lf 1531963) (lf 1531963)) (node (lf 70925010329681) (lf 8781541968785162420236) (lf 70925010329681) (lf 70925010329681)) (node (lf 8658083961) (lf 130849266565188) (lf 8658083961) (lf 8658083961))) (node (node (lf 123705863954585) (lf 1144037460319125600) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738221944865) (lf 1112510066856788028) (lf 35738221944865) (lf 35738221944865)) (node (lf 57731273498665) (lf 8560280126788628873242) (lf 57731273498665) (lf 57731273498665)) (lf 3408183))) (node (node (node (lf 2617319431) (lf 107212585435160) (lf 2617319431) (lf 2617319431)) (node (lf 876603) (lf 9298167911833444024360) (lf 876603) (lf 876603)) (node (lf 1695943) (lf 6493992579054663139336) (lf 1695943) (lf 1695943)) (node (lf 1007715) (lf 1044925280483311652) (lf 1007715) (lf 1007715))) (node (node (lf 1728659) (lf 1026927929504596020) (lf 1728659) (lf 1728659)) (node (lf 134702591025317) (lf 792708309194244104) (lf 134702591025317) (lf 134702591025317)) (node (lf 68725718556701) (lf 8191075021639542636556) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980598971) (lf 990895278289092668) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521223397517) (lf 1008892088102420508) (lf 88521223397517) (lf 88521223397517)) (node (lf 33539064504349) (lf 98417028661280) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345474209) (lf 9445732841830971326476) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304359002337) (lf 120953527566416) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 15235063971) (lf 7896161310237346398232) (lf 15235063971) (lf 15235063971)) (node (lf 141300197728417) (lf 122057803939908) (lf 141300197728417) (lf 141300197728417)) (node (lf 128108474212521) (lf 792721499911225376) (lf 128108474212521) (lf 128108474212521)) (lf 3211591))) (node (node (node (lf 1188972293469052932) (lf 138551552508028) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 7315365937) (lf 1008916280176803898) (lf 7315365937) (lf 7315365937)) (node (lf 64327672045637) (lf 9445525674049088651272) (lf 64327672045637) (lf 64327672045637)) (node (lf 1728691) (lf 8560289139485441769508) (lf 1728691) (lf 1728691))) (node (node (lf 954862087519273092) (lf 1026927930309902400) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1564851) (lf 806232303625043980) (lf 1564851) (lf 1564851)) (node (lf 9298154428528259072156) (lf 6936768482219049484300) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224768221) (lf 9445723861019995635772) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 14832345229) (lf 1116985076229275688) (lf 14832345229) (lf 14832345229)) (node (lf 139100906021021) (lf 846775147242684452) (lf 139100906021021) (lf 139100906021021)) (node (lf 59930430971941) (lf 6493992588950267789338) (lf 59930430971941) (lf 59930430971941)) (node (lf 3178761) (lf 8781695135152958406748) (lf 3178761) (lf 3178761))) (node (node (lf 1026919682161262724) (lf 9150341751067296202780) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1859779) (lf 135804450734160) (lf 1859779) (lf 1859779)) (node (lf 16040943843) (lf 9445579730438756728864) (lf 16040943843) (lf 16040943843)) (lf 3277145)))) (node (node (node (node (lf 286727) (lf 3457393) (lf 286727) (lf 286727)) (node (lf 57727112224777) (lf 8265096193911231774748) (lf 57727112224777) (lf 57727112224777)) (node (lf 127556839325832) (lf 5903588682303826657288) (lf 127556839325832) (lf 127556839325832)) (node (lf 1144045712696787118) (lf 9445723845626832846880) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 918820095555379332) (lf 1144021518205829148) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4362477615) (lf 1135030264822464608) (lf 4362477615) (lf 4362477615)) (node (lf 6510272537) (lf 74774039101448) (lf 6510272537) (lf 6510272537)) (node (lf 16443547829) (lf 1044931877553078320) (lf 16443547829) (lf 16443547829))) (node (node (lf 101715631349897) (lf 1026938375871692886) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120639513) (lf 1112516660705427468) (lf 8120639513) (lf 8120639513)) (node (lf 9371954918371161194654) (lf 76971183210508) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358985951) (lf 130849266335812) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1318945) (lf 139651399680126) (lf 1318945) (lf 1318945)) (node (lf 12953575611) (lf 98418102730800) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777095) (lf 990876586591420442) (lf 131407277777095) (lf 131407277777095)) (lf 3408169))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 101716168319113) (lf 7822257249148155150376) (lf 101716168319113) (lf 101716168319113)) (node (lf 1053962173398220994) (lf 693629113969360904) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 8657936465) (lf 8781442902787499622436) (lf 8657936465) (lf 8657936465))) (node (node (lf 11879456909) (lf 1144021519011135528) (lf 11879456909) (lf 11879456909)) (node (lf 483379) (lf 9298185957018279116896) (lf 483379) (lf 483379)) (node (lf 14967087323) (lf 8117261023746805940236) (lf 14967087323) (lf 14967087323)) (node (lf 1153058410315284712) (lf 8560280138883256778800) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 33537319477275) (lf 1135043458626453624) (lf 33537319477275) (lf 33537319477275)) (node (lf 138001394393243) (lf 135800021450778) (lf 138001394393243) (lf 138001394393243)) (node (lf 8657838173) (lf 1044912086343876620) (lf 8657838173) (lf 8657838173)) (node (lf 8658083905) (lf 108858899562566) (lf 8658083905) (lf 8658083905))) (node (node (lf 123705863938193) (lf 1135043455203901560) (lf 123705863938193) (lf 123705863938193)) (node (lf 96718788228421268288176160) (lf 103366106382396) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8121032805) (lf 1044919783193903130) (lf 8121032805) (lf 8121032805)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 107214061830190) (lf 10134560903) (lf 10134560903)) (node (lf 401421) (lf 1008916279371497518) (lf 401421) (lf 401421)) (node (lf 6510223439) (lf 8560027915313891016712) (lf 6510223439) (lf 6510223439)) (node (lf 2007267) (lf 8560181053094384680996) (lf 2007267) (lf 2007267))) (node (node (lf 12147957907) (lf 1144021519816441908) (lf 12147957907) (lf 12147957907)) (node (lf 16443220149) (lf 98415418048520) (lf 16443220149) (lf 16443220149)) (node (lf 12839492374438441811996) (lf 9445453618654073847820) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16846250171) (lf 1071960072789721148) (lf 16846250171) (lf 16846250171))) (node (node (lf 12684861595) (lf 1134992877669023772) (lf 12684861595) (lf 12684861595)) (node (lf 68723570860061) (lf 87966299349024) (lf 68723570860061) (lf 68723570860061)) (node (lf 140752589652128) (lf 1071933684510982156) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304358772929) (lf 122053039210576) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 3557105701) (lf 8412679151501408124952) (lf 3557105701) (lf 3557105701)) (node (lf 141300197630113) (lf 16576774212) (lf 141300197630113) (lf 141300197630113)) (node (lf 1049465172316979368) (lf 8191147090228696973344) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3195211))) (node (node (node (lf 92919001325701) (lf 109964250251288) (lf 92919001325701) (lf 92919001325701)) (node (lf 7315169293) (lf 1008916280579457088) (lf 7315169293) (lf 7315169293)) (node (lf 1761367) (lf 8117414143935113560072) (lf 1761367) (lf 1761367)) (node (lf 8121131109) (lf 8781695104366632828964) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642899) (lf 1144021520621748288) (lf 14429642899) (lf 14429642899)) (node (lf 1564823) (lf 806241099718197260) (lf 1564823) (lf 1564823)) (node (lf 69825498701911) (lf 8117360102938608271372) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224719037) (lf 9445732868219250393148) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1302559) (lf 963865987433283630) (lf 1302559) (lf 1302559)) (node (lf 139100905971869) (lf 990890335318802468) (lf 139100905971869) (lf 139100905971869)) (node (lf 107598678076773038304280612) (lf 8781388854094412939290) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326217) (lf 1071978764487721054) (lf 3326217) (lf 3326217))) (node (node (lf 6912548903) (lf 8264925057125391384604) (lf 6912548903) (lf 6912548903)) (node (lf 1630279) (lf 135805658841168) (lf 1630279) (lf 1630279)) (node (lf 8389501029) (lf 1044923081460056096) (lf 8389501029) (lf 8389501029)) (lf 3277149)))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (node (lf 89464347826474012186542088) (lf 8265105201110486532124) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 876635) (lf 630578719186059272) (lf 876635) (lf 876635)) (node (lf 8657952877) (lf 1044923081728786464) (lf 8657952877) (lf 8657952877))) (node (node (lf 10671497351) (lf 1144021518340046878) (lf 10671497351) (lf 10671497351)) (node (lf 4362477609) (lf 1135032463845720164) (lf 4362477609) (lf 4362477609)) (node (lf 8120868889) (lf 999873891315466248) (lf 8120868889) (lf 8120868889)) (node (lf 974951) (lf 891809488611885104) (lf 974951) (lf 974951))) (node (node (lf 10404368998033204142098) (lf 1144031966183538774) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16711622837) (lf 135799082156044) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 76973062258700) (lf 1843297) (lf 1843297)) (node (lf 140203773386943) (lf 1071977664975962180) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10625756950164884652056) (lf 1144030863249358932) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819325103) (lf 1153019922709741616) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 1071941381092048922) (lf 131407143297191) (lf 131407143297191)) (lf 3195179))) (node (node (node (lf 9463472261) (lf 3441021) (lf 9463472261) (lf 9463472261)) (node (lf 128105521225897) (lf 1117002670025932840) (lf 128105521225897) (lf 128105521225897)) (node (lf 5436465223) (lf 6493974564656153624584) (lf 5436465223) (lf 5436465223)) (node (lf 7047094321) (lf 8560136017098110894116) (lf 7047094321) (lf 7047094321))) (node (node (lf 88520417976457) (lf 1116999921649516590) (lf 88520417976457) (lf 88520417976457)) (node (lf 1466515) (lf 9150621013826612281444) (lf 1466515) (lf 1466515)) (node (lf 16846151899) (lf 8781343810401557757964) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315186360) (lf 999895881548021808) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 51131384569883) (lf 1026904287588679704) (lf 51131384569883) (lf 51131384569883)) (node (lf 1126003273486450842) (lf 98416626335770) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010313249) (lf 8191345237617185357836) (lf 70925010313249) (lf 70925010313249)) (node (lf 8658067553) (lf 999907976175927366) (lf 8658067553) (lf 8658067553))) (node (node (lf 123708011454609) (lf 8264952076524132401176) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197744829) (lf 1153024870713393212) (lf 141300197744829) (lf 141300197744829)) (node (lf 136904835916005) (lf 738678304382681120) (lf 136904835916005) (lf 136904835916005)) (lf 3522881))) (node (node (node (lf 1368199) (lf 107215269789760) (lf 1368199) (lf 1368199)) (node (lf 892965) (lf 9298167915131978907694) (lf 892965) (lf 892965)) (node (lf 14698602707) (lf 792708305771692040) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 999889283538616356) (lf 2023651) (lf 2023651))) (node (node (lf 12147957893) (lf 1026927929907249210) (lf 12147957893) (lf 12147957893)) (node (lf 466983) (lf 999897532694511624) (lf 466983) (lf 466983)) (node (lf 139103053717709) (lf 7305649320498383061004) (lf 139103053717709) (lf 139103053717709)) (node (lf 70926889492573) (lf 9445624781828193304636) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121508719730843) (lf 954849992085504030) (lf 121508719730843) (lf 121508719730843)) (node (lf 8389140541) (lf 990890335050367008) (lf 8389140541) (lf 8389140541)) (node (lf 15504023779) (lf 6493974574551758274586) (lf 15504023779) (lf 15504023779)) (node (lf 141303956119745) (lf 1071984262045827152) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 99517145063587) (lf 9371954879332323426328) (lf 99517145063587) (lf 99517145063587)) (node (lf 9445602264933595480224) (lf 135802974240838) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1925227) (lf 9445525687243228184608) (lf 1925227) (lf 1925227)) (lf 3178833))) (node (node (node (lf 110511187435657) (lf 1026927927625547800) (lf 110511187435657) (lf 110511187435657)) (node (lf 11142328850567662002214) (lf 9371954901322555981888) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 122609976631495) (lf 9445579717244617195528) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566549) (lf 846773491532791856) (lf 8389566549) (lf 8389566549))) (node (node (lf 7895918115861830975622) (lf 125357748936804) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023575) (lf 98415686483980) (lf 2023575) (lf 2023575)) (node (lf 52232641437727) (lf 8781442889593360089100) (lf 52232641437727) (lf 52232641437727)) (node (lf 1153060609606975676) (lf 1153024867290677308) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10805829787) (lf 109963646206010) (lf 10805829787) (lf 10805829787)) (node (lf 1135012671898730652) (lf 1112516662316040228) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 134705812644005) (lf 8117360110635189665818) (lf 134705812644005) (lf 134705812644005)) (lf 3260685)) (node (node (lf 11342766215) (lf 7822257242551085383708) (lf 11342766215) (lf 11342766215)) (node (lf 127007486189767) (lf 1071977669606621276) (lf 127007486189767) (lf 127007486189767)) (node (lf 1957999) (lf 8560181050895361425440) (lf 1957999) (lf 1957999)) (lf 3244383)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 9298167905236374257692) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794253) (lf 8190984947447971807240) (lf 1794253) (lf 1794253)) (node (lf 7449944145) (lf 6936768495413189017636) (lf 7449944145) (lf 7449944145))) (node (node (lf 13892968607) (lf 878307491728326696) (lf 13892968607) (lf 13892968607)) (node (lf 106114751733905) (lf 8412679184486756958292) (lf 106114751733905) (lf 106114751733905)) (node (lf 1549304248285167640) (lf 1152996279988355080) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2023655) (lf 8781541988576371720240) (lf 2023655) (lf 2023655))) (node (node (lf 102815008776339) (lf 1144037463741677664) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416524441) (lf 806232304564568090) (lf 12416524441) (lf 12416524441)) (node (lf 53332690051105) (lf 8117459182130410602508) (lf 53332690051105) (lf 53332690051105)) (node (lf 9408965512754617893054) (lf 1071978764487606340) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10625756967207516209176) (lf 1144031962760986710) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325167) (lf 891816092325429308) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266164902) (lf 999883785980477466) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391797))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 8560118009301034123428) (lf 9298113868637915480104) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7449731143) (lf 8117288043145546956808) (lf 7449731143) (lf 7449731143)) (node (lf 13577380159482652917808) (lf 891802890871013412) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 792721505079361672) (lf 878307492533633076) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11363716797751741530148) (lf 806229004821676040) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1810525) (lf 720652910756888588) (lf 1810525) (lf 1810525)) (node (lf 8523833451) (lf 9445777897618454413360) (lf 8523833451) (lf 8523833451))) (node (node (lf 51131384569869) (lf 837755302262030364) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362575931) (lf 806234503990509600) (lf 4362575931) (lf 4362575931)) (node (lf 70925010214945) (lf 9445723834631716569100) (lf 70925010214945) (lf 70925010214945)) (node (lf 8658034753) (lf 9445777909713082318918) (lf 8658034753) (lf 8658034753))) (node (node (lf 8265006124671624773776) (lf 1008916277895102488) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557171377) (lf 12013142084) (lf 106115557171377) (lf 106115557171377)) (node (lf 136904835915945) (lf 8560027928508030550048) (lf 136904835915945) (lf 136904835915945)) (lf 3227973))) (node (node (node (lf 1122313) (lf 123158389719136) (lf 1122313) (lf 1122313)) (node (lf 4094042149) (lf 9298023803242437673012) (lf 4094042149) (lf 4094042149)) (node (lf 5704933445) (lf 8191147077034557440008) (lf 5704933445) (lf 5704933445)) (node (lf 2056403) (lf 1153011673150914596) (lf 2056403) (lf 2056403))) (node (node (lf 954848893111255172) (lf 109964250579008) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1564857) (lf 135798813720584) (lf 1564857) (lf 1564857)) (node (lf 9298167940976811344076) (lf 8560027917512914272268) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 114852675792889672658419772) (lf 1153024867290447932) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914654638221) (lf 1134993977180651550) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557187765) (lf 98417028988960) (lf 106115557187765) (lf 106115557187765)) (node (lf 8634112179769926238370) (lf 8117288053041151606810) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 1157564758855778496) (lf 999920070803832924) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 810740302977712260) (lf 900812294920142876) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 565315) (lf 108863664521286) (lf 565315) (lf 565315)) (node (lf 8255299691) (lf 8117414157129253093408) (lf 8255299691) (lf 8255299691)) (lf 3342673))) (node (node (node (lf 7379382255801213173892) (lf 878300893853155356) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 131404458762415) (lf 1008922878186094676) (lf 131404458762415) (lf 131404458762415)) (node (lf 1108007568553951382) (lf 1044909887320522760) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980582645) (lf 8191201142220318539824) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214797321) (lf 139651400097918) (lf 2214797321) (lf 2214797321)) (node (lf 3825639465) (lf 98415686582284) (lf 3825639465) (lf 3825639465)) (node (lf 105785658228184424664121374) (lf 846753701128798220) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1153060609204125884) (lf 999907975236206660) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12819112095) (lf 1135009370343440442) (lf 12819112095) (lf 12819112095)) (node (lf 4362592315) (lf 1071955128611618852) (lf 4362592315) (lf 4362592315)) (node (lf 134155788370084) (lf 846761396904886298) (lf 134155788370084) (lf 134155788370084)) (lf 3277083)) (node (node (lf 11745419399) (lf 9297996768450533867548) (lf 11745419399) (lf 11745419399)) (node (lf 7896134315035445444742) (lf 127555362193512) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449927727) (lf 999887084515360800) (lf 7449927727) (lf 7449927727)) (lf 3424613))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 26940786663433) (lf 1117002669220626460) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490503816) (lf 135805658841196) (lf 13490503816) (lf 13490503816)) (node (lf 1144045712696983758) (lf 8560280130087163756576) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1155085) (lf 1008913529384468508) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1035945575461994582) (lf 1450033) (lf 1450033)) (node (lf 8120885333) (lf 891787500258377736) (lf 8120885333) (lf 8120885333)) (node (lf 16980549845) (lf 96762392510512) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805780617) (lf 1135023667417153620) (lf 10805780617) (lf 10805780617)) (node (lf 8120705081) (lf 1112511163147206668) (lf 8120705081) (lf 8120705081)) (node (lf 140202699579551) (lf 8781496932788888633356) (lf 140202699579551) (lf 140202699579551)) (node (lf 115457138711704186634616894) (lf 122052099571780) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14966579351) (lf 126457260146790) (lf 14966579351) (lf 14966579351)) (node (lf 4228341791) (lf 98418102501424) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777123) (lf 8781496940485470027802) (lf 131407277777123) (lf 131407277777123)) (lf 3277089))) (node (node (node (lf 873787397950718084) (lf 3473785) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716705222821) (lf 7822176178857304195102) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794243) (lf 5903651732698609958920) (lf 1794243) (lf 1794243)) (node (lf 8657936489) (lf 8191147092427720228900) (lf 8657936489) (lf 8657936489))) (node (node (lf 113261375897734) (lf 1035935127954047016) (lf 113261375897734) (lf 113261375897734)) (node (lf 864788446912512144) (lf 8412724221582542372950) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 6241869851) (lf 693631312992616460) (lf 6241869851) (lf 6241869851)) (node (lf 141303956283625) (lf 96764271657008) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 981886983952621714) (lf 1117019164512288870) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4094124059) (lf 98416626008090) (lf 4094124059) (lf 4094124059)) (node (lf 53332689952801) (lf 9445624755439914237964) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023808609) (lf 140746079174724) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 88521223381137) (lf 1035953268285292644) (lf 88521223381137) (lf 88521223381137)) (node (lf 70922862567457) (lf 999902483382517820) (lf 70922862567457) (lf 70922862567457)) (node (lf 8121032807) (lf 990876587665358874) (lf 8121032807) (lf 8121032807)) (lf 3424567))) (node (node (node (lf 4764803079) (lf 107212853870620) (lf 4764803079) (lf 4764803079)) (node (lf 1342130966965370914) (lf 8486529186987256873000) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 16040845519) (lf 6936714436824497684488) (lf 16040845519) (lf 16040845519)) (node (lf 111830139851395718072385586) (lf 90167201792036) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403111059) (lf 1035935128759353396) (lf 10403111059) (lf 10403111059)) (node (lf 16443187381) (lf 1112485874110955528) (lf 16443187381) (lf 16443187381)) (node (lf 12839492374438441861204) (lf 8560009903114404757516) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114816747) (lf 999902477678051388) (lf 17114816747) (lf 17114816747))) (node (node (lf 103914654638235) (lf 1026906486611935260) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723570860085) (lf 135800424005664) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709958095008) (lf 1044912086612508684) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304359002305) (lf 1071977664975962192) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 15235080355) (lf 8265096191712208519192) (lf 15235080355) (lf 15235080355)) (node (lf 106115288670369) (lf 127555362160708) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904835670185) (lf 7305703374689027883040) (lf 136904835670185) (lf 136904835670185)) (lf 3227975))) (node (node (node (lf 84122371432583) (lf 139651064135806) (lf 84122371432583) (lf 84122371432583)) (node (lf 7315267597) (lf 8486457139288823463994) (lf 7315267597) (lf 7315267597)) (node (lf 14832804051) (lf 846751501300236296) (lf 14832804051) (lf 14832804051)) (node (lf 9224480056518695862450) (lf 999889284478255140) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671562903) (lf 1035935129564659776) (lf 10671562903) (lf 10671562903)) (node (lf 1466535) (lf 1112477078286237708) (lf 1466535) (lf 1466535)) (node (lf 9298167940976408625308) (lf 792710504794947596) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224768189) (lf 8560289152679581302844) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 14832607389) (lf 1134999474738790440) (lf 14832607389) (lf 14832607389)) (node (lf 106115557138589) (lf 98417297096740) (lf 106115557138589) (lf 106115557138589)) (node (lf 57731139018789) (lf 738675005847797786) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211529) (lf 1071977664976093276) (lf 3211529) (lf 3211529))) (node (node (lf 1026919682362613892) (lf 9297915703657241051164) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1459221260487139394) (lf 135805256138832) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16846282987) (lf 891800691847757856) (lf 16846282987) (lf 16846282987)) (lf 3178845)))) (node (node (node (node (lf 548871) (lf 3482023) (lf 548871) (lf 548871)) (node (lf 57727649128457) (lf 8412670146501176623132) (lf 57727649128457) (lf 57727649128457)) (node (lf 15570903176) (lf 6051162634893771505672) (lf 15570903176) (lf 15570903176)) (node (lf 1144045712428351662) (lf 999887085454999584) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 112159850864772) (lf 963877533244899358) (lf 112159850864772) (lf 112159850864772)) (node (lf 4362477609) (lf 1144037464077221984) (lf 4362477609) (lf 4362477609)) (node (lf 8120885273) (lf 8560280116893024223240) (lf 8120885273) (lf 8120885273)) (node (lf 16443416757) (lf 96764271558704) (lf 16443416757) (lf 16443416757))) (node (node (lf 828750302635278472) (lf 1035945575126450262) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526453) (lf 76973062119436) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918371161129118) (lf 990868890010025996) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358887647) (lf 140746078945348) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 18144022470681) (lf 1008922874427998292) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575599) (lf 135801498075184) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777063) (lf 999883785980379162) (lf 131407277777063) (lf 131407277777063)) (lf 3424553))) (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160357) (lf 1008916278968844328) (lf 128105521160357) (lf 128105521160357)) (node (lf 14832738445) (lf 8117261021547782684680) (lf 14832738445) (lf 14832738445)) (node (lf 8657936433) (lf 846766894463025188) (lf 8657936433) (lf 8657936433))) (node (node (lf 10805715081) (lf 878307492130979886) (lf 10805715081) (lf 10805715081)) (node (lf 1482931) (lf 9298194964217533874272) (lf 1482931) (lf 1482931)) (node (lf 14832853203) (lf 8191048000041778364428) (lf 14832853203) (lf 14832853203)) (node (lf 9445854497302812360888) (lf 990888682293264432) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129505521691) (lf 1144050657881211000) (lf 51129505521691) (lf 51129505521691)) (node (lf 855787295844221082) (lf 990890334647713818) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510321697) (lf 76973062357004) (lf 6510321697) (lf 6510321697)) (node (lf 70927023611969) (lf 1071965570347958342) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 106113677861009) (lf 1144050654458658936) (lf 106113677861009) (lf 106113677861009)) (node (lf 96718788228420168508112928) (lf 135802303381564) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 7047258153) (lf 1071941381092376602) (lf 7047258153) (lf 7047258153)) (lf 3375425))) (node (node (node (lf 11208302727) (lf 107214464483380) (lf 11208302727) (lf 11208302727)) (node (lf 892977) (lf 1026930677881012270) (lf 892977) (lf 892977)) (node (lf 184724396580942) (lf 738665112927502344) (lf 184724396580942) (lf 184724396580942)) (node (lf 2007251) (lf 891802893421166628) (lf 2007251) (lf 2007251))) (node (node (lf 10537345157) (lf 109964250529850) (lf 10537345157) (lf 10537345157)) (node (lf 16443154597) (lf 135798813392904) (lf 16443154597) (lf 16443154597)) (node (lf 139103322218709) (lf 6493992581253686394892) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846119099) (lf 1153024867290349628) (lf 16846119099) (lf 16846119099))) (node (node (lf 14832345243) (lf 1144000076923781148) (lf 14832345243) (lf 14832345243)) (node (lf 4362575925) (lf 98417028759584) (lf 4362575925) (lf 4362575925)) (node (lf 6913040483) (lf 1152998479011610636) (lf 6913040483) (lf 6913040483)) (node (lf 141304224751841) (lf 1071978764487606352) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 6778331173) (lf 9150548914451132366872) (lf 6778331173) (lf 6778331173)) (node (lf 7121298999747529801888) (lf 130853897093188) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9150634525732254580904) (lf 8560081971703559094304) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3244363))) (node (node (node (lf 110511187370117) (lf 954870333587488792) (lf 110511187370117) (lf 110511187370117)) (node (lf 7315365901) (lf 1144024269400817728) (lf 7315365901) (lf 7315365901)) (node (lf 5839151175) (lf 8560136001704948105224) (lf 5839151175) (lf 5839151175)) (node (lf 8121131093) (lf 9445777891021384646692) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671546503) (lf 116561655914580) (lf 10671546503) (lf 10671546503)) (node (lf 2023615) (lf 1112485874379390988) (lf 2023615) (lf 2023615)) (node (lf 53332690001951) (lf 8191147079233580695564) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224522429) (lf 1044938474891575356) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 52229017165851) (lf 1116988374764159022) (lf 52229017165851) (lf 52229017165851)) (node (lf 864795044787683484) (lf 1044925280483172388) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 107598382910851810972958756) (lf 792718201376342042) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178765) (lf 1071984262045859944) (lf 3178765) (lf 3178765))) (node (node (lf 6912598055) (lf 9150368772665060474908) (lf 6912598055) (lf 6912598055)) (node (lf 12027736550504854511682) (lf 1112516666074136668) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 893029) (lf 87968178536480) (lf 893029) (lf 893029)) (lf 3342685)))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (node (lf 89464347826477860678582280) (lf 9371909845535072895004) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1486246157188972610) (lf 7305541231908302716936) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 7449976913) (lf 8781695102167609573408) (lf 7449976913) (lf 7449976913))) (node (node (lf 11745353873) (lf 878297596123529256) (lf 11745353873) (lf 11745353873)) (node (lf 106114751783081) (lf 1117019164847833190) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120967193) (lf 8781650052977196253192) (lf 8120967193) (lf 8120967193)) (node (lf 974935) (lf 8117459201921619902512) (lf 974935) (lf 974935))) (node (node (lf 10404369013426501156891) (lf 1026943873429831776) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12953526441) (lf 1071955127001006092) (lf 12953526441) (lf 12953526441)) (node (lf 6510338141) (lf 1071933684510654476) (lf 6510338141) (lf 6510338141)) (node (lf 9445881521099734106302) (lf 1153042459476590660) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 87046201075363972919820312) (lf 1008923973939626070) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12819325087) (lf 1153057306105086000) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266394310) (lf 891797393983979546) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359023))) (node (node (node (lf 1122437) (lf 3473789) (lf 1122437) (lf 1122437)) (node (lf 128104984289417) (lf 7896161319033439420456) (lf 128104984289417) (lf 128104984289417)) (node (lf 6376005711) (lf 6936696422425988169736) (lf 6376005711) (lf 6376005711)) (node (lf 8657707057) (lf 846766897147379748) (lf 8657707057) (lf 8657707057))) (node (node (lf 97316510998665) (lf 1135014320159031342) (lf 97316510998665) (lf 97316510998665)) (node (lf 1482805) (lf 9372081032898448162936) (lf 1482805) (lf 1482805)) (node (lf 14967070875) (lf 6051252709085342334988) (lf 14967070875) (lf 14967070875)) (node (lf 2056315) (lf 8781650074967428808752) (lf 2056315) (lf 2056315))) (node (node (lf 33537319477261) (lf 711654512695427100) (lf 33537319477261) (lf 33537319477261)) (node (lf 1126004372998078618) (lf 135800021680154) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838161) (lf 8560280119092047478796) (lf 8657838161) (lf 8657838161)) (node (lf 8658067521) (lf 8781650087062056714310) (lf 8658067521) (lf 8658067521))) (node (node (lf 7084274890716363292816) (lf 8264979098121896673304) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115691323553) (lf 1153057306910392380) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608659657) (lf 7305649331493499338784) (lf 128108608659657) (lf 128108608659657)) (lf 3547567))) (node (node (node (lf 1630343) (lf 13423370384) (lf 1630343) (lf 1630343)) (node (lf 499725) (lf 7084387492795500675124) (lf 499725) (lf 499725)) (node (lf 14430134419) (lf 7305703361494888349704) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 1044925280483409956) (lf 2023635) (lf 2023635))) (node (node (lf 14295670937) (lf 1116999922454822970) (lf 14295670937) (lf 14295670937)) (node (lf 516135) (lf 74774038863880) (lf 516135) (lf 516135)) (node (lf 121510330736797) (lf 738667310071709708) (lf 121510330736797) (lf 121510330736797)) (node (lf 68727329366109) (lf 990895278289190972) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10805813389) (lf 963857191340261406) (lf 10805813389) (lf 10805813389)) (node (lf 68723839311901) (lf 1112510064977739808) (lf 68723839311901) (lf 68723839311901)) (node (lf 15369789603) (lf 6936696432321592819738) (lf 15369789603) (lf 15369789603)) (node (lf 1157564759124410592) (lf 130849266565200) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 125906229436579) (lf 7895918118056491204636) (lf 125906229436579) (lf 125906229436579)) (node (lf 9445602264933327044768) (lf 990900781685899334) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449976939) (lf 846764695439769632) (lf 7449976939) (lf 7449976939)) (lf 3211601))) (node (node (node (lf 110512261177481) (lf 1035935126880305176) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702695) (lf 9298276011418640646208) (lf 11879702695) (lf 11879702695)) (node (lf 118211661586583) (lf 891787497708224520) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566517) (lf 7305757426680649449520) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253401) (lf 126457260564582) (lf 1253401) (lf 1253401)) (node (lf 9076653869361316282518) (lf 135799081828364) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825364418591) (lf 9445525676248111906828) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513900345000124) (lf 9445804925813288452156) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 105014166282395) (lf 954865385248292922) (lf 105014166282395) (lf 105014166282395)) (node (lf 1135011022429913244) (lf 90167201652772) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 134155989721314) (lf 8191147086930162090010) (lf 134155989721314) (lf 134155989721314)) (lf 3326221)) (node (node (lf 15503532199) (lf 8264979100320919928860) (lf 15503532199) (lf 15503532199)) (node (lf 127008023060679) (lf 122057804054622) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960551) (lf 891800694397911072) (lf 7449960551) (lf 7449960551)) (lf 3277151)))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 128104447402149) (lf 9371954881531346681884) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925325) (lf 8559919828922833928200) (lf 1925325) (lf 1925325)) (node (lf 7449944113) (lf 792723698934480932) (lf 7449944113) (lf 7449944113))) (node (node (lf 95668115996806) (lf 109964250382376) (lf 95668115996806) (lf 95668115996806)) (node (lf 864788446912512144) (lf 9150548947436481200212) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1549304248956272664) (lf 5903651734897633214476) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2023639) (lf 9445624775231123537968) (lf 2023639) (lf 2023639))) (node (node (lf 837756402579759250) (lf 1035953271707844708) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622825) (lf 1112477079225761818) (lf 16711622825) (lf 16711622825)) (node (lf 6510338129) (lf 8191246158425383026700) (lf 6510338129) (lf 6510338129)) (node (lf 2105473) (lf 1153043558988234820) (lf 2105473) (lf 2105473))) (node (node (lf 88521357631641) (lf 1026943870007279712) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325151) (lf 103366106153020) (lf 17114325151) (lf 17114325151)) (node (lf 9076870067985174806694) (lf 84669643751450) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424565))) (node (node (node (lf 1351813) (lf 3408255) (lf 1351813) (lf 1351813)) (node (lf 8560118005452542083208) (lf 8265105207707556298792) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7449862223) (lf 8191075019440519381000) (lf 7449862223) (lf 7449862223)) (node (lf 13577380158383141290032) (lf 90165322743844) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 1204243) (lf 109964250480692) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 806232303356608520) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725987057749) (lf 7305631306099873546252) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523833403) (lf 1071953475720282160) (lf 8523833403) (lf 8523833403))) (node (node (lf 10478164998020239958042) (lf 109961632940060) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 35738222026781) (lf 806241101060374560) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345490653) (lf 8560289126291302236172) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926620958785) (lf 1071965570348187718) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8265006124671624741008) (lf 1026930676404617240) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 141300197728441) (lf 16576544836) (lf 141300197728441) (lf 141300197728441)) (node (lf 128108608430249) (lf 738678307067035680) (lf 128108608430249) (lf 128108608430249)) (lf 3260741))) (node (node (node (lf 1188963496369373188) (lf 125357412974692) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3288637453) (lf 1008916279774150708) (lf 3288637453) (lf 3288637453)) (node (lf 6241820741) (lf 8560081958509419560968) (lf 6241820741) (lf 6241820741)) (node (lf 2056371) (lf 8560280132286187012132) (lf 2056371) (lf 2056371))) (node (node (lf 954862087519273106) (lf 954870336271843392) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1515687) (lf 1071955126732570632) (lf 1515687) (lf 1515687)) (node (lf 8265136760400524181660) (lf 738667311950757900) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 114852675792889672658288700) (lf 8560280145480326545468) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506840682637) (lf 1144001176435408926) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557187741) (lf 135800424333344) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876069) (lf 8560009910810986151962) (lf 1876069) (lf 1876069)) (node (lf 1157563659344150720) (lf 8781650099156684619868) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1026919682362613922) (lf 7822176177757792567324) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 581699) (lf 135802974470214) (lf 581699) (lf 581699)) (node (lf 909419) (lf 8560136014899087638560) (lf 909419) (lf 909419)) (lf 3178841))) (node (node (node (lf 7379454313395251101828) (lf 878307490923020316) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040468655) (lf 1026937276695609428) (lf 16040468655) (lf 16040468655)) (node (lf 1108003719927611542) (lf 74774039003144) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114405) (lf 846773494217146416) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825410057) (lf 963886881576763476) (lf 3825410057) (lf 3825410057)) (node (lf 3825639449) (lf 135799081926668) (lf 3825639449) (lf 3825639449)) (node (lf 105785658228184424395685918) (lf 8117414146134136815628) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2089087) (lf 1044943972181000260) (lf 2089087) (lf 2089087))) (node (node (lf 14966595743) (lf 1144016569598197818) (lf 14966595743) (lf 14966595743)) (node (lf 4362592303) (lf 1112519960850972708) (lf 4362592303) (lf 4362592303)) (node (lf 134155989721252) (lf 846761397710192666) (lf 134155989721252) (lf 134155989721252)) (lf 3326235)) (node (node (lf 15503581351) (lf 954873082634993692) (lf 15503581351) (lf 15503581351)) (node (lf 8486430125394151096454) (lf 135805256171624) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735087) (lf 87968178634784) (lf 8523735087) (lf 8523735087)) (lf 3457381))))) (node (node (node (node (node (lf 548869) (lf 3375473) (lf 548869) (lf 548869)) (node (lf 26940786647049) (lf 1135017067730141212) (lf 26940786647049) (lf 26940786647049)) (node (lf 127556839325832) (lf 140754065293420) (lf 127556839325832) (lf 127556839325832)) (node (lf 1144045712696983726) (lf 990879886200242208) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 147336437276676) (lf 1116999920441557020) (lf 147336437276676) (lf 147336437276676)) (node (lf 3288719401) (lf 1117010368754810966) (lf 3288719401) (lf 3288719401)) (node (lf 5839167513) (lf 8781541966586139164680) (lf 5839167513) (lf 5839167513)) (node (lf 16980549813) (lf 990888681219326000) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416458905) (lf 1144030866671910996) (lf 12416458905) (lf 12416458905)) (node (lf 3825541145) (lf 1044912086343639052) (lf 3825541145) (lf 3825541145)) (node (lf 9371954918371161194702) (lf 9445579719443640451084) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 115457138711701987074490430) (lf 127550328799300) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 14966841503) (lf 136352864796792) (lf 14966841503) (lf 14966841503)) (node (lf 8523341871) (lf 990890336124108848) (lf 8523341871) (lf 8523341871)) (node (lf 128108608643271) (lf 9445579727140221845530) (lf 128108608643271) (lf 128108608643271)) (lf 3326241))) (node (node (node (lf 1089541) (lf 3539321) (lf 1089541) (lf 1089541)) (node (lf 97318121808009) (lf 1144024267119116318) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925315) (lf 6493947543058389352456) (lf 1925315) (lf 1925315)) (node (lf 7315726417) (lf 8560081973902582349860) (lf 7315726417) (lf 7315726417))) (node (node (lf 9731940489) (lf 1116999921246863400) (lf 9731940489) (lf 9731940489)) (node (lf 105564995911824) (lf 9150593984532266614870) (lf 105564995911824) (lf 105564995911824)) (node (lf 8255168603) (lf 7305604284502109274124) (lf 8255168603) (lf 8255168603)) (node (lf 136905641238713) (lf 1071953475720052784) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1286173) (lf 1135033563021803622) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 135800021352474) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010329633) (lf 990868890010124300) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023808577) (lf 990900775847329862) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 106113677893785) (lf 1117018061578109028) (lf 106113677893785) (lf 106113677893785)) (node (lf 96718788228421268288241712) (lf 1112511166368432188) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047274537) (lf 999883786920116250) (lf 7047274537) (lf 7047274537)) (lf 3522871))) (node (node (node (lf 4765048839) (lf 107212988088350) (lf 4765048839) (lf 4765048839)) (node (lf 401445) (lf 9150611973642008690728) (lf 401445) (lf 401445)) (node (lf 1827023) (lf 738665110243147784) (lf 1827023) (lf 1827023)) (node (lf 2023669) (lf 1071946878650187812) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 1116999922052169780) (lf 14161240211) (lf 14161240211)) (node (lf 12685058213) (lf 846775145363636232) (lf 12685058213) (lf 12685058213)) (node (lf 12839366271999406669852) (lf 720652913441243148) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816731) (lf 1044938474622844988) (lf 17114816731) (lf 17114816731))) (node (node (lf 121506840682651) (lf 1035913685866692636) (lf 121506840682651) (lf 121506840682651)) (node (lf 4094124061) (lf 891811143248035872) (lf 4094124061) (lf 4094124061)) (node (lf 1153045214564941984) (lf 8781695091172493295628) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358969569) (lf 1153042459476590672) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1017911383462019235) (lf 9150539907251877609496) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197695665) (lf 135805256138820) (lf 141300197695665) (lf 141300197695665)) (node (lf 1117020816129425608) (lf 792721500716531744) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3260743))) (node (node (node (lf 92919001325703) (lf 878287699444989976) (lf 92919001325703) (lf 92919001325703)) (node (lf 4093943821) (lf 9150539925943575281722) (lf 4093943821) (lf 4093943821)) (node (lf 16443482325) (lf 7305757404690416893960) (lf 16443482325) (lf 16443482325)) (node (lf 2007157) (lf 8781650068370359042084) (lf 2007157) (lf 2007157))) (node (node (lf 14429659287) (lf 1116999922857476160) (lf 14429659287) (lf 14429659287)) (node (lf 1466519) (lf 806234502648332300) (lf 1466519) (lf 1466519)) (node (lf 1826911) (lf 7305703363693911605260) (lf 1826911) (lf 1826911)) (node (lf 139105067049149) (lf 999902478617788476) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719730829) (lf 837765197866680366) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472885) (lf 135800692441124) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930162274341) (lf 8560027925209495666714) (lf 59930162274341) (lf 59930162274341)) (node (lf 3227913) (lf 1153042459476721756) (lf 3227913) (lf 3227913))) (node (node (lf 1368103) (lf 6862972507520915324956) (lf 1368103) (lf 1368103)) (node (lf 1459212463387459588) (lf 12013371472) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 137454927306978) (lf 87966299488288) (lf 137454927306978) (lf 137454927306978)) (lf 3195229)))) (node (node (node (node (lf 548883) (lf 3539313) (lf 548883) (lf 548883)) (node (lf 89464347826477860678582308) (lf 9150539909450900865052) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 745551) (lf 6493884492663606050824) (lf 745551) (lf 745551)) (node (lf 9372022478413690945710) (lf 8781650066171335786528) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 112160656195725) (lf 1008913529518686238) (lf 112160656195725) (lf 112160656195725)) (node (lf 401449) (lf 1035953272043389028) (lf 401449) (lf 401449)) (node (lf 8120967253) (lf 990866692060708872) (lf 8120967253) (lf 8120967253)) (node (lf 991351) (lf 1071953475719954480) (lf 991351) (lf 991351))) (node (node (lf 32437673631771) (lf 1117010368419266646) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622761) (lf 98415686811660) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918370892693662) (lf 999876089398984716) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358887615) (lf 1044956066809086020) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 53330676293661) (lf 1026937272937513044) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575583) (lf 1071955129416925232) (lf 12953575583) (lf 12953575583)) (node (lf 128108608413863) (lf 1044919782925172762) (lf 128108608413863) (lf 128108608413863)) (lf 3457321))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 1026930677478359080) (lf 128104447385737) (lf 128104447385737)) (node (lf 14765629580) (lf 693629116653715464) (lf 14765629580) (lf 14765629580)) (node (lf 7315529777) (lf 846766895268331556) (lf 7315529777) (lf 7315529777))) (node (node (lf 11879456905) (lf 109964250431534) (lf 11879456905) (lf 11879456905)) (node (lf 1532083) (lf 9298276029010826690656) (lf 1532083) (lf 1532083)) (node (lf 16846135515) (lf 8559982881516640485388) (lf 16846135515) (lf 16846135515)) (node (lf 1153058410315284664) (lf 8781641067768174051376) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537051025421) (lf 1144052856904466556) (lf 33537051025421) (lf 33537051025421)) (node (lf 1126004373065261234) (lf 1112511164086730778) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 70925010313297) (lf 1071933684510752780) (lf 70925010313297) (lf 70925010313297)) (node (lf 8658067577) (lf 1153030364848586822) (lf 8658067577) (lf 8658067577))) (node (node (lf 123705863905425) (lf 8264843990133075312664) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691421873) (lf 1071960077420576828) (lf 106115691421873) (lf 106115691421873)) (node (lf 66527500738601) (lf 1153006175593005082) (lf 66527500738601) (lf 66527500738601)) (lf 3408193))) (node (node (node (lf 13355786375) (lf 102264245608506) (lf 13355786375) (lf 13355786375)) (node (lf 499749) (lf 1144024268192858158) (lf 499749) (lf 499749)) (node (lf 5839167571) (lf 8781388844198808289288) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 8781541981979301953572) (lf 2007219) (lf 2007219))) (node (node (lf 12147990681) (lf 954870335869190202) (lf 12147990681) (lf 12147990681)) (node (lf 9002857885867424759972) (lf 891811141637423112) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709890928797) (lf 6936714439023520940044) (lf 123709890928797) (lf 123709890928797)) (node (lf 9372081034554964132026) (lf 891816085681651772) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 103914386186381) (lf 756691608480841758) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221977629) (lf 87968916832288) (lf 35738221977629) (lf 35738221977629)) (node (lf 7181475939) (lf 9445804899425009385484) (lf 7181475939) (lf 7181475939)) (node (lf 141304224751809) (lf 1153043558988234832) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 55528894308389) (lf 9150593950447406153752) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602264933595545776) (lf 135805658841156) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1117020816129196200) (lf 792721502595579936) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3260747))) (node (node (node (lf 110512261111941) (lf 963877532842246168) (lf 110512261111941) (lf 110512261111941)) (node (lf 1433647) (lf 9150593972437638709312) (lf 1433647) (lf 1433647)) (node (lf 6376054855) (lf 846751503984590856) (lf 6376054855) (lf 6376054855)) (node (lf 8121131061) (lf 1071946878650515492) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429708439) (lf 117661167542358) (lf 14429708439) (lf 14429708439)) (node (lf 1368215) (lf 846775145632071692) (lf 1368215) (lf 1368215)) (node (lf 69825498701855) (lf 8560081960708442816524) (lf 69825498701855) (lf 69825498701855)) (node (lf 139104664395965) (lf 9445777904215524180028) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 52231030448159) (lf 1135002773273673774) (lf 52231030448159) (lf 52231030448159)) (node (lf 1135012671898730676) (lf 1044933530847346724) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 107598678076773038304034852) (lf 7305703371390492999706) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3195149)) (node (node (lf 11342766243) (lf 9297942725255005323292) (lf 11342766243) (lf 11342766243)) (node (lf 12027664488512300269574) (lf 120958292426844) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1024109) (lf 1071944679626932256) (lf 1024109) (lf 1024109)) (lf 3162463)))) (node (node (node (node (lf 1597573) (lf 3473779) (lf 1597573) (lf 1597573)) (node (lf 89464347826477860678565896) (lf 8412724189696705167388) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1695949) (lf 630578719991365640) (lf 1695949) (lf 1695949)) (node (lf 7449976881) (lf 1071944679627259936) (lf 7449976881) (lf 7449976881))) (node (node (lf 13892837521) (lf 878300894658461736) (lf 13892837521) (lf 13892837521)) (node (lf 97318524493969) (lf 1144050658216755320) (lf 97318524493969) (lf 97318524493969)) (node (lf 1549304248956272724) (lf 1044909887589253128) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2040055) (lf 8191246178216592326704) (lf 2040055) (lf 2040055))) (node (node (lf 10404369013426366930962) (lf 1117015865977405536) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12953526425) (lf 1112519959240359948) (lf 12953526425) (lf 12953526425)) (node (lf 53332690051153) (lf 1152998479011282956) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445881521099733975230) (lf 1044957166320730180) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10625756967207516225564) (lf 1026938372449140822) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325179) (lf 103366106054716) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394278) (lf 891797395863027738) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440943))) (node (node (node (lf 11074084997) (lf 3539325) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160329) (lf 8265096200508301541416) (lf 128105521160329) (lf 128105521160329)) (node (lf 7449747535) (lf 720650711733633032) (lf 7449747535) (lf 7449747535)) (node (lf 13577380159482921549904) (lf 8781496945983028166692) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 97317584773261) (lf 1144021519413788718) (lf 97317584773261) (lf 97317584773261)) (node (lf 93091568025198314593337380) (lf 806221308240166920) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698569883) (lf 6493974566855176880140) (lf 14698569883) (lf 14698569883)) (node (lf 8523849851) (lf 1044931877821808688) (lf 8523849851) (lf 8523849851))) (node (node (lf 51129505521677) (lf 756690508969213980) (lf 51129505521677) (lf 51129505521677)) (node (lf 1548349) (lf 1071955127940530202) (lf 1548349) (lf 1548349)) (node (lf 6510223393) (lf 990868891083964428) (lf 6510223393) (lf 6510223393)) (node (lf 70926889394241) (lf 1044943972449714246) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8264866511433774596240) (lf 8265006119719660945432) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 141300197744817) (lf 108863664209988) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608659625) (lf 738678305187987488) (lf 128108608659625) (lf 128108608659625)) (lf 3178821))) (node (node (node (lf 13355901063) (lf 116561319952468) (lf 13355901063) (lf 13355901063)) (node (lf 892989) (lf 8264979113515059462196) (lf 892989) (lf 892989)) (node (lf 8043744303020015894674) (lf 792708306576998408) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023603) (lf 90167201890340) (lf 2023603) (lf 2023603))) (node (node (lf 14295670941) (lf 1135014320964337722) (lf 14295670941) (lf 14295670941)) (node (lf 93696104730989123072213014) (lf 98415418376200) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103053717661) (lf 8117306059743079727116) (lf 139103053717661) (lf 139103053717661)) (node (lf 68726792364093) (lf 999902477678149692) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12684894365) (lf 1008893187614048286) (lf 12684894365) (lf 12684894365)) (node (lf 8389107765) (lf 1044933530578911264) (lf 8389107765) (lf 8389107765)) (node (lf 15772475619) (lf 720660607338283034) (lf 15772475619) (lf 15772475619)) (node (lf 1157564759124410560) (lf 140746079174736) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 125906229469349) (lf 8264852999531353325596) (lf 125906229469349) (lf 125906229469349)) (node (lf 9445602263833815416992) (lf 1112510067527876678) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 893035) (lf 7305757417884556427296) (lf 893035) (lf 893035)) (lf 3244369))) (node (node (node (lf 110512261243017) (lf 1116999920173121560) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403519221927) (lf 9372062987713613070400) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609976533143) (lf 74772159954952) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564565) (lf 846773492338098224) (lf 7852564565) (lf 7852564565))) (node (node (lf 1677910025) (lf 136352865214584) (lf 1677910025) (lf 1677910025)) (node (lf 1515577) (lf 891811141905858572) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424664186958) (lf 846753700323491852) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1153060609606779068) (lf 108857020432452) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 122606352326811) (lf 1008908580776837178) (lf 122606352326811) (lf 122606352326811)) (node (lf 1135012671898681500) (lf 98417297424420) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 127558718603428) (lf 792718204060696602) (lf 127558718603428) (lf 127558718603428)) (lf 3162395)) (node (node (lf 11745419427) (lf 8412553052910864777244) (lf 11745419427) (lf 11745419427)) (node (lf 127007083520135) (lf 135804585082974) (lf 127007083520135) (lf 127007083520135)) (node (lf 8523735147) (lf 8781541979780278698016) (lf 8523735147) (lf 8523735147)) (lf 3375461)))) (node (node (node (node (lf 1335443) (lf 3408249) (lf 1335443) (lf 1335443)) (node (lf 97318121824393) (lf 9298185919634883772444) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695939) (lf 630578721870413832) (lf 1695939) (lf 1695939)) (node (lf 8657952849) (lf 7305703376888051138596) (lf 8657952849) (lf 8657952849))) (node (node (lf 113260302041222) (lf 963877533915988008) (lf 113260302041222) (lf 113260302041222)) (node (lf 105564995961000) (lf 8412724220483030745172) (lf 105564995961000) (lf 105564995961000)) (node (lf 1549304248956256280) (lf 6051225687487578062860) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2039929) (lf 990888681219424304) (lf 2039929) (lf 2039929))) (node (node (lf 981871590655615122) (lf 1117018065000661092) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622809) (lf 806234503587856410) (lf 16711622809) (lf 16711622809)) (node (lf 8657838175) (lf 8560181039900245147660) (lf 8657838175) (lf 8657838175)) (node (lf 70927023841401) (lf 127550597431364) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 123705863954589) (lf 1117015862554853472) (lf 123705863954589) (lf 123705863954589)) (node (lf 1581121) (lf 135802303152188) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 1071941381092147226) (lf 1908841) (lf 1908841)) (lf 3473717))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034123400) (lf 9150548923247225389096) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14966972615) (lf 720650714417987592) (lf 14966972615) (lf 14966972615)) (node (lf 1007733) (lf 990882084149559332) (lf 1007733) (lf 1007733))) (node (node (lf 1237139) (lf 963877534721294388) (lf 1237139) (lf 1237139)) (node (lf 12685090997) (lf 792708304630841352) (lf 12685090997) (lf 12685090997)) (node (lf 53332555767837) (lf 720652911562194956) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114833147) (lf 1153018270220910640) (lf 17114833147) (lf 17114833147))) (node (node (lf 10478164998020038606860) (lf 954848892573876252) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 68723839311931) (lf 1112485875721568288) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025212065) (lf 999876090338721804) (lf 123710025212065) (lf 123710025212065)) (node (lf 8657838145) (lf 1153030364848816198) (lf 8657838145) (lf 8657838145))) (node (node (lf 8265006124671490523280) (lf 1117002668952191000) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115557105825) (lf 120958292295748) (lf 106115557105825) (lf 106115557105825)) (node (lf 136904835899593) (lf 8781388857392947822624) (lf 136904835899593) (lf 136904835899593)) (lf 3342661))) (node (node (node (lf 1188972292462395396) (lf 126456924602470) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 7315267621) (lf 1144024268595511348) (lf 7315267621) (lf 7315267621)) (node (lf 7852499029) (lf 792708308456046600) (lf 7852499029) (lf 7852499029)) (node (lf 1859795) (lf 990882085223497764) (lf 1859795) (lf 1859795))) (node (node (lf 954862087250788484) (lf 963877535526600768) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1515671) (lf 806229005090111500) (lf 1515671) (lf 1515671)) (node (lf 9298167940976811344028) (lf 8781388846397831544844) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 114852675792889672121417788) (lf 990895279363031100) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121508719763613) (lf 837761899331797032) (lf 121508719763613) (lf 121508719763613)) (node (lf 139101174472891) (lf 1071955128343183392) (lf 139101174472891) (lf 139101174472891)) (node (lf 55531981545509) (lf 720660610022637594) (lf 55531981545509) (lf 55531981545509)) (node (lf 3547567) (lf 9445732885811436437596) (lf 3547567) (lf 3547567))) (node (node (lf 1026913085091496068) (lf 8264898035527627112476) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630403) (lf 1071965574978715718) (lf 1630403) (lf 1630403)) (node (lf 876643) (lf 846764698124124192) (lf 876643) (lf 876643)) (lf 3211609))) (node (node (node (lf 7379454317793297612932) (lf 109964250284060) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040452263) (lf 1135023667752697940) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553853078) (lf 1071931485487398920) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114389) (lf 8781496952580097933360) (lf 16712114389) (lf 16712114389))) (node (node (lf 10805780631) (lf 1008922877850550356) (lf 10805780631) (lf 10805780631)) (node (lf 8120639541) (lf 990890333708189708) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862871) (lf 8191201122429109239820) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023726687) (lf 108858899480644) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10671579287) (lf 117661167124566) (lf 10671579287) (lf 10671579287)) (node (lf 4362592287) (lf 98418102403120) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 8117414153830718210074) (lf 1892455) (lf 1892455)) (lf 3522845)) (node (node (lf 15503515783) (lf 1008916278163537948) (lf 15503515783) (lf 15503515783)) (node (lf 8486466157489704943750) (lf 1112519965414375528) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826438291503) (lf 1071944679627030560) (lf 69826438291503) (lf 69826438291503)) (lf 3539301))))) (node (node (node (node (node (lf 155655) (lf 3441009) (lf 155655) (lf 155655)) (node (lf 31338833158153) (lf 1144024266984898588) (lf 31338833158153) (lf 31338833158153)) (node (lf 127556839325832) (lf 5682227753418909384712) (lf 127556839325832) (lf 127556839325832)) (node (lf 1076488969238724782) (lf 8781641058972081029152) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 85771571798148) (lf 1135014318951071772) (lf 85771571798148) (lf 85771571798148)) (node (lf 3288719401) (lf 1117015866312949856) (lf 3288719401) (lf 3288719401)) (node (lf 8120967255) (lf 990866690986868744) (lf 8120967255) (lf 8120967255)) (node (lf 16443547861) (lf 999895880608284720) (lf 16443547861) (lf 16443547861))) (node (node (lf 12416393353) (lf 1008923977362178134) (lf 12416393353) (lf 12416393353)) (node (lf 8120639529) (lf 1044912087350706188) (lf 8120639529) (lf 8120639529)) (node (lf 8265145767599913156766) (lf 891789696731480076) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358985967) (lf 7248412740) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8191210140627843104918) (lf 138551888052348) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341855) (lf 1112516663121346608) (lf 8523341855) (lf 8523341855)) (node (lf 128108608643239) (lf 84667764604954) (lf 128108608643239) (lf 128108608643239)) (lf 3375401))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 128104984289445) (lf 9150539910550412492830) (lf 128104984289445) (lf 128104984289445)) (node (lf 1925339) (lf 6936669400828223897608) (lf 1925339) (lf 1925339)) (node (lf 7315726385) (lf 792723701618835492) (lf 7315726385) (lf 7315726385))) (node (node (lf 10805715085) (lf 1135014319756378152) (lf 10805715085) (lf 10805715085)) (node (lf 434227) (lf 9150611998930776129622) (lf 434227) (lf 434227)) (node (lf 6376087579) (lf 693631313797922828) (lf 6376087579) (lf 6376087579)) (node (lf 141303956185273) (lf 8191345257408394657840) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143888236557) (lf 1144040762276560998) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559963) (lf 891811142845382682) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321745) (lf 999876089399083020) (lf 6510321745) (lf 6510321745)) (node (lf 8658083937) (lf 999907975236288582) (lf 8658083937) (lf 8658083937))) (node (node (lf 106113677893777) (lf 1117019161089736806) (lf 106113677893777) (lf 106113677893777)) (node (lf 96718788228421268288241696) (lf 1112516663926652988) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66527500754985) (lf 8781650062872800903194) (lf 66527500754985) (lf 66527500754985)) (lf 3359035))) (node (node (node (lf 1122439) (lf 107213659177000) (lf 1122439) (lf 1122439)) (node (lf 499761) (lf 9150620980841263448104) (lf 499761) (lf 499761)) (node (lf 1958095) (lf 8117306057544056471560) (lf 1958095) (lf 1958095)) (node (lf 2056437) (lf 891802891542118436) (lf 2056437) (lf 2056437))) (node (node (lf 10537345171) (lf 1135014320561684532) (lf 10537345171) (lf 10537345171)) (node (lf 134702859460773) (lf 1112492471180820488) (lf 134702859460773) (lf 134702859460773)) (node (lf 12839492374438441861148) (lf 8781370831999322030092) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114816699) (lf 103361341325372) (lf 17114816699) (lf 17114816699))) (node (node (lf 10537361549) (lf 1116978479159509020) (lf 10537361549) (lf 10537361549)) (node (lf 8389107771) (lf 1112497970349654048) (lf 8389107771) (lf 8389107771)) (node (lf 140752589668512) (lf 9445777877827245113356) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358969537) (lf 1044957166320730192) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1351717) (lf 8265105198911463276568) (lf 1351717) (lf 1351717)) (node (lf 141300197695649) (lf 12013371460) (lf 141300197695649) (lf 141300197695649)) (node (lf 1117020816129425576) (lf 8117360113933724549152) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3162443))) (node (node (node (lf 110511187370119) (lf 878307490654584856) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315365925) (lf 9298185936127558189114) (lf 7315365925) (lf 7315365925)) (node (lf 134155184283858) (lf 846751502105542664) (lf 134155184283858) (lf 134155184283858)) (node (lf 8389599349) (lf 1044925280752042020) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671546515) (lf 1135014321366990912) (lf 10671546515) (lf 10671546515)) (node (lf 1564839) (lf 1112479277309526028) (lf 1564839) (lf 1564839)) (node (lf 53332690034775) (lf 792710505600253964) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304224719069) (lf 8781650081564498575420) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117414157133615939724) (lf 109962840899630) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139101174472861) (lf 98417297195044) (lf 139101174472861) (lf 139101174472861)) (node (lf 107598678076773038304280644) (lf 738675008532152346) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260681) (lf 1044957166589247582) (lf 3260681) (lf 3260681))) (node (node (lf 3154452519) (lf 900815593455075356) (lf 3154452519) (lf 3154452519)) (node (lf 1459221259480481796) (lf 16576774224) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8389501035) (lf 990879885126303776) (lf 8389501035) (lf 8389501035)) (lf 3244381)))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (node (lf 89464347790445215167578120) (lf 9298113862040845713436) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 876623) (lf 6936606350433440595976) (lf 876623) (lf 876623)) (node (lf 7449976937) (lf 9445732852826087604256) (lf 7449976937) (lf 7449976937))) (node (node (lf 112160656171140) (lf 1116999920575774750) (lf 112160656171140) (lf 112160656171140)) (node (lf 532529) (lf 1117018065336205412) (lf 532529) (lf 532529)) (node (lf 6510256153) (lf 8781641045777941495816) (lf 6510256153) (lf 6510256153)) (node (lf 1040503) (lf 1153018270220582960) (lf 1040503) (lf 1040503))) (node (node (lf 50031738740763) (lf 1135024766928781398) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416622745) (lf 76973800783884) (lf 12416622745) (lf 12416622745)) (node (lf 9371950412022486253726) (lf 1044912086343778316) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 140204578824415) (lf 120953527566404) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 53330676293657) (lf 1135023663994601556) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114341567) (lf 1112519961656279088) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526599) (lf 84669643653146) (lf 131407143526599) (lf 131407143526599)) (lf 3522857))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 101716705222793) (lf 1035937876733116456) (lf 101716705222793) (lf 101716705222793)) (node (lf 1695823) (lf 8781343808202534502408) (lf 1695823) (lf 1695823)) (node (lf 8657903697) (lf 8191201135623248773156) (lf 8657903697) (lf 8657903697))) (node (node (lf 11879587985) (lf 1035935128356700206) (lf 11879587985) (lf 11879587985)) (node (lf 1466531) (lf 9372063005305799114848) (lf 1466531) (lf 1466531)) (node (lf 14832853147) (lf 693631315676971020) (lf 14832853147) (lf 14832853147)) (node (lf 1121531563521933496) (lf 9445723854422925869104) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51129237069837) (lf 1008889889079164952) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227824150620029082) (lf 1112516661644951578) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555735073) (lf 1152998479011381260) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926889590849) (lf 990900776921169990) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 123708011454617) (lf 8264925054926368129048) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691421857) (lf 1112519962461585468) (lf 106115691421857) (lf 106115691421857)) (node (lf 8121032745) (lf 6493992592248802672672) (lf 8121032745) (lf 8121032745)) (lf 3440961))) (node (node (node (lf 1237127) (lf 107214867136570) (lf 1237127) (lf 1237127)) (node (lf 303117) (lf 9150593962542034059310) (lf 303117) (lf 303117)) (node (lf 14430150867) (lf 6936768480020026228744) (lf 14430150867) (lf 14430150867)) (node (lf 2056439) (lf 990882084149657636) (lf 2056439) (lf 2056439))) (node (node (lf 14295474329) (lf 1008913531397734458) (lf 14295474329) (lf 14295474329)) (node (lf 516153) (lf 990890333439754248) (lf 516153) (lf 516153)) (node (lf 139103322218653) (lf 738667309266403340) (lf 139103322218653) (lf 139103322218653)) (node (lf 2072701) (lf 891816087560699964) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230797) (lf 783713206245113886) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311925) (lf 135800424103968) (lf 68723839311925) (lf 68723839311925)) (node (lf 7181492323) (lf 6051252716781923729434) (lf 7181492323) (lf 7181492323)) (node (lf 141304224555201) (lf 127550597431376) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 6778429477) (lf 9298167903037351002136) (lf 6778429477) (lf 6778429477)) (node (lf 9445602264933595545760) (lf 140749501890628) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1117020815994978472) (lf 8781442900588476366880) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3342667))) (node (node (node (lf 92919001391241) (lf 1008913529116033048) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288719399) (lf 9298167925027583557696) (lf 3288719399) (lf 3288719399)) (node (lf 5839052823) (lf 8781496930589865377800) (lf 5839052823) (lf 5839052823)) (node (lf 8389566565) (lf 1153011673151143972) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429642887) (lf 123158725681248) (lf 14429642887) (lf 14429642887)) (node (lf 2023591) (lf 1112492471449255948) (lf 2023591) (lf 2023591)) (node (lf 52232909938719) (lf 792710507479302156) (lf 52232909938719) (lf 52232909938719)) (node (lf 1153060609606975708) (lf 1071960072790048828) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 52231030431771) (lf 864793392700719162) (lf 52231030431771) (lf 52231030431771)) (node (lf 9298023808194401697948) (lf 1044925281490239524) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 128108474425509) (lf 792718202181648410) (lf 128108474425509) (lf 128108474425509)) (lf 3244301)) (node (node (lf 11745435815) (lf 900822190524940316) (lf 11745435815) (lf 11745435815)) (node (lf 12027736546106338197510) (lf 135804450865244) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8389501029) (lf 1153009474127560736) (lf 8389501029) (lf 8389501029)) (lf 3211615)))) (node (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (node (lf 97318121824421) (lf 9150593952646429409308) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679555) (lf 8117197971152999383048) (lf 1679555) (lf 1679555)) (node (lf 8657952873) (lf 1153009474127888416) (lf 8657952873) (lf 8657952873))) (node (node (lf 13892968583) (lf 878304193193394216) (lf 13892968583) (lf 13892968583)) (node (lf 106114751783057) (lf 8265105231896812109908) (lf 106114751783057) (lf 106114751783057)) (node (lf 1549291054145634328) (lf 1071931485487726600) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2089207) (lf 891809490490933296) (lf 2089207) (lf 2089207))) (node (node (lf 102815008792731) (lf 1135030264486920288) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711688377) (lf 1153057303689166860) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329693) (lf 891789697402585100) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881518900173848766) (lf 122053039210564) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10625756967207516225560) (lf 1035945571703898198) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819226783) (lf 135802303053884) (lf 12819226783) (lf 12819226783)) (node (lf 9076843046387410583718) (lf 990876586591518746) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457327))) (node (node (node (lf 1155205) (lf 3359103) (lf 1155205) (lf 1155205)) (node (lf 6789194545579406164104) (lf 9150539916047970631720) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6375989319) (lf 720650712538939400) (lf 6375989319) (lf 6375989319)) (node (lf 13577380159482921549872) (lf 9445579732637779984420) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 97317584773257) (lf 878304193998700596) (lf 97317584773257) (lf 97317584773257)) (node (lf 11363716799950966136882) (lf 1112466082901360648) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16846119067) (lf 6936696424625011425292) (lf 16846119067) (lf 16846119067)) (node (lf 8389615675) (lf 8781695110963702595632) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384602653) (lf 783712106733486108) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738222026805) (lf 1112519960179884058) (lf 35738222026805) (lf 35738222026805)) (node (lf 8657838113) (lf 8781641047976964751372) (lf 8657838113) (lf 8657838113)) (node (lf 8658034785) (lf 8781695123058330501190) (lf 8658034785) (lf 8658034785))) (node (node (lf 8265006124671624773784) (lf 963880281621315608) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197744801) (lf 135802974158916) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835915977) (lf 8117306070738196004896) (lf 136904835915977) (lf 136904835915977)) (lf 3195205))) (node (node (node (lf 13356032135) (lf 117660831580246) (lf 13356032135) (lf 13356032135)) (node (lf 892941) (lf 9297996781644673400884) (lf 892941) (lf 892941)) (node (lf 1744981) (lf 8117360100739585015816) (lf 1744981) (lf 1744981)) (node (lf 2056419) (lf 1071946878650286116) (lf 2056419) (lf 2056419))) (node (node (lf 810733705035399300) (lf 1144021520219095098) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1515699) (lf 74774777528328) (lf 1515699) (lf 1515699)) (node (lf 139103053652125) (lf 8191093036038052151308) (lf 139103053652125) (lf 139103053652125)) (node (lf 114852675792889672658419804) (lf 103361341423676) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14832378013) (lf 1116979578671136798) (lf 14832378013) (lf 14832378013)) (node (lf 8389107741) (lf 1112516662047604768) (lf 8389107741) (lf 8389107741)) (node (lf 15504007331) (lf 720660608143589402) (lf 15504007331) (lf 15504007331)) (node (lf 1157564759124213952) (lf 1153052355081388112) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 125906229436549) (lf 9371657643955939688476) (lf 125906229436549) (lf 125906229436549)) (node (lf 1597507) (lf 999907980940656710) (lf 1597507) (lf 1597507)) (node (lf 7449960547) (lf 846764696245076000) (lf 7449960547) (lf 7449960547)) (lf 3260753))) (node (node (node (lf 6198790635083801870468) (lf 1135014318682636312) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12819243183) (lf 9372081002112122585152) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568553951430) (lf 999873890375729160) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7852433461) (lf 8117414165925346115632) (lf 7852433461) (lf 7852433461))) (node (node (lf 31338296188937) (lf 138551888470140) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362543157) (lf 1112497969007476748) (lf 4362543157) (lf 4362543157)) (node (lf 105784551419033653416149022) (lf 7305757406889440149516) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1139548161054572732) (lf 990900775847247940) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10805829783) (lf 1116994971833925690) (lf 10805829783) (lf 10805829783)) (node (lf 1564735) (lf 135800692768804) (lf 1564735) (lf 1564735)) (node (lf 1099005867797004452) (lf 8781442897289941483546) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3195163)) (node (node (lf 15503515811) (lf 9150422815860589019164) (lf 15503515811) (lf 15503515811)) (node (lf 127008023044231) (lf 1112519964743286878) (lf 127008023044231) (lf 127008023044231)) (node (lf 8523735143) (lf 990879885126402080) (lf 8523735143) (lf 8523735143)) (lf 3391845)))) (node (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 128104984289447) (lf 9150620974244193681436) (lf 128104984289447) (lf 128104984289447)) (node (lf 1794255) (lf 8781280757807751200776) (lf 1794255) (lf 1794255)) (node (lf 8657952817) (lf 792723699739787300) (lf 8657952817) (lf 8657952817))) (node (node (lf 113261375783046) (lf 1008913530189774888) (lf 113261375783046) (lf 113261375783046)) (node (lf 97318457376912) (lf 9150593983432754987092) (lf 97318457376912) (lf 97318457376912)) (node (lf 1794139) (lf 6493947545257412608012) (lf 1794139) (lf 1794139)) (node (lf 8658034793) (lf 999895880608383024) (lf 8658034793) (lf 8658034793))) (node (node (lf 981886983952629915) (lf 1135032463510175844) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9150449853405299277976) (lf 1112485875318915098) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510338081) (lf 891789699281633292) (lf 6510338081) (lf 6510338081)) (node (lf 8658083965) (lf 1071984262045827140) (lf 8658083965) (lf 8658083965))) (node (node (lf 106113677910169) (lf 1135030261064368224) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738356260897) (lf 990895284127760444) (lf 35738356260897) (lf 35738356260897)) (node (lf 7047274597) (lf 8191345245313766752282) (lf 7047274597) (lf 7047274597)) (lf 3522869))) (node (node (node (lf 1543577607) (lf 3473791) (lf 1543577607) (lf 1543577607)) (node (lf 483375) (lf 9150593959243499175976) (lf 483375) (lf 483375)) (node (lf 16040714439) (lf 8781370829800298774536) (lf 16040714439) (lf 16040714439)) (node (lf 958563) (lf 999889283538518052) (lf 958563) (lf 958563))) (node (node (lf 1269907) (lf 1008913530995081268) (lf 1269907) (lf 1269907)) (node (lf 12416622757) (lf 806241099449761800) (lf 12416622757) (lf 12416622757)) (node (lf 68725987057693) (lf 8117288045344570212364) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599019) (lf 103359462277180) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805813403) (lf 963856091828633628) (lf 10805813403) (lf 10805813403)) (node (lf 4094124085) (lf 1112492472791433248) (lf 4094124085) (lf 4094124085)) (node (lf 141302345490593) (lf 8781650055176219508748) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304359002361) (lf 999920069864292432) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 11208532131) (lf 1144024266716463128) (lf 11208532131) (lf 11208532131)) (node (lf 141300197728433) (lf 135804450734148) (lf 141300197728433) (lf 141300197728433)) (node (lf 136904835899561) (lf 6936768493214165762080) (lf 136904835899561) (lf 136904835899561)) (lf 3162439))) (node (node (node (lf 1188972293469052934) (lf 136352529252472) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 4094042125) (lf 9298023806540972556346) (lf 4094042125) (lf 4094042125)) (node (lf 7852433477) (lf 8781442887394336833544) (lf 7852433477) (lf 7852433477)) (node (lf 1859763) (lf 8781641061171104284708) (lf 1859763) (lf 1859763))) (node (node (lf 954862087519223940) (lf 1008913531800387648) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 2023609) (lf 1112473779751305228) (lf 2023609) (lf 2023609)) (node (lf 9298167940976811278492) (lf 9445471633052583362572) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 114852675792886373586534460) (lf 8781641074365243818044) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12684861581) (lf 1035920282936459304) (lf 12684861581) (lf 12684861581)) (node (lf 139100906021045) (lf 806241101328810020) (lf 139100906021045) (lf 139100906021045)) (node (lf 59930430971973) (lf 8781370839695903424538) (lf 59930430971973) (lf 59930430971973)) (node (lf 3383707) (lf 1044956067077619804) (lf 3383707) (lf 3383707))) (node (node (lf 8412526037914533249156) (lf 8486258964412544385052) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 1112519963132674118) (lf 1728707) (lf 1728707)) (node (lf 1007723) (lf 8781496943784004911136) (lf 1007723) (lf 1007723)) (lf 3227993))) (node (node (node (lf 7379454317793767399558) (lf 954870333855924252) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16040583343) (lf 1144030867007455316) (lf 16040583343) (lf 16040583343)) (node (lf 9076798001593970114710) (lf 8117459179931387346952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114357) (lf 9445579739234849751088) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268893321) (lf 1026937276360065108) (lf 10268893321) (lf 10268893321)) (node (lf 4362543145) (lf 1112510063635562508) (lf 4362543145) (lf 4362543145)) (node (lf 123710025162911) (lf 8560136003903971360780) (lf 123710025162911) (lf 123710025162911)) (node (lf 69826438225983) (lf 1071965570347876420) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12819095707) (lf 123158725263456) (lf 12819095707) (lf 12819095707)) (node (lf 8523358271) (lf 135801497747504) (lf 8523358271) (lf 8523358271)) (node (lf 61029942616135) (lf 8560136011600552755226) (lf 61029942616135) (lf 61029942616135)) (lf 3178785)) (node (node (lf 8486285992611741450374) (lf 1026930676673052700) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595147913) (lf 1153057309863182440) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407411994799) (lf 1153009474127659040) (lf 131407411994799) (lf 131407411994799)) (lf 3359079))))))
set_option maxRecDepth 524288 in
private def p30833 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbca849d0b30266424a859ccbd025a355a3d2c2d50f661e92836c75720da1d623bbc8290eed42be2598783817e048a3b3c7670f053f9600e80dc8fcb06647f287e49bb3173c2e685510b35354e351875a99f7100c2e44cb7896606048574ca19aa632dc650812b19f5354e6a98127026a35f26a9cdd9025e354a858c7630edb20a43b650a3a1460212197c2ad065d1fa63f488030f7542be08e8d9f802e0272655cd9f1a6204c46554d9f825a04e46cf50ad82e24122362c6c50e2942ae2ad81dea153011c853c03300ed4296386827f0c1125be1d0896ea1471db441487631ab303e402d4ca99ab204cc0948137195135666ac81390262326a6acccbf025a35624b7c32312dd183632b85e30b2e1832850c531098d427e16d8280a13b1a9c3ac509b8452041c03b48119022190a84cc037028e02fc06f50978ab615f42e3509580320772849c129194d1d9e4018766a12314ac262508f81f2017a822c0f9032101860c0904480bf0184000805ea11b116c8024fb181c63ec2801c69b200542260f78280865b0ab4196415b82b642223bac775104e1dfa845c047014a027a844c0a70119421e0238031014a01ea3c2c7a90f0942168418428a0031a6c80050838bc617843315081807a016a83fc17b0dd141f61d08194a0f70c2c1e55079857e0bca83bd0751e5610ec7935075886a10cc7995073803e10a2838c0f301b11ba629f86e8a0df1c2c304506d8cf21bda835c6c1065941a61f08662a0c705048318088a0cf0c541e55065820e0bca831c4190239418608180788ee71ea43b9447b8e1612a421581610a76136c23d8504a0bf1c1c304505d90061e0a82dc8290fc911ee231847aa0b31a6c23d5057814e4104007809ca0ab12a428550538142028c828c0470171413e254870b0a76142a826c047014a0272825c137098d412605f86f8a08f011c055809ca08b02fc821c4b30239410621580a702b6022281fc69b0d2e143a81ec419082a40ee34d86970a0940e60c28399014540de171865f0b2940d620d841520671624303407d845201f2818c6a50cc540be013805c9fa33f4406c477990061de2816c53519711ba6385850a8dc71b8c3748662a057106c20a85890c050f1e1db83c705e540a620b902785620abc01150258a4e14d4700502382f6141a810c44b081a1312294c5292042146c2938f5ca04314a47a285131e9914a628e85330a523cfa80fc235020e01f280ec17702f20bca80dc1e91ed9143618c810a8a13143420f8508a03303a423c4fd78d2e0e547eb47158d2e1c5280bc6b50d1e1c7c2fd870086570ab419547cf8f9e104a80ac3d9005a112c1f290138f6e1f4a808c44b201f1dcc3d487d8a01b0c4406b432b87260caa7f8c38f07991ab634a86ac9f531a547d4476590321d9241bcff1106d3e4634a8f909fb33f6415b500b863a3e42192c2a90649402641c88368f6f20a43db50079f0a1daa802c3d91fff00b47ff80849f53170c7d4500381da4006227847a9fff0f947fec7730f521ef27fdc7ed104e1f423d8c7b10f6620d23cdc8210f351e9e41c87a6984704bc6114ff98d0a037a7fbc1f30b2d3fd67f482b69fab1a5418d8fd49fe71a542df86aa8f3f034c26d475d8eba1e7a15bc2a7056d3fc641c881a8f1b202c3c64fef8f5e207e410881e9fdb1af43784feb8f1a202c4114fe98f3220727f3c76d1fcb20a43c04fe38cae1bba7f0c75d0f613f7e1c783d29fbb368469981271c053f6e2a88572901f1a5433f83110d551d7e3af880f0c853f663d68799905e1e627ebc6c70e291e2e410878a8fff20e43ff4fd58cf21aaa404c80b10113f4e35e86629fa30d8c06e4f7f855a3dfa7e7c2ad0d2e1b1c33142cd85560b327e6c24f04a233ba7bfc6c71efd3f2e713825719953f263ff88390f0d3f1e35e87129f8b055c0de4fc3837e07fa37cc4af02391bd637c86470de93f0634d80e5089e11e24e2c6950cf627127dfc2ad065528ce34186f68af71a5451945758d3207dc2ab859487ab15d4324857a87a30f5416c83d09f7b02fc08e4fbb8d0e15ca7dcc749071e1c5211ec31904793ede0a98fb29f6b033c7d9c03701113ec618a819f02153ebe1e283b505e53eb601c808a8f7320643dc47dd885600dc0b080888d630c5c35847a38f6e20a43ee479584e20b543ca88210f450fee1ee83fa9f571a547d4c31b0d6128f6323865908cd1e5e34783850e0a09c441f880b0f2d28ee18c89cb81ca042a2ccc1f30b31271618d86ae9387270c4e289cb0902273251bc31d0d6128ce18e86ae938f271c51e8a3f090228da4e3c9c71476120c51a49c7890e123451949c39382271c24189c29383121c24689c09f4f07ec2a885949f4b03b4281839b08f2196438a4fa3813a027c03d807901da0e5c18c8f809f430f642af802b07cd3e7e18583ce9f3b200c3f44f9b87b2159401783e69f3300a4104805c9f2f040c06b479190521e427cac4b308513e4e021805c9f2319e43564f8f846601ea7c6c31904713e2e18a83d29f1320bc40847bf904e1efa7c3c22500f53e1641387748197031c06580229f07110c3054f818d3207cc1794f7f872a0cca197c3950d8e0cba7bec44701453dee18a81ab02153de634b86011eef07ec2cd4a478b3e16ac5234f758b3e152c2b44f7381ca11e27b8c231043e0bca7b7c2f7066e0e927b6c54b0b01) (ReplayFast.packedGroup 6 0x32dc8d451ad82fa05fc65b91ab85e646a608390a8a34f03b423e51a588da1e8e1f287a3092d42ce11090b2a20b128c8c185191f0a44128d1c1d101b94686253919f88761e828c6c047015a46348ca519d817e008c0df82f302fe09dc04d519b824e129c0b584f70fde1fc43bb87c30222001c1f650d7813a435c04f519987220cb28cbc27d04fe0bca8cac047015a43428c9c0a32323060c8c7c18505e5463604e809f020e03fc86bc39721ad3e1e01a8047015a3e1a8c5c45320b144c628c9130a313052c05f8120a21b4304021843708da4432895c42902421b2419650cfa256017a67cd0cf19f1461e0e98022a30b0b640c3518382d6129c0885181888e02728bfc04f00a20bca872c43921c942e60bf90b8a2eb02fc8ba8fbca2fb07a47e48820a2f7041c02451798e161522858d0b12181406e0a5901aa2ef015c179517589c204848b9c393102945c61048f92a2df0c3c0854ffd9ffa02127b6c43f1ed945b601b808ea2d700e4047408d816a02328a9c67f22a5447601a911c950711b42bf8a82a2d302fc06b81d10045459e06b868b01b1411e0bd8445208d45960558447206e407482350a5888e42927fecffd07cd458e06b80d90d160b328b0c10321a1457e23683eca2bb1dbc3b290c4a2b7156c1f351598f8e1fba8abc5db0f8d16562ca865d08f1455615a85a52189454e18886ac81c300740ee40db81c2004406d5151804e082489690e1205d453e057905f04f640dc0bc8177203a3dc41e182a2a29b152c0f485810cea20043fb8568a297089c14f514982e243e28a3c39110294516223904c833702ac023819b02f205dc8a1ccb700ed4506303857d056944fe3ad8759227b1af438c4395872a1b1c38c47cb8ad21fec3e5513ba03a0274050804f04ee0bca89cc09d009e0bca89bc44f08f144d63bc8412a267088c152513189421312888c4a1222144be3df87b4a25b158c1f3512b83960f9a894c7bf0569449e0818076a24b13dc3f987c4a2471efc3b051218e1640aa88fc039010d447611680768dd31ba438590fca2371c2c28250ffa1fe433c67c80a7006e021a88cc0a70fb9445e07380eb004544560588fb6a227029c7db51118a2613127cac4431f29443e87083e6a21b1d84885c7bf07d9442620a8088a20f1e84882c7e30989440e11382a4a203054c04350ffa19e054c67c50fd884e180a2acc1c10ab143ee4088800a1f304fc7de50f78cb2416287ac41f0d960284879c277065909b6220805304da028a878c45b07c943be0df8022a1db128c08950eb87920a8a871c03b21c5439e7c284a321ce0442874cf8509460454873c00d0f4143962bf82b4a1a300d41128076a1770ecc86850ad804e0212853c103214d4296057827b013d41fe01683e4a0ef17543d05033887e40ca83ac27b014141ae07e810505e5160e21f83f88ab315bc2c18558a0bf02bc13d84470141413e05781b8a03f110402980a2a03702fc06c4fa38d8e0e541964f6f803a035a7b6c58907f532de10e822f05e527062208053013911ee221847a9073011c7d1460d8c9e1832417c447214920b62f1905e905300cc80f46e988861ba2413c44720fd2086348901a8e0b09147e6470389262702350c6911ed91606348858087cb0f641f243e387b20f8a1f3c3d907cd1a3634686a08d1f1a3c38147018d1e1c121f7c68f0e010fae1ed83ea856b0f6c1f742a7854e0ad215cc2a705710fb61ed83ec90330de47b74817827e42b240ac2ad20d5204e3fc90769017111465b47f9886241d23d9c443209d1e3e3d9878e8efb1ecc3be47cd90421f323d4c8210ff11dee3d4877a8f8f20a43e347fb90161fea408c82f1021200e417882c8fef20bc3fb479390721e4a3f0c8030fc11f7e40c87de8f8720643e147a1904e1e823f6c8270fd9190e40b86428f9b204c32147cb902a190a209c7cd08251f263e584128f8f1f2420947a18f8e104a16ac7a105a9402e34a900aa02f0e1480b4ff78d323fda80cc45320313f1e34b8fc69fe70c6c7f94fb98d2e3ee27d2c6971f4928de34a8a368d631a543584fa78d323e9a2ccc6990b310ff61ee83fc86670ab41994331855a0cc238cc6970e311c4e34b871288ab0f7c22a46af8d2a1aba355c6950d551aa634a86a88e2f1a5c38b45978d32165a7bbc6991eed166e34c859a8b271a642c945958d3216521fcc3dd07f115661f08558838b0abc0e24f738d363dca23bc69b08ed11fe34d847e88f31a6c23c447d8d3611f281bc4472175195632a9036938b16fc4e247f390061fca871c2f3020a0afc06b50e18f6e1d8a86fc22703b942de25690b6a1a702bc08190a9045e087480e90d30365437620a841f09b5436e1398fc2a1b302bc0b886f90372005c06183b30786026c86bc27305e5408e22284a90a7a408a86ac44704f6181a869d01d015e0ecc14982f3009e026a866c103219943461e18048809700ec0ee40498092012a867c2571dad012e02582f2a19b036400b80769f933f2410650cb80620222864c48500b51da63d4876881031a7c543407f80fe003c04050c78daa131a862c043205d430e07c852b033143060218d58a17f091c85f824b1dad3e2616a86431f121e8285fc4310c5a3b3a85ec22b05e5076e0f1801303b542ee028827d013d42e60be82f2a16f12ac3315077a0ee10dc21c8f4aa16b420c30150b3846a)) (q (ReplayFast.packedGroup 6 0x2702803d007010945de1dc829c80ab01548bb52938302048a7f2c03b1fca0782948c07102154a3e29b851d1c154a360e48e42a51705fc1965289824e48c2943c05308820fe2942c315079d4a0e0729058a5030ba416c810aa0e741cc090493f928e24f4241893ea3db47b402d527f928e12344a0527d82d23df293dc43124f314d42255277803a077a93ac523089549ce2158faca4e3080402f526f8dda15ca936c16301b52e6e2158165011d2a9682c8b9b08f128c631686291cfd28be5528a310b4628ba935c25704a63baa934c25304aa32ba933c43324cb146c225526384ca33ba827d04f19c9354e3738d52a4c3094c1268cdaa21f00ac887925ca4bf404c225525d8056016a92dc15d24b31bac26e52578aca158468747d78ef21f5a7fec02d1ff9495631386311e0d386613582691c31099692a8e7b04ca389a92ac25f04b638ca925c25919b52a160738022937b33642b28d42936f26dc54289b9090e26f2542c48b09122a1a4dbca81136e124c54251c38cda470a403c81f100d1e9e3d3882a954b16bc2d28a92953f1a6434b8602953700ec06b49c38b6e1aba381c9c30e062a6c2448485153d2a6e54d848f15491c0e248870309162a5a516ca2d0b5616bc5474a2d946216a4516504f88da33aa718ce311c81179e2f387a09c63394c71884351cd210cc730841b082a413c735870b0c1209ec71292478c5a399a827c6291ccd38c69258e61209e049492387d30eda416c9188cd90856057c0a38e671cb638c46b285270daa128c2635247a496398482792450896396c0ab9246a49748e49258e5aa4730f6492292390fa5494e3e99244a4a3128421987c6a473128491c504fa496396c92287d320b6413c6dc80611aca493e251924d82564242827c52702f6413a925ce670856138e12b8cd889bb137420c84e2a4930e5c14052478a6a36e2922c5270895490e07580e300f1490601691f49f1b01e403d81ef1f1948fe7ce84c8a47b04141e181bca47713e42ed9158a2c7116c3f4c3e50fd2131287cc10300660ecc1de83c322c6012405e90f8a287041c15e80d6a1f302dc8a1504fa1f2396c215853d1c82394c66c8e67089600b43e9876d010a0494131826b1c4a38c41de904ea1f3390420c923b21f2359291dd23b0fa6112c729523b89460f6491cc7c70baa399a91bc04307d948d6293845b0896404c1f25233825e48c60168084a45f01e403d80e3196d44260189109211548b6223809ea457111c84552298d7a13f47dc522789fa3ee432c8f72a44b008c81381f505e5488e18e810aa4430e141f7521f801e00640f0521d84fe05e40504f6d87fe01347b6521b8d7a1d04377521980a6110404f52178d6a0fba90acde70da237aa1bec37d074d484e35e87149f071c2c7c1471987361c623c6c78d0f3946ee8dd8fbca41b08349068568a1b3051486c521189523b4a907cf75241b1fdc3c4520b884e136a904c5eb07cd481e0278faea40b1a347f783a4a40714ec88d5201806e058404751ff8946472a8fec1471f7947ee29a91ed1ab147e68fb900f210947de01391f5826a02128f9c43123e314d48f7d0c123db3b5c22551eb81521f7288dc443223547a609f817582ea3ef28f3c6950b8d4796222817b0139478e25091b0a3c30f248b6c17b037145563b691550fa6112a8aac0430ed61dbc3df876500b612241f650ff87920a92878c0b51f6d4216297844a9daf1da43ec4d7b9af60ad2766c4311d993b563e187d49da711142834ecd808602143b5876f0f7e1d948aa4e7589461f1a716c17b20bd375e057905f04f640741e18223053535ee2d08f9280fb041c03e4cf987ba4212633c58d05e52e6e21e83fa819733e45cd8c670062032c09291e0973b02cc88f4b9b9dae38b467c916d0196049487f8dd708563b4c20c812b1af63ef405f812107260cb473a8037082e2e6c5ce817d00a6008c0df8a3d05e60afc84c4ebf805643c273aced71d7e39d48f28e2d84a238b275fccf922da3b5c2ea8ecd008643fc6eb80cb08563b4c0958d7b024a02fc01b8ebf00c242fc76a84a123c5479667c80cb024a47428f1c3d90f8e1e843b187b520e145b667c80cb024a45b28efc41f012a3ef2065ccf9006e032c8ef8c6723c3029404351df9d7e33e487f8dd723c210ac8ef91db1da5478667c80cb22d9477e67c842b1da6106406584a3094235ec76a81811f794746054911e819733e487f8dd702c2051c7698d7b01963b548e88ebea3bb456427b40cb9dae2e745cd91dd19f24714222904d030646a473a908b014a011c01b808b082e032c179810700ee08a412e8e2c8197011c0fa81ef019642a28eeccf902c23b4c0a38d7b094643fc6eb8c671d7e476e01591d988b6475e84887e907c9455e21c9156a3ab435c8e9c1830139474622d91cfa262000c88251cd8f861f22838c02b07ca016c22b90708fcf42443f187e71f0a1ee4088800307c9472e2ea87c6a3931c2c30151c7a09a0e5c84551c5888a06148265085887e42128b9c12122e60472898d13107c920e6220804d07f620e41fc51318fd244c28e1c2fd0d1947061768280a37f137c26d86830d7e198a8dec39d054546ee1c98120a3731fb427b51b7888a060482651b590061b623b3c767032146ce385850ea0eb02a483a51b19f3a104a848c45b212146be0fb8557038946a602380ad21ae) (ReplayFast.packedGroup 6 0x14e47ae5373813a05f486b5371828a05c46cf86f8a6df08a403b536d817e052401d82c501bd4dae3ea9274a6d306047705367886648d296fcee102964b7a9b2c40b07f54d8e222817b01414d8600a802103b14b0e09292c2a6bf1114051535d8576076a9adc689059944e680e9138a6b31a6c07682f2a3cf1a648f3535782aa41ac0d9535586164be29a9c29f05420c4c11d4a85808e32dc0368a84a65f03fc854532b84a6032a994c7d326114c6e056809e88e703a423950e9826243a28b4c03b22d1466e21b919aa62719bc994520585224812986c3512619449621b9124a61310c48424ecd804e3b32882c12b22091ba622186e8a5d300ac6ac4fe985fa3fa2959c4a325654b1e396931a9c33098c70c51438066450a896c02f22594ab6014912c8c0b0e3430252a78b3e4caa0d4c0330351496e01a92a6a0c7029c8315233816a4aba4e1c67d138548762a0925aa2130294884511181ca488a83ac4472439208622390748b4316844105039888a40e2866c42b25d142061b29312a0171d2c805506181ca40022acc5e10ab1406634d90189fe719ec7f95049858a076a820c3bd0549404e80983e6a0433fec27c447381ca11cc9634ef38d1215ca778c03526113bb629e84da9dd300ec9564ee18296412276cc04324b93b46218929a82e712bc0a884e08287050c193817302353b2e0af90ca9cff147c236843709ed3786019906082eb05d476c4c71863a1ab2518c033219905d6778817518e2184c779860b1461361621a92789a0b10f4214419d823a107c04e41759de205d468290211bc2032c0ce8ee12082003c3098a31214a3bca0cececb08b640846f081751a0a029c0ce8ecb019600ac94f87bd0f721da43ea8d8526723ba40bd91e5210206d26c2d0211bc205d40a98d04833b06742888ecb019605d468290211bc200ac0538d8513823b44218844b0fa61f443ea87b70f7e1d9494f90c907d936168108de10a223b2c06583d902f605c47748d850866129c71bc44b23961f4a0cec1751a0a40846f080431da2067471b824b1cfd2ece22d911082eb05d476c4bb18192008a0bacecb005605d43e987b726a60f9a0bad23302ea00f48108de1265e47920bac1751d9640846f08bb317623bc42af861314623bb48a78ef2a67310cc28a844a82eb05d4919d2671dd105d6765802b07ce1ef43b98ffd024a40846f093551dc248cc99c8d85083205d29aacecb221e03cc7fe81252042378429e817b036a4cbe0578e7f04c63bc293ac43324e941e69939078a0434d4c76590211a0a032c015853507ce3ff43dc8125024e1f546c2932f08954d4e2f58ef0a6a300f46ac534f826a4232834c3df20d140868108ed8a69b1ef43b490c0a0434084770920188564802810c52f204204940958d85269a4cbe219932ea69b3b2c9a5c02b24694086765845b204141c601e9070a69302a49165021a53e1eec3dc8f9d0faa40829a3c40d08954d1631680caa687051c0305041a08237829a0c92f0916264a99fc67d0d514cf61ed84a1086e1e82879c4b7014243cc996533b8a021c5299cd1131a0a42b40978d8523d312cc8f453378eca1f5492253358faa49e2999c04322bd4cc63df915ea65f01847745315815e4a52929c76d24a538de05a911f1de2094471b460b808e02b49164605833e4a12210c60b084218127f4d3151fd2470a996c0bf02354c9e1ee805721dd457e21b915e8db71adc36d4ca98cde1adc9934ca199523282995c1eb0bf21a82994c351264f17bc36c53258cd216b4991c3070d194c8616281e0a63f202431b520585fe16bc336873924094c761278e6ca637199c2d7868ca633079c10653178ce60ada98ac66d054d4c4e18593118d0a0b32987c74d062e3e42986c5ed0e661b72985c25119894c2611281dca60f352c1288cdea60b0e441995303872218227d5d1531f56077a980d00907dd4bfe401881ca5fb14f40db52fb8ab63ff297bc67f25ed4be61c683cea5ef0c4435752f5862219fc16652f38f1608323e4c7b90f914bc61ee83df25054bbe42c8022a5db1cfc7c84ff1862e1d1c7f8506382e205048318089002e105404e52eb872e01e403d9243020e07bc17952e982ca45aa376c6ed0cc54b9e3108f20a5531bac954508181e64202972c2bb04560762971c59105e54b860a38fb2a5bf05fc05f912aa5bb0e8409b90c2a5b71f543b2908ea5b311140bd905680fb00d403e52d788d20ff296ac27b01524862874c3230bb643a2969c42500454b4677e8f21259f09ec90c52cda4a23c5a916c27b24594b2e1ea8980a59334441298ec6a58f459c23380d8a58b003c04352c3858a0dd2960c169073a065295fd0371bad42560079094a57b00642ba83faa2e300a48b852bb9d8e4ae61268e42a2470dec3ca4f9380863e4c89190e4a56f092468852b5848e3a2a959c32302620452958c42b029e432a957c159010d4ab616281d8a557052403052a982aa0f041ba52a7843206fc0ec41a9817a03fc06e419d835206744e052a5886a10cc78c52a3888e014c2c783fa9af700ac3e987d10faa1edc3df87651af60f9a839c4b7065241ca3e5c5d30bb21f2a892c04308da44941f652a1894604ac08850c7826e146425090c6a53f00ac1f2529d8a66112a94dc043056906ee04e81bb009e01441e35299826a476a062c0c508a94a5e053929582f6))) (q (q (ReplayFast.packedGroup 6 0x29402392eb10a6409a936c7b92669338601980ff017a036203ecce100fa42ae3828cda83c700041f6407d99c233bc03e93dc822f0b9c0c3407d99c233143008d1f08622c3408b827d04fe49b4116853508961f443df87ed278601f469e846d22be4ed40008caf246a3b8469a407d808e00d4586822d19de10c429a844b0fa61edc3e887bf0b3a111c2f88b0b161e42ac2e885dd0bbe43ec23480f105e601f415f86331a961c2c30185b303c543ee1f583ed000201141f383e50d4219d422c90faa1570f643e3849f215632bc2518d3527b318cc3d98d4aa49b48d469a50ab9f7a052483ec2471a01045e2238ce119de33143008d1f0862011c7be809f02d249b411693b7022e104483e8d3d24ea1f443f68e7ea0fb08b40b48b0d030606140c082f3195e14d422587d30fb2416c3db878520fa3404855924d1a69045e0b4843107b24f6469e92750fa21fb49388caf1cfe128469a811723114f661168169161a0f640c1818503020bcc657853508961f4c3ec87b70f8e1e14251907d1a6a42ac680526d99c24f64677524984520864179520987ce156c0ee4ce18c0218b46728cb519c2332c827cf9b0f721f5493d4ce18baa18b49f38ce1249208b4300862d19ca10c465a8ae907b2111c13e827f0a6a112c3e987d10f6e1f1c3df849f278618a4679920907da11a48d9904ea41300049044ce1a49208b4300862d19ca10c465a804707b214d422587d10fb21fb43c286290c2633cc67884471efa4edc0b48ce1228610442e88e7f0c121c2c6754ce1845a0afc08386a7063e0e741dd819519c204940948a9b017e327a8a1cae921724faa855c107057e00d40b1926d2286115c00e90ab07c54fae64f9271232233aa9f1c4650cc54f6e0a48120a787024c9e9909b27d9046607182f2822f0ab411680472786041c9e18119022e0afc54d52498c5a4f8a078c0ff017a03c2882c16b20f9180602383dd0c024f6c0528031204e20e41ff91052492389c126808702be39ea924c04707ba00c481380a510720ffc8828631048a399a882c62d0c4a09447124eb9a1723b82300c44127b60294826908b02d244143008dcd0fba4fac7558d750fcf116c251812b0fcd1806882844107ba461c97583ff014a18049f089c38c4a184c75b460188824134845910527d602943ee83dd230e4bac1ff91c7006a011c2a1818705ba0bb407680e7265e03fc92483fd0046074406e8601010e28f44e1815f14661d4c31286291d714fae1ee9187006a4faa882c44107ba461c97583ff014a18b488293e127df18843188f6aa20b18b4220904d07ba461c97583ff211602943ee91050c6238429f6d32f030d441631086311ed63d9c7af90370866116c91a909b000644146d453eb817e4c9c84d53e981da061a9f2c5232049319e22b83e290530ffc4148c6707f54f6e9ed8cef27ca4f9e3098cf0a7cb4f6c6778f6d27c7189467653e1a7a20f748c389c1243240dc9e953df88ae41e29edc62d27b64f763108d48a7b718b47b693d98c62350a9e9c035008e060c04993d29f2b06040308ee1215e0524216832d0bc63e5284dc035008e024c84d90b884db05a413653d7803a07629eac2c524d94f4e84d82f2a0fb04a483e52e387f20fec03e847525c54f460c2827f203d41e60a58ee1017e037c0be817f20f14e5e22093969b3f11140c08d9f02454f3e80c8022a793128c9e453cd858a057c1b953cb858a0db29e4c12b098902ee06d80d708ae02ec88253c784aa032a9e2c0170856053c37c809101114f0e85c858b27754f068d890c6a77f02fc01c84170832008c8fe81bf2171478e8f190c6a77b09fc0c28f7ca77742e40498fc2a17b086c85e50e7a1ce1f42061c0c302454ee625784e0a76f162c7e153b582d6129c27b53b3817e052454d51dd894214648ee53b1a37e10a2924c9c1249248629d7c15109b94bae02380a500624134975908aa5bf12bc96f5189895e46221d1c3a30329461e0238035204d0a8613b80a1071a0a820ebc1d7230d038600880e0a75b0aac15781e0a757088c15f81daa637011c98d49a39346168c4d253a9826604e46fb47838f06059a8e9c04f23a54e9e251812f098d4e960c093a39efa005c09153a18d2e1a6c0bd850ea73b0b140aa939ca73f0f742028852a73b0ef41ba513b815e00ec89d81db243e078410b822327260abc89c513b815e0aac15f913b05da4e6e02890d6a27702bc89d539984ee02820bbc0af00a627040bb90d6a72f1a6434d939580a60ff29c9c0af04ee05e404d5391878608c4152538f820642a2707c43108663202542c5150a5a383a32ac06d015a486413b8273138211041ee804700664cbc8549027020e46a49ac869907f901b6056921904ee2704220860b008e08cc1178a8500da0fec1fc865501da3e02542c22f046602b490c827704e6270422083dd0c16011c813883926b20ff434c857515094e3602380332717100403d5389887248da9c3c4311af7010c6bd5173817e45ca9c2d01324e94e0e1278e52a70310cc938c4a70f413f961628fe503b603cc938519f8942176c8cf50e5808643929aec22326b94dfe2228047015a47529bec4a702d6044a7c7c047015a00cc7c75347a68e131a9bdc2b1055a04829bcc0e701c62a6a9bbcdb7025e353a9bac03b03b60784100801d1536037c079845700be438494f4f5d8a46) (ReplayFast.packedGroup 6 0xbc601880a527e2111c5c580a50d2e1a54327864505d60b7c1e58629153e2e4c20d87590eaa432c26786f6831718b40c541f585de0bac1788281014a011c884908b013611140a38186831700c405286970d2a193c32282eb05be4fc41e5832d03162ccc31992b1180a1bdc3aa418b96b60bac16f8bab079625ba073c07d01332c443168aea80fb01f40c58ce71d462a640738ea50ba637141ec81f51d3e10ec30d8b831d4208b4843851f07fe3a44498846d083e026430091fd1add2e0e0738b8c8c3710ec2e980a5008e0f6490c809b1d2205a423691dd0fba3a720fac0e7170611148e293f521160a040fa861a971b183c75240e781ce2a661288e1e81cf451401880a5008e2e3454c80e301ce01dc9f68a9b02be4f1a5c6c447238e029481b914524562e0c9e94a979f6a2a5a4cdc4151f5924c65c291c7213e2e3241cc6270c2a3d423edc147010d186e77493c68c03129c8ac93b4892f465c7be93b7231d062e125807d1a5637ec5f280a50062062c41c83ff1e9e125c72a83d5005e158c8328f490a3e1f742a1899a892f062c5f28031014a20e41ff8f4f0882471c4e08dfb092e186c7a94497806202945f28047206e24c403b822927ea492485c8f4901ce366c9f68600831702946fd8f29092e395401787db1ea610e48328f490a3e11b43ee8f4108b6128489883e50f46062c8dc87b4a0cb02948db8d9b0fba3d0422d84a30256475a3edce55005e00c40528be51bf6011c2239145206e24c497593f900ee10047a0823527fa116c85c8f491b3604ac89844979e5200c40528dfb008e2d7c07989311ea610e48328f490a3e11b43ed84971e8141967a980a51bf60f648db8d9b0fba3d04295845b094604ac2ed9106926302945f28447228a40dc8e380e320c91f6e8668247019518063ee81a926f23d0422b8125239d01f6300807d0fb624c43168e99008e029401882511b5e2d7c59d84472456451481b91c725d601d49e14e998c26373a5c6c0a5008e471c8d88281028e0b8c9df90ca970b0ba48e045ff83be008421485ff0b8d2d7e03c911d080127262b2855f1b7124c601880a5008e18b449880f30c2627245c287dd020e03fc9f28b5f171a38a47598e991d5a00bc2368b9188b61e8a5c6c0a5088e451481b90b923612e1607980a50fba03fc9f28a991d663a64756846d092d2a6605284472456451481b909b236127263098629126218b401880a5008e11148e291d32116272454c87dd020e2d7c179827d04a238a25afc6610c9a197c8138b5f170a119c2bc8565154f116c47f4a99888a422c05291d3238a011c9fb8a9924b60a0254cc22d210e1114845904d238a00c40528047206e4f0c54c9027172216cc8e44aa38e1614ec3ac49c98802272254cc4452116413405291d3238a00c402393d327ee4d024e4d0870062029402384452116442c7c649318c5a00c4052804700ee01e4200911d0b7617042e186290c262e344e48931132b10540454931814a4134076817d153215944d28995091624c254cd3351c4638746b08523280249d24e4c047014a00c403c80770802170c2e0911d08fa500c20a844721963acc7148e990a6a11b42b28aa713922a8c2488543099a2a62a01c031014a011c8e390b32052022a5c6c031008e11149fe902717222e348e4c4252391500623687d10fda4ed29fec0a5088a47148e990b296c300c48148ecb16c14fde0838031019a0324865841724494fae1559341855e077a99ac43108663a528d8d1c7030e4132885c031014a011c9fa87f9a0523eb23edc07d014a180402393eb0ff237346f984312216382c28d846d0fb603cc88e8dbb005e4fe470284a108b60f943da87bf0fda0fac27b84f502d217dc8a28e148fb711b43ee8e05092f116c3d1849700024cc43ed510b96b200c40528047088a47148e9908b216601dc08382f304fa188470a47f98c0201f49f580a523621fe474b8eb10862148c885822d1c4e00bc91a9334a21700c4052804700ee03cc23687dd1d56116c24b87a30fb6000488553358fba3aaa3fcc60100fa46c49f580a527ee08b499a87f90c4239b401792350fba3d8a99ad3eb044208d48d88031014a011c2239145238e4cd49fc80750b864f942a1899d10b2409c9ac9340a7ef180403e93f7008e0294018807701e646c43108f691e76148c93a846d0faa1f7c3ee849708b63d8a9fbd1b1088e471c8a28047014a00c403b80e3030e48ac81b93fd213700c405280472136051c8148fb2a3634fac01880a5008e0f6422291b7238a474c84593f71d2e2e246ba8431216601dc29a87dd020e3aac179845b094604ac13e84c51d76176c8d853f7a7d6111405291d3238a4fdca0090b30c423002a00d3ff088a41340b491b700620294023807701e618846d5853508961f643ee87851ec604ac0c853ff886a10c479d53f7888a4cd405291d3238a00c402393f7216601d49fc86610c9a409c82c846710ae21042428854a7ef1114052903723a64714018804700ee4fdc9fed3f927fa10c45ec9064a7fb041c1798b7517da4fee0179234a7f300c4215808aa7ef111484580a5206e41348e28031008e1f749e18bed0cc21934813845b08ce21529fac0a5088a47148e99248a7d74fac9f78eb50c323aea9f9ceef27e3057c04353ed83a2008c20b808aa7d7111c2009334a5431ddc95053358062)) (q (ReplayFast.packedGroup 6 0x186e6208f9b0f763e74017920118ae186c848840d2469186e092812b00c23092239c053157e30c4561844707b200e42ea861b18b210cc2918c0508d240643009327184a051c4b7844f08f20b7475c84728c37014c2238c0508ea11c49e88053157e2b0c22386250c52316c6308589217a1c2c24b86030d4e186a05ec045186202f45c64ac1a47e1eea05ecc53086202f46208abda4da3e6a05ecc53086249e46298431157a2b0422385f107b21f4c3e887b723961efc20180bd18b2457c23684a500020fac31283e70a9643ea05ec49f1876315c25180bc987710ac8668161189e01846128323025221f44f7842906631b2419840bd817a30925c6c04518ba00ac61d8ebb086a48d45c64e1f82d6129c27c4c3b808a31740158dcd088e03e429a8bf51d2e014c60284690f46480422d8eaa980b0fe41fe858908152fd629a802b086247ba5c6d2011d551126218844908952b5e094844d86464df2224c043086200ac3e987d10faa4e1c3db87bf0eca4a7c1f3929b229a0172022c62d008907d63e987b7253e1f543b287d10f7e10c491b84851db101160fa8045048a36ea022c1f516b22d6c02284491c0a2b4c6f9805308822b5c31093391c2a382c9e886310c6638442268e1695af1f4c3db8ebe95a700ac498c431246911260fa90cd048e37720fac04503ea4e5c31686950ca2191417782df0d322f6c22482370af218c42e38bfa889300ac0e3862108922fbc98487d30fa21f549c387b70f7e1d9494f83e70cea24c2224c62118061a5417582df005643341e58633180a2a8c8868bf483eb01140fa92010c5a11224e5c02b218111262248ad300a6110456b820513962e0e3de8769211d2b5e310802b1cba39b429786311876399a4e5c24513952b4e93a8ad315ae3cc2569d279081a10c485f8b8d1e5d11263ea876508921f4c3db89cb9d7e39724b7d01901be036418789ca8893081484742bb88ae0ffa0fac62d008a07d490082bb0c4249d493c8f631ed210348ed8125025601846d542bb8fa61edc3108ebf1ec507d601c80450056111c90086330c622b4c93a9279081a10c42248b83057642fc02981f512de30ee2c483fd172711a45c8c0f9172107d61ee8053204e4f442238f651ebe1c2c2c484210c0640ac1fe827d084e11d423882f319f242f40fa4b83888e00ac7ac8f671e6203e422d80530b124b5c3d142bb888e00e45c1896f0ab22e341ee805327a2162481383fd08ea11c485e84970576076c2b890830cc61c3c3014b8da3b6057c09580611b2925be0158f35081603e422d805312de0fe25c1cf651ebe3cbc385815f205645aa56bd3091eb12b4e3ea876501f20a3402f496f88d21e8a498c43100864a6c02e820384060bc2352c03d24f90116022862d15b1011602286a48feb00e49f8475f8a2a30ea352c62d18790116022862d048a312a350c58907f9011631680448bff14ec26c45df8856058427045dd803a037a022c0450c42325a073c55b07c5011656a8447008a014c073927519224f44319863119323254226c70b0b12180c210902b07fa109c13e847508e233e417990bd0ae21a942e340e780a6111c56a80390c6618c464c8c950b120ff4073843319224f44385847508e2180c210902b217a125c137d083084e07d615f86a70ae217fa073c7d301ce1edc82d805307ba2b541ec90cd02be0b14646916b0a5e07d4208826f07c61314261855b02561b3c0ed8c2d06ea45a418a93be87ff00e40af82c50457037c00e81e0808b111c6418431008a49ea0fac7c724a2127c2518c91185a02f60c091fc808b1f4c3e887bf0c6618c464c804500020ad42be80bd0ba2180c385915f192102f63db83d90f8e07d464a855b01ce2b5401c90cd02be0b14646808f03b6487c251822b277e30b2022c7bf0f6e10c42f88ad715a6071c1f383e50cea02f42ee85df0ad21fd43af844d07da0fac02282f0817b1edc1f2845708620f6405e87c684df433422d8c8c83eb0f8c22b80bd817a039e1238c6c817b433464684a326da30b204cc099017a07d407382511995039e0fa80bd01ce111c9f340e783ea02f49f3807d017240dc0fa8c0d196a2ba405e85d507fe003c00c804f00a63394137862520a633b413f90bd01ce49d49848ceb0c5233a43d98cf281cf00ac07387d287ff40dc574809f013a09fc1378ce507fe49d4312862919d633b467991d30b1242f438582f307fa180c35384710c37171c2b8908287ff05a40158ae90fa61f643db87851f420f9c676855b0b120ff49ac80f90a6a064409282bf26e909be218862519da18a4679927900560f643e987d10f6e1efc8a183e7253608ac353909683eb18b405ed0ab19de4f7401d8cef00fa307466280b90c6618c46a58d4304de09fc83e9037088e00ac16281f5009e474c05e809d1a7a038c93a80dd0fa6115c3db929e83eb0b142238b0d217a0bcc35383bb063e03cc29a81f51a6a48d422d84310f46347c2348589272907d61dd81f515461ee49b58d3c84df33bc31884470be2071c03e8c1d0172027c90c803d1a3e10c4137840312cd09be015828704de01743b187610f6e1efc1f283e7253619d4178cf750d421ffc3fa41f582c60b141f283e708ae156c9ea80df063249da073c7b7241101f603e80e715f607d401880a5088e062e54f841b0115039e03e80e703162e2c1788613171d) (ReplayFast.packedGroup 6 0x82c956840b00be336c1fc80f30076406406c4387894e1104029851b16162c3c02c85f1180a11a427a84f7070e1ae43e6883d0c660fba15dc02b246a34d49ee817b27b1096625391ca80fb01f43168c1c84531d0c7e3407d8c5a01f20bcc10302f10866375875a82f3011c05580bd006a2d7c03b83dd08824e5c4e08219230e05e489c40bd806a04249b740bb83de08e203ec045208e34f4219807d19b600bc926807d19b6011405d82591a0102ee01790471a7a2c3458880ab02ba499c3e987b7225a0f946a18457271e040c6708235044242cc80e83af036501f60228b0d162200d40558047271e040c10c822916be40744e0404580fa011405e84951d462a6424a8ea31b8a11cc2778e9f0c363a7425080bb1ade0aec61880ca8577051c05f8e9f007200ac1ec82bb22d62b0c162936d0f6a105401e804301ae467c7488fc1180a3a9205dc12b0176032c86387e31f0a113205dc16b0a3200e4015815f05760b1405d87bd01e61da43c0461ba19a4f1a277c4951b8a11cc9008e9d2686177c6b7449588e6186c24a8dfb170237ec6fc8b4f169648046fb84a11d7e116c28987bb0f7a3e743b48bb30986049436786d50da2032c6ff916b279a0b14561849f06ea00f451e83b107764efc19944958c3611cc01583d912de09742778e5101f2443428f8e4700a6110424a8e4f1d7e116c3da87a308d230148cf8e56892b11040298e510a3e125460286151cad13c622380531809125601b8469092913be59d80f902be43341628ac300560aec3da87bb20ba1ef43b4849f08ae00f4021916b082a2cf41ec805f0a3e1e8c277828b032d13be27784f120ed2cf60158f3f1e4e03e4295805f0f460804105846903b62cf47a3496f9e9203e45c9896e984b113c7b980d6972700ac8868f2900a611041ee851f1726032c6128f41094230c609b91da984b032c21592df1b361dd6094844d0eea44125c9c0f90a3e00ac1ec90cd1e823afc22d87a30f6a11a4602919f1ea51f9628c90c7026e1f923c0c12b00b6064400392a10f012e363438466958700ac15d90e100ba016c10080f315852e0612e8db48c37092c30d4b3d87f216cc1fe4b3b84c2032a561c15f157f0b14774801d15352af62e984390f4125be72a820500be1d8c3db8ebf24023d0230dc4730c364d0c6cd461b9bf648047a085df8256128c8ed449f858a057c01c80db01be03cc00e805f04023ba215dc3e707ca156c15d44739912092c62a43ffa33e1ed20c1c46d11d9058601d9078817b011404ccce7049634aa022c07d013201145c680bd02c2060c20684350866373c75993431aee4804756812b23b5060e0228b8d017a060c74c92790fa61edc7cd86131c51060e0228b8d017a060a137c5d524e1060e0c18e9902c200ac13787d30f6e4a7c1f384570ab63afc1ff82551ced09be84286131d59060e866861304aa39f20b0c61318bd02f65c68045017a060c13781611b9210cc2398daf1f36125e3dc87d524c911ce6e480390baa146c2198b3b272e00ac1ec92350896371c3e987d10f6e49c494f93df1aa105860228b8d017a060c13780530056111c24b84730866301423480f90a6a1e8c22b845b006e05847534473893e49d43e987b7240211ca24fcabd1c45125e0228b8d017a060c13780530056111c01c8497093e10cc753852f1726301224fc02b07b24f94602844b08d217543e987d10f6e1fb494f8457093e4ed49288d71028e25ba24fd2351d4d125e01c80bd008a2e340c1826f00a600ac2238c0508d203e429a84958f46115c0b0c16112dd09be99a826f1b86372402184951b5e3e6c99887b4892b49942ea83d90fa649446e390cd04aa36fa137d3350be2125493c86250fa61edc7cd826f1c3912562f881c724024cd424a908524ea3a9a24ad3350c4a0f643e9826f1d2a3a4c23dc4a1239509be01587d30f6e0f9c3ea87650fa21efc021929b1db2017407bc5a103d203dc7e44183817a2e34022826f030611ec1288dae88f7014c2238c0508d2480429a825100562e4471044739f364a7c22d8e208307111c0c18dc31b5e10c47cd87b50f721efc3ea9237253611a42be8431089618a42888dd10e16186a0c1c62908e63e6c3dc87d5030614d4612844a830749e42188b8103063a6a239cbf51c3909be05e802b088e2e34022803908e60f74029939727a2409c1378c0508d211d423d8dc71d7e116c29387bb0fc23e7424a869d0a4e116c91a840d0c4a18a42618dcb1ba21b3c36a90bd0e161d546df83bb092d11ee23d86251b9511ee21583dd00a600e4813939708e212a467c847527a242f42b884970582076a137c05300720f7481393d1272e00ac2238c0508d211d4238847b0a6a189431480f90f46116c7548eaf0b1242f438584972056180c137842088f711c423a846900a600e41ee9027272e10ac2548cf90a6a00ac07c87a308ae11ec34085de88f700e40b082cb01be036c00e850d03bd11ce05e8447171a01141ec8abf1b8610c42ea847b1b8e3afc23987b50f821e8491b849f094611a43148d511ba206048d9447b9b8610c459e81f5253a37440c1c7b3030611ea55fcabf1586309620684311d26476c092812b00c235b2561c02b17ea48d47494abfa19a2fd412a8e728c3743f488d447387b2472c25193431aa102f65c68045186202f42398c41005e159430d938518b1)))) (q (q (q (ReplayFast.packedGroup 6 0x11e2376c6e50dd9172e34a86990c8a19442e54fc184ae3f027a8c2571ea13d762978f5ca14314c479f4ebd84ae3af284fcf6b1ece467c7af509d82aa0b141b5509b858a08aa611cc23026a049c615422b807608aa84bd097025a04e46d150979b0204bc76e4b4f969e36040998d5c9d7b094c75e50918446085c179508b84a63772843d087026604e470250879bba04d476e422b87ce0f942ad8457045541f622d8e5ca0f3158c72e507186b6048a832c4310895418e003915ea0a748940fc82f2a08f16141fe4eed8952055c776503988624552818c42709c1339e0818ce721f140ae1c482a2a01f049c6d150078396423a7f2c24f16ed3f26702812f1ab93f1e1278e5c9f83093c7254fb58dd60dd27cac24f1b753d461278e549d7b093c7194ebb844e4102759c24f1ccd194e32984669847308c61c407f806601ec8bd807e9d633a6c14f82a507163ebc9424eafa2a61ab433d81de84f30e3c304427584ea09e25afc16316bd3a969bf844505ba0b648d44b93877e2e4a751c1491f793a7e34c86950b993a76056865527193a6e15582af03b13a662228181013909e613c82f29d2b403c9204e9187ce0f942ad845700760b140b1822a9cfb3dc414f4e77940a17a44ff4e739f221ab433e84e09c4f0ee41514e1d9f5e0a8a6e8c12500c11e0615587809b9f014c10b859121b5373636a93469b9700ec16290491dd200740e08fbb01bd37261df83749b8f3f9c0424dc5877e454a6dfc6a7232136be02893b69aef1d2c8a94d75877e0a726b7c0f309cd35b6057904099f318a430886231ea10a6e1de829a966f15942af8e30966b2cd459b82f28b9715e42e54cf38cb21bba23ac05508ea0ff2678c0b722c1339e85d90d099cb1a5c2104c61803a004c06f4c5f85560ab41b54c59819618a40ba4bd58d2a1a5c3ac4b938dd61d5a5c5c8151f461d5a5c0c2790e1a10823e5c5cf0aa317342a885788f931a7424e470583f248921fcc05307f11ba636890a08a6712bc0a884de89cf0b149d94449829612bc8ba42bb82964ee20bcd39717a901163748b9302f2389c02280830e0905e65c986e91d460114016817918ba2e043e582c502aa4dd42ad83e70f721f5415d92671d610aee5c986e91d4601145c084e70f9605540bc8c5d058a4dd42ad8ffd0be2071c5c48b8b23d235d40978eab2552408c75e8533089218bc74b82bb1d69139e5c08b930dd23a8c022817918ba00b475d8435246a3aac2738eb10a36112c80a87d30faa1db43db8765010a0f9c2ad87c889cf2e045c986e9008a00b4751817918ba3aec21a92351d5611140bd853d204612a4285846909ce3a5c029901f20720a0412981bf03de3ba473d44e797261ba47518435008a07d4021938908961f0427387b724ba123c83f4b8197261ba4751804502f231740418dcd017214d462c8bf5081a10bc21a84331d2e4a6475d8eb100a627046028eab0f96060427f81631aea049c4a0417997261ba47518b891716011404181791b9a316421a843108663aec74b8eb10f964f441ee8b8127c20b147ca80731aea076c09392fa98b314d4016844b202a1f4c22b876d010a04cc0938e7b26da35d2374c25700890aee029844702f64f4415d86e898ab005c83842bb84fa0aea0d4c3fd0b6e0fe2078c0f108ee192c2278ce1035205541664c53a712010c8644b5f882a107c22290dd16be1382627c42708aa420a620c6eb275d02f602380ab017a459261dc4b3274930c60a584dc972709240224b818882011c9e892e296bf1bac2a34b4f825a049c6ee4b3d82c64962574c38906ba2052561c43724e12a6685c901e92df049c803896e8bb30f840e08022894b176425287a092df049c8c144f58bea13d2408c6810af11f3641b83ee8f97094c73d44e7805a0f643b187610eda1edc3df808520fe3b4491b84bd0be611a475587c72046139c75847c988ae205c7f28d75025a39ea2ebc5d70f951e0618582f28e1f10cc7b4414180724aba03ec14120c5011603e8037008a01f40539100857716242ac853d095211d4238850b0e1e198c04cc571057501f603e80988dd311140bd80a28d7310d491a419d8f6a3e6a0a0c00f0022029c0b881410339186e04e801701ae0c2c0d945e7864624e203ec04504b201f22a6d0590a1d13be8e582d4892b3b548af4473814e00c4880436f8dc60dba1c3c69b0d2e142216ac7d3267109660538037220101f6022807d19de096421a8431086633c46728ceb02f618943148ced19e61624374425980fa0e1c6068cef008a0f6416a8ceb0a360964674845b1d7e12843da87bb1f3a179c261425980fa01146778387181a0b54675851b089633bc16a8ceb07b21f4c40b8259193d0b5601582d5246a33a216ad3e705aa18a4679438780fa33bc5748aeb008a02ac312861319da33c48b28235271d0b560bd87b282df175425387c91f3501f6022807d02de10bc21a8431086618b402c8b11161a352468f8d3d00a630140bd93d108ea407c13e82f30c6618c46a58d430a7e1c2c1e3909c82df18b40b742bb85e642f481885c682df01f4015804507b22c3c58592351a6a0aec69e851b08961f4c3e887d503ea1edc3f687651a3e4a7c1f380530882115c22f8459102e055c6579271094e15341c38d490bb2204423987cb040a017402f803f008203ec24282d502de13da239c0590b3a) (ReplayFast.packedGroup 6 0x2b48d64449815a011c217809f088a10e41ed806d0892176c1278db11c7638fc8648d628aff08cc74a44fb815a011c217809f088a026c0198655245e061c2008233265d11361ed8de51b0e147c30044498caa02b4023842f013e111404d91a702d2107421c803300da02fc0bf817d004632dc5b881f7049e36c471d8e3f0a4611b493c8969132e1f442fe87ed09f510be0198655008e02b4139827716e208cc65b840112cd0ffe2f983ea83273bec6f48f151e1a0f6c21c90be820f094412b8cce81ff039423e40c79ff613ea036c047015a182c0368033018e08940c9810701fe2c5460187f504aa2eba07fc0ff1d39041e3fc8b1281ff031c0c99195020e03fc0238cf1044a195403680ad0c16435c9bf83ff089a10bc20a90491f5a340c6968d21198e34fc2bf8cb08327031c7c386550802031c8ca810701fe03cc0238cf1044a00cc05684490fba1fd45ce8fad024a051c20a9029054a41348e390d7073a05a40c3903d0a22064c30993c683272d6c5f38b3317562fbc0c9843521d21dfa224c06d0b321124588861315f51666586861315f111260639195020e011c67882250caa01b48c6937f085e0ffc22690490892032c68b8cbd1a4e329c28f87c28aff14d43e1444987b201b402380c719e219543098448889b031c8ca810701fe08947c380470b663a5486d82f28893347c6628d2b1a7a42f465743ff818e463420e9195020e03fc0198047015a4672063c0330caa02b430584490fba0ffc063844d0afe36f47368b7b16f2393472f85d51d3a08bc9bf8e65267a1f8c86393f11c6915fe22483ff018e00cc056860b04a209349f9444d88920ffc06380ad0fba1954023860b046642a49978107089a395c6de8b7b16f2393472f852f26fe435c22d8a971cc9113622680ad046611241ff80c70fba00cc023860b0aca166487e857e8b331984326865f17e2409c2338579154d15fe22480ad046642a4083932f0066011c4ca90d6889b02b411990a9020e03cc22483ff018e1f7432a860b1c2a3d4c6008c031ec639b479d852f26fe00bc22d91a51ed10ffe01980ad2201031e22683ff018e09443078e52889b184c1ff40c787fe02b422480470466113406387dd00661984326865b16c2409c5b48467066a1b5422d86f71205031e87e80c6889b09441ff40c7815a08cc8548107265e1124019804721ae4dfc20a841d0112051c06390cb1bc2026a1ffcb7507fe395430c8e6687ff2dd432a860b1d3a166411783d5089202b43ee803307b2011c2bf844d17ce3d047a7937f225a0ffc7a4444d808e19540198b7507aa182c74e85990afe11245bb844d0c322fea2bfcbf917b2409c2b1857f12351136117937f21f2176c117937f086a00bc05687dd07b2011c30586191ebe427c25087b50f9e0f943bd845719c232dc86b8277082a44247658125028e3bac2268da899c333840af824d1dd52dde85d8e1096eb02b422487dd0caa011c11990a9265e041c8318b7716ea392c83e8e5d1b7639549bf90d70a5e398c54bc47d0a8610542368a96a0c702b411990a9020e03cc22487dd0caa00bc8318f2917ca2f9c6fd8f4126fe116c29591a51e91418e01780ad0466112402390d120c643f634c86450ca21a542bc85c6a1a310d43ee803305561984326902917da119c765845b21322ea41f28b3121d21ed2831c0ad046642a4083932f0066011c9bf90d7082a107404480c7028e432c831809aa19709dc9125063815a08cc9978de19d2a061a224c60b00da112466e87f184a23522224c449072702b49c78655008e0e4c6f0444980da11243f88d2b16bf183c69447f18c26112403690d08893195403683d9015a08cc854932f01e6041c2248cd315f62be46958d17219632f4017937f0ba63e6c20a841f1a4e1ed428f846d15861e8c653845708b634940a582bb16be45ca224c06d0892184c66d4449886a00bc30980ad046642a408380f3265e19540368047161a2c446628d1f26fe435c29a8d3d082a11b43d1845708b634d45af8d010f86112465747c388da05ac9da84a702521fbc3f887770f86418c08850fb888a474a87cc6191ecd434630c8d4295bf2b7c56e82f2a1974c6c13b8afb15f246a2864c5350c0142fe2ed846d23b942f629185db0c0311b4300500f8a5e14546604fe5886a10cc69f4f8f99fe04a46614e95808e02b413b809b071a0a8a5edc135201d177609a937680db1774056938f0caa0e4c0364a839802300c179497d879215040de45dd84ae182c4be827304ee3a548ca8035044a195407f810715063a6c1798be717b6094c9ff89850a6a2eac5f79015058a3ba40b184570bb93a5632a897d04ee09cc0368257015a10047f28b6d04662dc699791aa96db093c5ba4a8396b22d6c17949859d2a4c224bec0ad243201b41c980ad053d0e4e119840080f3038c0c3406d9f1e3e1c02380ad0c160e4c13b90bd00da166403c89830b3e168c4c089c5130901e6019885300f2409c07f8cb7049e2dc24b3c0ff00f10e4e7c78f87008e02b4305809f2432026c2228a8312ce0e4c1278033248611f44be86191cca11b472643939f0e011c056824f047e2dc45b6897100660e4c9174a838c1602b47c38f8f008e027c222809b243242fc74e85990066490c23e824f150542fe7c393829507395c7238a831ca142f67c78e9ca177186470a50b389fe)) (q (ReplayFast.packedGroup 6 0x1a7405680cb0c2234bc1df81ff2556493c65341ff8a86266a056c1370159004e12b8d0901f200ac57c805308824e5c00993c703fe334c7cd87bb0fc212643088d2f0a762cf410c84570f91126657c85110a6e34bc1df86eb167a08646a9875708ae118c34e87090932198c234904683ff058c0299397006a00ec1139049058a182c2b78ee908c6007437680d706ea0ee47d88969052e407a009cd0907b2174c6938013194e46843da8f9b19a63a449e3401384aa032c770817d15f24e5c0bf8f710be246241ca8053088200d430887f91a5e0efc37587550b6e1a9c1fe8eb9021644dc13981ff0026406a307d1910c1d33ee0b490448ff33b840be9189055a05fc9cb8f710296014c220803507f20fec23c858d0c96118c3fc81610f96444418880da99e3024c1524ce18d12198a61bcf450a323d324cdd13f0eb209dc1cd901e8ff342e41798277014508ae12b8d1681c300d403680e118ce30da070c06d0ff208bc115803701524fc40368ce11bd6377401580e1049a36ea070c22b006e02a40368deb0fba38149f88ddd08720fa42f891d11f5a051c20a8d5d01c243a44cd4ce18c261fe2070c227006a038484a85d9013e3ddc67d47f9845600dc05493f100da032c12a8dfa845700d4036822b0ff23022633c61318791fe601a87c384ae30f2115c7c300da1fe41158cc51bd6009c21c8b77a46a3812115c7f900da2ddc6628f95004e058c16280f11bd643841154b778ff201b4553d08b19891fe630987c380da32f412b8dfa80db1f0c036803516ee1fe401b80a927e21f7421c83db006a184c6368c8d15b22b542ed8137049a021c6258147185a0c8c5538c910c3a43ec4ca8c98975f051c8e84b778f8600dc05493f100da00d4065825519111f0e0368b770f8600d45d78c111807095c63d4baf806a2ebc4c28bf984ae32325d7c0350c2630725bcc55b18cd2dde0368b770c2600d460e8b79049e312a5bcc03518f600b421c825318da49b47484b7780da1f0e01a8c1504ae3222036c7c3006e02a49f887dd00da10e41ed8b770c263c3c5bc90850bb64d0c96687d296f33b1c6c78f0f089311248424b778f8600dc05493f100da032c12a8f0696eb184c6a149cb8c2634d23e1c06d13961f0c5ad4b61824e36225adc6131a21182e01d8227058a182a599c41f09c1272e0368d0904ae3c1a305c0df003a3ba2078c027058a00ec02190c500b608040798f6f1dd101b603680f10c0302a42fac03727e103c65fa806d0c0217d4015860b1396095c0788d29044e41242ad934d07cd272e9a78d2a8c17349412b8f408beb00ac74887bd0ed2272a036cbf50bea032c30580cb00da093472a460b815247447d68125028e105c30582550bb600ac21c83db17ca2f9c6cd8323094643a455391570f6a3d243e083e721f643942ad8f4f044e2cca305c0a90fba09547a045f597ea17d402180cb16b64ea43054b5b8196095469545f597ea17d2599c44500764eac0ee909501c206fc86591928c1748c43b7876525d117d69e380cb0056182c84985f51a55182e065825300564da43054aa7894e44d49be4a978ab615f467d499b8f6a456a4cac2271329265e0c080a2932b440c14f82731f5d25a622291d492cf12cc0c08ed28ff3184c30c8c948f8710e43bdc02723e1195602187d30fa21f543db87bf0eca0f9c768805d0ab615f410085c684330efc10c45ff895217fa307c0a3052a0272305d10d1a4d18060368f511a5517d685892308b3312cc0c0811c8aff06048574193805215fa036c06d04ae064c6694393817e4f6a036c39300da1664054803727e2099c0654599806a3e6c3de876904ae272c60a457f84123e4a264c3db094210be8e69332872738ec1348d09032702a401b93f1278d03c67d0912f21c902b636a84c880db09446da4035815a00d4305806d179902b6056803500da182c79040ad806a03c403680ad0c162f2c12b85f51a2500d601a806d179200d40368613177500d61c980f1006a089474d819301e200d402380ad231a10bc20a841d01363eb4300857f0b3117d64cd918c832703c411280351d3617d40c9806d1d4a3c5a0c9c06d1bd6064c078919501e6089402380ad0a4649d43ec8785085e026c0b491bd032d17d63098193832601b432a8ef48327064c0368bb91d4a3c0a2f9c6eb02e5064e0368de500da147c23680f12336361c5dc8225006a011c0568193013e026c20e817f16e215fe05f90ee832701b45dc842e81e303c432886450af201b45dd8bc9032618945e241938466479a078c06d0c16064c5e580f089f7189478f40f181e2064c036860b0caa3bfa078c3db032601b4056860b1c8a00cc75280f11e3237b421b824f1a261f749f88f111e423b2425085d52781064e0c9806d008e02b40199029089a022c578444d849e2d8a0c9c06d0caa064c77e86131de9112687487d0845f18643098e10832708bc05687dd01e23a9432a806d008e112421784fb089a026c0b486190afe064a224c147085e4422117c0f1089219540368d0701e21124117400d894e05ac093843b12de0214006876b0fda4e042fa84f8845f1954036819b849e38e2078cea50066195402380ad27264e3c8698cb7045e066c0784449889217cc300c06d1a1213ec30c857f1a1d17ce0568047085e026c0bf817d196e0a7a226c4391e063c1c2e9844c8b33) (ReplayFast.packedGroup 6 0x38c405f814b237644ac37582bb08ae4a7c72043ed98920094730851b09c60fb47244b0d815e09ec875402589c600945868e25015e02a401a8e531b723364624802723f62c347128e67004a02bc0548db9002639a413d80351892394c66c8445007a010c0518e49030235940938535215a3f9c58e4b35815e0382598c4b307ba3412012ce53166233643ee80251cb52cc612b8e66964f0f7420088529647092466c4b2187ba1002012c4e31c62022c720802524692c7613d8b0199f6407a271ce53086a39a458080531cce2c34712922d0152138a586d2471ca52c0672484311ca52bd609790ac95cb011c9af4ae183ee155c2cb4add81ca0fcc085918b0b2e019c03581f700452b6e18b867b15ab1d443564aaf835e4a141e8838b250201c414f4211854e1e3410846538c8a194a538ca7115aa29b43948aae95ab1c9c39e8a7494e31ce439b872114e12b4601d9320933b14a44c9899d0906262a567c4a92236400c3d94acd813e0e5c04e4177888205da564c12f01092aee21891f8957319f43564ab5801a2ee2541c38f07121b324d3c05308820fea4cdc0370fba054c330c64d0cc20aac158846701bd00ce0198f9692d34864202436b82aa0daa4b0c44320dd12660a2849882372f1c08d8ad50bcf00d4022411b978e0034022811b086a10cc6008e2d17e5046e4b08b0d178e011400680af02360494918876d0fa6112c2f3817b0a362fca2f3c961161a2f1c022800d015e046c09292310ede1d943b587bf07b23ffc01582e305c20b5c172905f13822a0c6298bd88237003415682b10bce046c59845e792c22c3400682ad06d62ea409685e692c300341568961171202d403e8b3102a60dac5d4832312721f740988bec86d70ab4155836a92c31d9c5e3495f934e16944b046e98b4616bc4af436b877a0daa08dc171023500360068283008a1ba45e347f9888e3df482880a08cab00ac32a47ef881a1fa23bdc15f011d1d9e14180448dd318b4006444d8072089c74d400d893a003422686e9006a2aec5a0802b015248b45ae8435246a1f745a8444d801a1134374cae104ae2d62226c00d093a014c5a280e116ba09ec0548b590c4a2d54128914b16710fb622582af9daa4cca0b3c4310ef500363b3800d093a00d4156816723121ba45648bc115e22c8c2548127215a1dac3b687bf0fa60fb45da805307ba0abc1588023007611321f6c035159201b4218804307da2f2c22584690a2214e488d8bce8dd300d437487ef159e2ad23f7c03504ae2f645fa8ad48dd30abc15883dd00a6008c01d86e904ae2db23e4c5350ff11ba61ee82af0562014c011803b15ca09445864167806a0b8c17082d705ca0ab40b38afd16022ad4578857f0bbe2b7a0b3c035055a1ba45648bc1177a15fc297813523ee2c8c3b884a320ba3e7426384c50d9e115c5de8ac905ae0b9415682ab0216036c8618167073a0db2374c6e9269e2fb2374c0130dd2095c57e46e9806a193416b82ad0a5e1f245648bc115e22f2c8fb857f026a09ec3b5877116461efc7ce84a3274e1ba436786d5179e2e541df870b08421d542be86af1da216245da47c9806a0b8c17082d705ca0ab43e4857f04ae2b7c2ef8ab48f93095c5804767801a127401a82ad01521f2413d8821245a48640b4800f0fde1d9c5688bd717ea2f023f7c7dd27e21fbc5908b9917522e7c21885d5261204ac87347ef84aa2cc45f68bd902520c8c98487d721d91f2615782b10f920f74029803700451f263e4806d0c262f623e4cbdd006e02a49f88968801b127417082e509ca1f240c3800d0fde02a441089c10fba2fc40368bd28fdf0b8417284e5030e10cc01a87ef13362ad401a825715a9266e253816b0a4625bc4cd912515e9266e80f827b1626004c586496f804e25bc093800721451fbe01a8ab915ba009c17182e105ae0b943f78b3504f6407c8f88b268fdf2b7415782b100da2c9c1ee8053004600ec1278b1c801b0b8417284e5030e10cc01a8b5f0fde2b3480f827b16d20f7415782b100a6008c0128035001a266c21991f8801b148c56d800d15691fbe21982e105ca13940c384a116be00d45b4816b175a2ad45be87ef1cfd2df63b68b7c975b0f6c2508433267247e43e987c70baa2c325b4cadd23f22ae2566c433159a47e457a4b5f815200dc41089c127e225a45ec8255173125a60368c0104aa2eb23e4c49d12d21f2499c87d3086600d45af8b6915a92df69208ac896d3416c2508035218e472c1ec8b6904ae2ad25afc49d12d21f2499c87d320b6128421991f913362d7c5e390c716d22bd41ed91ca96d302a401b93f117292d7e4b487c9086647e44cd93390fa61edc155929f08ae4264567cbf515e9266e21982af05620f740298023004a00dc91a8af092d30ab48c447f9a02242b23e4c49d0f922bf405481471f6610649bd47c9806a2b3c2918433055a0aac158802708961f4c3ec876d0f0a02140928133265a2e7c0b48c5f073a065c12780f315362da23b3c4b31b3d183e17b83371fb220622e9c151093112760228b7c893312bc9bd43f99f0a4aca115c0d9061e037a009c6130025088e029844107ba0fe495e93ce8027038411580350026095c60a42198ece017a0ffc05308824e5c10b82230c1d02b605f832927b5004e12b8b5f04ae342407c85f10026349475f852b08b61eec3f08f9d093a))) (q (q (ReplayFast.packedGroup 6 0x291c5214a6786ae0d1453349f5943a0d1c4fa4a4783ee2cfa468c2e711a23e0465b83dd0b3a101c478859f11e5234620b808f148a16a4468891f068e2e7a522c8a50b562472521ca43148e29145584ba1861e0aac1ee805517612cfe0fe8bb09427130425f898a93af184c7b045fd8cde17a42fe82f0896f0e244eb80cd096e0c3c1e580351f610e16183838484d72c245fd826b174d28465088ae315fe04dc5774a1194222e840998b52942304d409c8b3e93af067c0d284b7871212dc7de8fbe896f107c21184b693ab0e2419649d393a6275450884f31435275627684eb1425274e4ea89d309d2275a04dc05104e6026a6c0c0c901a2034c5d892ef10aa4bc424088569acb354c4a084bb1279354e4a4898f097a267a682cd011d1a184c7414d018c5a33f630a8f0899f70c3c15582f303e207b45d8c0d11761317e0f88c5e99b30f648e54ccd8bc610a2654c52f026a1fba636c6250bbd12de20c84b698d701147384ac7958e032a62fc1ed004520de2a980228e0319a42d4868c870b17ec39083850d1a20dc38047ef88b61fbc91a4c5587b2467a562cac50bbd310e2a48966958b032c562825118852b160548fad082a2b12563c6130bbd2b165638ac50c2618946378b4118d5314e20d920a98930c5c7394c01a36a20725f9c5650ac23c325f8c3dd080d2f5e5eb8de897db154c0e24be58bbe0c8c6ae49c993922f5c70844c9886e13225eec6470cae15e25ecc65d0c92119a522c5a514891e9e3d3868c948716bc2d185a914852f5e5eb8dbb0ac637aa5ebc55f0ac236c25e9c5b91fed2f3e2fb8bce87ef17c47bb40efa032008c1fb80ef08f92f3e1f78639177b202441f43919f7e0e448154bad839a000225bcfbf065a02fc25b912a85ab1db416a400b801647ea03cd28100f12eae013910c95670114747480780862aca3d8d25f253d09fe13f8f7c8f4f201c31c46df8e660cf41d287b119510c963d383248dbb0c3498843ab8dba18f436f43a9873244f2167c3ab059e0ea2529c355068e294a5d4c66d1fea470a5d2c3a51fde470a5d1cfcd1f95295e19c83510696295a5cfc5df1d7a09446664b998aca00025aac25316a901b60c4806c842f085c86d421b843636ba561c3db158520e63168838972b18b49f749c38c5a270a542c52f150905de9cb8176971302fc8dd4b7d801e4f12055c0ab271d2dbe22293a096db0c1c96340e981d2462a5a5c00d16952d7e08d8be4932b109c8df46c38d8610a23e3cfe72461177e06585df1d8d1c1e38386028a9f05c405789c08223128c0958115022213143e384c721860e0c35b845d0a9e0bfc7c44969810a128c00187c7048204523d0c027207242b22efc5e718da1e846ee8b7d0f4237742f38c6d008a177c68089951dde09ec80f816912d210342198b23030236045a790ad0ed61dbc7c287650222001c97449698bce31b42ef8d010f4237743e487a10bbe25a468049958f42177c6808435132a1f4c3b6923112d325a45a74995886a1e8493c8ddc92d3179c63685df1a021e846ee91f91dba2eac5d4812500c22c8c93a87d30f6e4a7c22b81611d791e862f38c6d008a177c6808bab175202bc3d08eef229e429481b8eeb007a45446eb8e328f43179c63680450bbe34040578bab175210d43d08b23252a43ec767861903ea4a747758175132a3af23d0c4350bce31b402285df1a0200ac5d5851b08961f4c3db83e70ab607d4767844122763af22efc5df1bba011405a87a10f6a2db23d0c9690bb610d42ef8ddd16de36041ec93810f422c8c25192d91db925a62f380450bbe377405a8bab17523bbc5b58e33229e25a45af92ca92d3453c13d896896db179c6368ebf16d92df65fa8ece8bbf179c6368b6f1b022ce43ee85df1db92dbe0a38045015201f46ee8b6f24ea202c5914b6f8bce31b40228bab17521f4c3ea87b70eca4a7c22b8037017e42649708c5501b21054187937296db1f7476e4b6b816a2d425b4c43700860fb628d83ec96bf158c2b28eea96bb111c0538b59a06e41d489c4829809a20a255ec3db15792d5612b82491cf52d168f48d7896472c8c7724b3981520112591c25719fa2c8c06580a916892c8e59c8b2296a3054c88f4b458c5a39e259ccee516723b9c20a80cb174a2e8c7618045168218947714b41a45a013c13d82a11cf92ce606586131dc92c8e772825719fa3eb41288e2e963b48b481b9206956710c48f649bd9572037227bd15301ad138e3408fe30af1099670c8264892b096c1318e5c82d71ce40b542bb8e421ca438f8a7282d71ccc55940ad937a157c2b18cda8003394c0008e40804b12dc05640018002396c0128e6109c648e2000c0251cc2146c27182bb1aca129c720844b0fa21efc3f6800122be3924029844102d613dc23492870bce102a0b5c0251cc205a40b5809d1b7202bc02240019c820f640128e610576359425384e30a36112c3e987c70f6e2dac5b7803d00020f941f3845f08b2175c7348447092a05a40b580a3013a36e413d80a71646389224acb6b1c820094730851b09c6112c3e987b700020f9422c83e707b20aec6b284a70f8e2dbc22f85d71cd2111c01e87d10fda13dc234846d1c92179c60243ed892a112a15dce670c5a389415d803518910aee73386291cd6184c73480251cc2146c271805908960fb43e9843f0f6e01641f683dd095e) (ReplayFast.packedGroup 6 0x4945098d52932304b4674495b9856305c0968c6892af31ac09c8131193d24fe51a84c1148114a625b896b012e09ac1c681ab076e24fc8a980d326c614a24a8c48d13511bce20a84190a1514a6092932d0de62c8c37a852912ea0d244cf46f38e0a3dcc32586590de625444ba898b12aa267c08684c1069235f24a8c95109da26ac246899092a325444a9c48d12ad1c164c9870512b613a44a9499999562c8a49fc12501a64374050470589d613b44cc426b861e012c1e58781096e067c0d2932d035e06ac4b580d304d61c144f087dd16aa2bba382c705048e2c7a382c12d13c21f74588826115d509ae1c386950d3609aa04bc96b009612dc069830f071636d41e58781035e067c0d2869b0d2a0e1c99687050502025c49f826b13c301145cb8bbf02622c9249fcc530c051c16187804b07160f2c0cf81ab0dbb46041404645861e0b345d88649038918161c581f90f0109ae49f89d31b7a0c8c596404b861e1c141358b3f061e012c16686450c0a1e041d9803525011816302809a8477291c4b5404b809603344f0915313e21b7411d49f184d62cfc066804b01a624f236ec04b019a1b74135848d13e21b7402580cd1ef625024f8c071128124fe4f889f7091a27ca36ec9e122a60c3c069804b019a0b2c36e826b035e268c6dc807100ea2ec406880d3037e3ac434d893e93c30c3c382c3c9145d1b7643f92f11102120c240888515aa220a11dc26b047606ac4a3423b861e042c038894680971b7411d804b024a09ac25b830f0556032499691890242067c20f8423096612d4508803521723dcc523805107fa101236ec1250152075a11dc04b024a08ec36e81d70356480450f46dd809609ac11d8d7f076606ac06880c902062fc436e8ba7165e04b458446dd861e1e0467d8705053d075e068808680971b74092826b096e0c3c025868926b6074c2de89e105d6193c34b8a0103ae1bdc3a98605250a4cb40d5911f141e095c84b4a0f85de0bac57f8adf02622bba0ebc30f0dba012c9ad81d30d122784500864f0192049413580d309ba1bc41e48a8f141e075a547c4170846136a500c2eb024a09ac069830f035e268c6dc9285173a2ec43a78a11082e108c27049e1861e1b74025868926b615bc0e9812504d6034c1558a01216e278414f838b0f0207e45d8841720d2136c27086e1155d278618789e104d5299e5a78dae94030c3c36e804b26b6074c13589e10192049413584b7061e0aac14f838b0f022e84500810308051b7609284b701a60c3c1558299044e1b7411982cd1346034432284dd010e2a3c7b8404b8556479c53385c725ea012c8a981bf1f5d299e1358db5167e0a7a507c0670215280e20e842325e20e3c6ee49a1998e038465d4939883640c2135c23b096e034c187826b0cca1a1433f868913420334533918924022e7c5ff8a03053224e41a38948940b27c41a38a0e940712e44ec8a0313de281473b8b6d0e5a1adc97f86d697ff177c6d0829917fd36862e78cb700012ffe2f58942973f13740d78d7f0b9e08cc0854a6784d61a244d080cd0cfe1a1411d84b717fe0a642e78001196e02a4533926b015a343a533ca67173d32de4ec81cb13fd2ffe1358645196e0ecc0cf8bfe996f0334068826b0c8a12dc18782ab196e0ed45f1cbe3021532de9428087151e24ea5f1ccb700fd2686165826b861e0b346d081ab0792454c4d080cd223e0ecc06480d104762f8c1498de104d61e026f0c1bf03f207742ec857297c736841e4830f059a06ac8a989a1033e0ecc11d8e031bc21a643c08a4717c6107421286089c07026c4b54de1934210845f1cbe317ff026c3c04be397fe2ff430e8be29343089c2e68db5053d264e4d0899309e6255262ccc590bbd377628785469bb71ab4987875109b935fe6bf8f8f195935fe6ed8d7f0266356a6edc12d024e376a627cc4f0c1127ee4fd8a05097627f250fca1f1bb635fc0958eda943f287c6ad81311c0536861878a2f806a042a50fc13702523682500d11f140108ee2ce92f7047528066508121083e4e6a468c9d910fa16945238a008dd328141a389ee84771ba40d588d104760b2c50f830f2521287e2ce8a2d1fb628ba4f0c1ab2521277e4f085af0b46277a4f0c9e10b4a287a6dec50913a62c8a6dcc0671345115622a86cd0cc525ae34b838f0f011ba637488d1053d257e06485d917620f742cb46e992be23446da86e892bf23444b58db512be290a6dac38b0d3207ec3c0495f92d623442ce830f0556257c34c82751f4d25ae25b896b12ed2a3e1c683b3265a32824b5c23f12d5268e0d7810a91a308ec112916f0476075414c88d1061e0aac1d98f811345234611d830f055623441128a8f07663e04549859d08152a3e4688a8f04752a4e2cf85a915252a3e112916e91a32a3c4688b3f80e23dea522c55b0b522912468c23b007608ec2ad81dd037e234459f928505d63ac26d7ccaf025233126cfc25519e92cfe2ad82ab1f5e1a645214ab184ae177a547c55b1459260e4ec85ad140523462ad8a2d0b3a0fd6081840a84770c3c166864925ea4d6c2ce88d107ea0c3c166864925ea4d6c2ce829904762ac403a8983151b2a3c2d18a8c9307167c4c14ab1861e08ec032859707ba2ac21faca430b2e0f7451683f5156346bc5d848d181a20334187935b25ea032415584b721020b3432288d118be)) (q (ReplayFast.packedGroup 6 0x4ee284899c812f287450584bb142901a620b8c5e8097012c187806905ce0f2c0d781ab012e07b40f88d80812f0c3c025806905ce0f2c0d2819f035606bc1e684b701a60aac04b813b0d0a4c443a181bf01a2032499681d318d607940fc870504164bc402b802283f335cc098812d1d4e1f7467541e598d64cb43798fb31dda255c4c881e483a70b9c1e5819f037e0f343a68743035606bc17781d303f2008c02a820b03fa142437990591dda196437b41fd83fa0d14591420b89ca03fc38241f990920a1c42341d385ce0bbc0fc92ef244a21540e8c48d10bd04ee04b830f009601a417383cb034a067c0d581af096e034c26e813b25ea3fc499681d103a60b2c4c9820a859706fc17781f913c1082e0fe83491afa04344a78287129907f64ae828712c9074e187804b00d20b9c1e581bf034a06bc06984dd03560bbc25b8c6b0692278430281fd0842264c4bd89650bf63ab20e8c30f009601a417383cb096e067c0d281af01a6137404b81ab12f207446a981d283a30c3c025806905ce0f2c09d92f5037e06ac0e8896283a70794086895883a30324068830f009601a417383cb03560bbc4308023050e18144b6413b83a204ec187804b00d20b9c1e581ab096e25dc187804b00d20b9c1e581ab035e12dc246897482770744187804b00d20b9c1e581af012e0f3438d819f0356082c26086710692074c41a877d031204ec086895312a9082e187804b00d20b9c1e581ab035e267c0e8804b061e01a417383cb035625420f2d32d1ae10746187804b00d20b9c1e581ab01a6263c187804b00d20b9c1e581a5035e034c26e81ab1316025c187804b00d20b9c1e581a5033e12dc06984bf03a2289c532810d06924cb46be41d1812e12fc187804b00d20b9c1e6871b0796067c25b80d30cce07440f285a705960d24635820b020631a2165c0d3119a291c53141e583561c6c25f866726462074401897303a70d2436d41d1944628a41c1810d06921adc19286da812f025c0258069061e0b9c1e581ab034a06bc06989d31281025e04b830f009601a417383cd079606940d581e505de12dc06992f51fe21d340e381bf03a6278430281d113d2252449b894b128617f44a241d3837e0bbc0fe89e0812f0c3c025806905ce0f2c0d281030b3a4bdc46889df17e2291a034c1d30b3a4bdc0e980cd019214a40258069012d07464ec86e913ce0a1463540698b3a0c3c11c823d00d2019403a81d104d721f4011409783a60334294830f012e1a241e3935a812f14a406681d313be0ddc2ce896b00960c3c5168097059a0e143248db90b2e0f7432240978a5203340e98a2d13be0ddc0e9859d019209ac175809712d6012c25b80d3061e0e140d78db90596034418782ab13c217640108ae10aea2b741f88c4e870b1d4c1fa83d086ef012c29480cd03a60c3c9888685078e0ddc068859d03a208f4032807512be284a1bbc09704d614a406681d30d0a0c3c988804b13ee0f1c5168377071a25ac59f8385128d0f1e2ce81d51fb6277a1bbc30f2622074c0668529012e12dc06989e513d619ac50585af03aa276a0e9c30f03a61a141bb874d0d590dde02581d313ee27bc066852904d60e341bb82eb012e25ac25b82ab13da27e438d83c7127a1aec80f87cc8d770c3c08580d300e2018c03786bb15ca1fe480f80a31bb243748128f46927b034c49e49f38bf6488235dc9f30d76286a4fcc04b03a627dc4f680cd0a52034c1e881ab127b2504246893c93ef06bc3a783d093db14a406684b7012e27ae4fb823f13d5279633486751419274e51a893c8f9b139407f89d283a727bc0668529012e012c25b81d3076e1f344f289ed0bde2d5467749f58bd22ef431b49ed847e27e24f2c04b048e0eda499c06f0215074e02581d3076f26a463541d3819a14a413584b701a627d450281d3035e0edc50c9153091a24ca0e9c30f26b6074c4f249e98b7a4bda4f2c0d3096e14a4066826b05d625ac187810b13c2019c374493393ee0d1c51047cd93ca0d1c4f646bb8d76286c4f48a09142e277433585fb0f9a16bc9914385926e252c4998935128616a41c249ef8a52012c06989ef07a206bc0d581a5127a454c93f4a35891a251a4f7c0cd146a025c29489ef126e01c44f349ef8a52033451a84b7047e0344043807113dd28d618782ab04d60bac1e3810a943327cc1a38a18945f12bc26c4933928224cc276894a9307260c4ff452984d60e3425b8125265a14a2509ca93151914a6069804b12d6025c29481af07a21d3c5099201024a26ac0688a1f9672021a509c125194224e450986bf882a2cca294c12504d60e3404b896b009612dc0698529265a1afc6508c5321ba284e3048a111426287c5178615193e04cc6a84a2f996204cc6af4a1f825204b465a8615198d284e63586151b06377c0938d029423299c2ef49f193e2177c09b81311ab9283e50784bd09822a22507ca79097e29f2500ca01097a12fc5504a01953a130455449f18bbe38140948da293c30b2c06480d105562ec42ec8423084a4bc422a46bf824a034c35f84b704d60e3499685290096049426e8045135727844d58de7025236224f0cec11af204ac6e946bfa40225ac04b826b071a14a425b8125265a012c34286f70d7e034404784150c1201144f08ac71d9127864d582471d0926ae09b81311aa926a69a285de9327) (q (ReplayFast.packedGroup 6 0x2ce12785dc812f082c685407f871e1c52035c3e10af101a61c7874707a50136222819e808f034c026804b06c60d9418782ab00d6034406482c50166011c0d58097011e01fc11b837700d203fc16481f11672386a07fc0ff0b0e0f4a1bbc23700960d8c0688097011e105c023806b058a0a642e58556846f025c02380a900960d8c059806b06ca0ddc1c9406980de01a411b4393941e27ea1bbc04703560c3c085830f008e06ac025804d06c6034404b808f083203fc1e9875100fe0d641c980b300d60b140378a2d000232dc1bb8b37139204ac6d4437797ae04ac6c6407f80960d8c059806b06ca01fa07fc3b10a91025e02380b300d6012c16280ff009a0d8c1b2830f055611541bb80970982025c1df83b10ea228b41fa8ced1a8609740004377861e011c02582c508aa02cc03580ff009a0d8c1b282ab06ee333c6889257059213041d885878ea20fd2260c1ab0a910dde02582c501fe0ddc05642c983960b221bbc30f008e11540d5806b04720ddc2e7407f93fe29ec2608a90808f03440258363010e02cc16280ff06ca011c03f8587035e07e22c3ccc51972074e2b28cb280ff0c3c025835906c601ac07f82c501a202cc043804700fe062415580c903a6161c1d68be28b0f161c6678d1104ba338a2c3c93b025632bc2b28c9c80ff2c44573856515e5011e025836506c602cc04b81af01a201ac16280c9009a0c3c155807f008e042a059c06b0166161c4c041d3a65a0e4c85c841f0846074a2c3c0ff009a161c2d38b391a69169e2c3804b058a03fc0268b3903da0efc69c86291a49161e02582c5009a3c3c7808587077e18a478945879c7a097474240b381a2012c16280ff009a0d8c18784bf010e06ac50f8f0f1e0202cc085455780d6012c1d682990f02291c2e440b3816614a63168e848a1318b471044bf9a6a342c2b28cd4897b092c5d144ab8062021a24acbdb1f9111560d589328473179c05c40ff847203fc035804b061e115416284ab04ae1252255c0830532070a24ac08306c6260c0e182ab075a0fd47594455892a04d40d5804b058a0fc612b8f9484730c3c1f881af021601ac02583f1035e03fc026830f0556034406482c5008f00d4023807b0a920ec41fa8f8d0472027c20e8c5e87e3012c1b1836503f203fc035804b06ca25fc4c384550bde0fc44d24455809a012c1628fc681ff01ac07f83859ef601fa1bbcdc5009503fe33f806b00960c3c97b86ad00fe0ec43a3806f00c603fc2e4407f8cfe1a54025830f05564bdc35683c10762042c3c0822100fd01ae026804b06c60d94187806b0cfe1ab459f83bf0ea2034416280870386021c0fc8cd504a234d20f8cb390496390a0f2c0451d1501ae0f281f1167e0e141bb806b08a91256026804b058a12541348fc6892b095c72e4455809a012c1b1830f0216034416283bd010e3884755826919d101ae0f881e5070a0ddc59f804d00960d8c0358087006a3aac12b8ce887e312344c64385809a06bc2a44377967e012c1b1836503f1025e500809683cb2cfc026804b06c60d941bb81af01a20b1404381e485930e1416484bf0976276a1c2ca39148212f44f141e583f207921bbc1f1167e0134025836306ca0344162808706ee079624a81e486ef15240fc41f1967e0134025836306ca0c3c1e083bf02160344162807500ce07c41bb8087038607e40f2437786c6021c1628ba2859324fc4ee41f180960d8c18783c101a2021c16280c907621d241bb80ff148600040f8841f0846027c9128bfb04d22c220f8c04b06ee0b1407f8a4300020d8c0688087009a0d641c981f081ff012c16480c901a20d641b282ab0d321e040fb80ff25a61b348348a4686ef012c16480c901a20d641b282ab0b8e479c3c0858703ee03fc969845525e2291a07fc42300450136025836306b20d9418782ab064a034c49c8385009a03fc21184ab095a12a47b98fb901a203241648ddb07e20ec41fa80751b72171c8f380230aae0dda1fac5cf1f0217121f8c325035e0fc407fc04b06ca0c940d780d306c6138420b83850d7e0c3c07f853b01a2032425b903f008e0fd405144b7871a14a21fac38b24490f1e9858cb281ff012c1b28325035e034c1b1804d070a1afc49c85470e920ec43a880ff0d32479c03a85c481ff012c16480c901a20d641b2830f0556012441480ff08a90136064830f00960d941b18325035e034c1fa869b25e20b1406883c725ee489c1c285090d7e24e42d384b701fe151c02683b1244a008c304878103ee290c0e18d431a52184c6a244b78a1206bc29d85fd096e290c1f984008bfb00045d181c304ba350a2d3c03507090fd61c283f5006a0c3c02583850a121a541778699058a08e45218b870002096c58443f5864a06bc1fa838f070a0c3c3a48529806a0f4a1fac04b05920fd2284c031173512de1e982e7047228b21fac04b06ca0d8c19281af01a60e1435f893906b20c3c155837701a201241c683b11bba0fc62548546838709245d1404987c20aac3c080490386008a1e3cc5f0f020eb411c4385864a0e0e0d7916e86ef42dc22a432580960d8c1b280d309b907c60f881fd9fba07f465681351ab507f60fe8fdc85970bbc9cd420b96c2379a0fec12b025e330a0e9c05103a507e64c98d6483e324d40e5894283db33a40f2c24519a9074e17382ef244a027a0cfc0510139) (ReplayFast.packedGroup 6 0x1cb447249378e721ccc49448b78e722452084c85f0e5a2182024c1091e4622dc084893700923d5464c8bf51c2d042612b89390212008400a8d15127a156c2af85651a8e437c66f493d8212345445b8c2100560f9c3de87690212345449b88b7184200ac02490c1199124e61258ab2926f04241ee8d2304ae3cf245bc8b7006a2aca45bc249116d24d67fb885c926723d424388ec91a321a424988f4919b0f7c1ee885f0926121c420928310ad22de08485e71a2921f62d185a5114920de0f9859a905321742fb88628213042459c8417002a022a3f9c8a10b5e2472084cf0b02121fcc55947f98ff2231c1a388b68ff30cfc1aa88d48fe7105c00a86698152022a084c62d0ece3c8a024c049008a01245598f0b0c5a3c8a024c0af021201245598569806a4e7a084c0491566005400d81010466449a024c417009204247db8d2e8213105c7db80490c5a352a03ac3dd00b201d2024c04902030f7403ac40310a501260248b270206006c88e825b1cb101265938853004200542b4810900ea211c024885f22a616f4757884b10b607343168e6e8093214c593856900ea211c080859d04b6097c1458fe910a20124425456990a6167400a801b00ee21042e085c30b76216c42f885d0c5a152c33483090d1a208c3fd825b0ad11f364778481091e1f2e47692f110d11f163b480f08f5b1a042b941d183a24bba3cec71f11cd12c622284b119991e6e3168ce88d3f0004134826719fd035626c80d509bd14de34f8537150d1e361f088368d1f1ca417b83a50f5e1eac3cd9009056e18f434747819816095c625465f8632197a320c6bd0cf21cfc37845ef839617bc33785ad264a208c40e87fb100615a432093128ea70e2c14b87078356419a36dc6c10ded19b607280e30a1d046618a838b02320bcc072850e854f19cc0e482a70f1a1b6a192c2a7064a3dd2246c79905710e9e399829107490df607690b2819f2a540678a5d15161c1c545848d01a629fa067ca951516033c2468a7e819f2a545358a8b092626fc3a9866d06060adc3cc87ad06fa06340678a0686fb29ac3a9873b06060df41d38a2506f6293404989888ea70d345038493091a26fc0678a7e8e0f124c4df47058b52073c7f446f386f60e92374c5af03923fa22abc31520ce0f4c19a85568db70a1498c46bfa2fe028a17dc2fb262d1aee18b86ac8d6f007c00a80d68d57180c0fd86088ce32b842cb83e1004507de17990911f8607dc0ec456d9e1e2fcc71e456b8ad618fc2b644bd8abe2e620e1c4bd038642aa32fc1ef023119461628c6115a1192612b8c2c8c8b42dc9d845fd8c5a046a2eec15f22d5172e21283e107be10742b885b30e0e198a2e4c68308cd169e7d488d88b0f10ac04745578e363fa22a9c42b21e1154601491f28a634244151452da29205c409f80af083e43ca27ac7470e250f1e1f883c689bb0d4426344ab808a37aa060c0c1095513069cb8b46895700ec0b182c508c6037a07fc0ff1aa2092c6ae43fb959a061a02bc0570b220fea22ac6d51d7e116c5604411877e1d5207fc41101fd11362238b40882335742088c9b0152355c58d8b191f5a10543098d5f04f60fd2208c2571ab9103e016812f09461fa21ffc40b250d0fd604f804f053e0a8484843b1862e1aaa1cbc38f0d89047e1e792f90712047a08cc39702310e4e339834f054d0e1633e8c7087070d8c9aa43778e860d941e6436b86ca1d341e643258ff61e72177c0a91f590b262368411081e146c16487f309e90b26236840f0f8a0ffa158c4cb08cd01ae0358b5e84770b8c17082d705ca2b7c0958afc83db04d40938b2a80d701ac11d806b03da09445b341ed893a197c3268039089a15cc9d6406b80d61274006836b03d901ae24e806b001908ee12b8af8843b05c482f420b855a0ac4259929283f310244db41f1857605ac53b41ed84ae095457641d784ae2bc2068c05308824d92064c4450a7a05ec82a406b816a266a033c28126c500ce15582b10065019617e8ba8809714b42988de4806300c47bd8031061e042c024c04b06c6075c02583bd00ca01241b1836501a60b14064406580920c92018c10300960b1401840638496011e12b8ce2806300c40258065077e0124023868906c60d940698b3d00d6018c03381f080c7018c06980490096019459e8031077e0d8c1b280c983f207b2031c047061e032406880230aa60194344845500e215dc024820b00960d943a9823b0b9900c6023868900960d8c2558031011e018c20b821d05de15e210ec2c50095019602582c500c904ee12b8dea80cb0c3c02380c90d12082c03280d1006a0f4c03583d505ce1544033837680cb011c344830f03aa01bc03a8065043a0f542da823307a615e41c6804b06c60d9402480d309ba25ac105865d154a04ea024c0470d120c3c0d780490592075406880c90706019410e806b06ef2fb4011421d85ce08741e942c9808e1a24025830f058a0b244d180670af20f84177c55317610b2602580470d12082c16287cb07a902ce05983c7025632741288cae846f0e2c14b83d28093012c1d88047046e01243c042378d1219441628578809306bc18782ef0216012c16280c901a20ec40238689061e0122105c04b058a0324068804713d21a2434a830f070a454c1d88049809215e20f8c39303db07b4124824f1c4103fe6a782511ab9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41a432086c1127e07347158337119e1cac46b436d858e0db446388f7096e3ea445344b783ae0bdc02481cd1c8612dc00085b7124a0a44308917c896f188c024436d90ca075a163c1d70332043c02482c707c2133c1b6881112261cec48e436d8cd21cf448942c783ae01241638733123d0b1e02481d70cd224da0ebc04b00920f8416381d70af20f54340897683af012c47082c70332043c025804903ae239c49c85e91c86222402585a683af0f841ef84cf11be1c9c39b88e911ca1a5c32086ed02ca075c5e342c7821e008400a82c706da12dc1b481e086db0db425bc04b058e012449c84b722a6220a25bc021002a3eaa1b6c199021e012c02484cf11be1c9c39b88e90c822392163c199021e012c02482c706da133c34086f111be1af439388e886db012c02483e1127219ec27142c7821e06640a8804b00920f8425b836d058e138e4bb857286db239c0248021002a0db40ec8ff311ca1c747bf88e8896f05941f0926f06d212dc0314199821e012c0248021002a06642b688e70dea0da427181d903c21a047f9887a89c7012c2b688e70dea0da445c8417002a138c35b88e10116073c1b3456d80960124442887907aa23842b686d11e3a167c2d5895e90f3012444288790096220433488e1110e22260e58898910f170c46c488580921b3c02589390d9e454c0258021002a220c4a881e091070124010801512ee23642e181de833321940cc488180921b3c43fc04b127121e672186d11c7913f61ef83dd09f9219639980488333043c0258049004200540cc88650dea0da443c81e10d0221ee4a086ee90f31adc0af86f486cf0d9c7214865833224dc02447cf8d1215e23bdc2511c351cd63ff86110b411cbe33e84668cd30f8439744f787c213dc33d89750ae513de010801522a6077c7d488f683330664010801509ee19a448f81e103ba203c113828f0bd63a2a334c021002a3fcc8a981d889ef043c1f0866909ee1cbe33d85788cd319a497a44f78332247c46381cf09ee390a0ccc0490e520662334c15f0d6d13de20b80150d6e073c0458367849602a470d4199821e1bd41b48021002a19e412081e10dde1af446489210bd60662120c3e10ae615e42df9360821f012c024887b021e090444283670e6a1cac44388890cf21af43774367848222141b3915310f10d9e4418015003e0acc06b8241110a012c43d804920161ccc4434241821e012c43d80490e5e1cec39288871106222490d868310fe12444328549110606b4421410f809621ec024810f0e722212087c04b10f60124087873d1105043e025887b021e402c43284cb10fe108c20b83df07ba39cc16e9059090a2202087c0490846105c00a801f110e13843978885070a13da025c04b021e260a025c2150095043e0258215077a018e03192b71d1502ce0248015003e035c06f81af070a251204bc77b0d6d012e0878049048209e41ac841d084a2a7c55a8965130e108c1f083df003e19a41ae83670dda12dc4c581210096152444180b3012d19a64b28417002a19a44c1435986ca3e7a087c0490846105c00a801f021e0c2c1208279079e0d641b1808f02421f3c4a382c5020e0f1c46acd8f024e34423e7d153021d1ade083897e821f25944c38049021e18a41288e3b096f089c9b0410f92ca261c25b810e84f3109420e838b04f112de010801504620ee40ec92ba821f25940248241021e107421286b7096e22cc304823f071e0f3c1ad88d30e5a235225bc2970211043e087831707af005400f89bc8483090431486111e110906783861d1e41043e1c283170d6e108c20b810f09b2058c1e792f91405043e18b810f01c612dc085410f88461adc18b892d131a0d6c35b8125073a043a0ccc1cf1c85043e07980490a92012c1eb83dd122e233c44692150bda3bf47838d8f0862090408781990f0a1f3a4c6c049079e0e3c0258549122e1c7c48c492d828e05240a583cf25f20e243c146b7802a007c35b892d070a037a496c425082e107449686b7062a108c08f9073003e04749bd8965130e01241f08021002a251406f8fb1046615240ec84650af2479c834492d8d6e01241f0801507be007c06f8385131a1194496872d0e3e263c495492d80920f841ef89290e4224b44c7c38f1f9e0dcc942498d92ca262c02486b7002a007c06f8385128e328451e83ad06660dca4c5c417002a023a4b2c01b083a262c4b283d293170f444c3841700420054972877b0385085620b8015042926262808fd6930f01244c386230c523c124c3cf1d0c5e3c1a4c1d2c904ae367a4bfcd11049e390a3f9ca450fe525ee00a801b07ba4e2c9cf4215811e069c045420f842a0b4410749798392072c460497791b216f449c49758b7a23da4b9c015003e0372158c683056125b631980ca92d70c6c7c8496392c6229a4b2c38b071a028a4b1c72d1149257e1f083dd11c63fdc44c44fd89fa11da4aec9230b52246a4acc6970d7a41a21c9c2f70725255e11f88d292ab0f74039840492a724a41a888e492a3008400a880f129f3fcc0ec48b391621cb4459494d8e6e23924a5c8f50b5e226a025c04b1e0214e46f34949884a108c18b8a83079d25164a289150e5a245a4a3c8870e5a22124a2c7310e6e24a24a1c8ef0e6223da4a0c6bd127924fe45f872b119124f649e87290e7224aa49ec8e90e42239249cc93711ce) (ReplayFast.packedGroup 6 0xe2c26744e180d2109401080150036107400f86030e8e1d241b544cf83de109400d841d0dba422454f865e899b08b408044a5883a006c5af809f094a1a5432f809c894b2d7c4308069013e07bc169801b0eaa1a5c1cc865f0db912664ae84938b3e168c48e448f808a3414745448d89e626621afc5bf06bd121e1f083dd106d027e20e801b013d07ce0f985bb0b2d0e16243886d070a21aa243c487070a122447e4487920e123c47d447587ae0ec623a83b1120e124c486447590de21d4243886c87af108c1ef841d07ba11dc82c80ed0a150f3e1ef83dd01da11fa1d8c48b091224521c2c485090221ba1c1c021002a006c00f836a86ef022c0e1436b919a4bba1afc3e10cf615ca1adc5ed0bd6247a169c2d30ad208cc08043258bd2216a169c283108e21841ad807590be2db42d7881b20120b4c03a821285a701a438d83e107ba0b4c0f381e9064a212442e88631eee17c490b435b850625ec107c1010b3a211c00a801b00b201ec2de85b710b6217433785e90396083a1a1c3790dbd083e907820e864b0f841ee81e703d221247bc885c861f13ac4884213860e084a178c5f9124d0b1e2fb88ae8427084c7f58b6c856f0bfc1bc833d074d0ace2ce80690e360f841ee8f770b6217c447889f507dd0a9e1bc833d074902de01980b6834b0b940d242418cf6090211dc677056d07b60f6823a84fb0e3c1bb427586220daa11bc035158908a61a88a5282d71ca40b5421b805a0f9a10bc051042d085613e821a80af10fc02b4211871e08a2034c6cf00d1075e04893ba835b041430d40b7816e339a0d2c2dd08e9047620d8994821314ec56740138312004a071c43b094902e624c90d881670f841ee8bd280d30124034894500921cb40248069016622cc16380e3034a17b40d6811d12ad02ce03481a501660a5c42f40b380d20124059804b03ae01640848b390171075e03481a500920b1c071838f01660f4c18588c50ce60f741f08f7912460c4c4b181e910fa0bd41e883350392084208ec38f0d8e0ccc1ad811c835b3e8c2ef834711a5038e396892a80d3069418b869501660b1c1f083dd00d225241e782e105ce0e3c1c4827920d2454c46488d70b36199433d834311f23ea40d64069834a0c5c05982c7084a0cd40718b211f5216dc2de91530d5a199432381ad071e01a486a84f4839f25e445081cf112906b64548927124223242f482f9021b073419240e3858e23e405981a5066a0c5c03481ad10a602cc0d2831701c6043c21184170036107411b80a30a0204342a2864709c20ec41c1859d115a226c45d82f9054d06b614c885281c701244a180b3034a0c5c02482c7070a01a4141806b071e1a54212842307be10741ee81ad0d624a0c35685b70c8e01fc38985070c0e038c13a41ad834a0c5c55c80b300920b1c1c2838f079e005400f81ad03ae0d8c06c41d78e6222fa0d6c2b312e5069627b81d7034a22e4339804911b22c847d485bd0b3a16dc44c88e111c60be40e681e90bd2152c906861f05e106968a984f68167075c0598049034a1cc446f41a58166075c187810f058e23a427e88dd035a236c2428866816702cc1878215034a070a059c35f01650e16398891886bf0c3c0d2d15306d902ce1de830f062e4bd405981a507ad02ce1de830f25ea02ca187c30f0e5a0122187c1d711ca01241af8944858f0124163830e86bf06c442f430f8e421c7c49442c780920b1c187810f070a454c24688c70cee1ac456d835f11ed123638f804886bf3ea42db835e870b1c7c481435f80921c7c48f88c7114e249417c81cd0bee16842468800861f1c7c3938916858f075c3ce804883af0e74024893910ca075c47b85bd1641075e4328049123e075c08789030cea23dc5908fa90b3a16dc4539153124a0bfc14881e9118e152c0e6820d241a1cd43c3410f802a007c1c28ab9201a0f7c266872e821b0e6c99d404b821a012c0878125002a007c06f838501ad075e399873d122d04368a9804b8092012c0868938823b108c00f812113120472086c10d03ae012c02482ab0d0a256449e41ad835a21420ebc10f024a012c0248015003e0f7406f80d720c2075c265873911ba121c46f41d7821e049400a801f01be0686341819987be119a086c10f024a012c0248015003e23942d381990996037c024810f009623942d384cb0342049400a801f021a03620d0c6850d820d7c378410d861e1a142d381250846105c00f812111a60cec0eb82cd1af2043444781a11ba645ac0938cf483af105c00a81d683330f7c2e4819883af0b1404786b683330124087804b11ca169c0928015003e24f47fc921a821f075c0248739058e075c0cc810f009215b426785a78e7a24522b6c2c70ad913de49c8048896f0f8477942c7896e075c0cc810f00920b1c26786410e7a1ca448c42c7858e075c27b8048896f075c02484b7058e13de39984f686db008400a894f03c10b1e0cc810f058e0db40b192f486db0b1c0eb8199021e012c02489390092133c1b486851fda0db22b6c87f00910b1e0258049058e24e416381d70332043c02484cf09c71cf445b436d86da2464392891486db1cec395892a858f0db4163810f0332133c0eb804912d61cf444f44b78d2a06641f083df0dda0b5c7c842c786da043c0cc84cf058e156c0eb8049096e25e45b144b78cf21a541f083df0dda)) (q (ReplayFast.packedGroup 6 0x22403a885101161ce442f81af8cf2256416b92ec83330f841ee81f2811701dc024808910a21ca4431407780ee022403a842507c20f7c20e871b0e961d040d7808b0afa180c0cc830303da0aac342822503aa218c414837f04ea0e9419a82790cc61b040da427985be2e3c5fe9103262107562be83e10b3a21f424c81d50aed09d63d590090f5e207c0d7837f03320c0c045871b0d1a18f42fb83ee83db01dc03a874110c606bc147884b035e0dfc0cc830301161c6c2d1834b1749066603b80750e96217a045c07700ea1d2c42f8199011621740f68275035e01dc03a874110c6212c423837f0696481213ac1ed035e1c6c2da884b10b60d2c3824225851e06ba0f6c07700ea1d040d786990d0a0f841ef82ab0cc61b0413a86b30e360f740f6881b2012218c4f983ef07ee21220f6c0750d321a141f083df0556198c37081af06061c6c346866b147a2152045c07700ea1d04045419980ee01d43a0859d0117084442e40778112214401080150036007c9778199011601d40f684d510aa0f841ef80490dce1b84112884b00ee0cdc42782ad0cc61a6c34a84eb10ad01de03a808b0dc21b9c375807683db022c03a8423082e210c26d868303da012437586e1044a212c1a6807780ee177c9a2806a844b01d404586e10dce0f841ef82ab0cc61a6c34a83b10846105c066879e83a30f5c0d083848117005420b808b011201d41f083df03a20a0c42883830d2a19e40f680490e7e218c035837f0cc61b8c35986c1109e09944258311059a0a941138225273d09060658241059d099619b8819019609062ef87ab0c264c020e8c08910a202240f6804917aa01d41f083df051e127437182410d0a1b6c0e84241851e0f7c04481ed00922f5403a83e1093a1b8c6358021002a09e4120826484f30a3c1ef808900922f5403a83e1093a1b8c6358021002a1d644ac868104cb07841a582650bd6230213ac37f06f2235a107c4e3129a237a0f6c19910b1074663581b58672213a0d7c08910a10666044873d10a101de010801f002a006c977807508460f841ef841d12b2198c431903b00ee2c8a044c27903a201d442a81af0332034c185827d1082022413a83cd10be1d3c24583d710ad022613c807503320c2c13e8863035e074442a80d303da0be44218417002a022421183df083a0f74174838d171215340da884508fe132c2468856833306bc03a81d110aa1a0c17c884304f20054010801b003e212c0cc84cb25de0a4c1078389109e0d041db420f835e01d40e888550d0609e402483cd05ae0c5c4ac885f0e46218a0d7c1ed00ea09e420b801505f20224010801b003e0d941e083af035e4bbc0e1836d119906be00a801f035e035a0f6c07503a2215434182f9108609e420b801501120f841ef820f03da0a4c1ae83d305d6198c3768a3c86bb0d94189936103850a4e03a80150042006c00f836a83db0be400f842300ea0d740908279082e005404482d705c20f4c37581ed1695083e1f083df07a213d4149866305ae083a149c2df05d60f2a13cc417002a0be404481d100ea109421183e100420f7c00d841d003e0a0c14987430e9e0f241df806b10aa4bbc43188430d0601dc27a86630d322a7c81d827889eb108c00f86c10dc204846504293850601d403584f50d06256414942b187be0ac227ac1d110a90f3e341895885f301d40e883df10aa1a0c26a846680f70f841ef807b0fe61a6410886811fa508461f083dd021a164a0e8c21100ea0f84010801507be006c00f81d100920be434b86bd09ea4bbc1e787370cc619e442f44f580ea0be491488570d7a1a5c10883e107be0f3c331867909d7120c42f43cf851a01aa17cc1d10527012403a88630e424c3c42f41d180ea008400a801b003e1d3c3a681d084f320a45fb407780ee0be2108c0750042005400d801f108e09e4108886305260dae3a7874d06d50a4e03a80490e42217c7ea85c310a509e64238425083a09e408683cf0c0509e613c8293062601d400d8743242647941e94293884a0f8420e83dd0526181c7fb83cf8b76214a178c5fb05e10b4e1698ea110723d3a169cb9513863ad2107c2e1079501de27284e9079e215a03ac07700e9027e3ff85f70b4101de03b92f705a6027c107886080eb0b4c03a44cd87be1a2c23343258bd2240a03bc07705a7027c1468846835f06bc7c5407780ee01d604f884700ea2182080c04519c501ee43e88a30b5e248a03bc09f02020b4c33d8015003601ec03b85bd0af50b4e080939f0b7a214a080c101066a0b4a17cc4ed10890b4e04f8021002a077c20b82d301160d6c132410d884a005400d841d003e0f7435586710c05040604f801500360f74080807b080216f443085b7108e212c42d832510ba0be4339810c894b3fdc24c409f90c217b404f439387c21f3a1bbc3e107be0aac670409f813e0b4c20b801506ed09962ef82652496498a04fc86100d21c6c1f083dd038e027c1af81d510be212c1aa8fe90b3a168c49a409f90c201a404f83e107ba2d7c25284cd072602cc7bc875489c31a5434b8754899f18842474393838e01a438d83e107be2104428885b10ba0c043378f750ffa1fdc3fd875d103a20cc1c987011096217c33f86950cc61acc98944cd85a613340228e8b1e42188478344cd813e21840f783e107ba13842668596894b2d7c04f82d3094a) (ReplayFast.packedGroup 6 0x83e19288fe834f17a443840dd802a007c06e907b002a007c7e840d9834e03620f9c3e107ba12647fb87f283df0f843d641d583aa0a3c44c41ed87c216f42b9401b8036179c0da41d585160a1445541d187c220420dac3dd080506c603a83dd035f01c420141ab884610743848504831f063c47383551171063e1a8834b118d06361ea84b726c1043e2f689288093083c3ac8048821b043448c830f11210436086888d09d2222a086c4ed09e6241a072c8a500ca225204fc423083a0f5c282408b8b9e121c2e2407785121bca037c3df171901a6333830318021a32018c68112b1006e01888d9051e01bc477803111b21cf402480690eae1d6433c88f906fe2f541f08021002a0f7c00d801f00d61b8c33186b30d821b844658265117601dc120833b04d603340e840778042005400d801f031a063c13580cd10d101a63b3803100de23bc46c873d009201a43ad88f707c20f7c03b835f0cf615cc334889b1f9e16742d881c705fe232c47982a703d24bcc3d740778ece01a4018806f11de236439e80490eb623dc1f08021002a0f7c1ee88f10bd219bc03b889b05fe16ac04588f31ef222b41bd86df11963f3c33f86a303a9022e478889b0b56152c0f481cb241901de03488f70bd21d9c018806f11de236439e80490eb601d405988f30b3e011414a88ad254e17e43ff88050c6d01a6034803111b201bc477873d00921cfc47a8bd507c20f7c4ac86e30d0a01dc45d810f238620947f0833713522062034c03111b20a3c0354031808a00c403a8297115a2ba411f88ca806301d447b809f00620a5c0d54031811623dc034809f07be0f74018870b08ed00c647b8069013e00c4456874711ea0f741f08f7911e6168c1c7828103de1734169403191ee01a404f8747071e01bc477807500621c1c468403191ee01a404f874700de23bc1e088d1011623dc034809f0e8e23d40378417071e23bc21183dd01e64184072810d11d61364018889b129612ec45d828703ce3a4c2ab81cd0426010c88741ab915a01a41df823f021f3e8c465408b91ee01a404f874700de022a086c0750532011204fc06f084610741eb850511da027c47988f911de13a403a8425083a180c2fb8f4b091214d443481ab1c19027e47c88ef07ae23b42748423083a141447b8075011608442d888f10bd23d24244853510d206ac705408b926623ba044c3d7126501be044809f11ea01bc045830306120bf446c88691176034c01888eb01ca120c476408b91ea23e43908049017601d404588d9053206c43a7831311ee199c35a868d103620748048803202e22b41c583cb066a17b436c408b91ea23e4390804901760f841ef839d0eaa022c4128fe1021a0cd419c88cb055a1b041a588bb0d0a198c1758814821b0dfc390828f074901be044809f11ea02ec086871b0e821d2447b88d90cce0c0c346881d104a1e647f0810f00de0c3418c88bb10d20d3c17d410f80ea0a0c14a88ad06a21bca05dc3e107ba16742d18ff711e501be044809f11ea04343a488d900ea10941f0841d07ba02ec037810f1fee08f447981ef0b46181c45682890bf23ada087c0bb0112027c47a810d0e8223dc3a488d90cce0c0c38d859d0d1a20742f688251fc2200c411880900ea01bc1ee8351051e0b3c1d58e970c76317432a93088177027c47a8089021a1d2446c83030e8223dc333871b035e23ac05d859d0d1a208c40481b511e217a408741b5813e23d4044810d0e8223dc333874911b20c0c38d859d0d1a20947f083e107be1a1c7e788cb051e0a9a05dc8f70cce0f841ee8ff711e6168c346881b10461ffc3fd80bb1f7623c205dc3dd07c23fdc47985e9254e3dd445681c7017506be434849111e9043e1f083dd0b3a17147bc8487115a17c41448636821b01d4024873911b20a640d883131fbd027e04f88f90e8a01a40d788f6813f022418d809f11ee1d2c7c8409f811202cc47985f70a2201a438f86b506be1d4447888d90bd219bc2cf837f242e20ec41f87f7100620247ba86d90dae18d401783530fdd022628883dd1136022447a809f11ee01a438d87510e8a236447c82ff05221ad41bf810f0422043447985f70b4a07a45e792171e6e419441e883f0fa61e2c40487b7041a3e6c31b410f811223d404f88f700d21d4446c874511f20dfc35a889b05220bfc38d810f074e1eac804901707de22b42fb82b311e5043e04f88f7011223d4034875106a2236204fc08911ea005400f900b0e96043c6bb80dc8113226c03a8021002a1a742d780890b9e23c40da88f7013e012439c872111b223e40d8838f06b2075645d81df1759027e38d8741264a23e4108881b013e23ca0dac8f10b5e01a439685e9036a1d242f788d8836b23e4108810d11e617dc7b54089811201d402480690e721c8447b88d911f21a040d8838f12b20b5c035828307a5022644d808911b21d3c3a488f711f22db440d9009202e22b403a82970089022638d889b060e16bc1f083df052201ac04488f70d021d0447c837f011620947f083a5036a198c37083350d021b6c19c88ca836b109420e8699153e3a7c5fe85f711e5022e346866b056223aa044c39d060e1a741f083df0d9e2db42708755103a20943cc8fe1056e232c3638fcf06ee1a1c45d88eb069e08ea03dc48309221f2a03bc59d07c20f743268681094a01ea03ac0770092))) (q (q (ReplayFast.packedGroup 6 0x2f045b1846d011101a6047801f0d2a006c0258423223606ac83480691795023e00f86950036012c1ef83dd08ee084c1eb4073803e019403a83dd00e6170c20340218092007c34a80650036012c010801507ba16f435181df20d206ac0478e431c7238fc2368097921e17a4484408f803e01942de81ce811322f448481cd113901c6489848111fd01a600d8bc70c2a01aa024c01f00ca006c0258075084a107439f874b013e0f5c02485b70c0601a45e58bc100f6024c0864069803e019400d804b0e961cfc1eb869500ea0f7404481af0709012600d804b003e1d2c39f83d70cf21a5402486af070a0b5c044404980ca01d4038840a8063245c2f48912803f01a403280b30b3a007c2e08199123617ac04b401f816601a4032801b00ea008400a80e50b6602ec451828d01b217b4492803103a20764047818300920e2c3a98297003e2dfc044404981ca02ec03480b300ca16cc45180d90bda2494010801503a20764491804903620ac443984911201060e212841d0c06006c03d80d481b301942d9828d0036012c03a83dd17923bf474580d90b962cd479040d980360e4c06c8e4281cb006c010801503ba03941ad8e43030606341228e8a831b006c02583bf0211060e072835b0166171c00d804b07c20f743aa8f7903aa0a7474540e5802a00840ee80b323ce006c02583e107be03945e38e430dc6042612685de81cb005401081dd021102ce072818d03e6060c059835a80930aac00d804b00921d6a0f0d3391d0d069e3168e80834700d40d0c62d19c5063e05280748307006c0f98f1c821f0f74200806480931a144ac804881cb01944aa80748113006c02583df0d06022423340698afa01a424980e506b6025a084c01b0d6e01d41288366812f006c20b80151e3a171c0848e43049a025c2ef4109804200540f0822700363a2c12382c50bbd039603484930afa006c02583e107be02cc2e380e5178e2f2437185df049a390c11392b481cb042412a825101c904261258021002a4eb40f08227011e095463540e58036012c1f083df16c638ac5b286e28167019400d804b07c200841ef83dd178a2f0c78e86e31d8a09841338e8900023bc4202406980d2080401080e502123ba4059408f8036012c20b83e1002a0f7c37183691792023c12b8af282130424034820101ca02ec2be801b009610941f083df083a043c0188603125617dc5e686e31d91043e1008021021e3ba42ef410981ca01a410080bb031a019400d804b00ea0cd4059828d0212254c0878bc91d16172c14b8f210bf222c2084c335016601a410080bb0afa006c212841d0062180c49585f704aa3c82059c069040203949b081c7017602cc0f4801b00961c6c18381090f0e1e3c3ff88250d1a18fc33586670b02060c018818f0bee24120c7c0d3056211d20c1c01b12061334900898282130a3410640e5816601a41f081d117ba15e41c9866501ca0cd40c789d50ff10396072801b021e4a3446240e5851a006c025871b00ea0f743749323118e208c2f688091dfa3a2c59a863681770f8400a864d1d3615e2034c06500360f8400a80b300d219345e185790b823a6a034c06500ea01a42e0895480d302cc00d804b0e36229405d806907260392034c109114e17b405d85df00362f240c6806500961c6c03a8417002a4d842e583771e421acc2fc80691126226414b8363011e018a05dc01b0212229c2f68bc9031a019402583e107be0d541a38895112e1a241c98fcf0b9602ec45441098afa019400d804b084a0f8400a83df083a07bc0e885c11d3600c430188a90bee2f3479086e301ab095476440b38b3a019403a818d00e6102a045c1a309bd01ee17882c71169019603288eb00f6019447587cd0036012c38d87510e8a1d2c46c88f911ee0dfc04589c511360a4405988f30bee169490b883f0bda4c7a059c5b10421022e00d804b0e9623dc3a288f90d6a1d4446c837f084a107447885e901163c7406a80b311360a4415988ad0c1217ec79040d591f2006c212841d11e6180c05dc5f71e41022e2ce859f042223ca03dc07b11e90226370906880df069c43b406580ca1a1c33e806e80cb01940c1808b0036012c1ef83dd20d202ec384847711da02240848efd08da3c5a044c06507c20f7c05d8fcf1196006c0258183011641a437088f70e36108c20b80890e8e0d7c3a288d91136035414888bb0ce6183a05dc183011641a405d82110b3a06842d880888343019400d804b0dc223dc359818309721c6c03788f1021202cc337889b0dae20c43d481cb0ad502ee47c8425083a23cc30185f70036012c0328183011641a437088f70bda3c82044c18300ca022c83480890175060e00d8425083a1a6434b8a9f11e623e42fb8bcc817723d425c801b00961c6c35986e111ee199c36b8831103e2db444d80bb0d1a470c18488bb01a621a2044c0650116060c26583cf011223ba0c1c5ed11ed022e00d808a80df019400d806f030607cc5e28108830701bc03285c50d32042600d804b11e217a447b86830dc241a4045cbb90bfa01aa037c0650036012c1ef83dd1dfa23d447885a91e3a022c084847703063c5a032c01b00961c6c1ef81a100de119c266867d11ee23d447888bb0b520d5403242138e1241641729068839310c48328ed5056903767e38d3481b30724461401f80ea005400f80d901b9) (ReplayFast.packedGroup 6 0x397a0e7c065039e011421893fb03c507ce0708c9683c7003403481e281ef010c01588071da2017407b83e683c703845fa8c4c839f01940e781e324f507be0708f6283c71f4c3db8bf503c507b63168c8c83c73e6c64641dfa61200bc80941dd8df615f430141d99e22188474241d5a5560cb20e8cbf5182d073e5fa8c46839315f40e441cd826e04ac6134015802a12c20dbc0150c8906d600a91168363005482940ef802a03ba0d7c015230d06ae00a92de83330054895418d802a10a2011c0150045036609780fe80cb036412b8064811718946f44065811632e404580650bce30220c5c613198d036603280d90955060e2599071208505d65428e088277116c1f140d9806a30f2059c57d2251025600a92df012a3b8204fd04916f2182a045c065011600d40548c3d04aa17d46194097808a3412044c45b0a4e1fa203ac2311c4d01ce34c8ce480e30034034d349001e111c054818b08990196032825100d1019603481c7078e025c03880690052071c0328deb1c22272403a83e680e3019404580690112003404f8071168601ca04fc00d16a601ca044c065011601a4014843101120384703407ba2f2143a034c069016601ec034808b00ca010c06c82571c22012c317809f1c2e09ec12985df1aea080481787630ec21edc3df821b0b3e3b4206cccc501771894661407b80d201ec059c13b197101ee045806501c201a405d80b30116089c03d8065086205d412b8cc70c52332406c844b04ae2b8c006821504f6111c0c68183031f1ecc6df8aa2831b2b8c00683b5078a1afc8c881838a3633020baccc5154e3a440b187c50f79043e12985de821b464435f40b380f6019421880b304ae48d465f40bb80d232cc12b8dba80d301a404bd1eb011501a60458065001a01a404b8deb1686184c0728dec812f01940458069012e02ec117809e8177003405d862516ae039613d80a9088e0fd204fce150c4a384a04bc02b00ca10c404b861316ed025e032808b00d2027c04b40d9805601643e987d10f6e1efc1f38a971da1027e113809e817700ac059c43116ed027e13d80a9053d025e0158431246a381a045c08b008a3702047c4a92405022e31684aa811348d46f5407b804e00ac65c4075a1c245c2038c431005248d2034cdb715a636c2032c0691b6601941278cba80cb01946f1406f9dae4ce2032c0651be201bc03880691b664ab43de93490ed200f47cc406580ea32ec034806480eb01bc0388b47001a01ca037cdf5009601c2034c06f00d232ea037c00d00e2012c0378df480e702a422640719be618b46e1406f888e09ec26080a907e9012e2f8804b00de2682025c0e10152012a037c0e100d3095c6f94065849e36ca025c04b1b6609446f9404b9be609543fa8dd4809304fc9964031808a3a1a010c015029612bc05f8b890fba10ac8ef912a803f26b4010801f006212b402486e109be10ac032804b0bbd019602486e10bda273a025c92f135a012c11c8deb004a2352025c3c1012606da024c01f00921b944e7804b0bda0114791404b8dca273c32387330e5a26d435d89cc809305d44b68c6a803f012c024801f139e1b9462c401f8092012c1418031095a12e436784df0856316400f89b50e661b3c4d686b306e217b498683291a9620d46d68fe1024e0b3a025c9ad004300844d986c106ae273a024c9ad0dc2273c02583570091012e1df87570d8e0dc2024c9cf0bda177a018c9af0062273402489cf0e5a199c25c86b30bda1b5c415900913e62744363823f1365012635e86c10dca1b844e889b30e4200840ba4031935e26b425c804913a200c44d986c1139e405c41d88030bda27444e7871f06ae0eaa024c9ad0d7a1b1c4e789b3069201242f683710bbd012632383170e8e1ab2018c0210642196432786570cb6047425686fb0d9a1b9437081750e524c3c4da4021868a26b200fc297125d006e00a86c50d861c5200ac049002a1994032801f003607b41ad401b8036012c00f80310e8a008478b80150cca01a2018c02100920054332801f00ca006c02583df07ba00c420085bd1e2e14ec2338f0f08ba240c33788fe8063008400d809f1e2d008600d84e507ba00842368efc8043005400f806507be0f7402484770802243c2de866f1211005600f80650036012c21283df083a0f7400a8745080216dc301803109ca11dc0108efd1e4211b448585f7122100c600d804b003e00542128745083a01941ee84010b6e180c35183df00e200c4233853b1e32184c78140318062007c03283dd080216f402481b100e201bc242820e80e300c4234801b0096007c00a84250e8a107403283dd00ea10042db860308463c5c790850f012601ea018c01b0096007c00a84250e8a107403283dd080216dc30181b50a22008477e8f171e423c1c21c853b0a7e063c2258f0f1bd634443e987d1026a1db43df81e30109008600f806507ba10042de804906b500560398049003e019400d804b021e16f4351808f00d2005401080891e2e025c02480310912120403780d3064a01c2044c417003e019408780490b7a006c03a842307ba02242368efd00621224289851f00de3bdc0458de28113006c025801f021e1a8c34a80650b7a023c034801520d21acc2db859d00921c6c48789071212242c28985e90a961b5c2b387a910610056039801b002a0f741558bb527d6)) (q (ReplayFast.packedGroup 6 0x2aa0e4c05901060fa42ce805d039243c420a841b050601ac0ecca9f229d072607b803701060fa42ce805d02a6198402c862d0392011462841c988620f6c9a5808782a600dc5bf844700fa029c5ae85d51ad606b473a817b0fa6078202cc1c9010e089404381c900b2325a043c08307d2167402e8153006e021c26741c98392020c1f4859d00ba02d42fa861300b207642f3825518dd076605a81d58bea03520e4c61300b2020c1f4859d00ba054c01b8661014e01147db8c7d179a105405591c7046a088489c405981060fa42ce805d02a600dc02c8087816a021a0d0c2551dbd016602c861308620764316934b1d19016604183e90b3a01740a981a100fa029c26791d10bea177c02c83e9080624ec1268e5d0262359a0d0c4311e424d2c7b140a597ea344a04bc445132d017602e802f012e029411c85e71a21017603281ef086242140178065012e02940f7805d0faa1d943e887bf0fa614bc0e3843107b6068413d81d50baa39d49288c071832060461d92ab1efa3e8c01e81c90841075613d87b70a5e17c421883db1da209d42be90d5084217542f18e7524a2328c6868c3b0e2207520d0c0450341017603281ef005e025c05285f1038e307402e8d10845b011468841ef805e025c05281ef006a33a43168d3483df00bc04b80a500ca07460e88d0a814b07bc03280a5086242143e887bf0407111c177934904f6106c01e9140814b07bc0328431210a1f4c05283db0c5a175473a9251008a0a3474341ef801a07bc5f58f0d01ca01120f7c0a5001a01a407bc0450a51017698487d50eca1f443df87d30f6e14bc02180f700564a7c76883e700ba118410140a5801a01940f780a5045a179c78e422d80ca14bc2f881c7086242143e987d10faa1edc3df87651e3a09d464a40a5888e003410a8069008a09845e480a5238e08b45b84261888e14bc21880451d1631ec02193090fa61f443ea905b0f7e1d9415a857d04c2177c24f85dd0fea115c20c841b2792181c6c7809323f9098698487d90f0a4b720f7cf0f1ebe2fbc0d18b390899068e0228f0e813f089c04f4097805e025c03281a303de0984309843107b609f425091cb265109f678c85e7192509861ed93090fa209f40708261233e18b4743427da6121f543b287d10f7e1f4c3db852f038e10c41ed827508f63c6213ac27d008907be0d1806504ea07ba142c02b270907be0f7823f1e4107be0f782af261107be5fa8f1883b318b475641a38346019430981c71eb63c4429185e7008a419464782830fa61f4414287d48347068c787409780ca07bc0ec802f012e0a24130801303410a2629781c71a264c2402285e70fa61f443ea8283183e0a163db87bf0eca03da0f7c02f012e34dc1308d0a83b301940178285012f01940f7828903b2025c21883db01c200d42ea93090fa64d0c73a8c2e851702943fa41d9851207640708035191d0a260f781c700ca0a2429793090fa61f443ea905b0f6e1efc3b2828b0c5a0844251828d01c203dc9a18d90851b01149a18d6a8517071c146804526121f543b287d320b614bc9a1828b093e115c9e4824b1ad50a3698487d50eca1f443df87d30f6e14bc14180e1015203dc2fa8ec88517184c764428980ca2fd478880e104963a120ecc04503b109e63168e8c83df07bc790827581c2133a0f7c27900c9068e0f78044805f0194017827505160a24667855103463042145cd11051317c429a927b0fa61edc1458f9b05110a2e5fa85e718390a2683287d50eca1f443df87d30f6e179c0228c0b04fb0a0c07b427580ca00bc13a86131a2649ec3e987b71f36098466e4275805e09f40178274850f14e42918d40850b09e413ec27d1a260384671427d8c42344a13ccbf5047d09d61308d4884d708bc63d426796fa4d22132c32312e100be900802e84c30384022423f8bce08fa120c0e11e4108fe0f980448477148c3ba41ed97ea0192038c62d27cd00be03881ed005e08e601a85e7034107b603281ed005e01c411d862d047208fc1288c0a847f09ec21883db26121f4c3e887bf1da248dc2be846921aa10842e88e750aa232749288cd70e16310a11dc23b01c208f61288cdc847718b411ccc0d0aa2332a0f6c02f00e201940f68c17006a1e6a0f6c55119a900be038806519b600bc68841df8c4233ba017c5e7005e47cc60e41cf8c5a3a22038c1ed00ca073c038862d0472077c01a877a83bf15940ef42398bce00d470d41ed839e01c40f68431048a4fec117c0351d1508962f38f2083db179c72141cf839e01c20f1c62d1d51073e03281cf03c6073c82780350a51078e01a8508839f179c787407180e2073c032800103c6325463c84bd03bd078e2a88064839f01c400080650aa2322a088c4bd07aa10144c0407180ca01c40e7811103da078a109c27b00e5084636a904a83db31140f68c7d01c2083e3168c5083db003412e806918a1078e03281cf00e231ec088c55102224c243e887bf1da215f43e9843103c60f6c07080a91c8a43542ea841b1cea4b846b141e3a6121f443df93330fa610c41ed862d1c464d0c8ff8d608223154498487d10f7e3b4434887d50eca10c491b87d90f0a1f4c3bb905b0a5e0f6c5b991f301f24ccc237846b0006017c73181e9268604446b3407180ca078c0f6855101c201c464741ed80ca15440f68c5683c7397428480e100e2) (ReplayFast.packedGroup 6 0x77c579818f1a29077e1f48033009a0174017803526d218a40c4800d01ce077c5fa81e8831f1ecc0c783c5232107a66078c0718420c8c29a84030f6614ec1958a6083c7343c0f0cbf51835077e0ec8d470e1614ec5c941d984f6110c10a8227053a0ee41d6807302190746060936d004a4f8a059c04d006608b46888035016507267748163058a31820decc1915ae301a073c1bd006a189402680331a2202ce5fa8c1c816305a473f405d809a00cc05881d1009a00cc05883e90312017401a80e6816302c402683e90312017421890851af601341f4818901660172083c0e1020d02c602683e90312017401981c9006a02c20e4c3e9009a062402e81bd806618940de40b3806601663128d10809b01340e48193016617c41f480650066189471681d91a750136059819307d2019402680588393064c141806b005e02cc1f4806500662c4405792be832700cc080862d006608b2073c63119d1007616281551536036c00e845701ce2b42059c3e900ca02cc0c981c900662c5458983e9020e02bc5b48d3f20464d8c8f290fb01d209dc00781b1078608820e4c193006602cc6a483e900ca34dc218852708961f443df87d300660f6c08393331a7e17548f48e751961064e01980b300e2352205bc6251a8902ce1f48065016602dc3098193005e089c59a803500660fa458881e3208215042ef80b9195e0e440f441938c2600cc01a84311a6a307492281f51a2102de019861303bd02ce019861916e902c63128c1c805f00cc01780b30162189466d40b1816e00bc21891710ec21efc91b84690eca1f543128043016600cc0c992450c5e02c469a808f1a95064e01780b722e21d8c3db92ad032602cc0198d12837b18c46774107806a307a05bc0b3006602dc08380351839041e312802e8167093c0de802f0c323b340928107025e07841f48abb00ca009c3189039039238b405941e19ad22da40308e64820f02dc0e483e9037a00bc12786311d9a01ac30c8125020e059c7168064839306f41278b6904ae398a083c3e91cbe38a45bd816716d20194732853d015e05ec222821f01360ecc1e19138809b00f4852402f839201341f48107005e02dc01981e11c5a35120f0c03316e9072602681c9020e00cc5b48d3a809b00cc0838203086202dc1f4802f039207bc0f0802b15ce0a0c03580af02f64d8c22291e5009a09dc0079139246a33540ab81ac840707241f48107005e02dc0f781e10406086a110c53d02ae087a101c0330862184c0fa844b253a080c2888d4b02ae0f2410fc0af22d9080e92289ca83c302dc1f48107005e00cc10181e0843700cc71687f08407041c0198b5a83c7184c0f141ef8392010c05b83e9020e00bc01981ef00b207620f7c1c90c26041c021803300b234f20f0c28300d607820f4c40304c9078e30e8d4a83c32bcc8a78d1283b30a0c03581d883bb128427741d99606453c69f41cf850601ac6a68b17229d072608380b7039200cc01a8c1a83930fa4083802f016e073c0198c1d00662adc141806b0391073e01a80b68393453c3098c1e820f041c0de8bf5020e02dc1418257049e06f40e19231024a10c41f4806503ea2da4832929d0a2202bc73191e11cdd070e218876b0ede1efc3b287b92536431476c907f043607a4182854b0cea48320dec24f016e095c01a8c4a820f093c01981071c8504ee222821f04620432081c10316d23c6a081c61d0a423c6207bc27b00e6453a06bc02d126103561278e1a816f00cc0e140b387d2059c5b48af500ca388c8f48d608163457c69e40ab84aa360a043ca9f01c9016621883ec8067480402c8087006602ac3128f0e815710c41f480ab16d6019484287d10f7e02a407085f50162080c06a40b1850601ac5e480e5048102ae05485f518da189495c4033810e0164019803701060fa402e80ab02a648cc05a8473080a3b1449d807d02623632043c0b100b2021a058c0590066073c78e40ab80b200cc78640878c4a18c474540598bce020c1f4805900ba1894043804501060fa402c805d001a01940198431191a2fbc6bd86190c5e49d48328f631eca3d6428884430e162ce413d90370bea2c74306906c810f011404183e900b201740328431210a1f4c3db808701060fa402e8065086242143e987b7225a1f443df8d7b1896080c11f405980660fa42028059015602c45b580b507aa044483c8980816318c43128eaa8157016401983e91ebe02ac5b580b5022102ae019805903c63d7a02cc15300660fa4202843100b201145b580b50bea0f54088893b0bbe260409885631ace312c8f48d7b2672398a043c55f027501660a9803307d2101402c8b6b016a17d4088893b0bbe04c403e8da880b300cc218934b18b618b464a403381060fa42ce805d010e00cc08d805901622f2405540b18bce021e04183e90b3a0174019811b010e0164878841b082a0762043c0450066046c02c808307d2167402e8153006e10c4223807d014e068c83a90371b1e3edc5e48c7b2272128c20d81ad02d205ec78b851526721f443df87ed1da2077427c403380b2020c1f4859d00ba054c01b84310392445408180b1082a106c0198b6b0bea08cc54f90a7146202dc00b803d17b206f48b380d70af2144497a844b0b8e02cc3e84033808a03dc04183e90b3a01740e481530066016421883db0c5a021a055d165046a)))) (q (q (q (ReplayFast.packedGroup 6 0x10cc102425b84b6390c03180a716a1096e12d82591a210a2e7838289801a3bf412ec6311e3a3db497340b18c5a02c20a0c43f0d4102c6149803101620114780825d0282175414582951a02014c2208c751bca3c0401c80f90512032c0af82c501790a2e63a84c91de90506053814116750976022825c817b162414683fc81630a4c01880451e02128414b80bd1bca0a2c06590c70fc61fb43138d051e0a3db48a280b11de902f65dd80bd19f90a5e1228e3a84bb097471d412188a2114c09042938c5a0a4a14ac6271e090a4e02282631a11081610292db24890a3e28a85231c090a3680c8c2501bd0a261d087e4836f119423181b6806300c414480451e2d0a2631680451e050a1e0cf913884ff05a4892427d835e44e213ac5751dd109969cb8bde84c302bc9c8817684bf003474041ef83de0632120d397153108861988220846b111c5ac40b3884e02ca017c083005d07462e981d0835f0b8c11a41a5887a069205ec1af017908fe2158f0e84730dfc3474161a72e058211ac2ed059508ce4e48bd6845b149c3f740cf950e29a439280ce844b0ccc9e54175844a086a02bc17500ae08b48508df8844b1cc4112417582ea30dc6ff422d8a4a145c6fb40578a722a142908e00802300449eb405580ae0152114ce850272338a112c7370e7a29ca110cfa326063efa10dc21b155a1ce4537421b8e661cc43968a6c842f0e6c00d420f8866031a101c17f04fd07d623c83fe83e3295c1148a59067e297a0b5c2bb03e205ac3968a7480ab4d6402a858282eb3d740ba41f3a4ea1f5c56b41ef8d960cb2044c131011107b6297875e83c30e6c90941c580a642920e1c76d2511070637d84332042112a0d5c50307f9064e29787ef032604ac652406f80de3e620d1cf6d1d1102761fd809c832714bc6e887ee82cf2f640e24143805a32a2081d1af07f903ae09880ea806700cc3e940eb8946116c293808901d6131207ec525074503c60f3827081d71f8c00183f881af147c3ba40b3883e0e5c30440a582e20122047cac923ea03fa011c0bf004501c63f38cae809b18944eb4043a4ea3242019c7770eda04bc4b4402f8c9204bc4ad400d801a095c006804d004e40e4038803313060294026800d215a046c0388043005e10c45e4808f0ec21d943df87d5246e4a6c22584690afa085c16280b32046375c95481028167046c1f48065048202cc2f090d4811f0494026808f00190296006807104923a2a047c0f1005d01c60c9804d011e0a0c0a1800d00e2010c01983e90bbe04cc0968065102e49a2047c071001a177c12f81e480e3003402683e9008a01c43de876917ea431403282011ad901c60068043009a009c748802e809b013407e405b8c2631f2026c00d00860294022828304ae01ac02681f3192e186464a800d04ae00bc11380af04a641042ef404d801a095c052802f088e09ec56c83e904a6177c1fa80af00ca013464a8227042a076414e8c9107720eb493a82f30d7e1f4c0be876d251230b2026c00d04ae0294017862f19321bac1df92c3014a18bc64c800d086248c47fe876b0eda167c3df87d307d649d4234808f1921010e006802f009a0a0c03580d70346010c5df805b1e1e01c407580f38c263c42075c125015e429482f9075206e005c07590e280e32efc141806b1d9a3c34309914f1e21016e00681a307d2059c0324043801a01340d181c1024a0fa421891f900ca009c02180d7005e00cc03887d50eca40bc02d820101e62afc4c14071815e04bc092844b2672144403883bd043e06e40b88d8a8347035c07ec0a5032631ea06bc04d050601ac006802f04ae035c07e8bef034602bc0d58f5f044e453c7b190ff0c3a3d920d5c0af17de00bc30c92bf1ec5068e1f481ec8287003401781c724623b340e140fd81ae02945fc800c809b013402280fd1d0a091c76040fd808a003402680fd014a0fa409a813900ca318c5b4807081fb0704022804d014a0034628825f18c50136052800d005e0fa40a180450a52068c09a8125025e019401d866101fa009c316804d01e6149c40341a3801a050c02287a1014a083a0a1c00d0356068c0a182491d09050e092811b014a003401783e9026a04bc03280fd001a00bc218933701e103f601d8acb185205c48a480bf09ce107c0a180fd020a06c435f41a381ae068a0d5c0a5035631ec0e0c7a1001906ae1f4800d005e40147fe84570ab606ac03281550ca106ae4c281a2809b04e4097804c8327095c006418f8c4a3a2206bc0d70019029601a80a4820f04cc2ef40e78266177c05981c11dd1029602280a481672f2409381d11b1d0296019806280e304e40978b45164501763188f1c809b35ac2738c6a801b02cc006804d006601c40c480e1014a041a006c18f01ce01740268189001a00bc01984310166064c0f08d0f15e6343422380350ab249d42ea8c110fa21efc561929b194615f486a81d1083606aa0f0c02f032602cc0c780e700ba01340c4800d00660fa431481e10ab2089c2f381ef08063a7c0f18bf51832303c223827b24ea20b43e9877703d206f20f7c0e70be2013401781c700660a1c61090650fa61f443ea87b70f7e1d9413a41e1809a00cc01a81e083d33b849459188831f02cc0c7819283c7058c06082c50dda37220efc163013d063e073805d009a0624006802f006600d431481e3042a) (ReplayFast.packedGroup 6 0x9d460f4031800602f406391eb0061031e06392d50179031e05e800323d603cc78740b5806e02d488040bd818e003405e82571df902f6063800d03a202f413d800300a607140e081fb1bd606c409380d31b1d07ee12b80c6812b10840be84791f4a113c2f980948383095c78741b18a6a009c0e090ac833312543e440c7817a01ac0d8827b19720034683901f00a6111c688902d033205a40068d070b1210841fe86fb08d2140c6868433018e49d20d8cd1101ee06620b2cd3501ee039e3128d32817b000c03581b101ce02f40b241a388160a02073c1b102ca06c40fd81a301cd034e4c180d30d6d039e21a86131bd649e43e986b70eda089c07390ac834700340d182611dfd068e0068261034507ee78881fb1e220a3c6f380131e1d0a3e00682611ded0a060bb89a7250e0b7416d859484bf05741de853d043d08a62a083c900a64c540bb93930d4e44fa0fdc6191e1906c65ad8d1282bf129c02e411785da045a08ac4350e1d035630980b6814b00343098d208117184c69f400b8a3614d47054007851e3d62002c51b1a79000e0058c510006002c12f4003800e002c0018e8b0882014c5bf806b000a4f449a1808b0b1206941fe84710c522acc38584210c06465c2f185e121064c14161825518d6057c1dd836e8117002c0c78e8a800f002c031400380163a3421a8527011602946e090850fa61f543ec905b0eee1d943c28005268635ac251812b2792430c26384570006045419e8c6b093e1dec74540038006001c8fd400580160012052c44100a601ac053929724322b3401b81b08117002c25c806b19c647e49228dc10fa61db48568af5045235ac63580a501160352098c137026203fa0d8cb850882014c9cb828105b607ec1fe901903610a5612a8c1c8527095464b429182e2452487a80a48517184c6414275983a004c604426b983a09a63128c1a84bb43a461642598fb21e14822423f81f233120f7c32d0d9207ba11dc2c900b90896222817b26c6067c13b935680c304940958061196108160c0857f2556466480f41e58c4a34ea0eac6251a3906ae0d580fe83831dbc3b8876520ba06ae07c8d590d4a064200cc0f7015e48b40279075259e09ec00c80d703562c3403990908357189400686291e71035e0068fc08033003482f81711c5a02bc9678f311b2a0b5457a400b8016006403581ab00b2184c95d80b505de2f2420a82a101ae09f20d5c00b0032066c07080a9086a12e430089ab0356128c3098efd0bbe27042ed832302d20cac426913521d906ae3098d8e833702a401b87da80170064035800a82b7189463c4059816a17d2005c0a9001a4b44005806903a9002e006800b01524b3c27d401980322d6c00c8d13001a341c0ad80591a19056e13d901f00a6111c688819900df16240d5842080b3003468381c5197214bc13d901f02d2128402c8d0f0b1207042104047864e41aa00cc019008e31141348c7a808f0064023806f02b6011a037c00d033610d49298af5049e36c42a78d62808f01ac03791f70ee2417409a852f001a079413d804716023bf2023c00d008e094471c404784f601ac03791f70ee2417409a804683cb39141288f2080df01bc6d882691bd501be00681d1015e4b440f2922d038a38b48a7803d1c723be40378efa83cb09a472240198032260a0d1c6131df9035e1e19132817b18643098f1c808f14bc580401980d6011c00c80bd1a26004c68840bd801a341c2208053008e0624162803b04f6035c0ec825b029202f20ccc6251a1d006603580470032004c135815b886a47e200ccc03008e04d429791f70ee241740ad82271dd200640b2827b1efa4b0414e416584ae3c820adc04723ee1dc482e8135001a0744297815b1e3e3bec13d8dcf203e05a40c88d6f097210b48fb87711f3a14bc6c6896f274e3c543678185232200541dc822482b747dc3b687d3001a18948fc92750c5e056c13d8efd1e2e3c8c0ff8d7482b73bfc95281ff04ea034206bc0591a1d022e01d936d017e139c19393270ca641aa023c0470116184c6f5408ba73a0ef4057909d0d82022c75d800d0c323bea045c0af0a9e4c1490c4047801a011c6f6827b1bd618a46f783bf053a089c045404783a24e741de80af008e427495f86c1260a486477f40478a9e05c482f8efe8063003477b400b8c4a3bea002c00500720792002c039008e001402292011d0900160b280390062035c0228e8308663704250815b18a249143e89077000a002a0adc04502b63a0a0b2c259008d035e06b804504bd056e02286250346123a0a7c1552135035e0228e82808f00e40228046807300e4022806301ae059401b858681af00c401c804501ae018c78385df02b637ac0a7823b1b1d053e783800d1dfa018c310825d029e3c820adc4b9047e056a06bc62d01ad053e257842b0882053c5be82030332406460240d7806200e40228293040a035c86682511c75096e22380530b12407c1fe842107364fa206bcde50196008406b8d86840b00e488c829281a700ec06941d1a72e2eda069c0bf0bb20742058c0d306e9017621b842e807300c405880451e1e3c1c219828b18f6003477e80530882096c6f5805d040a390c14a8039248a03e43ea87d90eca1e1402f862105223c848618589024a04dc1fe85df058a0a3214acdeb1e0e31ec21991f91a2108166f58f0718f6)) (q (ReplayFast.packedGroup 6 0x1c00180090112000c003809d00d607fc9b49397088a021c6d58f6b2512049c3b78ffd0eca16ac847409da6d200ac02d8dab011b4a243b787b91d22043a044c4350a6a018e80a825308ae07242ef4009802201ac03081ff272e003c2228007000600240318d4880134da42ed8435195e0624015823f0a6a49e48fd87d30fb200243c887b70f0a3a442ef8a1106460644136824280c709ec6e7805b00c50046007801304ae01ac03081ff272e11140038011016e021e13d8dcf00c74f44086901f09ca14d407c840b250e13fc28189b914562924545831d1f62079c0678796802307fc0098257272e016c031856f0c5235340f1801080c741240084061801e0034003800326d201840438d1f1b2a049c04680631e75021e006825704a23342030c00726d2003c222800300d64e5c0308163010e0224046931d04f6016c80f80d10b1e0ffc047c4ff0a0611c408e8608811b10d493c824f0fa6070c6b3408980c2058c0299397088a336c0448d4904f6016c9de80d11a861644317810d260e0af41dc8fb4811306240158435047e49e43e987d50f6e1d94867408780d6000c0078053272e111412b8013047a09ec02d93bd203e034405683d502d2164408682f5000600ac1f387bd0ed21eec82e853501f24ba42058625032e010401f8a4b160e2c14891406180c249842ef406384f606c2030c2570026004402d86250d3d004612a8d02801f001c0358063001e01940ff8053001a130401d8445095201840b182c5209203047748abf1b9600443c68571037e4a04376866306ea0dcc3638315023219b40fb4061801e0184553407180ca3314967818a80c7001c00783c680c3019412b80bb00b60182007c4a9015e408c0bd93150a7a2dbc0ab806321f6479407481b92002003c30280de80c702bc9b1406184ae029498a818a8067095c0e94019877a4e7484e829b0dca4c12003c007000600ac006801900664b54797806126ce3cc2030c82102d2003496a8e2d030201943f38d9480670064003800300d60184015803300c501be054921904e611040299397006e01bc047937280c7045491a4061816a00cc1ec8f6300c247447ac8e0524ea176c3e891a1028e368a026c03700dd00ce00680a9009a00cc03180650c0201c42ef8f3b27fe11246ca40638152013401985f50152014c74c802b13e208b2026c00d1e5e003402680a9138205a403091d1024a3d8c70284350a6a096493c4061815217d40848e5c809b4a5c7974019800e000c0358019088e0134177841b010d013696a80a900d2044200cc003000e018401580190006001c0268063001a02a4035861304ca02240468053088248649b98273011f014c01b8147017e08ac0b38022811b00340328f331c9a15941424089801a00dc03782511c9901be02984411382027407681030369018e02680070152000c03185f5015201c4037401980324742038c02b0032202a037c6130156184c015822d025604c46ef4063800e018605485f500c1013600380a90bea01ac00180070066013403e83d900de2c8c03186131b4d018e01584a30111013600680a902f201849198159011a003c20a939304fa4e4402640618c260682019c0a923ca003c9b1827702f611148788153083206b45b78286806308245c14019824a08b2003c00300d600c4019825704f6001c00c8063005601849b38e0a80c701ac01880030066001c00c827b00c601ac00180310066001c00c807104f6095c0159397203e03440b481810b22125404791911ffa1dac3b787710eda0bd47c2876520ba3e743e980e70a5e47e40ca9347081a0d0c08981aa81cf156c07f823321da4d745f2407184f6016c031c06500c304d40d84007801a095c79781c500c2001c2198f5880c3095c0068f2f038a381413d901f030212540d84033800600c4035802b00660184031807126ce34f2038c62507b234ec037c43303b9018e03781c500c501be0068d1b0866128499c87d319b2347a031d00f088e00ac029858907fa11a4031802b1721018e9b38cc080c3003413d802b02ca2bfc69a8cbf1a3234c49678053203e4e14312855b097e34cc113858904b6075c81985c70842080c2f186a70e2900ce006827b1c5a00cc0308d1f198a407c0b4818100e101860198061001a075401980611c5a09ec80f8181005608b431281fc80c3016c006802b1c5a064c032405b888e09ec029806f203d00ce006844704f634d468c8053203e01bc07340318062000c030806300560f6402d803319523852019c00d1e764c542a781151ed236ac019933881bb4c5413081a280c700342168f631e5e10d403180f3000f00ac003844b0fa61db43db9231024a421c84d80dc81e738140cc8181166242bc364820480c700347978f6300560f6498a854f1eb2368c2ed825301ba46842ef87b5029d01860188003005634d4031805b198e03cc01580610459018e00180311a6a003401580631a424c54079cfe52469018e00180311a6a016e21a934a8063000c01882570056003468c86b91a4100c600182570056184c69b8031081a3f9498a8cc700c24762018c257269634da001c03100063a149008063006300c402d800d18e5016e018805b18f6056c13d901f02d2071461a8053087e1624037842107fa31dc93a85350df611a4107405b80b631ea069c28b1909031e6338c3e817b) (ReplayFast.packedGroup 6 0x2007c2830071002e0058005000e0004001803d0022006460c8c090a4610cc60e802f017a129c603800f04d100663e1802d00321f4c3b687b72462049484d824f0f01004601e800b0002000c0088c17183207b401940118002002c3e180110286000a01ec00b000a001c000800300d600f401f843d272e014c13d8f7d00b6102c94392a302c6023a01fc0bd04ae30f402087d30eda4a249b48648807b00040058003000e00140088527007a13940028335000e01ac9cb805327a209ec7be805b08164a1c02a84710a060df41dc82bd14d22a2c11c8a5a807b004495580bd005a308c116400b800a001c02c8001001600340314021808e0122005c007038a001c03580dc800b001401f80210015003e13d8053012e003a00cc2570085002e003800523d6002c0038001000600f4030801907b2094c6038c09037a306460e84a70ef21754219841280c3003403080639826095c641406180b60064129826a807b002c003800100fa002c0038001000602f401e92310eda1f4c12b8041992e361461e40058016001c000806b00820014031800d00c231fa031c0050082002c003800100060f640068063046e4b544108065190606042ea8e0f23c63202031c0050082002c003800100d6003406980618152014c74c8baf00dd001600080630082002c003800100060014006827b00c230cc6078c652482014c16a80971645018613d800d00e214bc0308c1300a6025c60c8033886600ca030c1370a5e09ec92087710eda3e743e98061001a060480f8dcd1905001600580070002001403ecc3318de004c2ef40058006001c000800b017a00b40024041800e000401f8041001a31fc96a8c8f0c263232020c03f0002002c003800d008202a411b807d25aa0954641407d818e01f46178613185901f614984a30a5e003421a8613190609744e0877f0fc605a426e819480e31f0c604406398d2094c60b406184ae48c464682d5192101060208c69187204a4615404182620734619400b8016001c2a9803f800200640008253052900f609686488017001c000800b046e002c000800300fa00f412a8c8c807b09540758c2c80671284017cc1d07b238da00ccab1181d00465fc8c168017000c003800b00020a440088c17181e03ac6034011805e42341298c68801702bc00340018002001a004c44308e2162485a4007808a000a002c1390459000600391eb000e000c015806b00120014006800100163cc468f92750fa61db43db9231024a04cc2ef909b1f81002e006802b04ae004c68d8af71a4210cc142927504f6111c312855b0aca1f4c68e8cd119b208542538ca523f600f405190b926ba095467b400180d6000c0038009000a004400c800b00660a1493a85230fa61f543b687650fbe48c409985df00561edc748824f0002102c94380f9211e11a42d6849a8067001c001806b1ece093c731802b007e09ec80f80331b4a05840be846303e900ce944876f0f72094c019403f8c323da2019ce911645002e00c800b24ea1f4c3b692310266177c09287d50eca1edc142896f272e0624007809f0066187498e4033806612bc7708b8902fa3dc48038e6f1aea0efc6784033a00e359a005c189001e0454005844b049e1f4c731876d0f6e077c0839230801706240054019805634f493a87d30f6e0f9422b8285003202b40b08e91195e07cc2ef40199a7a0a1401592750fa61edc1f2867508ae1f445878b0b031212e41ec859d001e352400c845919b6175c0b09381195d0066142855d005649d43e987b707ca19d43ec87850faa1d943e887ed0a4610cc5878b0b03120f6411f925d00be1164020803f040e038c321877d0f4a05b437f8191032e387c1cf813c802301ac12b818900560f64008800f00320a1493a8625097a1f4c3e887b707ca175422b938102c232b200cc25703c90046009825700560f6469f828524ea15943e987d119ba1edc2ea83e52702115c0b08cb0801f014c13d92cf0282162480f9035012a096a002c00f00ca02bc01583d9102e055c0088019080a0014006893b1e623cd46ca812d24ce177c3e987b71d2244b47254005902e34f468f8caf00660014253827f20bd0066008800f00ca205c05783d901ee00cc06b82270032043a019c8171a7a347c6578d49094e08ea008c00f00ca055c0578257002200cc06a827b214a40dc83a8017009e01cc871403384ae00ac05683e70f6a1efc0f286130066429401e915f03a900ce9998d208023095c40b83d901ee00443098d210baa057c658401181ee022a007c00f002200cc0308cc51c1610cc01d800b0816018c4d39287202a28ec077901908ae468a019c22700663314031ce0b0866002c0314011802201841e3401184c20f1a007c257001e004405d8061838a068a019c03b044e1104029817702ae04141e182bf051a06a418f401184ae00442a781611982146c22b84330f61004612b80530c26004466382290c52073a007c257001e02bc01980ba801f095c2208071259e4dc4309800e8067095c01580610a9e33040198433092e0f9a030c0530c26003c008c27b214a096a007c3d91fca3374658816f1a7d0026003800300d6003c00680610012004468f800d00564da40468d948023003412b936903aa32940098d21088a076467b82210646100c29a862914c214ec6914009802201ac03081ff001e))) (q (q (ReplayFast.packedGroup 6 0x3872058c2dd05d205f435f40ad82fa030a053c27b006a008414e8201014e03cc05580bb018e45748fb40a784ae028e128800c80f742e435f406785ce20bc0338b80807301ec07080388143093406740338066038410980d6811b00cc07080d6802f0d848a34005a6d2028404693690142013c02980550966003c00290590cba192c0c0827b1042005c2cc812500a2028c2cb8f830a921aa405380e301ba14dc00340a781620122051d369001e0284027805300aa12cc00290590cb2060413d8821002e16640928123006a008402480a7064e032c05880e301e6028c05640b184ae401422d80aa814f06042598123088a40fc105813b02620cb2050c09704f6003a046c03500a6100a018c0312559022e06c908c80fb128406840678bc2165a02ac06700aa4c54080405580aa01f4007808d2046058c0338055088a02bc87d90f7014101f61418067008a01f4045408d80aa03240074067811a01ac14182e100ce09240538102811b111402a800f016e05ec82b80b1011a032a033c05502f611140cf8066816f14fc0bd844500aa003c82a8709095202dc1c380af262a0f2412f80b9043e43ec0dd905901960cbc066865d0bca063426b81f0816305ec02a800f02ba1bac1e0921d01624bf2082c10514da0c244da410586020c0c4e640b78a7e05ec908800f00ab38b40828419008a023c05b911300a904164138e2d02030114045807d016d039e33c86ee81a3144c8b140bf830a4e62050c713030a028205ac0410a32012a050c3990141028e09b852b08a9026e0ad80aa812b09ec10a8227053a0ee41d6810c80674e5c019408d84a60402030c27b088e48b40508b1d009e05fc298404980c2002402480b70c02032c12a808e80fb18ac047406184ae023a02ac26300110126125808e808f1bac0b985ff030d010e03080e1008d00b6009804280470264009807c80430344010825701cd00860688095008a180408d401da06e111413d8f83259e2c7405089610aaa0a8c8c882310b2d003e0968023001e02a42fa80cb04aa02aa007c10700f60a0c035800f0072038459a801d02e2026c296813f077a00840d9401d8072015459a80e1006a00b4083828300d6176c00e83bd009208940514049894e017200ec1130159003e03d800f0a9e019400980aa801f01ec02a8035005a02b4013808d003a019409380851ffa1dbc2ad8765211e080402480cb2092072c007404984a602b200ec3d9050601ac0bb9315020a028c2ed8253049e4684065800f0f6a0072011c12d00460122043c11101c2031a011c023015217d406580b5025603840af40238152110408e89c1272e014c141806b0bea00dc0658087017e42e40a38023045647440b34087810e02a44e0816904aa023c3f38062810f02a42fa80b5023602ea024c12d0092021c077c0e301e6004c07f4087825a03bc09a908d010e004c04740ef809201b612b80ba80b303fc070803c8097012c0774041813201f40368040809302bc141806b02da0ef402c817100920c9c04d93570212095c001405982de00d408a8155077a3afc3da80590946043c07980ff157a315401e9315013d043e75f87bb1f3a116c12b812f081e2ecc288821f018101661de80af050601ac030810f18aa089402c416d82da032a0b7c08f04ae00220b6c25304aa03ca0b2c253049a00320b1c045016d057e12a8110825b01140964101848e040206cc13501b1056e128800e82b303cc7d0800682a7310406540898dda4eba00cc4bd0112158400c414f8c9633ca0a1c623000d020628e8080827b12bc0c641398a3e14ac051413183060a72096cd05011d04ae12a80c6822b045407341298bea032a02ec3db00b9036e51b80da823b0b6c0d740c5896a0312086c4450219046e12a80ca82331d641d4875a81b7203c99f80da822b095c068400180021e9a089c001265504460008f52821f0004594410980022f9a083c00117c1032e00080ca8207000457c40ff800234b2079c0011a5503be0008dfc81d700045a440e980022d32073c0011829038e0008cbc81bf000465340dd800234ba06bc00117d10356000863881a700047a740d180023222067c0011ca9031e0008f28818300047a440bd80023d5205dc0011bf502de0008e82815b000469240ab80023d02052c0011e89028e0008f3e813f0004693409d80023d3204cc0011bf102560008c74811f0004783408d80023c02045c0011e1502260008f04810f0004784407d80023d2a03dc0011e8501c60008f5680df00046ff4065800237da031c0011b3501860008d9c80b300046cc40558002365a023c0011b25010e0008f2a80830004793403f8002391a01ec0011a2d00e60008f24806700045e8402f80023cb2016c001190d00660008e3a802b0004728400f8002393a006c00119a5002e0008e56801300046844007800234a2001cafb000300042f38003000e0a240004007800208bc001c00700060114316800100123db40c74009801a069a003c0030c26011413c4005888e060403d8966800700d4000c005000218b400140058002003477e8001000600140038f2100a64e5c08d863324aa003c7918f1d27a2448438585590b1208540a081a5002a00242388098800f00043108002800b00047218001048a000a000c767000e0014300800d0002002c03140118b06050420540018ece) (ReplayFast.packedGroup 6 0x30406980810179005e04180058002005c0b880050025005e00784af1d45001667c81110c2e034a000c28300d6000407b800f102e000600d80170096000401a8021000a0104900802d175603ba009c02500de004c038401780a6110400d808d00020094141806b006a008400285472402005c94383fd0b0a16342db804900761c5c017803101de095c0a5846308ca3ae405e80bb0cc605ac94780f9062a007a018c08d050601ac26a84d1036d00be00280250e2e151c900808d050601ac38180c50112032c9428023006229c428f806e802f001480c844100360234000828300d600bc13b806100a2019423c8f71002e024c033812115d20a92033c14b0001005e257801702450196257817d015a005e00b86f880c34064257913702fa02b437c815109a607ba017c0050882006c0468001050601ac058901f08f244dc0bf8f71005e163412080510cb2192c01291770de100be00d808d050601ac22080b1203e05fc7b8865d0c96000401781610af1014601280050a8e30c2017c64b004a171c35683170539006e012827b0036014c2c4901f02823e94210401b80024624030827b004a0004257800500360144133803500422ba42a38a71005d018613d8447004a000425780050036014430485e30836108433c85b90de20544624829c80a33f5c0f093a28037001413d8447000200940308065003600142238001004a01445178ab905b214cc0f7918880cb00140008267004a00d4010802f80de027406e8bab005d006e002827b00e6111c0008025050601ac00d8065027a178c03f84210b16019c1c4832d077201ea033d18900010196002827b088e00040128061883618247eb918880a300942a3401b804a151c0ba4001800a003c0288001004a0a0c035844704f601cc05880b3003610842c58061004a0a0c03590b905e60eb41c48783023d01861dc816c8037111c012838f085a006a028c28300d601a4007403b850601ac16c82770481004e00980bc805b00b40254001804a015c2a2859d050601ac01a800f0be2111c13d8073016200048a980610076488c028403b804a003c13d800100c200d42a28057050601ac03984470162454c01d85f1004203e407a80eb01d2019403780bb0da22944537912303ce07ac52085b9155501464d789b5136201444e74061888e039c35e806080a30dec1a7873300ed00ee01082f501f6042c4da82f713610006141806b001e09ec03984470162009402b85450b3a00d401d800105ea042c082403b843629c40a792130d7a11e494086ef0d061c0a000c00f04f617c401280570a8a00d40108283014a01bc04e80bd01aa128407c88050f2600ec00086d308ba130c3f187eb0f7e1dcc99991f7005e4b5406e403b806a0a0c4e68a6d149e14341bd80f1147d0096012803b00da05940654025804a0a0c035800f04f601cc22380b100a2014c6e782031f5e424414e40618bc61822028c025001e09ec039828300d601840e3806d000a02dc0288447016217c42a1871b08fa019c2ce882d044e08547d7906d0e1a3e8c03d82f50d4e1d6c51986f7138e199416080990002293a04cc1e7041a1e1c3c487930f3209c415c838114a9019e065827b00e617c4141806b006a019c2049091149228ac540869301320f147bd89b725ee1abc33d81da8133079c01a802105062e2c5348a6106f60bfc154833b066e1e544fe8a5b01ea03344dc406d850601ac012800f04f601cc22380b1077e01b480f8099053a089c033909080ef0354402880d0f263f8413882d100ed0266012800f04f601b480f83bf016e00ec053406d806a008405b8025007605a40bf800f000a0144141806b04f601cc22380b11aea0804848804707e2095c07c821900bf04d40554051827201942898098808f028c079403b850601ac012800f04f601cc22380b1016e00142a1803501524d2496a8821206e01448d3817f017201ea012c0b700da14440238049004a032c018cee102d200c48f580ee806300d40108257017603e409980c2804b02dc0248047095e0014141806b006a0efc90081510dd603bc7708b89004a095c0be8719021202ec043803100be1042018c0210816034c11180310076033a02fcf710d4e0bcc139829c805b00b4043404784ce02dc0028035004201240158091008e027c02f910d0079017e01a800500da099c141806b04f601cc22380b1016e01240238091004203e406480f3005617c4288871b00a6407c008816908d21e8c22f8161001a3e6c3dd87bd20ba1f843b481970936017c17f820900010326010809f0056144422b91370f4611b4278803c808f02dc133804901220a0c035827b00e6111c058806d0a2212bc00280350042095c06080f91756031c770814b1712014c0b48011018644dc09981610196033c0238031206a034a036c0b724020244024828300d601b413d8073088e02c400280350042032412b80c101f2147c5d580c71dc2014c0b48011018644dc0998152819300d4010804900564804036828300d609ec03984470162001404f910d007a014c0088479226e196462081e880db480405b80ef00da001405b9201004603bc01a802101f2147c7709189009205a41ca80c302662e4c06540c38f8e0642011c023018102e67b8850d063607e205bc0af02e20f2482f800f028a15040dc409180da038a028c0510122)) (q (ReplayFast.packedGroup 5 0x2c05d8055015e0f0c0ab906b018248f44be81b3094e144405e8169224a031c0e2811108760012005c0350042001e001800100c64a243b787b9001202ac0138253000e032c74880ce80130004001808b00120004031400980aa00d40108003004e04bc03e80c0800f093c00140058dfa48ea001c003000a2dac0018005006e48cc0658255014100160548001000a002402692d50152001a004c00d000a00cc054828300d6002c93980e50072012440980870096002425080b500261f8c10881288017001401980a9050601ac000800b001e021a005c00d000a00444098049001600240ce801387b209ba005c00b01c200fa008c005006602a4141806b0002003a006c005006602a4141806b000203040068041001f111c4109349206e004402782a105e5003605492d5000e094400a4007a4e6003a002c005000d00260008042800f02a43ee800e800b0a0c03580690152111408e8033050601ac05f90fb05e609ec07280050196007496a803507aa10143ee809b0dea028436a801915210016054803500ea4d4a001c0350042000c015804880070024002800700b2038c01e80f300060a0c035803500424434860809f0ec61edc08d809502b20122004c005000e00d4010803d01e6003401480e321821d8c3db8f9b0091001e002803d006a008402a809f26661f0421b800101be129c1ed91cb01e5001600280af01de09ec80f844101e6002406e80130c46001c2c49035042e1082009c005015e002406e80ef01e6016c0a14009800a02bc077827b01e60a0c0358009013e011c0ff8d75023500260008005015e03bc13d901f09ca0024008c2dd2309002601a80ef04f6407c0008079022e038c01080f900a603cc141806b00120044076847926b2192c5c085891fb60fcc003855f1375001622080f300060a0c03592cf1382486408e80ff01de407402a83c3001e001430880dd02320c747e240058a82184406e4001833600040cd80050196009401a8021004e004c10e8091026602143b8905d002e05a40c08257017a03f40604017800a032c009821d0336024409980350042009c042876f0eca09ec9a88f7c8027066c00b81710026005c0b8818102d200d40108027033600140658023012204cc6e380fc802f3b840074005800a005c0549349029a4b1200bc0170003009406e8001000e188c0794005800a48040074017802e087400f815126d2006a00fc0252556015c2a28149003e000401a840913fa020c048825700bd007e00b827b01060004012803500a6025c00f854500ae0524205809104ae017c4fe401f802e054413d8053012e006e0128547000200d406d840b04ae) (q (ReplayFast.packedGroup 1 0x601a80210002018c0848005050601ac02a80af02ee08d406080c70222129c2ed805c800b0024141806b07b2000401a802105be0b6c16c80630156) (ReplayFast.packedGroup 0 0x124022800104ae000a000c08f006a008400080070175)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30833 : (runProg 6 (evenMask 217) (s30833,get4 s30833 0) p30833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h36 h38 h44 h56 h71 h74 h85 h98 h104 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s30833 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3786,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z989,(R Z5152 u36 36),Z989,Z989⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z6702 u118 118),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2850,Z7474,Z2850,Z2850⟩⟩,⟨⟨Z193,Z4160,Z193,Z193⟩,⟨(R Z1196 u85 85),(R Z5761 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2224 44),Z6851,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2977 121),(R Z7643 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z596,Z4604,Z596,Z596⟩,⟨(R u27 Z1400 27),Z6082,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2418,(R Z6989 u118 118),Z2418,Z2418⟩,⟨Z3233,(R (R Z7742 u98 98) u104 104),Z3233,Z3233⟩⟩,⟨⟨(R u71 Z765 71),(R (R Z4862 u8 8) u36 36),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u27 Z1564 27),Z6460,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2616,(R Z7350 u118 118),Z2616,Z2616⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1025,Z5190,Z1025,Z1025⟩,⟨(R u101 Z1896 101),Z6730,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2869 56),Z7506,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z4292,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R (R Z1251 u86 86) u120 120),Z5805,(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R u37 Z2278 37),Z6921,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3074,(R Z7663 u104 104),Z3074,Z3074⟩⟩,⟨⟨(R Z669 u69 69),Z4692,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1447,Z6250,Z1447,Z1447⟩,⟨Z2443,Z7007,Z2443,Z2443⟩,⟨(R u56 Z3269 56),(R (R Z7766 u98 98) u118 118),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z810,(R Z4888 u8 8),Z810,Z810⟩,⟨Z1620,Z6512,Z1620,Z1620⟩,⟨Z2651,Z7384,Z2651,Z2651⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3976 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 (R u21 Z1051 21) 22),Z5401,(R u22 (R u21 Z1051 21) 22),(R u22 (R u21 Z1051 21) 22)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z6794,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨(R u57 Z2923 57),(R Z7527 u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4448,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1348,Z5983,Z1348,Z1348⟩,⟨Z2348,Z6941,Z2348,Z2348⟩,⟨(R u121 Z3138 121),(R Z7691 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z699,(R Z4761 u8 8),Z699,Z699⟩,⟨Z1506,(R Z6310 u98 98),Z1506,Z1506⟩,⟨Z2477,Z7030,Z2477,Z2477⟩,⟨Z3293,(R (R Z7805 u104 104) u118 118),Z3293,Z3293⟩⟩,⟨⟨(R u65 Z866 65),Z5021,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1648,(R Z6550 u98 98),Z1648,Z1648⟩,⟨Z2689,(R Z7424 u98 98),Z2689,Z2689⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4044 u8 8),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u22 Z1110 22),(R Z5665 u36 36),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z2134,Z6828,Z2134,Z2134⟩,⟨(R u121 Z2944 121),Z7557,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z511 74),Z4532,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1383 91),Z6042,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2380,Z6971,Z2380,Z2380⟩,⟨Z3187,Z7722,Z3187,Z3187⟩⟩,⟨⟨(R u74 Z715 74),(R Z4796 u8 8),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1536,Z6358,Z1536,Z1536⟩,⟨Z2554,Z7308,Z2554,Z2554⟩,⟨Z3351,Z7838,Z3351,Z3351⟩⟩,⟨⟨(R Z934 u86 86),Z5085,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6608 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2738 101),Z7443,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3829,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1005,Z5158,Z1005,Z1005⟩,⟨(R (R Z1869 u104 104) u108 108),Z6716,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z2856 u120 120),Z7478,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R Z295 u69 69),Z4188,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u56 Z1210 56),(R Z5772 u36 36),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u44 Z2230 44),(R (R Z6860 u104 104) u118 118),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2981 121),(R Z7648 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z608,Z4628,Z608,Z608⟩,⟨(R u27 Z1404 27),Z6088,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2431,(R (R Z6993 u98 98) u104 104),Z2431,Z2431⟩,⟨Z3240,(R (R Z7746 u98 98) u104 104),Z3240,Z3240⟩⟩,⟨⟨Z777,(R (R Z4867 u8 8) u36 36),Z777,Z777⟩,⟨(R u91 Z1580 91),(R Z6482 u118 118),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2626,(R Z7356 u98 98),Z2626,Z2626⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1029,Z5354,Z1029,Z1029⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6769 u98 98),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u56 Z2873 56),Z7510,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u71 Z382 71),Z4312,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5841,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2304 101),Z6926,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3099 u108 108),Z7674,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z674,Z4724,Z674,Z674⟩,⟨Z1483,(R Z6264 u104 104),Z1483,Z1483⟩,⟨(R u44 Z2447 44),(R Z7012 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R u56 Z3273 56),(R (R Z7773 u104 104) u118 118),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z818,(R Z4901 u8 8),Z818,Z818⟩,⟨Z1630,(R Z6522 u118 118),Z1630,Z1630⟩,⟨(R u56 Z2658 56),(R Z7392 u118 118),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3996 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 (R u21 Z1098 21) 22),(R Z5544 u36 36),(R u22 (R u21 Z1098 21) 22),(R u22 (R u21 Z1098 21) 22)⟩,⟨(R u56 Z2019 56),Z6802,(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u121 Z2932 121),Z7535,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z488 74),Z4468,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u74 Z1352 74),(R Z5990 u98 98),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2355 u38 38),Z6945,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3149 121),(R Z7695 u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u74 Z703 74),(R Z4766 u8 8),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1510,(R Z6317 u104 104),Z1510,Z1510⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7034 u118 118),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3300,(R (R Z7809 u104 104) u118 118),Z3300,Z3300⟩⟩,⟨⟨(R u22 Z894 22),Z5030,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1652,(R (R Z6560 u98 98) u118 118),Z1652,Z1652⟩,⟨(R Z2696 u120 120),Z7429,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3663⟩⟩,⟨⟨⟨Z181,(R Z4084 u36 36),Z181,Z181⟩,⟨(R u22 Z1114 22),(R Z5710 u36 36),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2170,Z6833,Z2170,Z2170⟩,⟨(R u57 Z2948 57),Z7562,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4552,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1388 91),Z6054,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2388,Z6976,Z2388,Z2388⟩,⟨Z3197,Z7726,Z3197,Z3197⟩⟩,⟨⟨Z724,(R Z4818 u8 8),Z724,Z724⟩,⟨Z1545,Z6378,Z1545,Z1545⟩,⟨Z2563,Z7318,Z2563,Z2563⟩,⟨Z3359,(R Z7846 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u27 Z945 27),Z5108,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1765,(R Z6624 u104 104),Z1765,Z1765⟩,⟨(R u56 Z2764 56),(R Z7449 u98 98),(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1013,Z5165,Z1013,Z1013⟩,⟨(R u37 Z1885 37),(R Z6721 u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2861 56),(R Z7483 u118 118),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u71 Z331 71),Z4252,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1219 56),(R Z5777 u36 36),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u44 Z2239 44),(R Z6875 u118 118),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7652 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4648,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1424 91),(R Z6092 u118 118),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2435,(R (R Z6998 u98 98) u118 118),Z2435,Z2435⟩,⟨Z3257,(R Z7757 u98 98),Z3257,Z3257⟩⟩,⟨⟨(R Z799 u8 8),(R Z4875 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1590 91),Z6490,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2639,(R Z7360 u98 98),Z2639,Z2639⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1033,(R Z5379 u36 36),Z1033,Z1033⟩,⟨(R u37 Z1959 37),Z6781,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2878 56),Z7518,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z390,Z4412,Z390,Z390⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5854,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2316 101),Z6930,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3103 u108 108),(R Z7679 u118 118),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z681,(R Z4745 u8 8),Z681,Z681⟩,⟨(R Z1498 u85 85),(R Z6282 u118 118),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2451,Z7022,Z2451,Z2451⟩,⟨(R u56 Z3278 56),(R Z7788 u118 118),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z823,Z4984,Z823,Z823⟩,⟨Z1636,Z6530,Z1636,Z1636⟩,⟨Z2675,(R Z7401 u98 98),Z2675,Z2675⟩,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4008 u8 8),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u22 (R u21 Z1102 21) 22),Z5570,(R u22 (R u21 Z1102 21) 22),(R u22 (R u21 Z1102 21) 22)⟩,⟨(R u121 Z2102 121),(R Z6819 u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2936 121),(R Z7541 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z499 74),Z4492,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u27 Z1364 27),Z6010,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2372,Z6950,Z2372,Z2372⟩,⟨Z3172,Z7704,Z3172,Z3172⟩⟩,⟨⟨Z707,(R Z4775 u8 8),Z707,Z707⟩,⟨(R u22 Z1515 22),Z6326,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u121 Z2516 121),Z7295,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3309,(R Z7813 u104 104),Z3309,Z3309⟩⟩,⟨⟨Z911,Z5041,Z911,Z911⟩,⟨Z1656,(R Z6572 u104 104),Z1656,Z1656⟩,⟨Z2700,Z7433,Z2700,Z2700⟩,Z3689⟩⟩,⟨⟨⟨Z185,Z4100,Z185,Z185⟩,⟨(R Z1173 u7 7),Z5737,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2207,Z6838,Z2207,Z2207⟩,⟨(R u57 Z2952 57),(R Z7633 u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z560,(R Z4568 u36 36),Z560,Z560⟩,⟨(R u91 Z1392 91),(R Z6062 u98 98),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2400,Z6980,Z2400,Z2400⟩,⟨(R Z3206 u118 118),(R Z7731 u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u71 Z752 71),(R (R Z4839 u8 8) u36 36),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R Z1550 u86 86),Z6388,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2582,Z7337,Z2582,Z2582⟩,Z3376⟩,⟨⟨(R u91 Z970 91),Z5129,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1797,Z6666,Z1797,Z1797⟩,⟨Z2806,Z7457,Z2806,Z2806⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1018,Z5176,Z1018,Z1018⟩,⟨(R u101 Z1891 101),Z6726,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2865 56),Z7501,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u71 Z346 71),Z4272,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨Z1244,Z5790,Z1244,Z1244⟩,⟨(R u44 (R Z2247 u36 36) 44),(R Z6882 u118 118),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7658,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z656,Z4672,Z656,Z656⟩,⟨(R u91 Z1428 91),Z6234,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2439,Z7003,Z2439,Z2439⟩,⟨Z3263,(R Z7761 u98 98),Z3263,Z3263⟩⟩,⟨⟨(R Z803 u8 8),(R Z4882 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1597 91),Z6498,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2645,(R Z7372 u104 104),Z2645,Z2645⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1037,Z5388,Z1037,Z1037⟩,⟨(R u37 Z1970 37),Z6787,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2884 56),(R Z7522 u98 98),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R Z405 u104 104),Z4428,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R Z1331 u10 10),Z5966,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2329,(R Z6936 u98 98),Z2329,Z2329⟩,⟨(R u57 Z3116 57),Z7684,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z691,(R Z4756 u8 8),Z691,Z691⟩,⟨(R u22 Z1502 22),Z6294,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2455,Z7026,Z2455,Z2455⟩,⟨(R u56 Z3282 56),Z7793,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z827,(R Z5014 u36 36),Z827,Z827⟩,⟨Z1643,(R (R Z6538 u98 98) u104 104),Z1643,Z1643⟩,⟨Z2682,Z7407,Z2682,Z2682⟩,Z3635⟩⟩,⟨⟨⟨Z141,(R Z4024 u8 8),Z141,Z141⟩,⟨(R u22 Z1106 22),Z5606,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u44 Z2119 44),Z6824,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2940 121),(R Z7545 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z507 74),(R Z4516 u36 36),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1379 91),(R Z6020 u118 118),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2376,Z6955,Z2376,Z2376⟩,⟨Z3180,(R Z7711 u104 104),Z3180,Z3180⟩⟩,⟨⟨Z711,(R Z4782 u8 8),Z711,Z711⟩,⟨Z1527,(R Z6338 u118 118),Z1527,Z1527⟩,⟨Z2537,Z7301,Z2537,Z2537⟩,⟨(R Z3315 u120 120),(R Z7834 u118 118),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R Z930 u86 86),(R Z5078 u36 36),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6590 u118 118),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2714 37),Z7438,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3696⟩⟩,⟨⟨⟨Z189,Z4140,Z189,Z189⟩,⟨Z1183,(R Z5754 u36 36),Z1183,Z1183⟩,⟨(R Z2219 u108 108),(R Z6844 u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2973 121),Z7638,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4588 u36 36),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1396 27),(R Z6070 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2406,(R Z6984 u104 104),Z2406,Z2406⟩,⟨(R Z3210 u118 118),(R Z7736 u98 98),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u71 Z758 71),(R Z4847 u8 8),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u27 Z1554 27),Z6394,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2592 u98 98) u118 118),(R Z7343 u98 98),(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩,Z3446⟩,⟨⟨(R u91 Z979 91),Z5136,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1813,(R Z6690 u118 118),Z1813,Z1813⟩,⟨(R u56 Z2813 56),(R Z7463 u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z995,(R Z5154 u36 36),Z995,Z995⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z6704 u118 118),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R Z2853 u120 120),Z7475,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z247,Z4164,Z247,Z247⟩,⟨Z1201,(R Z5763 u36 36),Z1201,Z1201⟩,⟨(R u44 Z2226 44),(R Z6853 u118 118),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2978 121),(R (R Z7644 u98 98) u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z602 74),Z4616,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1401 27),Z6084,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2427,Z6990,Z2427,Z2427⟩,⟨Z3234,(R (R Z7743 u98 98) u104 104),Z3234,Z3234⟩⟩,⟨⟨(R u71 Z768 71),(R (R Z4863 u8 8) u36 36),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u27 Z1565 27),(R Z6462 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2621,Z7351,Z2621,Z2621⟩,Z3472⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3862,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1026,Z5199,Z1026,Z1026⟩,⟨(R u101 Z1898 101),Z6764,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2870 56),Z7507,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z4296,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R Z1252 u120 120),Z5817,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u37 Z2285 37),(R Z6922 u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3089,(R (R Z7664 u104 104) u118 118),Z3089,Z3089⟩⟩,⟨⟨(R Z670 u69 69),Z4700,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u21 Z1455 21),(R Z6254 u98 98),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2444,Z7008,Z2444,Z2444⟩,⟨Z3270,(R (R Z7767 u98 98) u118 118),Z3270,Z3270⟩⟩,⟨⟨Z814,(R Z4889 u8 8),Z814,Z814⟩,⟨Z1622,Z6514,Z1622,Z1622⟩,⟨(R u56 Z2652 56),(R Z7385 u118 118),(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3980 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5403,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1998 101),Z6795,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2929 57),(R (R Z7528 u98 98) u118 118),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4452,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u74 Z1349 74),Z5984,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2350 u38 38),Z6942,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3142 121),(R Z7692 u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z700,(R Z4762 u8 8),Z700,Z700⟩,⟨Z1507,(R Z6312 u98 98),Z1507,Z1507⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7031 u118 118),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3294,(R Z7806 u104 104),Z3294,Z3294⟩⟩,⟨⟨(R u65 Z872 65),Z5022,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1649,(R Z6554 u98 98),Z1649,Z1649⟩,⟨Z2693,Z7425,Z2693,Z2693⟩,Z3645⟩⟩,⟨⟨⟨Z172,(R Z4048 u8 8),Z172,Z172⟩,⟨(R u22 Z1111 22),Z5675,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u74 Z2150 74),(R Z6829 u98 98),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2945 121),(R Z7558 u118 118),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4536,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1384 91),Z6044,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2381,(R Z6972 u98 98),Z2381,Z2381⟩,⟨Z3188,Z7723,Z3188,Z3188⟩⟩,⟨⟨(R u74 Z716 74),(R Z4797 u8 8),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1538,(R Z6362 u98 98),Z1538,Z1538⟩,⟨Z2557,(R Z7310 u98 98),Z2557,Z2557⟩,⟨Z3352,(R Z7840 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R Z935 u86 86),Z5086,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6616 u104 104),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u101 Z2740 101),(R Z7444 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3830,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1008,Z5159,Z1008,Z1008⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z6717,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R Z2857 u120 120),(R Z7480 u118 118),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z4224,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨(R u22 Z1212 22),(R Z5773 u36 36),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u44 Z2233 44),Z6870,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2982 121),(R (R Z7649 u98 98) u118 118),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4632,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1421 91),(R Z6089 u118 118),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2432,(R Z6995 u98 98),Z2432,Z2432⟩,⟨Z3245,(R (R Z7747 u98 98) u104 104),Z3245,Z3245⟩⟩,⟨⟨Z778,(R Z4869 u8 8),Z778,Z778⟩,⟨(R u91 Z1584 91),(R Z6484 u118 118),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2627,(R Z7357 u98 98),Z2627,Z2627⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1030,(R Z5375 u36 36),Z1030,Z1030⟩,⟨(R u101 Z1940 101),Z6773,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2874 56),(R Z7512 u98 98),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R u71 Z384 71),Z4380,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5845,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2307 101),Z6927,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3100,(R Z7675 u118 118),Z3100,Z3100⟩⟩,⟨⟨Z675,Z4728,Z675,Z675⟩,⟨(R Z1494 u85 85),Z6270,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u44 Z2448 44),(R (R Z7013 u104 104) u118 118),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3274,(R Z7774 u104 104),Z3274,Z3274⟩⟩,⟨⟨Z820,(R Z4902 u8 8),Z820,Z820⟩,⟨Z1632,(R Z6524 u118 118),Z1632,Z1632⟩,⟨(R u56 Z2660 56),(R Z7395 u118 118),(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4000 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 (R u21 Z1099 21) 22),(R Z5545 u36 36),(R u22 (R u21 Z1099 21) 22),(R u22 (R u21 Z1099 21) 22)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6803 u118 118),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2933 121),(R Z7536 u118 118),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z496 74),(R Z4476 u36 36),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u74 Z1353 74),(R Z5992 u98 98),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2367,Z6947,Z2367,Z2367⟩,⟨(R u121 Z3150 121),(R Z7696 u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4767 u8 8),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u22 Z1511 22),(R Z6318 u104 104),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u57 Z2490 57),(R Z7035 u118 118),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3302,(R Z7810 u104 104),Z3302,Z3302⟩⟩,⟨⟨(R u22 Z896 22),Z5033,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1653,(R Z6562 u98 98),Z1653,Z1653⟩,⟨Z2697,Z7430,Z2697,Z2697⟩,Z3665⟩⟩,⟨⟨⟨Z182,Z4088,Z182,Z182⟩,⟨(R u22 Z1115 22),(R Z5716 u36 36),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u44 Z2172 44),Z6835,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 Z2949 57),Z7563,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4556 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1389 91),Z6056,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2389,Z6977,Z2389,Z2389⟩,⟨Z3200,(R Z7727 u118 118),Z3200,Z3200⟩⟩,⟨⟨Z728,(R Z4823 u8 8),Z728,Z728⟩,⟨(R Z1547 u86 86),Z6385,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2564,(R Z7333 u98 98),Z2564,Z2564⟩,⟨Z3372,(R Z7849 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u27 Z954 27),Z5112,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1786 u36 36),Z6660,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u56 (R u22 Z2766 22) 56),(R (R Z7450 u98 98) u118 118),(R u56 (R u22 Z2766 22) 56),(R u56 (R u22 Z2766 22) 56)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1014,Z5171,Z1014,Z1014⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6722,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u56 Z2862 56),Z7484,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u71 Z334 71),Z4260,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1232,(R Z5780 u36 36),Z1232,Z1232⟩,⟨(R u44 Z2242 44),Z6876,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7654,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4652,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1425 91),Z6094,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2436 44),(R Z6999 u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3259,(R Z7758 u98 98),Z3259,Z3259⟩⟩,⟨⟨Z800,(R Z4876 u8 8),Z800,Z800⟩,⟨(R u91 Z1591 91),Z6492,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2641,(R Z7362 u104 104),Z2641,Z2641⟩,Z3536⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3877,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1034,Z5382,Z1034,Z1034⟩,⟨(R u37 Z1960 37),Z6782,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2879 56),(R Z7519 u118 118),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z391,Z4416,Z391,Z391⟩,⟨Z1307,Z5872,Z1307,Z1307⟩,⟨(R u101 Z2317 101),Z6932,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3105,Z7680,Z3105,Z3105⟩⟩,⟨⟨Z685,(R Z4751 u8 8),Z685,Z685⟩,⟨(R Z1499 u85 85),(R Z6284 u118 118),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2452 44),Z7023,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R u56 Z3279 56),Z7789,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z824,Z4995,Z824,Z824⟩,⟨Z1640,Z6532,Z1640,Z1640⟩,⟨Z2676,Z7402,Z2676,Z2676⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4012 u8 8) u36 36),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u22 (R u21 Z1103 21) 22),Z5587,(R u22 (R u21 Z1103 21) 22),(R u22 (R u21 Z1103 21) 22)⟩,⟨(R u121 Z2106 121),Z6820,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2937 121),(R Z7542 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4504,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1371 27),(R Z6017 u118 118),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2373,(R Z6951 u104 104),Z2373,Z2373⟩,⟨Z3175,(R Z7706 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u74 Z708 74),(R Z4776 u8 8),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1516,Z6328,Z1516,Z1516⟩,⟨(R u121 Z2523 121),Z7296,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R Z3311 u120 120),(R (R Z7815 u104 104) u118 118),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z918,Z5065,Z918,Z918⟩,⟨Z1657,Z6578,Z1657,Z1657⟩,⟨(R u37 Z2703 37),(R Z7434 u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3690⟩⟩,⟨⟨⟨Z186,Z4104,Z186,Z186⟩,⟨(R u71 Z1180 71),Z5750,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2211,(R Z6839 u98 98),Z2211,Z2211⟩,⟨(R u57 Z2953 57),Z7634,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z565,(R Z4572 u36 36),Z565,Z565⟩,⟨(R u91 Z1393 91),(R Z6064 u98 98),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2401,Z6981,Z2401,Z2401⟩,⟨Z3207,Z7732,Z3207,Z3207⟩⟩,⟨⟨Z753,(R Z4840 u8 8),Z753,Z753⟩,⟨(R Z1551 u86 86),(R Z6389 u118 118),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R (R Z2588 u98 98) u118 118),Z7338,(R (R Z2588 u98 98) u118 118),(R (R Z2588 u98 98) u118 118)⟩,Z3380⟩,⟨⟨(R u91 Z971 91),Z5131,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1799,(R Z6678 u118 118),Z1799,Z1799⟩,⟨(R u56 Z2807 56),(R Z7458 u118 118),(R u56 Z2807 56),(R u56 Z2807 56)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1019,Z5177,Z1019,Z1019⟩,⟨(R u101 Z1892 101),Z6727,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2866 56),(R Z7502 u98 98),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),(R Z4276 u36 36),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R Z1248 u86 86),Z5793,(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6917,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7659,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4676,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1429 91),Z6236,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2440 44),Z7004,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3264,(R Z7762 u98 98),Z3264,Z3264⟩⟩,⟨⟨Z804,(R Z4883 u8 8),Z804,Z804⟩,⟨(R u91 Z1598 91),(R Z6502 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2646,(R (R Z7374 u104 104) u118 118),Z2646,Z2646⟩,Z3566⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3882,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1039,Z5390,Z1039,Z1039⟩,⟨(R u37 Z1972 37),Z6788,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2885 56),(R (R Z7523 u98 98) u104 104),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z406,(R Z4432 u36 36),Z406,Z406⟩,⟨Z1344,Z5970,Z1344,Z1344⟩,⟨Z2341,Z6937,Z2341,Z2341⟩,⟨(R u57 Z3118 57),(R Z7685 u118 118),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z4758 u8 8) u36 36),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1503,Z6302,Z1503,Z1503⟩,⟨Z2464,Z7027,Z2464,Z2464⟩,⟨Z3283,(R Z7794 u118 118),Z3283,Z3283⟩⟩,⟨⟨Z828,(R Z5015 u36 36),Z828,Z828⟩,⟨Z1645,(R (R Z6540 u98 98) u104 104),Z1645,Z1645⟩,⟨Z2683,(R Z7408 u118 118),Z2683,Z2683⟩,Z3637⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4028 u8 8),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u22 Z1107 22),(R Z5610 u36 36),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u44 Z2128 44),Z6825,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2941 121),Z7553,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z508 74),Z4520,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1380 91),Z6022,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2377,(R Z6956 u118 118),Z2377,Z2377⟩,⟨Z3181,Z7719,Z3181,Z3181⟩⟩,⟨⟨Z712,(R Z4783 u8 8),Z712,Z712⟩,⟨Z1529,(R Z6340 u118 118),Z1529,Z1529⟩,⟨Z2541,Z7303,Z2541,Z2541⟩,⟨(R Z3316 u120 120),Z7835,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R Z931 u86 86),Z5079,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6592 u118 118),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7440,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3725⟩⟩,⟨⟨⟨Z190,Z4148,Z190,Z190⟩,⟨(R u71 Z1184 71),(R Z5755 u36 36),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R Z2220 u108 108),(R (R Z6845 u98 98) u118 118),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2974 121),(R Z7640 u118 118),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u44 Z585 44),Z4592,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u27 Z1397 27),(R Z6072 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2407,Z6986,Z2407,Z2407⟩,⟨Z3211,(R Z7737 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z759 71),(R Z4848 u8 8),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u27 Z1558 27),Z6396,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z7345 u104 104),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3449⟩,⟨⟨(R u91 Z980 91),(R Z5148 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1814,(R Z6692 u118 118),Z1814,Z1814⟩,⟨(R u56 Z2815 56),(R (R Z7465 u104 104) u118 118),(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3826,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1001,(R Z5155 u36 36),Z1001,Z1001⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z6708 u118 118),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R Z2854 u120 120),(R Z7476 u118 118),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4180,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u22 Z1202 22),(R Z5765 u36 36),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u44 Z2227 44),Z6854,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2979 121),(R Z7646 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z603 74),Z4620,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1402 27),Z6085,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2429,Z6991,Z2429,Z2429⟩,⟨Z3236,(R (R Z7744 u98 98) u104 104),Z3236,Z3236⟩⟩,⟨⟨(R u71 Z770 71),(R (R Z4865 u8 8) u36 36),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u27 Z1571 27),Z6470,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2623,Z7352,Z2623,Z2623⟩,Z3475⟩⟩,⟨⟨⟨Z35,Z3864,Z35,Z35⟩,⟨Z1027,(R Z5276 u36 36),Z1027,Z1027⟩,⟨(R u101 Z1899 101),Z6767,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2871 56),Z7508,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u71 Z380 71),Z4304,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R (R Z1253 u86 86) u120 120),Z5820,(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R u37 Z2290 37),Z6923,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3093,(R Z7665 u104 104),Z3093,Z3093⟩⟩,⟨⟨Z671,Z4704,Z671,Z671⟩,⟨Z1470,(R Z6256 u98 98),Z1470,Z1470⟩,⟨Z2445,(R Z7010 u104 104),Z2445,Z2445⟩,⟨Z3271,(R Z7770 u104 104),Z3271,Z3271⟩⟩,⟨⟨Z815,(R Z4891 u8 8),Z815,Z815⟩,⟨Z1628,Z6516,Z1628,Z1628⟩,⟨(R u56 Z2654 56),(R Z7389 u118 118),(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3984 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 (R u21 Z1096 21) 22),Z5405,(R u22 (R u21 Z1096 21) 22),(R u22 (R u21 Z1096 21) 22)⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z6796 u98 98),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨(R u121 Z2930 121),(R Z7529 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4460,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u74 Z1350 74),Z5986,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2351 u38 38),(R Z6943 u118 118),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3143 121),(R Z7693 u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z701,(R Z4763 u8 8),Z701,Z701⟩,⟨(R u22 Z1508 22),Z6314,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R Z2485 u104 104),Z7032,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3296,(R Z7807 u104 104),Z3296,Z3296⟩⟩,⟨⟨(R Z878 u85 85),Z5026,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1650,(R Z6556 u98 98),Z1650,Z1650⟩,⟨(R Z2694 u120 120),(R Z7426 u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3647⟩⟩,⟨⟨⟨Z175,Z4052,Z175,Z175⟩,⟨(R u22 Z1112 22),Z5677,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u74 Z2162 74),Z6830,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2946,Z7559,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z548 91),Z4544,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1385 91),Z6046,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2382,Z6973,Z2382,Z2382⟩,⟨Z3194,(R Z7724 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z717,(R Z4814 u8 8),Z717,Z717⟩,⟨Z1539,(R Z6364 u98 98),Z1539,Z1539⟩,⟨Z2560,Z7316,Z2560,Z2560⟩,⟨Z3353,(R Z7841 u118 118),Z3353,Z3353⟩⟩,⟨⟨Z936,Z5103,Z936,Z936⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6618 u104 104) u118 118),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2748 u85 85) u118 118),(R (R Z7445 u98 98) u104 104),(R (R Z2748 u85 85) u118 118),(R (R Z2748 u85 85) u118 118)⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3832,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1011,Z5162,Z1011,Z1011⟩,⟨(R u37 Z1879 37),Z6719,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2858,Z7481,Z2858,Z2858⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z4228,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨(R u56 (R u22 Z1214 22) 56),(R Z5774 u36 36),(R u56 (R u22 Z1214 22) 56),(R u56 (R u22 Z1214 22) 56)⟩,⟨(R u44 Z2235 44),(R Z6871 u118 118),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7650 u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z621,Z4640,Z621,Z621⟩,⟨(R u91 Z1422 91),(R Z6090 u118 118),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2433,(R Z6996 u98 98),Z2433,Z2433⟩,⟨Z3246,(R Z7755 u98 98),Z3246,Z3246⟩⟩,⟨⟨Z793,(R Z4870 u8 8),Z793,Z793⟩,⟨(R u91 Z1585 91),Z6486,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2630,(R Z7358 u98 98),Z2630,Z2630⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1031,(R Z5376 u36 36),Z1031,Z1031⟩,⟨(R (R (R Z1957 u98 98) u104 104) u118 118),(R Z6776 u118 118),(R (R (R Z1957 u98 98) u104 104) u118 118),(R (R (R Z1957 u98 98) u104 104) u118 118)⟩,⟨(R u56 Z2875 56),(R Z7514 u104 104),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u71 Z385 71),(R Z4384 u36 36),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5850,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2310 101),Z6928,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3101 u108 108),Z7676,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z679,Z4732,Z679,Z679⟩,⟨(R Z1495 u85 85),Z6276,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2449,(R Z7014 u104 104),Z2449,Z2449⟩,⟨(R u56 Z3275 56),(R Z7775 u104 104),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z821,Z4914,Z821,Z821⟩,⟨Z1634,Z6526,Z1634,Z1634⟩,⟨Z2662,(R Z7396 u118 118),Z2662,Z2662⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4003 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 (R u21 Z1100 21) 22),(R Z5550 u36 36),(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,⟨(R u57 Z2067 57),Z6804,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2934 121),Z7537,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z497 74),Z4480,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1355,Z5994,Z1355,Z1355⟩,⟨Z2368,Z6948,Z2368,Z2368⟩,⟨Z3155,(R Z7697 u104 104),Z3155,Z3155⟩⟩,⟨⟨Z705,(R Z4768 u8 8),Z705,Z705⟩,⟨Z1512,(R Z6319 u104 104),Z1512,Z1512⟩,⟨(R u57 Z2493 57),Z7036,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3303,(R Z7811 u104 104),Z3303,Z3303⟩⟩,⟨⟨Z898,Z5039,Z898,Z898⟩,⟨Z1654,(R Z6564 u98 98),Z1654,Z1654⟩,⟨(R Z2698 u120 120),(R Z7431 u118 118),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3666⟩⟩,⟨⟨⟨Z183,Z4092,Z183,Z183⟩,⟨Z1148,Z5735,Z1148,Z1148⟩,⟨(R u44 Z2175 44),(R Z6836 u118 118),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2950 57),(R Z7564 u118 118),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4560 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1390 91),Z6058,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2392,Z6978,Z2392,Z2392⟩,⟨Z3203,Z7729,Z3203,Z3203⟩⟩,⟨⟨Z734,(R Z4824 u8 8),Z734,Z734⟩,⟨(R Z1548 u86 86),Z6386,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2567,Z7334,Z2567,Z2567⟩,Z3373⟩,⟨⟨(R u91 Z964 91),Z5113,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1787 u36 36),(R Z6662 u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u56 (R u22 Z2768 22) 56),(R Z7451 u98 98),(R u56 (R u22 Z2768 22) 56),(R u56 (R u22 Z2768 22) 56)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3839,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1015,Z5172,Z1015,Z1015⟩,⟨(R u101 Z1889 101),(R Z6723 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 Z2863 56),(R Z7486 u118 118),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u71 Z335 71),Z4264,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨Z1233,(R Z5787 u36 36),Z1233,Z1233⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z6878 u118 118),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7655,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4664,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1426 91),Z6096,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2437,(R Z7000 u98 98),Z2437,Z2437⟩,⟨Z3260,(R Z7759 u98 98),Z3260,Z3260⟩⟩,⟨⟨(R Z801 u8 8),(R Z4877 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1592 91),(R Z6494 u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2642,(R Z7367 u118 118),Z2642,Z2642⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1035,Z5383,Z1035,Z1035⟩,⟨(R u37 Z1961 37),(R Z6783 u98 98),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2880 56),Z7520,(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨Z393,Z4420,Z393,Z393⟩,⟨Z1329,Z5954,Z1329,Z1329⟩,⟨(R u101 Z2320 101),Z6934,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3106 57),(R Z7682 u118 118),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z686,(R Z4752 u8 8),Z686,Z686⟩,⟨Z1500,Z6286,Z1500,Z1500⟩,⟨(R u44 Z2453 44),(R Z7024 u118 118),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3280,(R Z7791 u118 118),Z3280,Z3280⟩⟩,⟨⟨Z825,Z5005,Z825,Z825⟩,⟨Z1641,(R Z6534 u98 98),Z1641,Z1641⟩,⟨Z2677,(R Z7403 u104 104),Z2677,Z2677⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4016 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 (R u21 Z1104 21) 22),Z5591,(R u22 (R u21 Z1104 21) 22),(R u22 (R u21 Z1104 21) 22)⟩,⟨Z2112,(R Z6821 u104 104),Z2112,Z2112⟩,⟨(R u121 Z2938 121),(R (R Z7543 u104 104) u118 118),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4508,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1377 27),(R Z6018 u118 118),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2374,Z6953,Z2374,Z2374⟩,⟨Z3178,(R Z7707 u104 104),Z3178,Z3178⟩⟩,⟨⟨(R u74 Z709 74),(R Z4777 u8 8),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u22 Z1518 22),Z6334,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u121 Z2525 121),(R Z7297 u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3312 u120 120),(R (R Z7816 u104 104) u118 118),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z924,Z5066,Z924,Z924⟩,⟨Z1658,Z6580,Z1658,Z1658⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7435,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3691⟩⟩,⟨⟨⟨Z187,Z4112,Z187,Z187⟩,⟨Z1181,Z5751,Z1181,Z1181⟩,⟨Z2214,(R (R Z6840 u98 98) u104 104),Z2214,Z2214⟩,⟨(R u57 Z2954 57),(R Z7635 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4580 u36 36),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1394,Z6066,Z1394,Z1394⟩,⟨Z2403,(R Z6982 u98 98),Z2403,Z2403⟩,⟨(R Z3208 u118 118),(R (R Z7733 u98 98) u104 104),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z754,(R Z4842 u8 8),Z754,Z754⟩,⟨(R Z1552 u86 86),(R Z6390 u118 118),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R (R Z2590 u98 98) u118 118),(R Z7340 u118 118),(R (R Z2590 u98 98) u118 118),(R (R Z2590 u98 98) u118 118)⟩,Z3441⟩,⟨⟨(R u91 Z973 91),Z5132,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1801,(R Z6680 u118 118),Z1801,Z1801⟩,⟨(R u56 Z2808 56),Z7459,(R u56 Z2808 56),(R u56 Z2808 56)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3859,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1021,Z5181,Z1021,Z1021⟩,⟨(R u101 Z1894 101),(R Z6728 u118 118),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2867 56),Z7503,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z4284,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R (R Z1249 u86 86) u120 120),Z5796,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6918,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z3052,(R Z7661 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R Z666 u69 69),Z4684,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1430 91),Z6238,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2441 44),Z7005,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3265,(R (R Z7763 u98 98) u118 118),Z3265,Z3265⟩⟩,⟨⟨Z807,(R Z4886 u8 8),Z807,Z807⟩,⟨Z1606,(R Z6504 u104 104),Z1606,Z1606⟩,⟨Z2647,(R Z7375 u104 104),Z2647,Z2647⟩,Z3568⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨Z1040,Z5394,Z1040,Z1040⟩,⟨(R u101 Z1995 101),(R Z6790 u118 118),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2915 57),(R Z7525 u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4440,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u74 Z1345 74),Z5981,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2342,(R Z6938 u104 104),Z2342,Z2342⟩,⟨(R u121 Z3132 121),(R Z7686 u118 118),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z696 u10 10),(R Z4759 u8 8),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1504,Z6304,Z1504,Z1504⟩,⟨Z2465,(R Z7028 u118 118),Z2465,Z2465⟩,⟨(R u56 Z3284 56),(R Z7795 u118 118),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z829,(R Z5018 u36 36),Z829,Z829⟩,⟨Z1646,(R Z6546 u98 98),Z1646,Z1646⟩,⟨Z2687,Z7409,Z2687,Z2687⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4032 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u22 Z1108 22),(R Z5616 u36 36),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u44 Z2129 44),(R Z6826 u118 118),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2942 121),(R Z7554 u118 118),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z509 74),Z4524,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1381 91),Z6038,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2378,Z6957,Z2378,Z2378⟩,⟨Z3182,(R Z7720 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z713,(R Z4787 u8 8),Z713,Z713⟩,⟨Z1530,Z6342,Z1530,Z1530⟩,⟨Z2551,(R Z7304 u118 118),Z2551,Z2551⟩,⟨Z3339,Z7836,Z3339,Z3339⟩⟩,⟨⟨(R Z932 u86 86),Z5081,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6594,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7441 u118 118),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3726⟩⟩,⟨⟨⟨Z191,(R Z4152 u36 36),Z191,Z191⟩,⟨(R u71 Z1193 71),(R Z5759 u36 36),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R Z2221 u108 108),(R Z6846 u98 98),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2975 121),Z7641,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z592 74),Z4596,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1398 27),Z6078,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2414,Z6987,Z2414,Z2414⟩,⟨Z3219,(R (R Z7738 u98 98) u118 118),Z3219,Z3219⟩⟩,⟨⟨(R u71 Z761 71),(R (R Z4860 u8 8) u36 36),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u27 Z1559 27),(R Z6454 u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2594,Z7347,Z2594,Z2594⟩,Z3458⟩,⟨⟨(R u91 Z982 91),(R Z5150 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1817,Z6696,Z1817,Z1817⟩,⟨Z2824,(R Z7466 u104 104),Z2824,Z2824⟩,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3828,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1003,(R Z5156 u36 36),Z1003,Z1003⟩,⟨(R (R Z1868 u98 98) u108 108),Z6715,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2855 u120 120),Z7477,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z4184,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R u56 Z1208 56),(R Z5771 u36 36),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u44 Z2229 44),(R Z6857 u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2980 121),(R Z7647 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4624,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1403 27),Z6087,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2430,(R Z6992 u98 98),Z2430,Z2430⟩,⟨Z3239,(R (R (R Z7745 u98 98) u104 104) u118 118),Z3239,Z3239⟩⟩,⟨⟨Z773,(R (R Z4866 u8 8) u36 36),Z773,Z773⟩,⟨(R u27 Z1572 27),Z6480,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2624,(R (R Z7354 u98 98) u104 104),Z2624,Z2624⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1028,Z5282,Z1028,Z1028⟩,⟨(R u101 Z1901 101),Z6768,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2872 56),(R Z7509 u118 118),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R u71 Z381 71),Z4308,(R u71 Z381 71),(R u71 Z381 71)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5825,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2291 37),(R Z6924 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3096,Z7673,Z3096,Z3096⟩⟩,⟨⟨Z673,Z4708,Z673,Z673⟩,⟨Z1476,Z6258,Z1476,Z1476⟩,⟨(R u44 Z2446 44),(R Z7011 u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u56 Z3272 56),(R Z7771 u104 104),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z817,(R Z4895 u8 8),Z817,Z817⟩,⟨Z1629,Z6520,Z1629,Z1629⟩,⟨Z2656,Z7390,Z2656,Z2656⟩,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3988 u8 8),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u22 (R u21 Z1097 21) 22),Z5409,(R u22 (R u21 Z1097 21) 22),(R u22 (R u21 Z1097 21) 22)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z6800,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨(R u121 Z2931 121),(R Z7531 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z486 74),Z4464,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1351,Z5988,Z1351,Z1351⟩,⟨(R Z2353 u38 38),Z6944,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3144 121),(R (R Z7694 u98 98) u118 118),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4765 u8 8),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u22 Z1509 22),Z6316,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7033,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3297,(R Z7808 u104 104),Z3297,Z3297⟩⟩,⟨⟨Z883,Z5029,Z883,Z883⟩,⟨Z1651,(R (R Z6558 u98 98) u118 118),Z1651,Z1651⟩,⟨(R Z2695 u120 120),Z7428,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3661⟩⟩,⟨⟨⟨Z176,Z4080,Z176,Z176⟩,⟨(R u22 Z1113 22),Z5696,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6831 u104 104),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2947 57),(R Z7561 u118 118),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4548,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1387 91),Z6048,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2383,(R Z6974 u104 104),Z2383,Z2383⟩,⟨Z3196,Z7725,Z3196,Z3196⟩⟩,⟨⟨Z721,(R (R Z4816 u8 8) u36 36),Z721,Z721⟩,⟨Z1542,(R Z6370 u104 104),Z1542,Z1542⟩,⟨Z2562,(R Z7317 u118 118),Z2562,Z2562⟩,⟨Z3355,(R Z7843 u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u27 Z941 27),(R Z5105 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6620 u104 104) u118 118),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u56 Z2755 56),(R Z7447 u98 98),(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1012,Z5163,Z1012,Z1012⟩,⟨(R u37 Z1880 37),Z6720,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2860 56),Z7482,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z4244,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R u56 (R u22 Z1216 22) 56),(R Z5776 u36 36),(R u56 (R u22 Z1216 22) 56),(R u56 (R u22 Z1216 22) 56)⟩,⟨(R u44 Z2236 44),Z6872,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7651 u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z634,Z4644,Z634,Z634⟩,⟨(R u91 Z1423 91),(R Z6091 u118 118),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2434,(R Z6997 u98 98),Z2434,Z2434⟩,⟨Z3251,(R (R Z7756 u98 98) u118 118),Z3251,Z3251⟩⟩,⟨⟨Z796,(R Z4874 u8 8),Z796,Z796⟩,⟨(R u91 Z1586 91),Z6488,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2632,(R (R Z7359 u98 98) u118 118),Z2632,Z2632⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1032,(R Z5377 u36 36),Z1032,Z1032⟩,⟨Z1958,Z6777,Z1958,Z1958⟩,⟨(R u56 Z2876 56),Z7517,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R u71 Z387 71),Z4404,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5851,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2311 101),(R Z6929 u118 118),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3102 u108 108),Z7677,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z680,(R Z4744 u8 8),Z680,Z680⟩,⟨Z1496,Z6280,Z1496,Z1496⟩,⟨Z2450,(R Z7015 u104 104),Z2450,Z2450⟩,⟨Z3277,(R Z7784 u118 118),Z3277,Z3277⟩⟩,⟨⟨Z822,Z4972,Z822,Z822⟩,⟨Z1635,Z6528,Z1635,Z1635⟩,⟨(R u56 Z2665 56),Z7399,(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4004 u8 8),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u22 (R u21 Z1101 21) 22),Z5569,(R u22 (R u21 Z1101 21) 22),(R u22 (R u21 Z1101 21) 22)⟩,⟨(R u121 Z2093 121),Z6818,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2935 121),(R Z7540 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z498 74),Z4488,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1363 27),Z6006,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2371,(R Z6949 u98 98),Z2371,Z2371⟩,⟨Z3158,(R Z7702 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z706,(R Z4770 u8 8),Z706,Z706⟩,⟨Z1513,(R Z6320 u104 104),Z1513,Z1513⟩,⟨(R u57 Z2499 57),Z7293,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3306,(R (R Z7812 u104 104) u118 118),Z3306,Z3306⟩⟩,⟨⟨(R u22 Z901 22),Z5040,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1655,(R Z6566 u98 98),Z1655,Z1655⟩,⟨(R Z2699 u120 120),Z7432,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3670⟩⟩,⟨⟨⟨Z184,Z4096,Z184,Z184⟩,⟨(R u21 Z1149 21),Z5736,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u44 Z2179 44),Z6837,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 Z2951 57),(R Z7565 u118 118),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4564 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1391 91),Z6060,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2395,(R Z6979 u118 118),Z2395,Z2395⟩,⟨(R Z3205 u118 118),(R Z7730 u118 118),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z740,(R Z4838 u8 8),Z740,Z740⟩,⟨Z1549,Z6387,Z1549,Z1549⟩,⟨Z2571,(R Z7335 u104 104),Z2571,Z2571⟩,Z3375⟩,⟨⟨(R u91 Z967 91),(R Z5128 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1788 u36 36),(R Z6664 u118 118),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u22 Z2771 22),(R Z7452 u98 98),(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1016,Z5175,Z1016,Z1016⟩,⟨(R u101 Z1890 101),Z6725,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2864 56),(R Z7487 u118 118),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u71 Z345 71),Z4268,(R u71 Z345 71),(R u71 Z345 71)⟩,⟨Z1235,Z5789,Z1235,Z1235⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6881 u118 118),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7657 u118 118),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z647,Z4668,Z647,Z647⟩,⟨(R u91 Z1427 91),Z6100,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2438,(R Z7001 u104 104),Z2438,Z2438⟩,⟨Z3262,(R (R Z7760 u98 98) u118 118),Z3262,Z3262⟩⟩,⟨⟨(R Z802 u8 8),(R Z4878 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1596 91),(R Z6496 u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2644,(R Z7371 u104 104),Z2644,Z2644⟩,Z3540⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3880,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1036,Z5387,Z1036,Z1036⟩,⟨(R u37 Z1969 37),(R Z6785 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2881 56),Z7521,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z396,Z4424,Z396,Z396⟩,⟨(R Z1330 u10 10),Z5956,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2322 101),Z6935,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3112 57),Z7683,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z687,(R Z4754 u8 8),Z687,Z687⟩,⟨Z1501,Z6288,Z1501,Z1501⟩,⟨(R u44 Z2454 44),Z7025,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R u56 Z3281 56),Z7792,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨Z826,(R Z5013 u36 36),Z826,Z826⟩,⟨Z1642,(R Z6536 u98 98),Z1642,Z1642⟩,⟨Z2681,Z7405,Z2681,Z2681⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4020 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 (R u21 Z1105 21) 22),Z5596,(R u22 (R u21 Z1105 21) 22),(R u22 (R u21 Z1105 21) 22)⟩,⟨Z2117,Z6823,Z2117,Z2117⟩,⟨(R u121 Z2939 121),(R Z7544 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z506 74),Z4512,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1378 91),(R Z6019 u118 118),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2375,Z6954,Z2375,Z2375⟩,⟨Z3179,(R (R Z7709 u104 104) u118 118),Z3179,Z3179⟩⟩,⟨⟨(R u74 Z710 74),(R Z4781 u8 8),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u22 Z1520 22),Z6336,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u121 Z2529 121),(R Z7299 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3314 u120 120),(R Z7817 u104 104),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z929,Z5072,Z929,Z929⟩,⟨Z1659,Z6582,Z1659,Z1659⟩,⟨(R u37 Z2712 37),(R Z7436 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3692⟩⟩,⟨⟨⟨Z188,Z4116,Z188,Z188⟩,⟨(R u71 Z1182 71),Z5752,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R Z2217 u108 108),(R Z6843 u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2956 57),Z7637,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z582,(R Z4584 u36 36),Z582,Z582⟩,⟨(R u27 Z1395 27),Z6068,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2404,Z6983,Z2404,Z2404⟩,⟨(R Z3209 u118 118),(R Z7735 u98 98),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u71 Z755 71),(R Z4846 u8 8),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1553,(R Z6392 u118 118),Z1553,Z1553⟩,⟨(R Z2591 u98 98),Z7341,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3443⟩,⟨⟨(R u91 Z977 91),Z5135,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1811,Z6684,Z1811,Z1811⟩,⟨(R u56 Z2811 56),(R Z7462 u104 104),(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1022,Z5184,Z1022,Z1022⟩,⟨(R u101 Z1895 101),Z6729,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2868 56),(R Z7504 u104 104),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z4288,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R (R Z1250 u86 86) u120 120),Z5799,(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨Z2276,Z6920,Z2276,Z2276⟩,⟨(R u44 Z3069 44),(R Z7662 u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R Z668 u69 69),Z4688,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1446,Z6248,Z1446,Z1446⟩,⟨(R u44 Z2442 44),(R Z7006 u118 118),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u56 Z3266 56),(R Z7764 u98 98),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z809,(R Z4887 u8 8),Z809,Z809⟩,⟨Z1609,Z6510,Z1609,Z1609⟩,⟨(R u56 Z2648 56),Z7383,(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3884,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u22 (R u21 Z1044 21) 22),Z5400,(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R u101 Z1996 101),Z6791,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2916 57),(R Z7526 u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4444,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u74 Z1347 74),Z5982,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2345,Z6940,Z2345,Z2345⟩,⟨(R u121 Z3136 121),(R (R Z7689 u98 98) u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u74 Z698 74),(R Z4760 u8 8),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u22 Z1505 22),Z6308,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2471,Z7029,Z2471,Z2471⟩,⟨Z3291,(R Z7803 u104 104),Z3291,Z3291⟩⟩,⟨⟨(R u65 Z859 65),(R Z5020 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1647,(R Z6548 u98 98),Z1647,Z1647⟩,⟨Z2688,Z7423,Z2688,Z2688⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4040 u8 8),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u22 Z1109 22),Z5661,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u44 Z2131 44),Z6827,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2943 121),Z7555,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z510 74),Z4528,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1382 91),Z6040,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2379,Z6958,Z2379,Z2379⟩,⟨Z3184,Z7721,Z3184,Z3184⟩⟩,⟨⟨(R u74 Z714 74),(R Z4794 u8 8),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1533,Z6354,Z1533,Z1533⟩,⟨Z2553,Z7305,Z2553,Z2553⟩,⟨Z3341,(R Z7837 u118 118),Z3341,Z3341⟩⟩,⟨⟨Z933,Z5083,Z933,Z933⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6596,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7442,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3727⟩⟩,⟨⟨⟨Z192,Z4156,Z192,Z192⟩,⟨(R u71 Z1194 71),(R Z5760 u36 36),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2222,Z6850,Z2222,Z2222⟩,⟨(R u121 Z2976 121),Z7642,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z593 74),Z4600,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1399 27),Z6080,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2415,Z6988,Z2415,Z2415⟩,⟨Z3231,(R Z7739 u98 98),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z764 71),(R (R Z4861 u8 8) u36 36),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u27 Z1560 27),(R Z6456 u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2600,Z7349,Z2600,Z2600⟩,Z3469⟩,⟨⟨Z985,(R Z5151 u36 36),Z985,Z985⟩,⟨Z1854,Z6700,Z1854,Z1854⟩,⟨Z2845,(R Z7467 u104 104),Z2845,Z2845⟩,Z3784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30833 ok30833)
