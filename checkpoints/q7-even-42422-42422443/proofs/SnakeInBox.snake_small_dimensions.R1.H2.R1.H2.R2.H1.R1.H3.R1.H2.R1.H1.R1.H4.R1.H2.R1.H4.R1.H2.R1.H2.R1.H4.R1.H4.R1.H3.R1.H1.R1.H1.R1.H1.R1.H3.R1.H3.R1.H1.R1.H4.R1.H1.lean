import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s30693 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 102266661453876) (lf 1351717) (lf 1351717)) (node (lf 106115557105825) (lf 1008923977697722454) (lf 106115557105825) (lf 106115557105825)) (node (lf 16712016073) (lf 130852219371546) (lf 16712016073) (lf 16712016073))) (node (node (lf 756688309476966532) (lf 13087801408) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 33538393350181) (lf 1008916277895102488) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449862223) (lf 96766150443016) (lf 7449862223) (lf 7449862223)) (node (lf 2105521) (lf 9445804910420125663264) (lf 2105521) (lf 2105521))) (node (node (lf 14429642899) (lf 1135014320561684532) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447589) (lf 8265105201110486532124) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810525) (lf 6493974566855176880140) (lf 1810525) (lf 1810525)) (node (lf 141304224522429) (lf 140750642741316) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 18144022454287) (lf 136349643374616) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570745373) (lf 9297969755648862617644) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101304993) (lf 8707908114877520871436) (lf 15101304993) (lf 15101304993)) (node (lf 3260681) (lf 9445732872617296904260) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3342687) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 139650862661696) (lf 125906229436549) (lf 125906229436549)) (node (lf 1859779) (lf 9150593984532266614870) (lf 1859779) (lf 1859779)) (node (lf 68726792478821) (lf 6493992592248802672672) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 774704907278172292) (lf 17047249022) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130304812884133) (lf 900812294920142876) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430150867) (lf 8781442887394336833544) (lf 14430150867) (lf 14430150867)) (node (lf 8389566517) (lf 8781442902787499622436) (lf 8389566517) (lf 8389566517))) (node (node (lf 828750302635278472) (lf 123158725681248) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515577) (lf 7822194193255813709854) (lf 1515577) (lf 1515577)) (node (lf 139103322218709) (lf 8707601870102859120652) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304358756543) (lf 129757942218856) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 87421577519247) (lf 138548935098396) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472861) (lf 1117002670294368300) (lf 139101174472861) (lf 139101174472861)) (node (lf 59930430971941) (lf 8191147080333092323342) (lf 59930430971941) (lf 59930430971941)) (node (lf 3195163) (lf 140753327095916) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122437) (lf 3342703) (lf 1122437) (lf 1122437)) (node (lf 11745419399) (lf 136353804124246) (lf 11745419399) (lf 11745419399)) (node (lf 128106595131529) (lf 9298276032309361573990) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484269) (lf 7231916398394055458848) (lf 16980484269) (lf 16980484269))) (node (node (lf 1204243) (lf 109964250284060) (lf 1204243) (lf 1204243)) (node (lf 131403384938639) (lf 9297933718055750565916) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443416773) (lf 130851011411976) (lf 16443416773) (lf 16443416773)) (node (lf 140754200461544) (lf 130852890460196) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1286173) (lf 1117010368419266646) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 900822191330246696) (lf 12416524441) (lf 12416524441)) (node (lf 105784551419033653416149022) (lf 8560081960708442816524) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889394241) (lf 8191345257408394657840) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 53328528793629) (lf 98967321215016) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228341791) (lf 9298276000423524368428) (lf 4228341791) (lf 4228341791)) (node (lf 130307497435301) (lf 96767358402586) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178801) (lf 9445804950002544263272) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402149) (lf 6862891440528599253016) (lf 128104447402149) (lf 128104447402149)) (node (lf 1794243) (lf 84671522357256) (lf 1794243) (lf 1794243)) (node (lf 17248936173) (lf 120957017227296) (lf 17248936173) (lf 17248936173))) (node (node (lf 14295441541) (lf 783718703467708456) (lf 14295441541) (lf 14295441541)) (node (lf 1369129474381430824) (lf 8265006121918684200988) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1549304248956256280) (lf 78074720927756) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16846250171) (lf 130853695766576) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361549) (lf 1135043453861691459) (lf 10537361549) (lf 10537361549)) (node (lf 1548349) (lf 8265096200508301541416) (lf 1548349) (lf 1548349)) (node (lf 70925010329693) (lf 9445615748240659480588) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224751809) (lf 8707854098070271393852) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 123705863954585) (lf 116559775957036) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862583857) (lf 8412670162993851039802) (lf 70922862583857) (lf 70922862583857)) (node (lf 57731273498665) (lf 7231970438291049119770) (lf 57731273498665) (lf 57731273498665)) (lf 3391803)))) (node (node (node (node (lf 286727) (lf 3293515) (lf 286727) (lf 286727)) (node (lf 88255274414894044227608580) (lf 105565599039546) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197695665) (lf 1035953272043389028) (lf 141300197695665) (lf 141300197695665)) (node (lf 9150634525732254580904) (lf 8707854079378573721626) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 900812294652502148) (lf 14228676692) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 59927477755949) (lf 9150539907251877609496) (lf 59927477755949) (lf 59927477755949)) (node (lf 1958095) (lf 120955406614536) (lf 1958095) (lf 1958095)) (node (lf 2007267) (lf 1343524) (lf 2007267) (lf 2007267))) (node (node (lf 7895918115861830975622) (lf 109964250579008) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702859460773) (lf 8486511165991677591580) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332555767837) (lf 8117288045344570212364) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345131228) (lf 1933420) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 52228882915343) (lf 92369446043676) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557187741) (lf 9150422824656682041388) (lf 106115557187741) (lf 106115557187741)) (node (lf 6913040483) (lf 9445804899425009385484) (lf 6913040483) (lf 6913040483)) (node (lf 3195149) (lf 127558113624156) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 15436677222) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1459221259480481796) (lf 9298185957018279116896) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1639378441399517228) (lf 8117306070738196004896) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 7527046286980775231620) (lf 954870333587488792) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062946280693858444) (lf 8486258964412544385052) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134419) (lf 8560136001704948105224) (lf 14430134419) (lf 14430134419)) (node (lf 16712114405) (lf 8560136017098110894116) (lf 16712114405) (lf 16712114405))) (node (node (lf 85232590831888008332066826) (lf 136352865214584) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639541) (lf 1035937876062027806) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976811344076) (lf 107761535320076) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1153061709118423230) (lf 140753327095916) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 122608365592731) (lf 95668115193886) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100905906333) (lf 8265096202707324796972) (lf 139100905906333) (lf 139100905906333)) (node (lf 107598678076773038304280612) (lf 87971265249306) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440927) (lf 8781650099156684619868) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 136354475212896) (lf 1384489) (lf 1384489)) (node (lf 876623) (lf 76974940848136) (lf 876623) (lf 876623)) (node (lf 69826438291503) (lf 7231970441589584003104) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10403111059) (lf 1008892087766876188) (lf 10403111059) (lf 10403111059)) (node (lf 1071953480082833550) (lf 8264925057125391384604) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430126230) (lf 8707854069482969071624) (lf 14430126230) (lf 14430126230)) (node (lf 140754200363192) (lf 8781641061171104284708) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 33537051025421) (lf 1117015862219309152) (lf 33537051025421) (lf 33537051025421)) (node (lf 1531963) (lf 8265006128515753967656) (lf 1531963) (lf 1531963)) (node (lf 123710025162911) (lf 7231970430594467725324) (lf 123710025162911) (lf 123710025162911)) (node (lf 14167680482238152835136) (lf 8560289146082511536176) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 53328528777241) (lf 117659019165736) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341855) (lf 1117002670428586030) (lf 8523341855) (lf 8523341855)) (node (lf 8707908163813707907236) (lf 120956614574106) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3326257))) (node (node (node (lf 1122313) (lf 3211649) (lf 1122313) (lf 1122313)) (node (lf 97318121808009) (lf 7822176175558769311768) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925259) (lf 8707556831907562078216) (lf 1925259) (lf 1925259)) (node (lf 16040927409) (lf 140748226822176) (lf 16040927409) (lf 16040927409))) (node (node (lf 954848893111255172) (lf 1008898684836642856) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 11879702697) (lf 954873082634993692) (lf 11879702697) (lf 11879702697)) (node (lf 8255168603) (lf 6493947545257412608012) (lf 8255168603) (lf 8255168603)) (node (lf 70926889492573) (lf 120958896275516) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121508719730843) (lf 1144052856904466556) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064504365) (lf 8412724196293774934056) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010329633) (lf 129751768203276) (lf 70925010329633) (lf 70925010329633)) (node (lf 17249018081) (lf 120959433146436) (lf 17249018081) (lf 17249018081))) (node (node (lf 123708011454621) (lf 136350985551916) (lf 123708011454621) (lf 123708011454621)) (node (lf 35737953509409) (lf 8486529196882861523002) (lf 35737953509409) (lf 35737953509409)) (node (lf 15638257893) (lf 8707709964190497603610) (lf 15638257893) (lf 15638257893)) (lf 3309885)))) (node (node (node (node (lf 1106053) (lf 3178845) (lf 1106053) (lf 1106053)) (node (lf 99517413499043) (lf 125356808634426) (lf 99517413499043) (lf 99517413499043)) (node (lf 9445602264933595545776) (lf 1144050658216755320) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8255299691) (lf 8707863086577828479002) (lf 8255299691) (lf 8255299691))) (node (node (lf 1155211) (lf 15033983072) (lf 1155211) (lf 1155211)) (node (lf 59926403915789) (lf 9150593950447406153752) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714383) (lf 130851011411976) (lf 16040714383) (lf 16040714383)) (node (lf 1859795) (lf 130852890460196) (lf 1859795) (lf 1859795))) (node (node (lf 3825410057) (lf 1116998270033264704) (lf 3825410057) (lf 3825410057)) (node (lf 1396149973103722518) (lf 8486529180390187106332) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 12839366271999406669852) (lf 9445453618654073847820) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9335178535360133824700) (lf 127558113624156) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88521357615247) (lf 105563585773596) (lf 88521357615247) (lf 88521357615247)) (node (lf 103916399599773) (lf 8265006130714777223212) (lf 103916399599773) (lf 103916399599773)) (node (lf 15369789603) (lf 7231844330904412749838) (lf 15369789603) (lf 15369789603)) (node (lf 3326221) (lf 127558247841886) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3244397) (lf 1089541) (lf 1089541)) (node (lf 3154452519) (lf 117661971955796) (lf 3154452519) (lf 3154452519)) (node (lf 117111478853765) (lf 9372063005305799114848) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980484331) (lf 107762877497376) (lf 16980484331) (lf 16980484331))) (node (node (lf 9961593105863866925062) (lf 1008913529116033048) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1433647) (lf 6862963500321660567580) (lf 1433647) (lf 1433647)) (node (lf 6241820741) (lf 8191237149027105013768) (lf 6241820741) (lf 6241820741)) (node (lf 16980549845) (lf 8117450188125295378468) (lf 16980549845) (lf 16980549845))) (node (node (lf 102815008792731) (lf 963886881576763476) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639529) (lf 7822194198753371848744) (lf 8120639529) (lf 8120639529)) (node (lf 9298154428528259072156) (lf 127552744914956) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023841401) (lf 107763951239216) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8191075032088930599054) (lf 13423067166) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9298023808194401632412) (lf 9371900847131911159852) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307497681061) (lf 8560009910810986151962) (lf 130307497681061) (lf 130307497681061)) (node (lf 3293473) (lf 9445777921807710224476) (lf 3293473) (lf 3293473)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128485) (lf 136354743648356) (lf 57727649128485) (lf 57727649128485)) (node (lf 1679555) (lf 76974940848136) (lf 1679555) (lf 1679555)) (node (lf 17114718443) (lf 8781496943784004911136) (lf 17114718443) (lf 17114718443))) (node (node (lf 14295441555) (lf 1116999920441557020) (lf 14295441555) (lf 14295441555)) (node (lf 1450033) (lf 9297969746852769595420) (lf 1450033) (lf 1450033)) (node (lf 5839167513) (lf 8781650052977196253192) (lf 5839167513) (lf 5839167513)) (node (lf 8523833403) (lf 9445795905419894161444) (lf 8523833403) (lf 8523833403))) (node (node (lf 51129505521677) (lf 1135030264486920288) (lf 51129505521677) (lf 51129505521677)) (node (lf 105016045559963) (lf 954873083440300072) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371954918371161194702) (lf 8707709956493916209164) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304359002305) (lf 8117450201319434911804) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 10625756950164884652056) (lf 136350717116456) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114341567) (lf 9297996781644673400884) (lf 17114341567) (lf 17114341567)) (node (lf 1612345848116297766) (lf 130852219371546) (lf 1612345848116297766) (lf 1612345848116297766)) (lf 3473717))) (node (node (node (lf 9740061028098481635332) (lf 13087473688) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128104984289417) (lf 7084324427007554584600) (lf 128104984289417) (lf 128104984289417)) (node (lf 1941709) (lf 6936714436824497684488) (lf 1941709) (lf 1941709)) (node (lf 17248919785) (lf 8781641058972081029152) (lf 17248919785) (lf 17248919785))) (node (node (lf 954862087519273092) (lf 783720902490964012) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12953460909) (lf 1035937875927810076) (lf 12953460909) (lf 12953460909)) (node (lf 16846135515) (lf 8117261023746805940236) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792889672658419772) (lf 130854501072956) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914654638221) (lf 94568200896536) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860061) (lf 9371972902526925963304) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838113) (lf 8560280119092047478796) (lf 8657838113) (lf 8657838113)) (node (lf 9482770506747171569856) (lf 130855037943876) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1008911880453079196) (lf 105564793733166) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691421873) (lf 1135017070146060352) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638257865) (lf 8191237158922709663770) (lf 15638257865) (lf 15638257865)) (lf 3522881)))) (node (node (node (node (lf 1597573) (lf 3293533) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 123158187999296) (lf 125905692598437) (lf 125905692598437)) (node (lf 9445602263833815416992) (lf 8486511196778003169364) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16040943843) (lf 8781713113267584204826) (lf 16040943843) (lf 16040943843))) (node (node (lf 1206980094170578948) (lf 16644595832) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 130304007577765) (lf 8412426952121298173980) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679561) (lf 8117360100739585015816) (lf 1679561) (lf 1679561)) (node (lf 8121131109) (lf 96768029491236) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805780617) (lf 1144021520621748288) (lf 10805780617) (lf 10805780617)) (node (lf 1564839) (lf 9298275991627431346204) (lf 1564839) (lf 1564839)) (node (lf 123709890977949) (lf 7231862344203410636812) (lf 123709890977949) (lf 123709890977949)) (node (lf 14093889002893577404478) (lf 127558247841886) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 122606352326807) (lf 123155772080156) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557138589) (lf 9371810775139363586092) (lf 106115557138589) (lf 106115557138589)) (node (lf 8634112179769926238370) (lf 1163278) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260687) (lf 129757942218856) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483134469) (lf 3162479) (lf 2483134469) (lf 2483134469)) (node (lf 11342766215) (lf 136353669906516) (lf 11342766215) (lf 11342766215)) (node (lf 8412670170696942895236) (lf 9371981942711529554020) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16980484325) (lf 127554087092256) (lf 16980484325) (lf 16980484325))) (node (node (lf 927828394254614662) (lf 756690508633669660) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11142328850567662002214) (lf 8264916049926136627228) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14295916741) (lf 120955406614536) (lf 14295916741) (lf 14295916741)) (node (lf 16443416757) (lf 9445615761434799013924) (lf 16443416757) (lf 16443416757))) (node (node (lf 8043492070650799079562) (lf 1135023663659057236) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622837) (lf 9150359772062875484200) (lf 16711622837) (lf 16711622837)) (node (lf 53332690001951) (lf 7231916387398939181068) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023808577) (lf 122057602613296) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8191210140077751713934) (lf 136350046027806) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592315) (lf 9298167914032467279916) (lf 4362592315) (lf 4362592315)) (node (lf 134705812644037) (lf 7231862351899992031258) (lf 134705812644037) (lf 134705812644037)) (node (lf 3309861) (lf 8707908159957497610334) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 89464347826477860678582308) (lf 138553901154406) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1695939) (lf 8707493781512778776584) (lf 1695939) (lf 1695939)) (node (lf 17114718415) (lf 8560172043696106668064) (lf 17114718415) (lf 17114718415))) (node (node (lf 10537345157) (lf 1008893187278503966) (lf 10537345157) (lf 10537345157)) (node (lf 35737416605737) (lf 8264979100320919928860) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120967253) (lf 8781713103371979554824) (lf 8120967253) (lf 8120967253)) (node (lf 16980598971) (lf 120958090969136) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805813403) (lf 1144037463741677664) (lf 10805813403) (lf 10805813403)) (node (lf 137451705696443) (lf 1117002670025932840) (lf 137451705696443) (lf 137451705696443)) (node (lf 9371954918370892693662) (lf 8191237151226128269324) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 17249067201) (lf 120958896275516) (lf 17249067201) (lf 17249067201))) (node (node (lf 88521357631641) (lf 98967589650476) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819226783) (lf 954873084648259642) (lf 12819226783) (lf 12819226783)) (node (lf 130857454854310) (lf 8191147086930162090010) (lf 130857454854310) (lf 130857454854310)) (lf 3408183))) (node (node (node (lf 110511187370119) (lf 11677491246) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560081976655523119240) (lf 7084387477402337886232) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13758931085) (lf 8191093033839028895752) (lf 13758931085) (lf 13758931085)) (node (lf 1941681) (lf 8781695102167609573408) (lf 1941681) (lf 1941681))) (node (node (lf 10671562903) (lf 1135001673426501676) (lf 10671562903) (lf 10671562903)) (node (lf 1387141674337476644) (lf 8486457122796149047324) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 14967070875) (lf 8781343810401557757964) (lf 14967070875) (lf 14967070875)) (node (lf 139105067180221) (lf 122058944790596) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14832607389) (lf 13423018008) (lf 14832607389) (lf 14832607389)) (node (lf 68723839311917) (lf 9372062974519473537064) (lf 68723839311917) (lf 68723839311917)) (node (lf 17248821471) (lf 8560289126291302236172) (lf 17248821471) (lf 17248821471)) (node (lf 3383707) (lf 8707854102468317904964) (lf 3383707) (lf 3383707))) (node (node (lf 11208532131) (lf 125356003328046) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744817) (lf 9298276011418640646208) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638241481) (lf 120956614574106) (lf 15638241481) (lf 15638241481)) (lf 3227973))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 105565196386356) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197728433) (lf 1117010368754810966) (lf 141300197728433) (lf 141300197728433)) (node (lf 16712016041) (lf 140747824168986) (lf 16712016041) (lf 16712016041))) (node (node (lf 900803497552822404) (lf 1638539) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941055082509) (lf 1117002668952191000) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989263) (lf 103363220307976) (lf 6375989263) (lf 6375989263)) (node (lf 1153052362330144944) (lf 96768029491236) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 10671546503) (lf 954865384912748602) (lf 10671546503) (lf 10671546503)) (node (lf 12685090997) (lf 9298122869240100470812) (lf 12685090997) (lf 12685090997)) (node (lf 51133398294557) (lf 6936696424625011425292) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104664527069) (lf 1802332) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 52229017165851) (lf 138548666662936) (lf 52229017165851) (lf 52229017165851)) (node (lf 95509714830349899919622172) (lf 7084387488397454164012) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 141302345474209) (lf 9445777877827245113356) (lf 141302345474209) (lf 141302345474209)) (node (lf 3293449) (lf 8707908145663846449220) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 6641602578041397330052) (lf 14362935382) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 9371954913417183887446) (lf 1613893) (lf 1613893)) (node (lf 68726792429613) (lf 6936714450018637217824) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 918820095354028164) (lf 711652313336627224) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 130303739076749) (lf 7822176177757792567324) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698586323) (lf 7231970428395444469768) (lf 14698586323) (lf 14698586323)) (node (lf 7852564565) (lf 7231970443788607258660) (lf 7852564565) (lf 7852564565))) (node (node (lf 1269787) (lf 125357748936804) (lf 1269787) (lf 1269787)) (node (lf 4362543157) (lf 7895981169550786134046) (lf 4362543157) (lf 4362543157)) (node (lf 123709890928797) (lf 9445471633052583362572) (lf 123709890928797) (lf 123709890928797)) (node (lf 140203773386943) (lf 130857453863016) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122606218076311) (lf 139648446742556) (lf 122606218076311) (lf 122606218076311)) (node (lf 103915996946589) (lf 1135017068803883052) (lf 103915996946589) (lf 103915996946589)) (node (lf 57731139018789) (lf 8191237152325639897102) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277083) (lf 140753461313646) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 138552827412566) (lf 15503581351) (lf 15503581351)) (node (lf 15638012041) (lf 9372081023002843512934) (lf 15638012041) (lf 15638012041)) (node (lf 139104127590605) (lf 8117360113933724549152) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1237139) (lf 954848892238331932) (lf 1237139) (lf 1237139)) (node (lf 131404458745999) (lf 9371720694350722990108) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098999269653364932) (lf 140746616209416) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153058410180968632) (lf 140748495257636) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 18143888236557) (lf 1144031962425442390) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622825) (lf 7822257249148155150376) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664121374) (lf 8707655913298387664908) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926620958785) (lf 8560280138883256778800) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 35736342749209) (lf 105564391079976) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341883) (lf 9372062976718496792620) (lf 8523341883) (lf 8523341883)) (node (lf 134705543946405) (lf 103364428267546) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211569) (lf 9445804952201567518828) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10134610055) (lf 3408255) (lf 10134610055) (lf 10134610055)) (node (lf 97318121824393) (lf 7084252369413516525592) (lf 97318121824393) (lf 97318121824393)) (node (lf 1925315) (lf 6493947543058389352456) (lf 1925315) (lf 1925315)) (node (lf 1958125) (lf 122056528871456) (lf 1958125) (lf 1958125))) (node (node (lf 14295670937) (lf 864783496760524840) (lf 14295670937) (lf 14295670937)) (node (lf 1369129474381414440) (lf 9150449837458353291292) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1794139) (lf 5903651734897633214476) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 140749300564016) (lf 16846119099) (lf 16846119099))) (node (node (lf 12684861595) (lf 1135043458626453624) (lf 12684861595) (lf 12684861595)) (node (lf 35738222026805) (lf 9150539916047970631720) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690051105) (lf 120955675049996) (lf 53332690051105) (lf 53332690051105)) (node (lf 17249050849) (lf 8781641074365243818044) (lf 17249050849) (lf 17249050849))) (node (node (lf 123708011454623) (lf 117659287601196) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738221944865) (lf 8486457139288823463994) (lf 35738221944865) (lf 35738221944865)) (node (lf 66527500754985) (lf 103364428267546) (lf 66527500754985) (lf 66527500754985)) (lf 3440955)))) (node (node (node (node (lf 548871) (lf 3342667) (lf 548871) (lf 548871)) (node (lf 95119098552483) (lf 13423296570) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197695649) (lf 1117018065336205412) (lf 141300197695649) (lf 141300197695649)) (node (lf 1925227) (lf 8781641055673546145818) (lf 1925227) (lf 1925227))) (node (node (lf 106507) (lf 14362435670) (lf 106507) (lf 106507)) (node (lf 59926672416781) (lf 8265105198911463276568) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695887) (lf 122054918258696) (lf 1695887) (lf 1695887)) (node (lf 2007251) (lf 120957285662756) (lf 2007251) (lf 2007251))) (node (node (lf 1253401) (lf 963875882702389312) (lf 1253401) (lf 1253401)) (node (lf 16443220149) (lf 9150593952646429409308) (lf 16443220149) (lf 16443220149)) (node (lf 68725987057693) (lf 8560009903114404757516) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345131196) (lf 1949806) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 52228882882575) (lf 94568469331996) (lf 52228882882575) (lf 52228882882575)) (node (lf 139101174472891) (lf 9297996777246626889772) (lf 139101174472891) (lf 139101174472891)) (node (lf 7181492323) (lf 6493947546356924235790) (lf 7181492323) (lf 7181492323)) (node (lf 3244301) (lf 129757136912476) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 16644636792) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940565910645915652) (lf 9150621011627589025888) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788191944845590572) (lf 8191093047033168429088) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1171471) (lf 963853892469833752) (lf 1171471) (lf 1171471)) (node (lf 1062952877965025420) (lf 9150341751067296202780) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8043744303020015894674) (lf 8781496930589865377800) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114389) (lf 8707709969688055742500) (lf 16712114389) (lf 16712114389))) (node (node (lf 85232590957989897477251082) (lf 138551888011388) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362543145) (lf 8412670147600688250910) (lf 4362543145) (lf 4362543145)) (node (lf 8265136760400524181660) (lf 1146892) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1153061708313116862) (lf 140753461313646) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 122606218043535) (lf 98966650126366) (lf 122606218043535) (lf 122606218043535)) (node (lf 7084401006900703232156) (lf 8486457131592242069548) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307766132963) (lf 6936696432321592819738) (lf 130307766132963) (lf 130307766132963)) (node (lf 3178785) (lf 9445732885811436437596) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 138553498501216) (lf 26940786663461) (lf 26940786663461)) (node (lf 876635) (lf 6493884492663606050824) (lf 876635) (lf 876635)) (node (lf 13503516619794991923246) (lf 8117414157129253093408) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161240211) (lf 1008913529384468508) (lf 14161240211) (lf 14161240211)) (node (lf 1071961176731410574) (lf 9150368772665060474908) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14899929238) (lf 8781641045777941495816) (lf 14899929238) (lf 14899929238)) (node (lf 8523849851) (lf 8707863092075386617892) (lf 8523849851) (lf 8523849851))) (node (node (lf 51129237069837) (lf 1117015865977405536) (lf 51129237069837) (lf 51129237069837)) (node (lf 1414197357364871227) (lf 9150449844055423057960) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 140202833862815) (lf 103363488743436) (lf 140202833862815) (lf 140202833862815)) (node (lf 14167680481138641207360) (lf 8707863098672456384560) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 53330676293661) (lf 123156577386536) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575611) (lf 1144024268192858158) (lf 12953575611) (lf 12953575611)) (node (lf 9003056068993060733092) (lf 122056126218266) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3375413))) (node (node (node (lf 9740061028098481635332) (lf 3277185) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101716168319113) (lf 7895963151853741735960) (lf 101716168319113) (lf 101716168319113)) (node (lf 8634058124478226382986) (lf 8781343808202534502408) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 2105583) (lf 8191345248612301635616) (lf 2105583) (lf 2105583))) (node (node (lf 954862087519273106) (lf 1008913530189774888) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12953460911) (lf 963880281889751068) (lf 12953460911) (lf 12953460911)) (node (lf 6376087579) (lf 6936669403027247153164) (lf 6376087579) (lf 6376087579)) (node (lf 70926889492541) (lf 122058407919676) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10805813389) (lf 85772107743256) (lf 10805813389) (lf 10805813389)) (node (lf 68723570860085) (lf 9150593959243499175976) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657838173) (lf 130851279847436) (lf 8657838173) (lf 8657838173)) (node (lf 17249018049) (lf 122058944790596) (lf 17249018049) (lf 17249018049))) (node (node (lf 123708011454617) (lf 138550008840236) (lf 123708011454617) (lf 123708011454617)) (node (lf 70922862469153) (lf 9298185936127558189114) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108608659657) (lf 8781496940485470027802) (lf 128108608659657) (lf 128108608659657)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3195229) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 136351925076026) (lf 125905692565667) (lf 125905692565667)) (node (lf 9445602264933595545760) (lf 8265105231896812109908) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040960235) (lf 8781650062872800903194) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171595) (lf 15301959780) (lf 1171595) (lf 1171595)) (node (lf 59927477723149) (lf 9371954879332323426328) (lf 59927477723149) (lf 59927477723149)) (node (lf 15101190345) (lf 140746616209416) (lf 15101190345) (lf 15101190345)) (node (lf 137455329886418) (lf 140748495257636) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 10805780631) (lf 1135012668542779456) (lf 10805780631) (lf 10805780631)) (node (lf 1564857) (lf 9150611967044938924060) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441861148) (lf 90169349013516) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445872510601273245884) (lf 129757136912476) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 105014166282395) (lf 13423050780) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100906021037) (lf 8412580083304722071596) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772475619) (lf 90169483231246) (lf 15772475619) (lf 15772475619)) (node (lf 3162383) (lf 129757271130206) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3260781) (lf 872488965) (lf 872488965)) (node (lf 6912548903) (lf 123159530176596) (lf 6912548903) (lf 6912548903)) (node (lf 8412670172896167502018) (lf 9372081019704308629600) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906726061) (lf 1310752) (lf 15906726061) (lf 15906726061))) (node (node (lf 9961593105864873598986) (lf 1116976279800709144) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 34637904994319) (lf 7084324429206577840156) (lf 34637904994319) (lf 34637904994319)) (node (lf 7852433477) (lf 8560172030501967134728) (lf 7852433477) (lf 7852433477)) (node (lf 16980549813) (lf 8191237164420267802660) (lf 16980549813) (lf 16980549813))) (node (node (lf 120407194837147) (lf 1008922874092453972) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526453) (lf 8264916056523206393896) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976408625308) (lf 129751768203276) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70927023841377) (lf 8117450194722365145136) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8191210140627843104918) (lf 116558836432926) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298010295745849426076) (lf 8265105209906579554348) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 125909316706469) (lf 8707583863400931000346) (lf 125909316706469) (lf 125909316706469)) (node (lf 3326241) (lf 8781713149551467921500) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 138553766936676) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794253) (lf 8117197971152999383048) (lf 1794253) (lf 1794253)) (node (lf 16040943791) (lf 107762877497376) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147990675) (lf 1134992877333479452) (lf 12147990675) (lf 12147990675)) (node (lf 26941189365801) (lf 7084387479601361141788) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120967255) (lf 9445732839631948070920) (lf 8120967255) (lf 8120967255)) (node (lf 17114833147) (lf 103365904662576) (lf 17114833147) (lf 17114833147))) (node (node (lf 51131384602653) (lf 1144037459110920203) (lf 51131384602653) (lf 51131384602653)) (node (lf 138001528627387) (lf 1008916278968844328) (lf 138001528627387) (lf 138001528627387)) (node (lf 8265145767599913156766) (lf 8781496932788888633356) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17249067257) (lf 8560172059089269456956) (lf 17249067257) (lf 17249067257))) (node (node (lf 10625756967207516225564) (lf 138549740404776) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819325103) (lf 9298023803242437673012) (lf 12819325103) (lf 12819325103)) (node (lf 130857454854370) (lf 140747824168986) (lf 130857454854370) (lf 130857454854370)) (lf 3506485))) (node (node (node (lf 1188972293469052934) (lf 10470121500) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 128105521160329) (lf 7822194189957278826520) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679501) (lf 7231862342004387381256) (lf 1679501) (lf 1679501)) (node (lf 1941737) (lf 9445723845626832846880) (lf 1941737) (lf 1941737))) (node (node (lf 2080579607) (lf 837764098019508268) (lf 2080579607) (lf 2080579607)) (node (lf 12953460905) (lf 1117002669220626460) (lf 12953460905) (lf 12953460905)) (node (lf 14832853147) (lf 8191048000041778364428) (lf 14832853147) (lf 14832853147)) (node (lf 114852675792889672658288700) (lf 140750105870396) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121508719763613) (lf 98966247473176) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738221977645) (lf 9298194933431208296488) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101321437) (lf 8707854071681992327180) (lf 15101321437) (lf 15101321437)) (node (lf 3252619) (lf 140750642741316) (lf 3252619) (lf 3252619))) (node (node (lf 1008911880453079192) (lf 13423198254) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691421857) (lf 9150593972437638709312) (lf 106115691421857) (lf 106115691421857)) (node (lf 15638257833) (lf 8560172040397571784730) (lf 15638257833) (lf 15638257833)) (lf 3547567)))) (node (node (node (node (lf 1138823) (lf 3342685) (lf 1138823) (lf 1138823)) (node (lf 125906229469349) (lf 125357211287616) (lf 125906229469349) (lf 125906229469349)) (node (lf 565315) (lf 9150593983432754987092) (lf 565315) (lf 565315)) (node (lf 16846282987) (lf 9445795899922336022554) (lf 16846282987) (lf 16846282987))) (node (node (lf 1206988890263601156) (lf 16912572540) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 103915728511117) (lf 9371657643955939688476) (lf 103915728511117) (lf 103915728511117)) (node (lf 1843405) (lf 8191147077034557440008) (lf 1843405) (lf 1843405)) (node (lf 8121131093) (lf 8117360116132747804708) (lf 8121131093) (lf 8121131093))) (node (node (lf 12416458905) (lf 116561655914580) (lf 12416458905) (lf 12416458905)) (node (lf 1564823) (lf 9372062967922403770396) (lf 1564823) (lf 1564823)) (node (lf 139103053766869) (lf 90169349013516) (lf 139103053766869) (lf 139103053766869)) (node (lf 14093889002893577273406) (lf 129757271130206) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 105014166282383) (lf 125354795368476) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472885) (lf 954873083708735532) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876069) (lf 127552879132686) (lf 1876069) (lf 1876069)) (node (lf 3293455) (lf 130857453863016) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630618117) (lf 3211631) (lf 4630618117) (lf 4630618117)) (node (lf 15503532199) (lf 138552693194836) (lf 15503532199) (lf 15503532199)) (node (lf 8412670172895966150788) (lf 9298276031209849946212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676941) (lf 129753110380576) (lf 15906676941) (lf 15906676941))) (node (node (lf 927837190347636870) (lf 774704907143184412) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 97318524477583) (lf 8412490002516081475612) (lf 97318524477583) (lf 97318524477583)) (node (lf 134705007206597) (lf 122054918258696) (lf 134705007206597) (lf 134705007206597)) (node (lf 2039929) (lf 120957285662756) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539944263818) (lf 1008923973604081750) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526441) (lf 9297933724652820332584) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701855) (lf 96766418878476) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023611969) (lf 127555160834096) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1318945) (lf 138549069316126) (lf 1318945) (lf 1318945)) (node (lf 4362592287) (lf 9371954890327439704108) (lf 4362592287) (lf 4362592287)) (node (lf 128108474179749) (lf 90170288537626) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375401) (lf 8781695136252470034526) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1543626759) (lf 3441021) (lf 1543626759) (lf 1543626759)) (node (lf 89464347826474012186542088) (lf 138555109113976) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1794255) (lf 8781280757807751200776) (lf 1794255) (lf 1794255)) (node (lf 17114718383) (lf 8707745996286051516448) (lf 17114718383) (lf 17114718383))) (node (node (lf 12147990681) (lf 1134993976845107230) (lf 12147990681) (lf 12147990681)) (node (lf 11215908654132681343016) (lf 8412553052910864777244) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6510256153) (lf 9445795890026731372552) (lf 6510256153) (lf 6510256153)) (node (lf 17114816747) (lf 122057602613296) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521223397517) (lf 1135032463510175844) (lf 88521223397517) (lf 88521223397517)) (node (lf 1126004373065261210) (lf 1135017068535447592) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9371950412022486253726) (lf 8560172032700990390284) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358772929) (lf 127555966140476) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 106113677910173) (lf 102266124582956) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325167) (lf 963880283903017018) (lf 17114325167) (lf 17114325167)) (node (lf 130857387704486) (lf 8560081968405024210970) (lf 130857387704486) (lf 130857387704486)) (lf 3424567))) (node (node (node (lf 92919001325701) (lf 12080734260) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560118009301034123400) (lf 8264979098121896673304) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15906611405) (lf 8707601867903835865096) (lf 15906611405) (lf 15906611405)) (node (lf 2105577) (lf 9445777888822361391136) (lf 2105577) (lf 2105577))) (node (node (lf 10268893319) (lf 864786795295408174) (lf 10268893319) (lf 10268893319)) (node (lf 11363716799950966136868) (lf 9150539909450900865052) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14698569883) (lf 9445426597056309575692) (lf 14698569883) (lf 14698569883)) (node (lf 139105067049149) (lf 127556503011396) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719730829) (lf 116558433779736) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311901) (lf 9372080988917983051816) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101321377) (lf 8707863078881247084556) (lf 15101321377) (lf 15101321377)) (node (lf 3178761) (lf 8781641078763290329156) (lf 3178761) (lf 3178761))) (node (node (lf 15235063971) (lf 136351119769646) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744801) (lf 1008922878186094676) (lf 141300197744801) (lf 141300197744801)) (node (lf 15638241449) (lf 122056126218266) (lf 15638241449) (lf 15638241449)) (lf 3260741))))) (node (node (node (node (node (lf 548869) (lf 3244363) (lf 548869) (lf 548869)) (node (lf 55528894308389) (lf 13423247412) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197728417) (lf 1117015866312949856) (lf 141300197728417) (lf 141300197728417)) (node (lf 15638012073) (lf 8191345245313766752282) (lf 15638012073) (lf 15638012073))) (node (node (lf 900812293645844612) (lf 1638595) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59926672416805) (lf 7896161310237346398232) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731087) (lf 107761266884616) (lf 7449731087) (lf 7449731087)) (node (lf 1666398940121808978) (lf 103365099356196) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 14429708439) (lf 954870335869190202) (lf 14429708439) (lf 14429708439)) (node (lf 12416622757) (lf 9371909845535072895004) (lf 12416622757) (lf 12416622757)) (node (lf 68725718605853) (lf 7231844329804901122060) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664395965) (lf 1818718) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 52229017165839) (lf 139648178307096) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187765) (lf 7822257251347178405932) (lf 106115557187765) (lf 106115557187765)) (node (lf 17248821409) (lf 8781713105571002810380) (lf 17248821409) (lf 17248821409)) (node (lf 3326217) (lf 8781695121958818873412) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3457381) (lf 1335435) (lf 1335435)) (node (lf 8412526040113757855906) (lf 15034024032) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1459221260487139394) (lf 9298194958719975735382) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1639378441399517284) (lf 7231862355198526914592) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 918828891447050372) (lf 864774700667502616) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304812884109) (lf 8264898035527627112476) (lf 130304812884109) (lf 130304812884109)) (node (lf 14295916691) (lf 103363220307976) (lf 14295916691) (lf 14295916691)) (node (lf 7852564533) (lf 103365099356196) (lf 7852564533) (lf 7852564533))) (node (node (lf 32437673631771) (lf 126457260564582) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639465) (lf 8264916051025648255006) (lf 3825639465) (lf 3825639465)) (node (lf 139103322218653) (lf 96766418878476) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153061709118554334) (lf 140753058660456) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 105014032031887) (lf 92369580261406) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905971885) (lf 1144024268058640428) (lf 139100905971885) (lf 139100905971885)) (node (lf 64328745918533) (lf 120955809267726) (lf 64328745918533) (lf 64328745918533)) (node (lf 3490077) (lf 8560289170271767347292) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3359091) (lf 13221568645) (lf 13221568645)) (node (lf 15503515783) (lf 139652339056726) (lf 15503515783) (lf 15503515783)) (node (lf 127556839309448) (lf 5682227753418909384712) (lf 127556839309448) (lf 127556839309448)) (node (lf 9298226494919463764140) (lf 8560081971703559094304) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1269907) (lf 954870333855924252) (lf 1269907) (lf 1269907)) (node (lf 855780697969049742) (lf 900815593455075356) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14899929298) (lf 8191345235418162102280) (lf 14899929298) (lf 14899929298)) (node (lf 140754200461496) (lf 8191345250811324891172) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 33537319477275) (lf 1026943873429831776) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622809) (lf 9297996775047603634216) (lf 16711622809) (lf 16711622809)) (node (lf 123710025195679) (lf 8781442889593360089100) (lf 123710025195679) (lf 123710025195679)) (node (lf 14167680482238421467232) (lf 8707854091473201627184) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 53328528793625) (lf 13423149096) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228243487) (lf 9372080991117006307372) (lf 4228243487) (lf 4228243487)) (node (lf 9003074085041039229124) (lf 107762474844186) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3244337))) (node (node (node (lf 11208351879) (lf 3441023) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402121) (lf 8264843990133075312664) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925339) (lf 6936669400828223897608) (lf 1925339) (lf 1925339)) (node (lf 16040960177) (lf 127554087092256) (lf 16040960177) (lf 16040960177))) (node (node (lf 14295670941) (lf 109964250382376) (lf 14295670941) (lf 14295670941)) (node (lf 106114751783085) (lf 9298023790048298139676) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376104027) (lf 6051225687487578062860) (lf 6376104027) (lf 6376104027)) (node (lf 9372081034554964132026) (lf 107764756545596) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14832345243) (lf 1144050654123114616) (lf 14832345243) (lf 14832345243)) (node (lf 35738222026797) (lf 8265105207707556298792) (lf 35738222026797) (lf 35738222026797)) (node (lf 8657838175) (lf 122055186694156) (lf 8657838175) (lf 8657838175)) (node (lf 17249050817) (lf 8560289152679581302844) (lf 17249050817) (lf 17249050817))) (node (node (lf 106113677893785) (lf 123156845821996) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862567473) (lf 9150539925943575281722) (lf 70922862567473) (lf 70922862567473)) (node (lf 66527500738601) (lf 8117414153830718210074) (lf 66527500738601) (lf 66527500738601)) (lf 3473723)))) (node (node (node (node (lf 155659) (lf 3227993) (lf 155659) (lf 155659)) (node (lf 99517145063587) (lf 116560715481146) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197630113) (lf 1117019164847833190) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449976939) (lf 9445723842328297963546) (lf 7449976939) (lf 7449976939))) (node (node (lf 122891) (lf 14362894422) (lf 122891) (lf 122891)) (node (lf 33538124849165) (lf 9150548914451132366872) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040845519) (lf 127552476479496) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 127554355527716) (lf 2056419) (lf 2056419))) (node (node (lf 1677910025) (lf 1008911878976176192) (lf 1677910025) (lf 1677910025)) (node (lf 16443154597) (lf 9298167905236374257692) (lf 16443154597) (lf 16443154597)) (node (lf 68725718556701) (lf 8707583855704349605900) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345000124) (lf 2097280) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572614550765582) (lf 95667980976156) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 103916399665325) (lf 900825490133614636) (lf 103916399665325) (lf 103916399665325)) (node (lf 15504023779) (lf 7231817309306648477710) (lf 15504023779) (lf 15504023779)) (node (lf 3260685) (lf 130856648556636) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3178861) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855876) (lf 16913072252) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125907840344261) (lf 9298194964217533874272) (lf 125907840344261) (lf 125907840344261)) (node (lf 1639378441399468076) (lf 96767761055776) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 9961448981879698046982) (lf 963877532842246168) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1062952877763625100) (lf 9297915703657241051164) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1744981) (lf 107761266884616) (lf 1744981) (lf 1744981)) (node (lf 16712114357) (lf 8781496945983028166692) (lf 16712114357) (lf 16712114357))) (node (node (lf 85232590957988797898440714) (lf 138551887888451) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120705081) (lf 9150539910550412492830) (lf 8120705081) (lf 8120705081)) (node (lf 9298167940976811344028) (lf 120955675049996) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1148555359906676926) (lf 7231970450385677025328) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 122608365592719) (lf 102265185058846) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401697964) (lf 9150539918246993887276) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 128108474425541) (lf 7231844337501482516506) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211553) (lf 8707908158857985982556) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1351813) (lf 3408249) (lf 1351813) (lf 1351813)) (node (lf 31339370061861) (lf 139653010145376) (lf 31339370061861) (lf 31339370061861)) (node (lf 12175328519692063621130) (lf 6936606350433440595976) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 13503584176538449985582) (lf 8560136014899087638560) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10537345171) (lf 1035913685531148316) (lf 10537345171) (lf 10537345171)) (node (lf 8781505959783715618958) (lf 6862999529118679597084) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510272597) (lf 9445723832432693313544) (lf 6510272597) (lf 6510272597)) (node (lf 8389615675) (lf 8781695104366632828964) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569883) (lf 1135030260728823904) (lf 51131384569883) (lf 51131384569883)) (node (lf 11585104751533025091610) (lf 9298023796645367906344) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 140202699612319) (lf 8117414146134136815628) (lf 140202699612319) (lf 140202699612319)) (node (lf 17249067261) (lf 8781650074967428808752) (lf 17249067261) (lf 17249067261))) (node (node (lf 53330676293657) (lf 125355600674856) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575599) (lf 9150593962542034059310) (lf 12953575599) (lf 12953575599)) (node (lf 9003074083391570215076) (lf 127553684439066) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391797))) (node (node (node (lf 1188963496369373188) (lf 3309953) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 128104447385737) (lf 8264898033328603856920) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679557) (lf 90169080578056) (lf 1679557) (lf 1679557)) (node (lf 17248936113) (lf 8560280130087163756576) (lf 17248936113) (lf 17248936113))) (node (node (lf 954862087250788484) (lf 1116985075893731368) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 106114751766697) (lf 1008916278163537948) (lf 106114751766697) (lf 106114751766697)) (node (lf 14967087323) (lf 7231817308207136849932) (lf 14967087323) (lf 14967087323)) (node (lf 70926889361469) (lf 127555966140476) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 12684894365) (lf 86871619387416) (lf 12684894365) (lf 12684894365)) (node (lf 33539064438813) (lf 9298167911833444024360) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510321697) (lf 140746884644876) (lf 6510321697) (lf 6510321697)) (node (lf 141303956119745) (lf 127556503011396) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 864779649745649816) (lf 139649520484396) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 96718788228421268288241712) (lf 9298194943326812946490) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 128108608659625) (lf 107762474844186) (lf 128108608659625) (lf 128108608659625)) (lf 3375425)))) (node (node (node (node (lf 1204357) (lf 3244381) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 138550948364346) (lf 125906229436579) (lf 125906229436579)) (node (lf 9445602264933595480224) (lf 9150548947436481200212) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15906726115) (lf 8707908122574102265882) (lf 15906726115) (lf 15906726115))) (node (node (lf 1269899) (lf 15436636262) (lf 1269899) (lf 1269899)) (node (lf 103915728511141) (lf 7895918118056491204636) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695945) (lf 7231916385199915925512) (lf 1695945) (lf 1695945)) (node (lf 2007157) (lf 6936768495413189017636) (lf 2007157) (lf 2007157))) (node (node (lf 10268893321) (lf 1135014321366990912) (lf 10268893321) (lf 10268893321)) (node (lf 1515687) (lf 9298185919634883772444) (lf 1515687) (lf 1515687)) (node (lf 12839492372788973043740) (lf 6493992581253686394892) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2089087) (lf 130856648556636) (lf 2089087) (lf 2089087))) (node (node (lf 122606352326811) (lf 116558702215196) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100906021021) (lf 9150449846254446313516) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504007331) (lf 6936714440123032567822) (lf 15504007331) (lf 15504007331)) (node (lf 3211535) (lf 130856782774366) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483101701) (lf 3309933) (lf 2483101701) (lf 2483101701)) (node (lf 11342766243) (lf 125358553464916) (lf 11342766243) (lf 11342766243)) (node (lf 7822338331541218279556) (lf 9150621013826612281444) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139104127639781) (lf 120957017227296) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 96217938911367) (lf 1116999920173121560) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026184060943) (lf 900814493943431196) (lf 61026184060943) (lf 61026184060943)) (node (lf 121510330785989) (lf 8707745983091911983112) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443547861) (lf 8707745998485074772004) (lf 16443547861) (lf 16443547861))) (node (node (lf 120409073885339) (lf 1008922877850550356) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416622761) (lf 8412490009113151242280) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 130851279847436) (lf 1826911) (lf 1826911)) (node (lf 70927023841345) (lf 8781532981377116962864) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8191210140627843104910) (lf 117658348077086) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298023808193998979228) (lf 9371909854331165917228) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130307766132933) (lf 6493992588950267789338) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195173) (lf 9445795936206219739228) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3375485) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128457) (lf 139653278580836) (lf 57727649128457) (lf 57727649128457)) (node (lf 1925325) (lf 8190984947447971807240) (lf 1925325) (lf 1925325)) (node (lf 17114718439) (lf 8117450185926272122912) (lf 17114718439) (lf 17114718439))) (node (node (lf 14295474323) (lf 864777999202385950) (lf 14295474323) (lf 14295474323)) (node (lf 35737416622125) (lf 900822190524940316) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510272537) (lf 8707908112678497615880) (lf 6510272537) (lf 6510272537)) (node (lf 16980599019) (lf 107763951239216) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569869) (lf 1144037459983581280) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001394393243) (lf 1026930677478359080) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918371161194654) (lf 107761535320076) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358969537) (lf 8781532987974186729532) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 10625756967207516225560) (lf 139649252048936) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819325087) (lf 8265006138411358617658) (lf 12819325087) (lf 12819325087)) (node (lf 1071984270166999206) (lf 96767358402586) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3522869))) (node (node (node (lf 1188972293469052932) (lf 10469531676) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 6789194545579406164104) (lf 8264916047727113371672) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14832738501) (lf 90169080578056) (lf 14832738501) (lf 14832738501)) (node (lf 2105581) (lf 8707863089876363362336) (lf 2105581) (lf 2105581))) (node (node (lf 5838725143) (lf 864785695783780396) (lf 5838725143) (lf 5838725143)) (node (lf 864788446912544936) (lf 1135017067730141212) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14967070931) (lf 8559982881516640485388) (lf 14967070931) (lf 14967070931)) (node (lf 114852565098911132447113276) (lf 1605700) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12684861581) (lf 102264782405656) (lf 12684861581) (lf 12684861581)) (node (lf 35738221977629) (lf 9371981909726180720680) (lf 35738221977629) (lf 35738221977629)) (node (lf 141302345490653) (lf 8781641047976964751372) (lf 141302345490653) (lf 141302345490653)) (node (lf 3318163) (lf 8191345268403510935620) (lf 3318163) (lf 3318163))) (node (node (lf 1008911880453062808) (lf 116559910174766) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197744829) (lf 9298167925027583557696) (lf 141300197744829) (lf 141300197744829)) (node (lf 136904835915977) (lf 8707745992987516633114) (lf 136904835915977) (lf 136904835915977)) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3162463) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 136352327729216) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 9298185950421209350228) (lf 1614019) (lf 1614019)) (node (lf 1126030764565946594) (lf 9445804907121590779930) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1206988891270258698) (lf 16913031292) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 130304007577741) (lf 6346436651858344083484) (lf 130304007577741) (lf 130304007577741)) (node (lf 1843401) (lf 8560081958509419560968) (lf 1843401) (lf 1843401)) (node (lf 8121131061) (lf 8191147092427720228900) (lf 8121131061) (lf 8121131061))) (node (node (lf 12416393353) (lf 117661167542358) (lf 12416393353) (lf 12416393353)) (node (lf 1368215) (lf 7822176178857304195102) (lf 1368215) (lf 1368215)) (node (lf 121510733455517) (lf 8117306059743079727116) (lf 121510733455517) (lf 121510733455517)) (node (lf 14093884496544365527102) (lf 130856782774366) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 122606352326799) (lf 126454307012636) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557073053) (lf 963880282963492908) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930162520133) (lf 130851414065166) (lf 59930162520133) (lf 59930162520133)) (node (lf 3326223) (lf 140753058660456) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 11745419427) (lf 139652204838996) (lf 11745419427) (lf 11745419427)) (node (lf 15638012101) (lf 9372063007504822370404) (lf 15638012101) (lf 15638012101)) (node (lf 15906676909) (lf 130852622024736) (lf 15906676909) (lf 15906676909))) (node (node (lf 927837191354310794) (lf 837755301926486044) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 105015240155279) (lf 8486276978811053899804) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832804037) (lf 127552476479496) (lf 14832804037) (lf 14832804037)) (node (lf 8658034793) (lf 122056797306916) (lf 8658034793) (lf 8658034793))) (node (node (lf 8043618171440365453450) (lf 1008923977362178134) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526425) (lf 900815594260381736) (lf 12953526425) (lf 12953526425)) (node (lf 69825364451359) (lf 8117360102938608271372) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889590881) (lf 129754184122416) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 18144022470681) (lf 139648580960286) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523358271) (lf 8486529189186280128556) (lf 8523358271) (lf 8523358271)) (node (lf 134706081079493) (lf 8707601877799440515098) (lf 134706081079493) (lf 134706081079493)) (node (lf 3457321) (lf 9445777922907221852254) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (node (lf 97318121824421) (lf 139654620758136) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925327) (lf 9445363544462503018504) (lf 1925327) (lf 1925327)) (node (lf 140203773485231) (lf 8781532972581023940640) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14295474329) (lf 1144001176099864606) (lf 14295474329) (lf 14295474329)) (node (lf 1369121227842879528) (lf 9150422815860589019164) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 8120868889) (lf 78074720927756) (lf 8120868889) (lf 8120868889)) (node (lf 17114816731) (lf 127555160834096) (lf 17114816731) (lf 17114816731))) (node (node (lf 103914654638235) (lf 1135033563021803622) (lf 103914654638235) (lf 103914654638235)) (node (lf 137451571470490) (lf 1144024267790204968) (lf 137451571470490) (lf 137451571470490)) (node (lf 1843297) (lf 8707745985290935238668) (lf 1843297) (lf 1843297)) (node (lf 17249050873) (lf 8191345264005464424508) (lf 17249050873) (lf 17249050873))) (node (node (lf 123705863954589) (lf 105564659515436) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114325151) (lf 1035937877941076026) (lf 17114325151) (lf 17114325151)) (node (lf 1908841) (lf 8707655920994969059354) (lf 1908841) (lf 1908841)) (lf 3473719))) (node (node (node (lf 110511187370117) (lf 12483387450) (lf 110511187370117) (lf 110511187370117)) (node (lf 8560118009301034107016) (lf 8265006119719660945432) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14832738445) (lf 8781388844198808289288) (lf 14832738445) (lf 14832738445)) (node (lf 17248886961) (lf 8781713116566119088160) (lf 17248886961) (lf 17248886961))) (node (node (lf 14429659287) (lf 109964250480692) (lf 14429659287) (lf 14429659287)) (node (lf 1387172460931514421) (lf 9298113862040845713436) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 16846119067) (lf 6051252709085342334988) (lf 16846119067) (lf 16846119067)) (node (lf 141304224719037) (lf 129755526299716) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8117414157133615939724) (lf 117657945423896) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570810925) (lf 6862999537914772619308) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345490593) (lf 8781650055176219508748) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211529) (lf 8560289157077627813956) (lf 3211529) (lf 3211529))) (node (node (lf 15235080355) (lf 138550143057966) (lf 15235080355) (lf 15235080355)) (node (lf 106115557171361) (lf 1117009269243183188) (lf 106115557171361) (lf 106115557171361)) (node (lf 136904835899593) (lf 127553684439066) (lf 136904835899593) (lf 136904835899593)) (lf 3293509))))) (node (node (node (node (node (lf 155655) (lf 3260747) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 138550545711156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115288670369) (lf 1135030264822464608) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904835670185) (lf 8560280126788628873242) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 900812294652502150) (lf 14228217940) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 33538393350157) (lf 8265096191712208519192) (lf 33538393350157) (lf 33538393350157)) (node (lf 1827023) (lf 1114120) (lf 1827023) (lf 1827023)) (node (lf 2056437) (lf 107763145932836) (lf 2056437) (lf 2056437))) (node (node (lf 14429642887) (lf 1135009370007896122) (lf 14429642887) (lf 14429642887)) (node (lf 12685058213) (lf 8412724189696705167388) (lf 12685058213) (lf 12685058213)) (node (lf 68725987057749) (lf 87970325725196) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104127525053) (lf 1900648) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 52228882915351) (lf 86871887822876) (lf 52228882915351) (lf 52228882915351)) (node (lf 106115557187757) (lf 8264979109117012951084) (lf 106115557187757) (lf 106115557187757)) (node (lf 1153045214564941984) (lf 9445795892225754628108) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178765) (lf 122060555403356) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3408231) (lf 1597579) (lf 1597579)) (node (lf 8412490009117514285188) (lf 15302459492) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1459212463387459588) (lf 9150612004428334268512) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1639370194860933164) (lf 90170691190816) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 918828892453707914) (lf 109964250251288) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1062952877965025444) (lf 8412471988117571960860) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14698602707) (lf 8117414143935113560072) (lf 14698602707) (lf 14698602707)) (node (lf 16980582645) (lf 8117414159328276348964) (lf 16980582645) (lf 16980582645))) (node (node (lf 50029859676187) (lf 136352864755832) (lf 50029859676187) (lf 50029859676187)) (node (lf 3825639449) (lf 9371720695450234617886) (lf 3825639449) (lf 3825639449)) (node (lf 139103053717661) (lf 103363488743436) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153061709118554302) (lf 130857722298476) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 122606218076303) (lf 94568603549726) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100905971869) (lf 7896161321232462676012) (lf 139100905971869) (lf 139100905971869)) (node (lf 59930162274341) (lf 6051252716781923729434) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522845) (lf 8707863122861712195676) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1155205) (lf 3473779) (lf 1155205) (lf 1155205)) (node (lf 8486285992611741450374) (lf 125359358771296) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 745551) (lf 6051162634893771505672) (lf 745551) (lf 745551)) (node (lf 1957999) (lf 8707655924293503942688) (lf 1957999) (lf 1957999))) (node (node (lf 1728659) (lf 963877533110681628) (lf 1728659) (lf 1728659)) (node (lf 1071961176731410598) (lf 7822203199355556839452) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122060220809366) (lf 8560280116893024223240) (lf 122060220809366) (lf 122060220809366)) (node (lf 136905574121656) (lf 8707854084876131860516) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 51129505521691) (lf 1035951072684589152) (lf 51129505521691) (lf 51129505521691)) (node (lf 9150449853405299277976) (lf 900825489865179176) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862871) (lf 9445525676248111906828) (lf 140202833862871) (lf 140202833862871)) (node (lf 14167680482238421270592) (lf 8781641067768174051376) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 53330676293663) (lf 116559507521576) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341871) (lf 8265006131814288850990) (lf 8523341871) (lf 8523341871)) (node (lf 9003074085041039229092) (lf 1261594) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309873))) (node (node (node (lf 747680011046158471) (lf 3539327) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 101716705222821) (lf 6346436649659320827928) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794187) (lf 8117261021547782684680) (lf 1794187) (lf 1794187)) (node (lf 1958121) (lf 129753110380576) (lf 1958121) (lf 1958121))) (node (node (lf 810733705035399300) (lf 954855489308098600) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 11879702701) (lf 9371810766343270563868) (lf 11879702701) (lf 11879702701)) (node (lf 6241869851) (lf 84671790792716) (lf 6241869851) (lf 6241869851)) (node (lf 2072701) (lf 1540156) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186381) (lf 1144050653250650179) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311931) (lf 9150548923247225389096) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510338081) (lf 127552744914956) (lf 6510338081) (lf 6510338081)) (node (lf 141304224555201) (lf 8781695117560772362300) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 123705863938201) (lf 125355869110316) (lf 123705863938201) (lf 123705863938201)) (node (lf 70922862567457) (lf 8486511182484352008250) (lf 70922862567457) (lf 70922862567457)) (node (lf 1621361843598295080) (lf 8560136011600552755226) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3522875)))) (node (node (node (node (lf 548883) (lf 3277145) (lf 548883) (lf 548883)) (node (lf 125905424130211) (lf 123157785346106) (lf 125905424130211) (lf 125905424130211)) (node (lf 7121298999747529801888) (lf 1135043458961997944) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7449960547) (lf 8560289133987883630618) (lf 7449960547) (lf 7449960547))) (node (node (lf 221195) (lf 15033524320) (lf 221195) (lf 221195)) (node (lf 59927477723173) (lf 8486511163792654336024) (lf 59927477723173) (lf 59927477723173)) (node (lf 14966972559) (lf 129751499767816) (lf 14966972559) (lf 14966972559)) (node (lf 2056403) (lf 129753378816036) (lf 2056403) (lf 2056403))) (node (node (lf 2214797321) (lf 1008913531800387648) (lf 2214797321) (lf 2214797321)) (node (lf 1098981675520925860) (lf 9371954881531346681884) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12839492374438441861204) (lf 8781370831999322030092) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513899808129212) (lf 122060555403356) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88521357615255) (lf 102265050841116) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021045) (lf 7896071249239915102252) (lf 139100906021045) (lf 139100906021045)) (node (lf 15772459235) (lf 87970459942926) (lf 15772459235) (lf 15772459235)) (node (lf 3293453) (lf 140752253354076) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3195245) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 17047289982) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 9298276029010826690656) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906726117) (lf 103364830920736) (lf 15906726117) (lf 15906726117))) (node (node (lf 9961593097067773902854) (lf 1008889888743620632) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8707709976289488437388) (lf 6420241642551826022428) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5704933445) (lf 8117450172732132589576) (lf 5704933445) (lf 5704933445)) (node (lf 16980549861) (lf 107763145932836) (lf 16980549861) (lf 16980549861))) (node (node (lf 87421711769747) (lf 138551888470140) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825541145) (lf 900814494748737576) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976811278492) (lf 122055186694156) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2105473) (lf 8707709976285125509168) (lf 2105473) (lf 2105473))) (node (node (lf 7010483411371519295630) (lf 105563719991326) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298023808194401697948) (lf 9298113870836938735660) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307497681093) (lf 8117288053041151606810) (lf 130307497681093) (lf 130307497681093)) (node (lf 3277089) (lf 8781695135152958406748) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1613957) (lf 3449251) (lf 1613957) (lf 1613957)) (node (lf 26940786647049) (lf 126459138850916) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695949) (lf 7231754255613330292744) (lf 1695949) (lf 1695949)) (node (lf 13503584176538181550126) (lf 8707709967489032486944) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12147957907) (lf 1116978478823964700) (lf 12147957907) (lf 12147957907)) (node (lf 1071961176664227982) (lf 7084360458003596869660) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120885333) (lf 8707863076682223829000) (lf 8120885333) (lf 8120885333)) (node (lf 8523833435) (lf 8781713118765142343716) (lf 8523833435) (lf 8523833435))) (node (node (lf 33537319477261) (lf 1135030259721961539) (lf 33537319477261) (lf 33537319477261)) (node (lf 1414197357364863002) (lf 9371810772940340330536) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 140202699579551) (lf 8560136003903971360780) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304359002337) (lf 107764756545596) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10625612834976808796184) (lf 126455112319016) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575583) (lf 7084387492795500675124) (lf 12953575583) (lf 12953575583)) (node (lf 9003074085041038983332) (lf 129752707727386) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424565))) (node (node (node (lf 1188972292462395396) (lf 10201686040) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 101716705222793) (lf 6862963498122637312024) (lf 101716705222793) (lf 101716705222793)) (node (lf 1810637) (lf 6493992579054663139336) (lf 1810637) (lf 1810637)) (node (lf 1958065) (lf 8707854082677108604960) (lf 1958065) (lf 1958065))) (node (node (lf 954862087519223940) (lf 1135014319756378152) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 11879686313) (lf 1026930676673052700) (lf 11879686313) (lf 11879686313)) (node (lf 14832853203) (lf 84671790792716) (lf 14832853203) (lf 14832853203)) (node (lf 68726792364093) (lf 129754989428796) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14832378013) (lf 92369177608216) (lf 14832378013) (lf 14832378013)) (node (lf 68723570860077) (lf 9371954888128416448552) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010313249) (lf 8191345237617185357836) (lf 70925010313249) (lf 70925010313249)) (node (lf 17248821441) (lf 129755526299716) (lf 17248821441) (lf 17248821441))) (node (node (lf 1008894837821505688) (lf 102266258800686) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 96718788228421268288241696) (lf 1117002671636545600) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16712016103) (lf 8117450182627737239578) (lf 16712016103) (lf 16712016103)) (lf 3408193)))) (node (node (node (node (lf 1335429) (lf 3277149) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 13423345728) (lf 99517413531813) (lf 99517413531813)) (node (lf 9445602264933327044768) (lf 8412724220483030745172) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16846266603) (lf 8781695098869074690074) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 16644137080) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 8264852999531353325596) (lf 97318390243469) (lf 97318390243469)) (node (lf 1843407) (lf 96766150443016) (lf 1843407) (lf 1843407)) (node (lf 8389599349) (lf 7231916400593078714404) (lf 8389599349) (lf 8389599349))) (node (node (lf 88520954929289) (lf 1144019867797536832) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515671) (lf 9150620974244193681436) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441811996) (lf 6936714439023520940044) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70927023726687) (lf 140752253354076) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 88521357582479) (lf 117658213859356) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557138605) (lf 9298023798844391161900) (lf 106115557138605) (lf 106115557138605)) (node (lf 15772442787) (lf 103363622961166) (lf 15772442787) (lf 15772442787)) (node (lf 3244303) (lf 140752387571806) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3342701) (lf 4630585349) (lf 4630585349)) (node (lf 11745435815) (lf 126458065109076) (lf 11745435815) (lf 11745435815)) (node (lf 8412634141899923931268) (lf 9298194966416557129828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104127639725) (lf 122056528871456) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 783713206178758790) (lf 1134990678310223896) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026049777679) (lf 7822194192156302082076) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832804051) (lf 9445615746041636225032) (lf 14832804051) (lf 14832804051)) (node (lf 16443547829) (lf 8781532974780047196196) (lf 16443547829) (lf 16443547829))) (node (node (lf 6862900449933387776138) (lf 1117009265149542484) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416622745) (lf 8486276985408123666472) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701911) (lf 140746884644876) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023808609) (lf 120958090969136) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8191210140627843072142) (lf 123155906297886) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564735) (lf 9150593961442522431532) (lf 1564735) (lf 1564735)) (node (lf 130307766132901) (lf 6936714446720102334490) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227941) (lf 9445804943405474496604) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543577607) (lf 3391869) (lf 1543577607) (lf 1543577607)) (node (lf 57728185999369) (lf 136354877866086) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679499) (lf 8559919828922833928200) (lf 1679499) (lf 1679499)) (node (lf 16040911023) (lf 8191237162221244547104) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295670931) (lf 963857191004717086) (lf 14295670931) (lf 14295670931)) (node (lf 35737416622121) (lf 7822257242551085383708) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120885273) (lf 8781695088973470040072) (lf 8120885273) (lf 8120885273)) (node (lf 16980599003) (lf 1441840) (lf 16980599003) (lf 16980599003))) (node (node (lf 10478164998020239958042) (lf 1144037459110920259) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 104466222637210) (lf 1035937876733116456) (lf 104466222637210) (lf 104466222637210)) (node (lf 9371954918371161129118) (lf 8117450174931155845132) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17249067233) (lf 9445615774628938547260) (lf 17249067233) (lf 17249067233))) (node (node (lf 10625756967207516209176) (lf 95669054717996) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325179) (lf 9298023806540972556346) (lf 17114325179) (lf 17114325179)) (node (lf 127558852821158) (lf 8117360110635189665818) (lf 127558852821158) (lf 127558852821158)) (lf 3359031))) (node (node (node (lf 92919001325703) (lf 10604339230) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118009301034123428) (lf 9150359763266782461976) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906480325) (lf 8117306057544056471560) (lf 15906480325) (lf 15906480325)) (node (lf 17248919729) (lf 8707908125872637149216) (lf 17248919729) (lf 17248919729))) (node (node (lf 10268893331) (lf 1008900883859898412) (lf 10268893331) (lf 10268893331)) (node (lf 1482805) (lf 8412670146501176623132) (lf 1482805) (lf 1482805)) (node (lf 16846151899) (lf 8707556834106585333772) (lf 16846151899) (lf 16846151899)) (node (lf 139105067180253) (lf 120959433146436) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14832345229) (lf 105563317338136) (lf 14832345229) (lf 14832345229)) (node (lf 68723839311925) (lf 9298275998224501112872) (lf 68723839311925) (lf 68723839311925)) (node (lf 123710025212065) (lf 9445723834631716569100) (lf 123710025212065) (lf 123710025212065)) (node (lf 3547567) (lf 8560280149878373056580) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 123156980039726) (lf 1335331) (lf 1335331)) (node (lf 106115691323553) (lf 9371954901322555981888) (lf 106115691323553) (lf 106115691323553)) (node (lf 16712016101) (lf 8781532969282489057306) (lf 16712016101) (lf 16712016101)) (lf 3195205)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 138551351017536) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 9298194957620464107604) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 90170691190816) (lf 1941613) (lf 1941613))) (node (node (lf 9887652997285959254020) (lf 17046790270) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103915460010125) (lf 6862945485923151052828) (lf 103915460010125) (lf 103915460010125)) (node (lf 123159128408264) (lf 8707655911099364409352) (lf 123159128408264) (lf 123159128408264)) (node (lf 8389566549) (lf 8707655926492527198244) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715631349897) (lf 123158725222496) (lf 101715631349897) (lf 101715631349897)) (node (lf 104465954029718) (lf 900814494077648926) (lf 104465954029718) (lf 104465954029718)) (node (lf 139103053766813) (lf 8560027917512914272268) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304358887647) (lf 140752387571806) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122608365609119) (lf 136349911810076) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472877) (lf 1035937877001551916) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930430971973) (lf 140747018862606) (lf 59930430971973) (lf 59930430971973)) (node (lf 3162395) (lf 130857722298476) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (node (lf 15503515811) (lf 123159664394326) (lf 15503515811) (lf 15503515811)) (node (lf 13490495625) (lf 9372081021903331885156) (lf 13490495625) (lf 13490495625)) (node (lf 16980484301) (lf 140748226822176) (lf 16980484301) (lf 16980484301))) (node (node (lf 7600842271574514024582) (lf 109961632899100) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403519221903) (lf 9150359765465805717532) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443482325) (lf 129751499767816) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710125199416) (lf 129753378816036) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 8043618172539877081226) (lf 1117010364661170262) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711688377) (lf 8264925063722461151272) (lf 16711688377) (lf 16711688377)) (node (lf 69825364418591) (lf 8191147079233580695564) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889590849) (lf 130853695766576) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 35736342749213) (lf 94569274638376) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228341807) (lf 9150611975841031946284) (lf 4228341807) (lf 4228341807)) (node (lf 134706081079461) (lf 8781388854094412939290) (lf 134706081079461) (lf 134706081079461)) (node (lf 3457327) (lf 8781713150650979549278) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (node (lf 92919941079177) (lf 139654889193596) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695883) (lf 6051225685288554807304) (lf 1695883) (lf 1695883)) (node (lf 9372022478413690945710) (lf 9445615759235775758368) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12147957893) (lf 774711504212951080) (lf 12147957893) (lf 12147957893)) (node (lf 1369129474381430828) (lf 9297996768450533867548) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8120967193) (lf 7231763265011608305676) (lf 8120967193) (lf 8120967193)) (node (lf 17114816699) (lf 129754184122416) (lf 17114816699) (lf 17114816699))) (node (node (lf 121506840682651) (lf 1135043454868357240) (lf 121506840682651) (lf 121506840682651)) (node (lf 137451705688218) (lf 7896161319033439420456) (lf 137451705688218) (lf 137451705688218)) (node (lf 6510338141) (lf 8781532961585907662860) (lf 6510338141) (lf 6510338141)) (node (lf 141304224751841) (lf 8560280145480326545468) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 106113677910169) (lf 13423181868) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581121) (lf 1135017069743407162) (lf 1581121) (lf 1581121)) (node (lf 66527500755045) (lf 8781442897289941483546) (lf 66527500755045) (lf 66527500755045)) (lf 3359035))) (node (node (node (lf 110512261243017) (lf 12886040640) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 963880281621315608) (lf 1417261) (lf 1417261)) (node (lf 15906480269) (lf 9445471630853560107016) (lf 15906480269) (lf 15906480269)) (node (lf 1908913) (lf 9445795903220870905888) (lf 1908913) (lf 1908913))) (node (node (lf 10671546515) (lf 1008913530995081268) (lf 10671546515) (lf 10671546515)) (node (lf 1387172460663054372) (lf 9371900838335818137628) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 9224371956933029675162) (lf 87970325725196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653533) (lf 130855037943876) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1302559) (lf 123155503644696) (lf 1302559) (lf 1302559)) (node (lf 68723570810909) (lf 7084360466799689891884) (lf 68723570810909) (lf 68723570810909)) (node (lf 17248821469) (lf 9445732841830971326476) (lf 17248821469) (lf 17248821469)) (node (lf 3227913) (lf 8781650085962545086532) (lf 3227913) (lf 3227913))) (node (node (lf 124255955353763) (lf 139649654702126) (lf 124255955353763) (lf 124255955353763)) (node (lf 141300197728441) (lf 1135023667752697940) (lf 141300197728441) (lf 141300197728441)) (node (lf 136904835899561) (lf 129752707727386) (lf 136904835899561) (lf 136904835899561)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p30693 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe543af80dd01b60d8443e8897110e21ec196869b1f8a413c17e454f836a06ec04a80930a9e1d343ab8913129a071c45b905f11b5153e84c8ee30ae2153c4864755868a3f8a0dad099114606d4486854f114642640da890d03761d543738467012a117c049895511661cd40d890a101f222ac77141b583761d5404a8093114a1d640da88b391464264233845f11b2155c6c548a58eaa0cf40dd841707a242aa451c8a50eaa426437381bb08ce025422f8093114606c485080f9035e1c841e788ab8aa21dc433d90770d8d228e84c846708be228c2ab85671db5228e45190990a9e1d6446a48a3a132119c22f8d8b0aae071c3ac887e8eab426483e8755208e41a43ac88a3114b15c477148a3a132223a3aad07d213206ec45188a5115e24ec455890d211a1d5426b8948915742642a7907c914b41f445181bb2132242c455854f114a42343aa84d31165242e83e81cd0ae2137c26a8ee3127e1d5448548a3a132119c22f8553114541f684c81bb08ce025422f809320fa15440d888a39b16235c46c84d5114541f683e90990376119c22f9091215b155c6d05091812a024c1e78105035d41f684c86e70376119c04a801308be008c0499069036242842a8810520fa1dc433d86c70d561ab4076507d9dc6424483bc68b099141a6834890d20ee22ba834d06920fa2292834c1cd20d142ae84c81bb08ce117c771908d0aae362c46c873311b942a61e88759082d36860dd8095012606c46d050a788ce115c439852f2139222e26b888aa13b0254048909d19d242960a88dd6a14704941a650a1812a024c84fc317062606ba846c0950126423284ec143028e34f284dc86110bd426624e88829b4321dc6c5c0950126362c6ec81811b41362e04a8093030606146c54911a0c2244284bc3430d85425627581890251424e18d8416a1231b143ea508f812a024c07c80db035e21ec1ea83cf10fa3f1443f47f790a61fda846c3cf082e0c5c0d7508b9fa21e1a840c41b0076420404c50898c0e4042843c105210b128426450838836026c840c42715131e443f587fe8a9f06ec04a8027004a004c00d845f012642040d8854f07ba06bc544888f039a21ba840c877038e223a83fc877038621ba3e7c84f0f9d1f7e43087dea0fb071c45150778386073446c48b7929a073445b507390e641cc43b45f38be641da83dc5f30caa09f283cc87f112e1ce444f50778476175a833d06305f941962ff86c2a02b1abc31c87089fb70f3c20b49658d1e1c3248bc6af20c91f563ea89648f7709641888fdb0f751ea618890150f511f5683389168eef1ddc3ea50758da61c92839c1bf10fd412629281e9012a024482450718c721c3a3dec8430f7941be67f8d2d028e339a836c6410e1d245e48b874312a941ae357870ca0d3071446a50678e6e1ce448650658c721c2a831c7cd10994186830894d0e7e2432830c73d0e86244a82fc0f907ba06ba0dac0f9079e06ba0d8c1b1063606d282ec1d120b71e2482cc8530f59415e35786390b8a1a34384504787ba411a82ac6b30e191fc63bb87f09cdb381c6b881431cd9414e2c685c4a08f02540498105208d20a64218828908b1ab419c86c28ef31de44228684a0a316342eb504f8fde1f3642c87cca09b1b7c39447d78ef21f5c18846578486195c2ec504b8d4e1b0a824c3a102f9411e2a781b8a08b1b6438450439d063b7c1488d24a0830a4c7694a77877e1b341a5495f8e82257a165c6d30e4d0b261648319059529ce53b84d914e540fe0fc8246a07b13cc09c47138326063c18f470f8e261a1c38748ed8d522a32474c68d0b8d239e35887108b9f23a447684d911cd172611f85950ba910662e486890b9d105620c831308292d2e5a78b490e6e2d2a81dc34320731aac363503782de12f429550358d6a1712819c75b20630f44394502f868209ea816c0491f9905ae0b59028a0570374814c091008e028a813c121204b067c18f482b867a077c090440988120fe418f47758eea20aa811c091054611fc02480a49fef3fdc7fc90219062407e42487f8a03b0c64208501b88fa011c0bb80a2a0330cfc364501794da40245b54fc980963f2280ac84f0fb5404e048804b08f20292808c3430d9125964b289490e762442807c33b068207ca806c6870d1e130a805c29701491efe42187be84fb08ec2ec427984f20c5413e4a8d86861b1a544c0f901ee154c233802e950f2a1c5448a8d099a2a42804c3450d91401e1a286c696c72a2c5b38b6b099a2d8a545ca8b16ca133c5b04a8b89a613645af4a87950a2a2c2678a86950b134c26c8a84a00b024c05d50038b1a1752800c6a90d813ffe01c828301363ff616e8ffb8f12214c3e14fcd81223f327fcc41b0b3e00dc214477381361e2c3b987f908513fde2cf86269feb1e347f9c83d102d3fc620d85a7007a10a27f7c03504a601ba7f6c61308d53fae3fe87b9903e1ee27f4c4f50d253f9e15a80b09fcb13e423547b780721edc04dc08b01353f8e35386c4816302340584fe1807a09442d182069fbf007c00b827101093f7619e84169fb721843eb4fd984d202127ebc26d01093f563c38fd390a21e4a08bc117063d3f46428879e9f9f20d440f878e9f9b11cc05247b7840e1e2c42487b69f97122c05d40d98a0e1a7c37940cd819a03640174fc988f210da7e3c0fd098d3f16191836307d9) (ReplayFast.packedGroup 6 0x11323eec80108990c463ee83108fb71f6c18847d98fb20c428acc15b0146114c09c5157808a10da46ac09111a9217e3b5885e917b12a445e50658686419281ec095207904ee04a813a826f025409b413d812a04f209fc095027d02de04980b6817f024c05f4139812a04e2255c41f0955029e04880a68153024405440a18122028221ac41d08691666210859888671074219443b883a10ea21cc41d087110de20e84368173024c05c4fcb81263f2a052c0910149028e04880a2a29f10748a740bb892202ea476c48b20bd17fe2ff88ec9f9310747e45155895a14aa8a9c31f02360c1407351518fee1df28a7c05108ea12ec2e1843aa25f13c489747f98ff221243cb8805015e049c226514d889e116c295514b85760c7a41fc81f107d45262d685b90d25451e38b864ca28b05bc08c81f48f7704643dd5143880e44f28a0c04d044d1dce01d82910b4e1dca89fc08d0efa1e5403680af021605fc0f7513d80be018418f47bba27a03a2197cfc500da0cbc3dd513d803a020289dc4292273408431348f3883a23ca3c2c7eb0f0902261488e84810f021c0088088a26f1abc38551358dde144a116c10f0ada075a112c22d002e089205dc09300ca0b0405d5133894613fa898c1a1063d44be2778692a25b00ec3b950e78e1e287a82cc17d131509ce139831e8f43214c3d047afa1ce1eba409d059102544ae155822ca25310742368434a21f024c27c81a7221d449e6d58d0319d6051c6a64dab9b56050c0a88de49b57392c0a58daaa24b0a2c693512384aa01ca890c77d0f13214c3c4511f87d6285a88ec21904f1446e1f58ef2a2330a2c7775117a1c2286288ac41d00a210da7abcf510dd23d5a826c0952099205e40b883d0ff5444e276852aa223136c28a510f8272007405c510da21a35bc0a68cf2a21b05240aa8e04a2171b7439451098dde18a27fdc03304aa026c7fd82e2a08f00cc8234b7796ee2db439b8b7aa20f3fec16f5105867a4364090510380ba44060208080a1ff1e24429877d1b5f043c0364cf19b5e053c0a2815319e136be6d78155029a338a6d7cd09029236ba87eca2114321cdc50e50fb8ade144a87cc6932192108423550f7883e132287ac6ef1e2943ce84881cea1e30f8c16f47c98fd61f22877c305044543b600890e8a1d7007c11350e9803e088a873c83d0f01439601d859f0ee5438e2b68510a1c3127450b50df821e01ca86ec1830ace432e08781d08eff11d4865407590921dfc039c075000201ca86dc4b12101436618d840ea19710748658528a1af12ec25a90c8a1a71074869482b81f220aa86ac78d2122075a869c04f0875432e25d84b5219543462a881050991433e11b82c6a19b1fdc3d6479f8f3e21443d5488b89da222a80dc09120351ece3f587b2a19711ac864c61b0c321a4a05ec0930179431e1f181d2a18b08a4182831e95670aac55950c382de14aa860c46f0b02127a85fc7230aad42f62bb903788ea40da85dc6d906b142e62108692a16f159c08781d6916f12fc45b50b5867a103a859c5610a2542c6239816aa15f046404150ad883a10fc47950ab88e640a2853c289050e35a23c8c7eb0f21428608580e6a13b0fac0e9509980ba4012848c83d0f5d423e4298812a11b155c83fc55509ea132283ec4ed0aad41e6276871f0aea155a83bc6b10e15413e048904ea0e7054c2895061812a031481e505f8126413e02e80b8a09b031427c8138a09300cc04d504781321e1c3c4885110a61e7c3be8129000e01ba7e2c03300dd1e8e41e87a29b4309447ff4d8b9216026a4afc29505e9244e377829302aa18a47e7809c922318a4486c8351031102e1fd840b063d242e7e786288f8f207c3e348f3809e11d425e843491b7065c0cd831e906b207c41a48d588f202a22acc341024115562ac845b0aa9196622e84650aa5194632c865108d522f608084c691770f5c82648b78db21c2a459c38d061e0d5c0268211018a00ba455c06d0f271e4c428877a914b2444830895f1291228e680814b1c85227e18b83130371222e2bb852e90ff026c43ec78910a61df4036480b9016113243dc3d506ad21de3c5806f10df21243bf4861912e1cf4447485f867e1804364482f905e22f41b788ba905f0dc41c088f28a9f004c00d833d067602020dac1b5113620bc2a781bb0742218420a482f905e153c0dd886f10be2186430854f03761d443ea8da090df429c430c1b5113620bc2a781bb0ece217e8468876905f153c0da81bb0026008c6c5882f10e6070484e889b111e15d42908415073603ba417cd8b0a9e06d441781bb0faa226c1d08751082920be2a781b52092226a3eac46708be155c84885508a9f06d42a7889a8ebf1e5434dc853105d153e2a781bb0d3642843af87d50376025404984670362117c2a88105035e0f541db8535111e21fc44f887d03960734368887310de1c6c43387f1211d1f563978fe30fa91d7e0da889b10be1a6c04a81bb012606c42a490a10a9e2184771875f112e222c43748618e5e3f8c83c485f8a9e227c34d81bb012a024c07c81af07aa21f436881b511360edc0d8853510f63b8c38d857510be427443088730fda423a43dc72f0eaa41e234dc54f0d3621fc77181b5113e1ce483f88970eaa226a34dc54f08ce117c856887f20fe1cbc0da81bb012a02446d0887720e6226c2ba83bb02fa)) (q (ReplayFast.packedGroup 6 0x10b42e252a38022007c11552a185864a7e0cd80bca53b107423a846aa4eb00e42d09274a25b106c896529b8da20d32606c69f0a1a1bca605c6cb0e31302639a83bd07dd2d66328872696af11b48ab4b5598122d645ab85df16a9302660585e50bc63022605cc0d0bc2302a94cc6d30e5142ce27290b2a52f13b4246846aa52b00e4949c29101354a461ee872ca51f14ac29984e30dce1f744168628907b012441e47d188ba19642a883dd0e4d1ef63de87d0a49b49348af527989da49e2946c15f09e614aa945c04702ee02a28b8c4c122e14a2627c928782c2457a942c033233b054404c5199891a46723bdd1990ef54a0e0a584e70a2111362268ff30a1d06560ac819522bd4a061488eeea49346342729248a4ff1a4430e527d82fe155a93dc6ff0a5149e62478552a4ef00cc93ac6271f9e026a939c1bf05bd49c67e987c0a4df15d4297513b8836167c89d526d89f206da921c03722e9459e35b92429003459c400526b801201ba934c3590dc211aa7f0c03d1fc13fae7f58206a4cf00dc2589265a1c6205c2135263835602e2930c03d0b4e10aa92fcff321c549768718811102a3f4480f81290006109a921c21f061d47b60879242888311048f6525b891e06b48275259856a02ca92bc13d240a04e27f3c4851fcd4956374856f0a2d494e19486bea4a30c74163524f8a5e14ac35886d50d251b7e36f83d70e4d49361ea813ca4970a7405252499fe61132923d1a9241a49163ce881aa487015490a50e38962438a920c5a72411467e256919ea47f01748a58263023a440a91ec105099509ce1328272a4771abc2e3523989021f728a5c0b92296401291bd1db013d48d616082c3063d48ce25b91d8a46313440e8522f835606b418f514b87b2452a254c4a9099146a62b191a8a45b0594915c0c5027948a6235813d0dc20d62913c4ed0a5148963be878922b9488e10a802ea4430c4c0d9521f830613ac0945131834a44c290ec86d0ab51e7e273818102521e7c0e850ff80aa43fa3d1c4e703021e8c094521b823a44f290cc01f0451485e8648fe4a42b06142b3920d24270744908d0910f31483e3bd8fd32419409e0b29026a41b120c0c280aea41702bc7ea8098a4131834313520788f61c0c25f85309fcb02547f2520587aa42ea901c337024148060879162a3ff00ec2cf91fda3b602628fdc5610a1d47e601f80a2a3ef11fc0b551f588fe0a8c02480a89fc33f843dc87fd234547ce141809aa38b1ab48e251f189e640f409e91ef8a5e064c85d51ed88ee16d48ab51eb8082020a8f4c33b04ed479e24181890165479604a80c501ce478e106802ea3c3039c35c80e8a0bf0674247905ea3bf0cd4187510f8922443a8eec03b0506168c04d91db951210a28ecc6170c2a1a4a8ebc0e701d2475635c830ea3a704648b051d18eea179a8e7d12f0d26185c23551cd86360b2a8e5c41d08ee11aa8e4c04f086d03c623b80f0a38f45fc3c9806aa38b0ce436251c3818e12aa8e0c029044d03c62e0911481d703c400a80eaa37f00cc12991a322a23f128dec4770b5e16f4217912f0a6218d423551bb89f61a4a890d121013546e60c8917ca36f0f4c85d51b58b82456a8d9c263010120a614e9012904b01442e0843a8d0b0f5c36f872c8b5316a44128684862320a418851b191b602e405e8063057a0c7a8d7c0b900c60c7a8d6c4a1098d45fe242917ea35709540379151084d04b6273812ca35313942884117823e045a8c6c4e52319469e3c88098a34b1e1c04c51a38b4610a28d0c037203e45d214bc049052e02828cfd01f084d467638f8550a33703fc081802ea3333f4c05747a38f461e64057519788f205aa8cac4e30a56464e2568426a3231ad42e6518f803a020a8c6c55f0a213f962468fe4a31710d48c4c6b50b8d461e3748628a30b44f404051838fba1fd4213518188f2012c051517f80aa3f9a8bec15922bd45ee34784c8a2f30af41ac5177807645d62588426a2e7139c095517189721a4a8b7c71d0696219e3f38866a2db112c289516b82b2409a8b4c5b30b861a4a8a9c04d22a5459e41f864aa2cb3f442738129001e1f728b0c04322c1458e02a806ca2c309a4040515f818a04e28a1c3f7228545760198098a2030464880515b88ea013c25e843aa21f0afc80250e58076109a86dc055015d42fe1459048a12b044c08d831ea103124405e507980aa02c2813c0c501d1402e27784f10b661a4a542c55710db1b7c1eb835890870624421886b800e02ba42cc02901cd09be30682b50c99098e131826f063d215e02a87871fa602c2413c82710721bca197c033065d214e07c902690a3022c86d484f88364392424c08b21011dce20d8772908f123485f4843811e425241ec0912015208e26f8a84884f106c213442b883610aa212c41b084910a620d8428825b023c096412b811e04aa094c08f025102ce04680b2815b023405640af811a02ba04cc08b01310276045809c813f022c04f47f3891e443a3f5c48d20f11f9e3f987e68f4f1fcc3d347db909e1f6a3cec7eb0f39200e42988028f6b214c3da47a590461e92412c843104920e642c88568fc321643f0481f903e21b23f4c81f0fd1207641e886a901f20f4407480d909220323eec8510fb920264288838900f214440e4685908e1a12226c80708992016402844c9007200c22648019012) (ReplayFast.packedGroup 6 0x4f6e062813ea7b300cc90053d7890602ba9eac43d11e54f4e25084c483c30784041523989ca48e29e8c04f08694f3e141809ea6d7121c9b553cd80ba23b49c89358a77b077c209471987861b441a588670e31418e9de906324a54f2e23f80a8a793031409b53c78b9611dc2e353c58e5622ec1e883b0a7871b3437953c1812a0244893ccf1224d117e233845f0faa077c2ab46bf86621afa3e5c7df0f954ec6183822a90b71bcc9d8885a951b1aac54642fd8d420bf29dfc60320214ef634e82faa7770ccc9dcc6b3061d4ede3b0833f1fc54a0635e8d809d0b3a149408d26a76b03e40d753b38d4e1b029d8c7cf05f94ebe1ed872a8e371b2c38d53ad875e4eae1e9835ea367009400991c5202208a23f7c29504451f360cc819f23651dde354900687df051c09443bd8d960ef43e587cd0eee426c3f7885d0e360fbc2b186f2a75319c436248cd8bc62332949c03b25262a24930534f87b64a62845c4e7269e422c04e53a78e0214ba9d2c6d10e3548960198055244a01ba9d1c6ad06721b1a9d0c3390d5a0c3a4a6c68d0b8924e649c894d0a1a24ca9cfc46708ae1604295539d90de01aa9cdc70f11494e66347872692734e64284850b12714e66461850711a54e5e80f880491af14dc29d88d6a72b107c98653939122223c01751598322056c8ac80a3003a113c05c539187b2020c04292c7023a08dc18f538f8282457a9c6ca4909aa26029c5c6bd0ad629229c4c6ab200d4e1e51590092022021a410c79d10414e16844900901014e0e1ce8414a70302cc93882dea6ff054404e432b85ba0cac16f51f3807247ca9bec7050d254dee276848726f54c6e0a1809880af015c98d50478116411a9bdc5730aad4de60b09028a6ef45fc15a9374a5f3120c97c5375a4e20b729b8c04926e10a7e024829f01494dce1f1815304594dc614f80a8a6df0cec20b536d90de437a9b5c57b093d4da63b281f4a6cf177c4e853658bf210623bdc77b00d94d8e08c8086a6c303148be84fb207a478426180e8a1d70044875535f94564d7624e8a48a6b716342e9535980ba3f2a223c03f1f99063e7fe809c825306040e987ad0f561e847e980b3015a111c0038128819303240c78138a6af054c8635355860e088a9a9c1630fe54d4612f81f904454d3e0a58128a69b16fc2d88692a697123c05c53498dde1834485534584664d129a3c04d060e08a401481f922a54d162c485d0a22b11b488a53438c1a18442d44309844e08940fd83090d254d0623f82a5014d20f6239883ca67f139c0a38128a67b054c2b184e522694cee0a7809ea37f01548df533988f611943188530a66f093c03753358ae6127a999c28b01354cc61f582fea2ab05048aa4817884e205c287532f821e25e2996c0b903e6018c032840a898f128408284c6a65705448d3c513234e206a968d2d1013d4ca60a58850902b2054993d01f084949ee276857524f54c960a89323a5a202728fcc47323f14c8623c8434a63f0524421531d809610ea98dc0590fad4c66014801701d94c5e5db84dd17514c5601b9200a62715c42b28e7485ff15c40eb425984b21ef417f531186b204f2987c1432551104e19e8412a61b03f4264530b86360c4c0905309933e26542678996a433004490c487f80aa00cc43f5307933e13644cc530588ea10ea981c04d01da4c060148228a5ff486404052fd86ca280a97dc475008a10ea03ac0750f154be60c490da95d7133c57552f7891602e297ac17901d54bce29086b10e114bc61ee872aa5df11f40bd80a881c30384068802ea5db131c54352eb83f21184233804300c200ba974d16925cf014421d4b7f85262dfa972cf2125b30a4c7764d1f850e410476f4b8197022e2e96c8d1e97032e048208d24970335446a14b7f851a3a3a5becb7d172e2e041b18b8a96fb2df45c1836b16fd2df61b3837716f94b8e20281f081ef03ec07b802ea5c3178c51452df8076026a455c055115602c296ec17325b71c0429652d985163542421cfd11fa6120c42151fd807647f2797c101005d3aae2f18a2a9d2b0a4c1488e949aa33544797828d1d3d354614382831d55347e96c8d5105023482601c9e513c6134c4f44c019a3e169c6c04a8380aa02b2540c6cb18161bcc41c886294ff29fc6008a8109a62a0a600c4d709aa301253fcc0114fe137c60152d985160a141448d16a4a71a7492952d78fbe2152841c03b21054b5602a806ea357052404e4c21809a039a60dc0c301cd305601b91aa950f2a1c4118c13982613542688c1a9827305426d8c209047137441184d718254b4e1458628a4bf497c3c6486b90d604a2968cff50a2114ce83c90488a5b14b42298532a59f0f6416352cd88e6028a3e0c2df0f861f043c48fd30136000405652cb82860a2c04e52c982962662963c10301f2020a962c03b23394b0e7f98516a58300fc92552bf8916127a2a1c7170a85242e485809ea57b205c28a52bb8236101c0fa52b989624ade21388170a21475e08c804107ee100420391d7227a030c8d952b5832202e2959c47f205141e6019805520f202bc7e2806d078a03cc1698231065d4ac608e92af8606039a956c78f0f36026c00080aea557052c954c03b0131492e23f924aa54f088c11385f710892a363038a8c8a8f151c819868f1f8d1b5e017823d063d1b5636a86d708d54a9631d85f9085b))) (q (q (ReplayFast.packedGroup 6 0xec21487ff0f0a1fdc8fe8a27028212743378c7f1d5a475c24293f318e1537601d94dd08521ffc3c2816d08020a4430f8423083231fc30f8423083212745134c7f943607d4523810b0232458c8048c7f0e862942a6ec29129b7167c74654d5860e5352a6cc029002e03ba83cc77d0f2a41e2947c03b0116106c3068629121620c40a0901f23264a3aa6bc44326c5535693593548e271c4c8304bef8e6a1cc45f754d3856e4122a68c6eb0292242aa67c29528350ade24280550f0e1e2c7e9886f015e02c415b806ca99b18347fb5449852a5122a65c7731b254d260bf81f0950700ec258815515110f160aa9348865f05fc1588a82856f03cc1e282b7065d45563c487f722a953260a890fb8dd243eaa63c03b0a5214bc25681411511531627981690a5d530e02093cca8830c1ca20545982ca5162913c46f0ae6489a9a3c16d268d5306127807523e515062408540a463133491854bf82860742a5ec1490286393a96dc17925b552660619498a97705bc2964611884207ec01744e98c2213a43ee534386020d1a7fecffd2665183e3079342a9730ccc18f54b78b3644b28acc2831d1d056e0ad9158a57b12c495e9242811f120404754b5818e130a423c57709da211a8a9c16f22a520063068800a7eb1834325415b802200540c8815b27e952ce05c801d01ce0ccc0f654b18992156aa57c305068d09ce1398117010d52b6377814d0a2552ae359852ca95308dc13b54a7879a0b1aa52c429204218aaa51c60d2471516e377945aa94305fc83047478dd61d1a935c02918413fae01b8ff10b4e0a1412787ff1fd61e14935549f8ede10523a5c56f0e954b0e96187faa93b11aca4dc6e106b9526606281b2a92f1fdc921549582ee14aa3a5c3eb0dd21d2aa49c7ff0f0a437aa48c1fb0b31523e9218f12a91b05140eb526f89da49baa45c2890dde52263068628a90f08a401480eea90b03bc014822aa45705849155483860a4c0aa40c3e3028a517426d81cea8cf0474a33547f80063f4499f52658962139c0a39264a4a30c6c928547d8ffa20d4316547b8b4e44e2a3cc4b11db151de001933ea8eb05d405054738082045406180e8a8e30c640d9546f84d6097c18f546d897e1a4aa35c16302792cfe16c82d5167d51a607c831ea8cf0c1461050f1851243c2084c11501860422a32c1790a5544e63069138a4bb12c4273814724b9518e2588a32a8c30f4c16350ef808609ac877545f8052088a97ac30725e951760a290c68a23139c288545b83ae204c28b406b90de01aa288c1470a21516627985308a83060c27585408fb31f843ec5441818a058c610408f811e51029edc4f927b5515e2d382850c4d493e927846aa8ab0f3c207545382c24f22171c3eb05c54cf60a98563267a204c863522d89e648b2a28c56f07ce074aa27c05d0889488e1109222a38300548e0544d84ce0c141124ff59fea027a931c06324c5512e273814b0a255126183816d288f10041da5445a88e0894951825d04ce51148d75447860a46c68d89339863a452e032914a9ebb0af405e413b832204ea738c47b267219126d5c141029e36ac3f98f5c9ca339440aa8e709513027c5448426a88b0af40cd80b6a887046488151cf88f6473a8d4c1512351510627587dca87f099ca18543d81fe03e46104da79c52052c6d3543b8962420aa1cc48f034e02e281ec15f032240f400e80b8a86f03140b1804d060e03ba8ddc4fd237550d622984650c89138635e84e0a867123c0ce80bca8630c04112542f889e1174322542d8d6e0c3aa15c6870d1a172a8d7c8db235d50a61d681310769509e23d870702e6222a8a3c481228d509608a9102a84705448fe4feb807a3faa9b0c15926c10ef639983bca6930a4c9a447a3828e1e8a8f2c04d23c91e7e0a3879ea2cb023c8b253c5a0ea4f12845c14b211549d61489274a84300dc6d749138116244a831c32920c524e60a08938a36740048d9533b80664cea8d5c2932355347e1b08d1e9d2b0a2c74a504185164102411c10b10454ac602092b081130a4c04451a3806a468a7efc4431fbd50162cb9404a7f311fc9fc53bd879e4ef29a8c04326a14e961e193a4a68b17849a252dd8b064b72a0fc473014d4a6e1e1929aa54312449505139a27210a2945c47d25154eee1cd93baa643012c990531d88f24c72a0ec0fd210941963549064a8370c1c112541994ba288439f8a5e9faf010c7eb541781f206daa0ac6ff08f614baa09c4f302be14baa08c6e70a61503e1f582dea81b0f34166540b8e0e4feaa04c26d010d501e2728540a80b1b8430e525f82a2497c9625403808204648b55401a12a4aba9ffc4ed27fb15dc2955355809a4d528aad0e522aa4aa246ac04b11a941860b2906096af10fc5ab5241850a49029fdc4f302d214c29fcc2a5014942be02090ae9fb3010c7ec52cf91da4b3c9ac53f7856a3ffa9fac13908b602e28c6c4b123194fce02a913ea7e3033c01751a1a3421e2a9f7c4ad21054fb602a920ca7d7014c6d753e982a221423bcc77910aa1bca9f3c28b109d4f9623590b9883e42e29b6d36d0f15483e02a920f1b5d4f8e35586c0a7c3423c34d85110896189a035c06b0012081a2ddc43d0b754f7e15689de8b7716ec88a517989fa02f48bc93c8832b13e40ca447788ee434a9eec477087a16d421b482588ee20927f5cfeb0851) (ReplayFast.packedGroup 6 0x39c2120c6d704820c7a6c9cd97051a364a90dcc83051a31b28b0c31522c148164ef82f1142d467e0a58842a3071d549db81f4a2c30c4c1675153823205bc2c0812703e9450e276816f27f944fe1a493daa27705b420081f4a2731bb48594c238aca1c5c611512d88ca14c2093c119024e475a889d0ff0131443e241877aa1d315cc88950c582863822850c0c502b2039a83cc23d26a9363e33c867f1b1d3f7e0a58da89f8339bc0a58db29d5b060499f4d9d871e03ba6cdc7ff0f0a36ba6c7c0711e41335e383847b0c89150e24284eb0312150a50dc7071ce101c6038884f1e4501c603887bb85263b9a3dcc041010a486c043420989b22792038c7b900e209a410487ba8f7319fc1048cd685ef058c8af420984fe01c430f8423041217746ce82691d5a3b32104c27f00e2366c13493551fbe3c1a0e4c293190501c66438f231ff21ffc3c28d8f091601c40e491ff109e05040a7827f041202f47e58011003e014c03280631f8a092417a8223079e52e2104c27f0bba187c2118ee705d23b320e4c0af1c6501c67918d8f1ff21ffc3c2859f0bba187c01d8423083201c48ff8a27093a291c0e481cb00da286c02982eb1f9501c601d8f231ff21ffc3c88d8f1f82027c0a085030f0a1ff43dc859f015e387c71e8253221e082400e801100a60bdc85080709f8302bc1488e1e9b1f3fe43ff87850bba187c21191ff109e050413f82931f82363c98a90791b2d363e7fc87ff0f0a213c1498fc1015e363c7178ff90ffe1e1402a8fc50492213c13f91ff0282177430f84231d9941e6766824921bd3f063b980af1c3e4c54a6546ab9fc61b1435585309ecb013400f806321893d66830922d240a5162791c67f1e0d3b360268307299e4d5401481fb206a03ba5c9d05b01311eeea5b94ce8c5b1cc483145158e2a43f439c873b1491143e0ae81ec8a07183489d419b89fe11aa057c0af0d023c32057c66f015e122c01d850f0f76066c281859f08521ff441a862d0dd6145437582bb057a3bc48d78401052a0c045c945038cfe3c8a0cdc7bb0a1e02bc245867f0076183489c859f1eb23f2ca1980bd003a0194031819103363b3414a850329a237f2281d1530a053b36057850f0f763d6424580bd03363f2c032803b2272166c76690ea9eb300ec89c859b015e122c17394449d9b099c8d74503807644e42cf8f651ebe120428147bb8f763c2a28acfcb017a0194778851511b52e4e37386e9076a05cc78a47bb8526143c057848b0076106c3068b930b3e10a43dd87fd0fea1b9c374883f1d9a50cc05e81911b8e023c7824ecd8562451c7828ee71e0613b40b994da97270a4c057848b0cfe2e4c7e580bd00ca066c77691af0a2b099c28a4b93852609fc057848b0cfe0aec15e8eed235e1004a1f83010b361eec37386e9076a05cc788450f9b3a19fc30f8423083202bc245803b1d9a143c21487fd0ffe20d43c8862d013e1bac0a08b931f9602f400e801100ca018c0cd8ef128020c7a5c9c6eb0e5e3bc42008b929d9b00ec748cea92271367e37394c697270b9c5c94d9d85223a226cdc2910cfe3a32663c24905e931fe375948892bf0a54a1f483185223a42281c6e90076022c20d860d2912242c41688310fba407c28184268f7700ec21490211f7518862d394a48a2b10044af450f8b4e167c76644499fe61452197c68f0e1102be63f867f0d0202bc197884f0cde44b42248f250076022c20d850f0dce188437586e91ece3d7c242816f0b02536ca5d84e3095a460a287c03b0a1e050404f878f106a5224791450f8076013479194890a1e20c4134919f0f75143e01d860d090a522441b890b0f224124663858108de4a3a224c66f007652dc10082d1299e3c8c13494d319190cbe057868100760cbc224859f08521ff441a850f1b3d32ae37394da8a1f18b43758d96889319fc6cd432f815e31fc33f803b052a05b418394470dce366c115c59f28fa10a2057cc7f0cfe1a0413f82931b3a08ac96c866f015d049e8a19160815f3bcc1978ead080e0fdc01d859f08521ff441a87f5009a022c20d80af024e32ac08c82692309049e7dd86e70a1d02be01d859f08521ff441a87f70fea022c20d91ff1de201547e9860d090a3eec3ee913f015e1ba427181e30b02049c8be8de4865f00ec2cf84290ffe1e143fa87fd106a3bcc20d8ead1fa6022c19784490a1e32ac08c826903ea1274043450f8c1a12147dd87dd0dd2138ca6d8f588893187c373870f1f7616048a28caa8457367463f822b0cde167c13f830702da511c373803b08521ff441a8fbb0ffe1e143fa8fd308020cbc648804d023209a48749160845719bc01d86810cfe31fc6ce822b08521fec7f987fd106a1fdc200827f02da0c1ca2386e704021894224860d1f8241e4287422b880209fc0b683070756511c36c804d0c3e166c112822b04ba00a461080ef212a4bcc1ea81f09b3b0a4c6ce8d96a9b71604237852e9b3b00ec33f8c7f1b36167c21487fd106a09fc0b68307288e1b9c7dd866f1b393eee306862497271b9c5c994470e7e21145df4ead828247fa197c05522c63f14085824903da0cbc17a477b80aa1dea63fc6810cfe31fca654cc7995205546634c7f98fe335e754912c8a1f335c08c81f50aba16042bd8faf1f761ba425884e50a1d3aa62d394da98ff187c211841905220a4ca6e8ea90b3e)) (q (ReplayFast.packedGroup 6 0x24ee1e781e3036d23766128c430a6e30b21bec37d06de2f3a34ec69d20ce494a46bc8d712aa24ec29f88d891af235c4a1853911b92c8e5918bb3164a14fc5dd4b23976a2c8c29b8b26976b14e429d8bb497a30d941bc837317a151fe18a831d024132a66549335849e09547464ca9995209446384d1f9a3e55b2609c46d2ab52fd639c8bf4851b0a0c14648239046304a137c48504dd4936062924c87870f0ca8951ad88de4cd2423c19f108d042602f8108895304148d64101820212a2914c095245146f620e91bca73b1b6c23547b7849e00cc8f987b70f1600249ce50e38ada4c8a408c1810ada12c427390e3256e51fc4085571818a493498850ffa1fe4a12ab7c49101764a848d751658af23baa3d1c14b090a06048b28787233a000400187a2aa6b11b4a9a556da0823bbaab5c1951bc14cde01a9336aad31a442e34207850a081aab3c04b27b9525e8bf94970f294b4e30692d2aacb0ad46d0550389620544a8192c4aac71a042c35199852218348cc5561a0024f8c869555f8f26448a92cc48524b1557633c928e85ff0fac08782feaab710fc24f50f3a1e61e62aacc52326415286a50877aa3df1af4779415f82be47ba81ec48b207947be23784f30b0241848f7922ca3bf08348ef51ad8a9246b28c7c015231d4566145915897372e6c5d084cf1739555e19a88da83c323b402e81e0aaab0eac1da86d906bd554e08c816d03d9554624d860295070a1c54154cb8abe532aaa7c28b1dad553681a86b50d22130a74ac65b07b61c9a12dc32504b5354674a8d50802f007c00b80848c070464301554b85060a2c7635375aa2a0b1a301c499010e08dc17493752a96180c33382cd20be23b40cb84cb14fd552e24c93752a96553c18b84cb20be5534043554f810e52a4021913d0105553611b937505d20b12aa5c499010e552c33593bf14fd552e9ba8499010e552617490cea6eb0f341ec81f297eb1cc439b8bf4885700ec2154c01a6ea3002215c42b013d551e148828b1d2d55169ba95439dfa168468c53758b3e168c69040b1a6ea02c2a54c2e9295155060209360a9f753ec3cb51778f16407c8bb553f89e605942955247a3520544923881b000254f63c8919ca8d713f4a354d9d9b3a4feaa9dc4ad28b154e60229157086a1ad42c785c6a17b13b485e54658ae65192a9bc693097212aaa9ac43f26d50ade3c38fd322fe0adaa99c1670fe554c60ba9028aa5f50e40d394f300ca518405e5335890e4cd2a8bc1a70aad366e921803700aa366a86bd0d72a2d54b601f93f8a9930a2c9bf878f0f1a20d47f991870896532287bc57309da498c04993590cb6194c2a890f7252d54ae0bc852ea93b0d74371949caa5300cc04f552782ce4dc293dc47b24f5549611f85950bad548e04e878f0f1a20d47f99521a2da18aa6cec179018a367491647bd81fa048425485d700f201f411f802e85f71db4362425b85f61ef412d45d58bde1b043648689062a1752a8fc5f720014c460629467012a4034021913d2622038c08a831f28de07e4114802f0d6a42e2988c0c5201a4784a2084c309464c42a8ec5c116ad0a361468ed2a76301349d840fb81f203ec05c551b8e62287aa8cc515149946663748d8aa10f1af46a747eb89da466484387eaaa2f107423a9296aa2b40141ec80b8aa271b441a55511829602629ebc05503021e8c001877a90cb01549eb417182e24d023f6c61308f64a5a02bc0570fd91f3e3e78864a4e301ec03b802e85b749c416d4a03808e4fe20e2c10f12dd06f650181c5037a2b82501ca7d0382298a1b5ca0314120dac50f4ad395ca0dac569550f81d20cdc077550d85224a547e7cfcf2411542e9d192eca43f050c90f55098f56074290fcfd1011e003c90f546b818a0d54a3554eb82a653aaa83c4ad286d31fe1498c7ea4ff1a3c93f5505a35a14c22c9c5930ba9540e3c68ff30ada145a13ec27d26b617241135501828637baa7fc45b0a61216642c9354a9fb0cf4090429b808e0a6aa7dc86f284153e640e8832885710ac3c54d978e0e365aa42c47b290953de1a4813ea9eb11fc14e8047014953ce0d393daa9e30314a3554ef89ce051c87d54ed8dd23eeaa75c6ef0a2d53a62c7861ca9cf05848c054e5a302010404180dd264130ae8048c2aa9c7163c30e86870b8d538661890091525537e8b28810a9bb3a1c1488d28a9a71a3c38554d181fa132aa67c29305223a8aa3acee5051a3a1a14dc29b28e951ee2d18faca4c7123c9314bbf807a51ea215d01f08552ef66a781451a152cd65de8b350bc62efaa65c4e50962052c95b50c582a243126d3c1511b4d531e0a88fdea84b050c705523fa6b20af4245923f05d25092287c1910a1d25963458964a97b1c5c5264d9780761e243fb80990852109c0a08d969b5705446d554b781f206caa52c13f027205741ac54858e0e5312a3ec70129894df637d937ca88b1a2430e4b7f81122dfaa1fc16d060e0eaaa00c4b7018e03a296cc30725b1430e23d90c2a5b3013496c53fd89623e2a7b0c57103a537a66f4814902aa38226f4cde902963d8293ec10f1c7536cea5e8de9029e36ca936d26d02792dfe5bf8eee95f31c5493e4aa395462be42f18afaa67f099c12e831e933b26242f0899c9c9f393c0a781551cdd393e72781511ec14b6621484270b3612b4a42528f80e23c226cbc59b095a) (ReplayFast.packedGroup 6 0x2aec59182931dc92aee775814f1cad2ab62aa8a95155a4a3c77c4aad9ab2167c6bd4a9f933a2a76897846f0a552676893899c912702dc1fb859b05e2224a54dc73116dd293e5278a9f155a0dbc54e4a4f8aaa4434591838106da2d1249fca2b0bca271249bcaa10bca2bca449c0df044e1ebe0fc94b88cfb166c05b8013004a173e1788226816f038c9dd80b708ae036c2338531066e50b4449830f0d164e8417980db01c619f49e081eb0b9e17944a48937099a132449f467d919e179445c40b7866e0c3c34480db27764e84a1685dd079602dca5c840907a219f417985d70f5e293c5f48b11186a30dc61c836d15031cc47794a4f966e29423d7cabb1de61ebc2f093668f5f295c2f28b730e622dd233ec2f301b6033c1e78137066e0c3c34480df27764e84a1685dd0bae0fdc2ee82f101422cd4540867d0cf23bbc2d08b271a2e050c6db467d957e177c55e40b7866e0c3c34480db019e037c9dd93a1285a0f2c18c867d25ae08fc17880a1016e44f403286790f5e293c59a47af9d0a2aec3d74a4f85e2042c5408b52816f037c06d8337285a4e8406780e307964eec18786890cfa4b5c11f82f101420c643438a4f153602dc540cb170bbe17945404b1797822afc1b88b88816f0bac0858b1703be475c05b8b5396a619e47774b538b42345c638887f1b292c5e17885dd08261dbc33b852d1dde16845938ea71a2e0544abe4a9b85d62aec7428665153619dc2094a9b821607ac0ef91d72976103405b8ef30e4e2c5c54d8b770bca17846204a9b9de6177454d86bd202e1ccc5bc4a9b8bc2080c54d8ea6962f2d4c555cb170bc22aaa5a9c5dd210e17946c9922524352aee55d836f07022a7c2f28adc95772aec1b68aad0bca2c6255dcbed0bc22d12527c2f1157607ac2068b35149e1ebe3d7838106da2faa527cb351de63a143328727167a2cdc5274b3d987a30ec3998c26966f178c4e64abb85e2104c3b786770a5a048491f8adb15763a144f34adba4da04da55dccf10f5f2c5456d836f157508fe11f87ae8cfb0bcc01680210cfa0bac123467d8bba19bc2e943cb866e0f2c33e9585061d1ebe12293f08cfb0f2c19b80db0f5e19f489e882a960b14342858a32953714342858c1895032aa459b838116e50f1e54d8a290bc62bcc5e48c1117fa30145d08c0f0a160f1c324869f15012a6e4e889cf167a2d4c5508b5b16ba2cbc5a883c70c92142434b8a8187022a0233ecb05066e0f2c18f8a9b081e4cfc2099541048e19b6178867d0cda4d6c8a04b05866e0f2c54d82eb081d2c0614986ef2a452a6e0ef81e50f5f0f2c3d7915f06ad1ebe22d84610f5d2a5654a8a9b160214fc5874a9b8a7614e45824a95952e2a5429b8a9aab171af461752f780ca4bda15dc065057602daac4c0cf01be038c9f8939311124e54ac3c4cd111956163438358ab0756044cc8507132956064d08a3b0a12292aabfd57f050e0a4c7a5557f9a7e0a246bd557d95722b042838ab6aa8307e418f5521a44650b29f8c0df27e14b5e11c95208de31b4414286f107874b5c1e155098aca52f287fc1192a81210e0c088432a11197601990fe8cb311942ad86590cba0f6c2bc8726a963119434786db296154f630d846aa89754f440d502b8af21a0a23cc479205544462739111289555ee2b586e9289542ce37490b2aaf3130497447af88a61eba887c185221d55de33a8eeea92b12f4a4a55759b1e353a8edc03723b64122ab9d28502a24352ab6c18524b1255677280711a4d085e10b8954aa4f12744c95521846a00baa4ec591005d4f9636d8724a50f05e450d4fed812612447f64fcf9f9e0272390c72107b2155a934c0b900c6132a925c52507421c3a711c5a70b423dda051ce230146492c377901b0dd61a0478b524b808e492c80d80a31c463c4c37686811e5140ae81593209c47011c14d80a320363ba49258eef0dd21a047794b279c9a16847114a59883a1112474c68711d1294e2c881fe8a93152491e4a438d221a3427f483da11e1a6ca904449889220ca40ac4b1102a145a310c03d0c411a96343868d0b99066e01681ff0d221a342cb819a8c0f1a4434484c28147011c80d829b2496028c340870e8bab22f40178107099509660348120814728b412c8a5b113a11cc9bc829b01221254051949d1429096612c8a2c864b08147464259907a0a6c9d08a0705a20c942fe82590d4a294a192c83d0536011c2398fcd24960c9417789d2864b0c943038a530bc22964340866f0ba9181e20c86812ac10c969d08a071d1a081452984190d5210bc8038a3b01da260c08084d1148509662ee86070bfa17d44e98a5314b20c94102823304b10736340867f0d91028e0238fcd05e2287c340847301460a6c8588a2d093a292c3a18ef31c7e0d8c0e68a0701b6260a3d7c35706b2031427e92288f3f0a9c7e64003828e1e7c0c0800303a21ebc90041a989f24a1c91581a92a4e49a237bc6f70c621c0c9f24b25890e15ec0ce9263017a2c9459384c8aab7184c24691caaa2711d4276915b097a10742439465244e4a7435786d50c6a1c2a8e4c1432391494e98594b6a393210c3c3930ea0cf060c0a1905d261d310e3ef83c2984b0f3c2084bb589fa13ec8a444a5894a128c09e4bb388da4722593c68f09ea3a542ab4b258aa6155427b8e94869b4b5c1a64955866a4ee24a1c335063d)))) (q (q (q (ReplayFast.packedGroup 6 0x155c27b905514960dc4540453b889e114c2ab43c782824f2429d90b1078d14ee2048fc70d161a3c386853b141e28cc4db8a4b024a14341b88de48a7714e429d8a5d09b228f229cc9b30a6f13644dc44098eda10244de853713690f1e8868eea86db050407183370a5a1acc9dc836d03f62a721b6c14101c6453483e852d017a1acc80d91c502320db41e390c305561c2c334868f0b923f1c204957f1805102629c853b14890f1e0a080e3078e119c03393f086db3bcc775856501c614b4204868f06d9102635980e30e16430c277836d9f8e1db214bc3cd297109f60ef83cf036502de05b8499052d04f60ef827c816f19fc19b813d01c650b486980db205202dc37242fb86da233a172c36f157104f609e80db05ca471420482fb133d102606d813d01c6265217dc4d905f604f406d899887f32b5c56e84d915b10bee24e829685cb1dbc172833701c604f406d830d05f60a5c206812100f20fe41b687af27e10db646184d911910b9614b80df066e1034090807f00f20b94071813d01b60db2172d3a30bfa10242fa81f905ca19da1b6c337061a0bec46793f103f2102217dc8c5272a231c26784cd11a20bec46542e585ca091a09ec66502820f2c067922d027a114c1b6466585e2050434480b70cfe19b40f5840d02820a5c07186650d6e10b4187c30f19ea353c0a68d708ccb0bcc05b867f0cda07ac06f83f705e2050414b80e30932434c33295751b1e33d40a694b91ae219dc9dd852c861f0c3c7764759829e05246d6468981be028233bc1f9044d0f1e22884610a550db60a083cb066e033c81487bd078e52e214bc3cb01b60a5c1ef8993240a0db45054669934e0db44d645c993ca0db450744138ed62112187c14902aa381a14bc41301b60cdc18780b70796038c2e4866903d6077c20693c91de60a5c33f8d4f1256379c7af856b259119a619b841307960c3c06d8297016e0bc433f86790d02353c9de92e5279219b44c545c9866e104c178830f05e645040fc80170eb252e2209c6b70826037c17880db0142038c21c80b70796172433f8d4f1ebe19a49de867712aa3bba334d3c91bce052c4c945c98d66104c06f82f101b6028406783cb066e0e043de94b9078e19fc2e443c7a79204f40ef83c704f9172635986b7016e0f2c06d80e301be10e417880a10702199406f80db01421722209c6b701c61ab4359868905e60bc405b83cb01b60c34916901b1ce214b40f5876f08260c64417866d0cd2176c30448f988aa44b246ecab715ae0dbc57e48d39802356a449c263024120be1c08e851569098e13187b88edb293451f853f136d1b962e48efa8cfb1b149db876d0a5919b63368bbd19e919b63368de7029e36c2336c14902863932332cdf31ea605246ad45d78bae3d5c77745d78dda1bac7bc45cf95d22bd42838aec8b93363c69840b78bba4e8c05b43c788b6452a1c0caf515aa0dbc55a427d879e224a05bc67901c6172435b80db0cfa09f41e3842d0b9e175c05b8297066e0f2c17582f3070219b43de94b8885b14b448b868d09e24a942954381a77a4f2414b82f10bba0c6481f801b004244f42168445093219bc24a85b30d7a1c3c779866508d619b41c085e31516129c26443818dca13645d58381183d1b96616837117cd19b655184d91612178c55246658c3a1a3c36d94b1261a293c2f18665154613645844665a21a2c8c1c088dc8baf1adc06d82f10bba0f2c071858d254a175c1fb81192972296411f84670a561af47799071105e23e4483836d11a5175e2c684130632175a1e3c0b70b920854179866d081a0fe413e80b7066e0bac179812100f240fca5c427d8cfa036c1e582eb05e2173c17980e30cca1c5413e86e50e5e1d941e3492b91e614b43b289170c7225323acc3f7261509f605b80e30bba19f42e4858d14223f6419b86b7019e036c11082f10b9e0f2c13e46658cfa02dc2e486b701b60cdc067822107960bc42e782f30bba038c3ac858d14223f6413ec121081a24ac911841d04fa19942e2492b8bba115c23384350a561af482b8ef3105e24aa508c2450bad1d6651787590dcb284451b86e514ab2a842f18af0946f2f742f18b4094232cbc2f18b9e8dcb0db48f7467d816e172435b80db066e08841e585cf05e6038c50886e500f219f2372c76f03d6104c18c85dd20a21b9426486910cf244a42e246e58ede0bc43728a55146e178c5a84a55899e2f6c35e8ef306da2e6a372caeb154512ae25586e50d2528460f58337016e048424e8fd88b930f2c05b82f10b9e0bcc2e480e321d6037c06d822703f22a7c52a8a1103d61dbc209849d1fb24c2a508ca4714221cdc55684d915ed2ab617884091de60db44f34a9f87a252e24cec7370e7a30fa49fc07900ce42042ec4243879a090ca5c45cf8796284c17885cf13d1224e56d81ae8f7b0f3c1fb93c9224d173e06d85cf133d10b6296914d0eca245c31c86d50d1a10b233ec1eb0241173e1b68ee68b930bcc2cd80b70bba1724028867d2a4a173a33ec0db05e2224c071859b016e172498e8051260a0f2c9738453238204f44ce45c985e202dc026893f093a02dc2cd822703f224fc449867d079610249de841307a2036c2cd90eb2382184411380e3066e0a5c09b85c9133a52ac54f45c9805a17742e487bd0cca2ab455d8d290b3e3bbc67b81451a192aee2aa928f1b66) (ReplayFast.packedGroup 6 0x8fe228845700ef010c03b91e28473009c1cb83990472038c50d4239804e0e6c1cb823f06da50bc22f834f047211c4322849f0c2a01e418381ff27e10db619b802707360e141cc8397047e117c23194350ede4714501830729e2198c23886790ce6127413b86450b262d54746836d081739b42058cf502a236c2205c40b1cd9118e1f9811688bf08fc013920307e652e211fc679047d104ea808e548817051c0a58d0a846b019411a43fb989635041298d1487f314e4ac1423f81c608fa1e5c6bd19e90e064cf8a13024a26e21b6c9891336080c4c5423f804e0e6c1cb833706320e6405b8673082608fc33a8416869f115c2348644846b0c6411a42619cd635bc0a18e04847f286c18c8239285e077c20284710c8a11a4232861716b2155c11f94d1261214e47c3423988a2118c322423581261b5c80240d980ca02e205bc1eb0ede105a03dcb1515ee141c5834027816e0cdc03d8319081e07ac06c80e3046a08e406f80cf04c2009c01782e5a726225c26c8886804f009cac44261a74209849d140d9866e02dc03d80d906321d94208423f8a6a5344204420d89b2226206cc337016e01ec18c84110ed6083406c83cb14260cdc05b807b0632103c0f583cb09b2283a06cc20d066e02dc03d8319081e07ac06c84110e5e077c11f850d0d3e0dc414b885d0f4e0b921a6c3c121450b960dd8157024a14dc4db423f866e02dc03d8319081e07ac5258665041b038c51d8337016e01ec18c840f03ca07ac071852d1466036419b80b700f60c6420781e503be0f2c071850b041a2cb45f2812506e24f246f2420d81b2142c19b80b700f60c64208872f081e077c1e580e30d2e083417285e3047e0dc476982550232329a11fc0e3120a240c11f8be285cb1cbc28586970d7e213441c8a0d052f0dc49e1420d963a2d0c1e0812506e21b341a693c281b3036405b807b066e0c6420781e503d6038c3d7899881b30cdc05b807b06321dac208407b81b217749d180d901b6033c1b680b7066e01ec1a7845708a20834a9087bc841b52e41b680cf01b6036405b807b0bba0f3c14b820d07f224fc3b6420d866e0f2c1b680cf01b6036417280b700f60d3c14b916709322a841c08ac5156a0b4c769407b8bba0cdc13b902f00f601dc03f820d117e2304017434f81b2036c1b6834f0f790fe61fc8aab16250fe61fc8aa70bbe2aa21fcc5e30bca2c421a7c0db05ca03642ee836d29720f3c14b8a9f07960d3c82883f907f601e424a80bd00cd0fee19b942d042a038c2fa43f9919e233445c434f866e1adca168221016e1c3406c85dd01b60db40718435105e414c8018661082a04641fd42e5816e0b9206cc33701b21acc1a787610d890d3e05b80d905cb0d3c17280db06da038c4cc84d913290d3e0f5876708290b961b680db133d036606d836d153e0f2c071833705ca459c1a7840b0d461a6422f80d915f62b7458c8b1b1616141c4628c4310aa4f0a06cc0e307962a7ca5c83cf06da036c19b82e522ce0d3c20586a30d320a5c1db871b01b22b645868b0f0e620fec338807f15d90366071836d01b6102c1e5834f07f2038c54f836d01b60d3c205845f08ee1b3406c8c4309b22bfa06cc73d10aa03644ca46a395ee2c4c26c8b068d331a643518afa8f5f231c4ca445f88160f2c54f94b906da1ebc172834f016e0fec22f8119055e19d420a4671952e2c2c5528187161d11de57e8b0d09b22c6222fc11908be10521fdc0db01c60db4a5c833702420fec464445f8422036c071852d066e459c1e7884b08be155446184770ce20aaa23bcfa51af23d2454186ef1efa11dc7dc445f81c6534422f87d70be9212e29a94d11529102e19b82e501b60db454f83cb01c61ab49d082110d8a102c09087d710e617d23ebc07913251c6e5638ac909b22b2c3b591c4869f02dc38641878d9a08c419886bf10961f7c84d87d70e36061c1a742e58f5e036c1b68a9f016e0f2c46589070e1a038c46e852d05ca24ac2838ed892570cdc56084d916321ab46928edd2752347a483c3cb06da1ebc06d80b7153e232c07188dd120e0a1c386852d05ca34b428389a0920f0db406d898a9197038c483892b15822adc5618ab1157e1b343988ef31886215406c88ca9257255449b892a92ab3b4c4a6d1251ddd24de3388eec92573bcc48bc9a113461cc44cf4907866e1ab43b586c491a317f49d148cb8ede2ae23d7c36d016e038c3d7841503d60794464c995238a4c1a463c4d9133d231639e873316351ebe1b680db118a4acc05b80cf01be40a4050845101b60a9c3d78992918b0cdc205812091872c6458184cf15f90b9656c82e5161920be52a8af28f7b266c4cf85e513111ebe024809100f200bc10880a08edb24dc577436d816e0db4386c1eb293d172622794fe86db0504a5c83cf07960db49e485c90e1a1db40a2814919fd1db6673814f1b511c366938dc3028638ba372c6e50a12143460346e597f6142c5ff46698cd214242858c1c8cd3305c2868c288beb0c3406780df27e218442308463272a12aa2e4c14106da0cdc8fc81208a7305045829580878f381c35e8e0c86db0f2c05b8a9f052e52e41e783fb06da47140a093c901c60f1c2aa85c90a7217d4334917b20a919a651d866589b2296a2fac5f506e2283426c8a128beb142c7798de50e7a049450945c9a38a283c5248a4d090e)) (q (ReplayFast.packedGroup 6 0x53c203dc33703d61dbc118827101ea038c03b86b7004e0e5c1cc839b01be0c1c9458121047e172447c81eb027a0ae4276929d0a624d942e687b90d22132403d42b98936127421a84190d4a19fc8188469208634dc16984770e622f2a14dc539298e41ba13ec73113a909c624e89c4846308c41fa89d08463038c03b86b7004e08c42c685e901be0c1c9e385cb093a10d2118c49d04fa08bc07a876f01c60fd403b8027070a0e6c1b08271060e0a6c51c89fb14ae296c509869f0462143436683bf14ee1f943f387bf10ba0ae437a86470c92187c2558a5d11e60f44352872684e309f407a876f03d60fd4013839707320e1419b80df019e08d405082eb07e252e4138838119cd0bae14d8417079e0e04674429b85a627ea14bc8d51406106213ec3370ede07ac09e422f804e0e64a9340f5804e0e5c1cc80f5131504f61e682eb082d03d60138397073627ac1fa8027072e27a40138397070a276c09e8027072e26fc366869f0a1a009c1cb8361066209f41e0834d0fc61f9c42e82970e620a6c54f8547045e1f6c07a849d17390a6e0138397093a2e9213ec69f0a1a009c1cb836104fa152c14d89ec8a971f9c42e829706db1cc44f6427d8ede009c1cb827d134d0a6e3668731181a215484d8609093a2c7a09ec76f03d6038c1fa8027072e0e141b0833716622eb45c283310d9a0db45d88731027a14042a5834d25362c840a3814b079e344414d84168a971f8443193a50a6a161a1b6c0e3004e0e141cb8b850ede0d8454f854704fa08bc5d38b2107820d3407a87d8827b07ac0718027070a0e5c5c286cd07ea2eb434b876f07320d8419b829710aa1f7c1a681211642033c1b6830926a604f213ec3d10a961ca4a35827c8c134a6c9d281230a6a09f22f2c5cb278e10d21fac07711a20fd22e7cd2d1db20a0c74544138826355a2adc53520622c8a29cc5391a5914261458ed8889f1b747f44439891e036211ccd470dd2350a03bc0e300ed080e37285ce80f7114c22783cf07a2156a03bc0df004e0e5c1cc80a10a12080c21c830700ee08e41cd807b0bca18240f583f88c13343468285a719f9179601383990a120e6c1fc876f066e009c1cd838507320e5c11c820300ee0c1c06f84390a12028403d81bb019e08d42f285f587e2224a2f2c5e51a3233b46ae8d611a72051c14286e9158117964c9814719ee169c672407b804e0e6c1cc850900f607ac06f83970142080c21c80cf00ee0e1419b8121279a04f49e485e51a0a338c2588af7165604945f045e5946a12c46768cdf028e060454c4235a79253c409e913108b6118411a45959ae6355c2d38d1c8b27410c1428d128a6f00fc050450ba18a3f02255c2911d1501de19b84ab03d60484101802707360e641cb85090a1612ac0f5807704720e1406f80cf060e4f3409e93c9132605446d382911f81142e4f5898b0a1a2782284c203144e009c1cd83970406277c29b8508895712ac013839703fa009c1cc839b07f2142a29bc6231459142e2558203004e0e6c5128a2d0a12188c2858a508a1301dc11c8f128957080c1fa446384862ae45608ac30e663eaa1fac6ad004e0cdc9d186c5080a0fd409094b904ca1ee2101c85f0405117e600954311a509c609e81b3091e452a101c203004e0e5c22f420388c609c403b8239004e0e5c1cc839b093a142429b807f00fa12ac05085931aee34f46b984010c46342418385711a3a080c5b6459380ee08e401383070a733a2c1488f128a6f01dc11c8027072e0e6419b812101be0c1c20080a11d363d141488d3c8957118c24e850900ee3b6401383990472127403f840107e2033c1838385247e04f456d839b0956291c285c4d914691426013839907360fe203dc66900f5090eabe850904862ee2284c50d0a162ea2231c0770472009c1cb83990736037c18380a108be118c22b447793a60b4c4fe4457aa96115a231c49d07f1117e24e81fc84e301dc11c8027072e0e641cd840301be0c1c3b7827103fa028423483f908af35cc1428d1c84e30e5c1cc80a1060e410c0fe42438a122eba0fec9e513d213644f04077869e1dbc19b834f03d6038c22f802707320c2c33e830708ee13cc276827d09e240cc2778fc700ee0e5c0fe839b04720e141b08443048609c45cd904322b228b45178d370e6228aa121c4430bba182433f8243082e0edc0c3904322b2115c255418793ae27ac4ed89e9134e27b44df86970e62061a22bc45713fe27f4398846286130f3c18481ae8a0f537477e44ab94b6274452883810c46080c6de4477804e0e6c071839908de14c2231c9ff13fa27e44f789fb0d2e1bc43118d2088af410c16989c480ef033c03b436d879e24ec184d23f082d01de1a7802707320e6c03b857308de3f1c253950480ef0d3c071802707320e6c03b83d10eb615cc237910b0a6101de013830b00ed07f601f92ee80ef009c1cd8399069e07ac071823f08be4bec2e488f90aba08e41cb8385066e042c1b6842100ee037c916928b03fa0f341fa83f1061213b4231807908ae277c2349545144d11a68ac904288af34c47b684571d19118e210802f0b2a197c34144578ee638547dc90671ced0c26237846a83fb1084a5c913d03fa00ba11fc45708c501de34684210d22010c184823f00ee118e233853088bf0d3c0f5920286db44bc255434f804e0e641cd80e30a59) (ReplayFast.packedGroup 6 0x1b641c7870a9313108420e86a90bee17124b1c601125d2566178841492ab052c7bb46558842195203cc0791df925463008884927f24fc4b4873b12a124fe3a0873512b1248e49189630e86254249dd3e3201203b2165c3dd059524e649c8f2d07d6392249cc3e507ce390249bc605110924ae39f889892471cfc3a0894a8cab19542e94907862a4072482c6d32171240e210841d005a006495386a90b9523e649185df12512376a3a8d2891af2424494873f125d234e7fa851291a3052c6f048cf830a482a466c28b1e51232e24e888490e3107c44c84df09a621c4986888c915700cc45548c984aa0fe2463c01900424e12462c4b1074d083610693929187123c04984f72a790876108821d005d07fe017884d244607fa460c05f099122fe18b909286c72b4c1b1837715bd22e622a9538912f1a2ca6945778aee4512449d211218d221e29480e50a5d21ee07594b501cd21660268307054205b442c487389ce469a431c7610731215e27b934c90ab3bcc1438ee2909b1084a4e484b851602c415a80011ff90e061a08380907329cc26d84df1759205e877802928cd202e39f873916f5201627c848f2a2d1f9e99388048bd717ac9ad44a38946130a3f2c3cf079a02f2292c5250ec641b23f1c52711cd085e1d2821685db0cec17684108fc3079485a47df86660e5c20747db89da14ba3ecd39d16b1004e011801301cd1f5e199839708211f5608980268f7f427ca2a47bd896e12fc87c47b79ef2388c75847af850634a23d3d359046e4b3a3c9c27f088e11a62c984691a651dfe4aa8d1f051234922c9c4690b2519a602291288ccb19a4332476d88b6114c24f43c7878e28aa3adc4b1102d1c6e141943a8e1b00ec8bb9332870308dc1c046f5a2b640dc8a7900a8de300ec99946e5a2b614ec8b4453189e21b5429845838b064e9a35fca4b14921cfc50c4603a57e180c9ac400b9fa618343ee800b1fcd1ab627194da848b176432b82451f951a9638b89d48d4744bc927469f8e0e1c04341469d8d7a15949ae4699a2a2448a344c2830f6d19f66188c330e7e2fda25ad12f096a432494e4643862e0c4c0db46358c6a190c2354671875a2df476946698cd22e5c3988b948cd31ce439a8bc08ccb2f145cc873f178519860278475097a367232fc333067608a2327c2a12761112e22586248c77139437491fa8c2b093c01a83f88c131b5483b45f586320c4c13d45e9879e06da2f2c4e509021132219c46d086505ae23e816a8b9b13e409c45c98c1a49d2118c28b046116ae0b284f320c249340db455b850a093c9bb454ba37206440ac845b22f1151e23995308a77031c0268179060e12dc0774539890e13d423545378cea38fa281c50316361cec58545038e721d0c587447782f2335c23b8a1a895705a49fd847788ca481c919446389060ad438b864e880754540d943f189220fc21fcc05525aa1e4c7f343f5809e4f721f8c5230a3a149c3bf43d9852241221e1d1d10ff90efe236843d086d0e9e01d814b09ce4ada1cdc6ef234d0e6619f86c2870b0c1c026948687030f64a34434f874e41521a6c39b08210cc6098887a84e7041c797426581d203b4183817c822f045c030805f04e5045e041808504ca045a194c60d090a202a192c5dd1b1d0c26148932285f7050c0c0898685d7178419242b990ae412214dc2c701790a5e5a58b770e6a1cfc3a08c3084e300ec28142618ac6501a121c99d167908d606e808684631834313882d106e3f4c3c88fe70002026a117c2a913ad080e239829e81630ad424280b083fb0f0c379418786521a7209ec6bd13a104962b984ed2a5503d64e889cf0bbe273206fd1f9182610fcaac4077940e0d8c50a402780ee0cdc0138120815329245258731149901ee0a18e0c804f009c1cb83990d12009c20080df00f60fd41cb83990736038c18380a881bf01ec1a74077823201da067c061010901de013830700ed01e676a828b1a5101de071807b004e01dc96d807908060fd41cb8399073602a61fc85cf03f901e60138397073214da03bc027060e01dc35b80e301be02a403c85cb087e179203cc027070a0e5c03b8337027a02a41cc8297019e037c07180f500f60fd41cd869108421a342c68591046a0c240c383d107e2080c03c930d0aaa0494417884b1e31049629681250461080e0138399073601ec29683f5005e0bec49c87d51f8e235c1304187a97244f412340a9866e009c1cc807701be0e5c1fa807b01ea038c2fc813d0bea105c1e783b7215208bc29d80a90bba0e6c1cb83850406061a117c337004e0e141cc8077019e037c1cd839700f6038c2fc85f5082e08d41e790a90a5a08bc05094d10406090c5918260840717e41cc839b0a5a080c2e742318a5a090c2ad8260845f038c29680a11096118c092c3f90b9d03d603b833701e901ee03b833703d61dbc03d80f584360bcc2fd8417063209da03dc02707320e1419b80df019e127411a8337004e0e6c1cc80e30ede037c03d8a03060e0e1403b863b04e208c411780f50d6e10d414d81250ce6172a092c1eb082e0f3c31d86910b1a16ac15c853109da3f1c9708e8d05d626c40928bd9099e2f6a175cce70506370215cc40b0b9e178ca638a3716520494673429b83d60cdc2fa802680f701ec0f5876f045e03d4013839707320e1406f83070142161c14d823f89f2))) (q (q (ReplayFast.packedGroup 6 0x311a52ac0c7018a13fa528c095018a00ba3a7c74f2531293e6548ed2948f15b40878a7c948b007409b4a3d8d7a4d7a51dc0471f9928de99a83fa946b0a4c7744a278296318250dc1f1070207d21a9d37d0d260c7c1a983b288971ba42254a15852a3b32509d4d51da52846183816d184128368ec846a94174a3c77e4a078286373a4fdd46b22e250da4fcc151029e3d8a4f7d3752009193e0b6864f060e046493545038a062b824edc155029655ac77549cf850e3b924dcc2871dd126d608c944093431e243fb92d9133f0504954499d82022a1a4c4d27b12d312fc91949638a7650dca35946c92bb12f43308f588dcb12f429886e492b705b41c249598dda3bba4a8c4d71455252e27394ac928f005498049258c2e2492253c4a7098925161ef8cc6928313c4235493f96023baa49ed2b1227924de63c84411d9524d60ca8db49263055489c46558aea19522fec59b0bf924a6065813e9197232c6ee46d38b3e1b4a482c48d1209249627b846a924710544758a16923b0b4c5e3491b8542506a487c17f1db64a246e04909853e3bb2482c4f70c3611aa47fc7b326e523f60d384f929e64d4c90e45998b3244ba47cc17b205123ae4518ee307ce3b4a467c4ed091e11aa465c0c50b9a3d2a461c4b928d6452245ac6ef20e522ce0b088b1818a22b6926887691530f8ca4648a798f24a2462f48a387c6446a450c0e30451087636a84fe8033006410e41ff803207fa44ec019118518d600c86348a63006429846a380321a8a3ecc0190fb1182600c8608913300648cd424180320902139c01904e5225600c9270835300640d4489180324b5a07bc01901ed223600c93f0911300647f645d5803217523f6c0190fd9221600c91ce81c3006407046d580321b52440c019252d1b5e00c86d690ef006491448718032485a42dc0191fc91dae00c91e48ca30064328446b803211aa066c019019900be00c802e8ecf0f743b2c54d07711d861458e2c8ea7007c87746d38962109235cc0bd00c60f740d946a1a8de461232ac6550a5517f6305862686bb1b8c1ae447d88fa52522f9c6e90e8917c60aa9134844f089c11281fb0d721a4a2f7c159279117b61d293b8838f08ec2f690508387462c8ab41bd837a071c0e181bf14c9174e0bb928b012213cc291c019018a011c9158139249a06dc32180f90206478445980e688c31cd439c8a5a8843148c29083b4883f11eca058f5884370cd410d942c883b1a8442d43b98032442c9ce872885fb0bf40a190a485fb228c6d442eb86460bf212dc03310ee54a2106c151119d01fe1f190d4805b0c5c86c402ba4c24084a2b4019910a127400c8f0d00fe1d741dc4019803200b4440802b112100b603f86a7005908161d4906c805b224400c888100fe1cec48288a080571d0c44c401980fe1d9403f80190d62241410688a080431d944ac4019911200b400c802100560814465939300fe1b4c210841f0d261a9c438420591420814106c20d11962242106cf0d00fe1cdc44c895110c5081603f802d0032008401587670ec2083203fc89d0bde01fc00c802105d602040428069272a174c23087690ed6107430093a3200e1a542f8958711d6251447f890f04661784102825a8be301fc00c802105d6020404284610c024e24444425b86ee096a230c4611131174e03f801900420bac04285ef112a10842f8866b0ba51186230807f05d600b4015801900424e4c040939509a62232230c07f00320084175849d01090bae44e82eb0cf6296444241eb83d63f7222cc03b246d107635480190042021404085fd200d01fe44e89370492107c175867500fe12742bc84c508390bf61bb82fc883b0bac3b48459114e2264175876f0ed21cbc210841d0be6242448e84cf1236038c81a88fd11f20ddc0c344599252135c48e4451862e0c7413d407f85d6114422c849f00fe22a43a98460915322c454688b5115a248c45448b5916a248c26a8934916b24f426d8930916322c4492893d09be2502458c8b1116a134c456446188c2107c22c84c5125f1324082855680ff114422c849f126e01fa495c0690889249626b84d51295248e26884cd11611d4e3a983b9805a0064010802b12450d2e36683b906ce0d2a491c871272501fe03f8a588fa335243778d568f4f34243778d0288cb11943e84603837636aa2c1d23f0f4d14e60b9858286fb107c29c40b7867a02da0f0c1e10c050de61bc837c8fd713b43f54921807610a2292c3a90a4924661b78a76922b122c95a490388de43a2480c7672495218e35388628cd310fc33442eb8dce0baa477c48b21ed0ade01982b691af046ca5948c780ca3d92408c14710211fae23794648cab15d43f544e9890213a22fbc15328a117be44e82eb9e1a0bac465802d0032008401588990e7a4e4a175c2eb10be22120c4c1891b510bae4408f0d07be0bac38a8735122a127449742eb9e1a0f7c17588d705d63c3424e892285d717dc175892f0bfa231a175c5f712c617dc4b485ef12ba211449790891202256c016801911de08a417545ef8bde1952472c60127c517de48c8f0d0e82232c49f93bf1242240c4a288e50bed248630089209207166c475802d0032211432a822911fe0bac4a345f7a0ca17dc48148e58c7a26222f9c421124a17cc472491992563c32463c8c714b1245649f8919122a1ccc487499b8d66) (ReplayFast.packedGroup 6 0x604a5f41f783ee066a58cc26926c524f600e893c958b0a54562486b90d64d5a550d2471e3922ce02780dd0869155e0a58aa08aab0f6c27ac5570aaa13d4459453d9fa614f2459c4f711652bfe14f8e4c91ab09fc16c88d5028208b252bcad9217d27fe029934a93b713e423548d785a211a4154933514ad1b3e4ed8f508c9b43c4653424b87c6092a325d30f03022bfa307c0b90022235a2d4c71713fd162630788030c9a192c36785890b5117be58c85ee916313cc0b288b096873b4c820814f1c8d2d069288402967f05244244b3d808e02440b093790142114c2914b37857a4a7a59ac19f06bd1b96129949284bb097433b447588ea1b92598c17327fd2cbe3bd81811b912cb635e8bcc96570c74a3843d387a60d5a459d08525d1123627c848d11651e863c487a128ee4672371d16104811b8637086e286b30eac19b81f486af0d643708356965303a4a87947f10a522b627c88ac964f46ec8be4b23a12a4cb2590d4d927612c7e12494d4928b0ac44a24b1d82c6264a58dc4f911652c661a890948dc71b8c235475fa4821d7c92c4ab5860e2ad258bc307102e0bdc9269351287a0c7a567cacf05ed224ea4582b5106e1f24878456382a6158c4494b15891e0174049847f24b6426481482c7219e440c11e80cc91270614449956c962705cc9be888a8653139c194405b80b63692578c16d15e12c466eb8ad31e812c3e25e94ba961b010ca37808096131bac3768f44960f0a1c88c4af182322bc2582c4a10a51016e7c593330f0e3f4c3c7883f0f8e016c7c54b0385162b6404d4aff9faa49621f9c3f3075e0f54aa94afd856a34d24a6d0a71299128e8f084a301d12bee3b193688a87150c8f34ad98f1e2b643c34af78d7a3c4257ad009238a404480092fe95e74fbc97a4af1860e23c2577c2b51e292bb61fe83f3063d016e02d8f8c82bb05740f8422b807608aa575c4b115112ba627384e51bf52b9e01c93ce95cb1fd47e9925891a323447a881491bdd23460aa88d095bf05945654add806e483a56dd0a1113d2b663e3883f1fa6016a3acc1430eb2378256bcf4f15a637b256ac0c50c22258a569d31f0f0e46aa568cf9923ba3afa566c567159905a6279816920c22b3e926941728812b3624184eb028a21aca2e402b8c1a00aa565d15f249a51cc0db4ac98f2a00144014481883612048bf4a3788361204ab6453d8a7a002a106c4830419239e0ac81ee841b00cc106453d84de14f492c420784a216841034821a47a49a2388d335146d1a8e34595688ba3061499e41c7821e21fa067d051038e033a1e4c03326550cae410940686230604a2e4233897e12dc351405b8516183415a84850462212c7f3826f24b20cac3258233268a016c1e483108b174964240c79d0651118e38888e70b8610ea1f0c119142109369f287250dba11aa125c2871591062e15a84810e2e368414191f327ee1e3c3c3824d04961f1c41f8fd305be118c326925907c2162c2e8818b06212b2688392de8a8720842a14a75907229d21abcab106ae02542354ac7a7c62092562c16d023253523b2c45b0ec90bf604b82fc9087050c42149f993f2394244dd001113523f624788fc80430e7c0104767812211cc328866b0922196c3b380bc8eff187c3bf400b811a002a132c04d04c9164e30f859287e3024c1f845d78e5e175a194c08d0651090e2ae8242835302540d4465988ba19620dcc89903712b0ea1d8f889517034c4a3491d967e24745a448fb81ae251a47ad43b1ed923c64a38c2091c72eec5c8873517710db64f4836d13d5238618083ac91bf1af45fc42d385a6238c46f82d511c1238e16c82d711e10b4e47a88e305a623ea53ad31714e906260c48da31cae06046f84189831236440c18d8c90af13d442b4a5d86762a2a44dc84520220892430c8611135145687e85152a321d0c52e4ac181a6005600a945e957f13744f04abd95ce2b943988ae286c70d8c5668ad106ce2b3a50ed41908c2546c50e493383de30940fa427d93a609f44e848af9266252426e88ae95372ddc54d8b6a95770f741dc485590aa34da544c03b15110dce03b8372940328b45158731145d19f633e8bf5185e1cd45f943739de60dae28a941886d30dac1b492fc86d728041b98a0880ef0dac03b836706ee280255ccef315762ae46bb4abb82aa05247064ab9829a33ea1bccab716fa0de45e9836917ad2ade1ef8bd116f92ad6062804d2ae203ba140c2811dc92ac63718358954f2a9c5a44aada66a3912555c04702c24f2a554c3dd25312a9e5b6873516dd2a8e3c5886f25a917de37685f707ce05fca7b8382954306546304a9fa6da467254ec14b09ce411a54cc10f19fd083602a820c952f01547f74403880602e254ac03d24c909863c68ff321221e1c4038151030a120c13091a890d71eb43d587a11fa621aa0cdc04114a10096012819a884b0c542074261a4620982084c041258e04221e1c5a304a212c435e83c308490a361468e99050e3a92350c04d060e05b40898c1a819305bc08c804309e60314064924d28ce1a8251bca3718ad11662d18458951b224413b4a8b854250c2541c4e702964b42540c0430232500c0ac936103264c420c4c1850311249e8d9892694fb052c8884a77832217ba539c3eb0ade074a532d511233a36a252dc4ad14b305448714a5784f226fa51bca3704a2)) (q (ReplayFast.packedGroup 6 0xc45d2823084731b3c243857b0ce619eca9a8d13101208e42ad8d32847315ec243867b0ce610f43678ee3047215ac236891f180e1b5480a87090d6210ca404c4851896316462e860d050a461c4168fd31012002c92c826f09c62be2367c6732a6a34ac367803914ae1d4a411c5f3177e208c5e386151dad2f1ea9a8bc72aca32325e3d5351901208ea9a882318d92efe68d8bbf0c2a34ea5dfd53518a1295e30a8ed8903b00cc5df475399322c0c66446cf9d8e3a6c52b8c768be7049c69587530cfe1b3c5e3867917924a3c77d8f6b17961a0477e855f0c1a0a442d0920924ee20cc65b881d0d7a1c5c2f94bcb8abe00e45e58f6f1ee6168435e87170dd253b4a7c8744979704642c2913b0f992f1e33c8bc68d9f19e45e38bc9251e3db433c86ce8f9b3dbc1e28f4e8d9f00e40ca85351dfa0f1430682910b42482493b88370f22027c36787cd144d2f269478eae978f2f1c5e480af0b923dda5e4d28f1ef12f1e76380af1d612f067b480af1f151d4e69581270cfe1d4a310ccbf1986188465d4a7d921a53b23a9cf030cf22f1c34087531d1a00e45e4475388da55843a9849d14561af45e08ec28ea71d4c5158a250d7a157c7cb475394fa1d4c5e0494988da191c24a8cc3197615ac35e87171291179630685e4978f11b433c857b0d02558453e8039178e2f267ce91991f312f1e9c58bc18b923e8253ece8d27163b0a310c62129d91d4e35e856b26b9179637485e48c43243431d42e1a72e49820e6c6ef14fa01b2093c1cd1c6619cc28081270cfe1d4c2c0816f27aa17741708bc10c2a188476f4bc18c2a3b52170c03308de12140468bc108363a0c15a917f05c21e543cd87f7107e24842c4d0e5095e12cc2c447538ea6321a5d4cc9717232c0c65f4621852218820e6c1cd1c650f6673b8b031c890a3672d8b031c8107362808127039a0f64146803310462efc76e91bf1da9208e0198bbf1d050a361ec8823051a2e446408c8d23ba32125c8c58102de010408c9145280207bc33a83df02fe2f0c2a784c5150e12b45d487c19dc63cc487287fd103e3cec35e8f390e2e15943a4428d98da16040b78119228a07bc1ef817f1d320ad492c87c11d5e1e5413f8d970519208e1ec816f104600e45e38b9117922c0c66a4bc9a3ba002465a4b91890a023464e8c95193e168c5c84bc78b0205bc08c914503de0f7c0bf8b0f17530ad414187c0961f2ea479e49e788de222c57d868290470f644118c7300762ef2411c3d90b02191c8a289e7080a1a0a1ecc58102de12f4479915b273e45341ec8033177e3a6479d91bd0b923cf21ecc581161e456c31c90ad22b6166c64b8231197d07362c0816f0a02049c24281cd0cf2208c5e38033251e4fcc1ec8efc978f00cc94793f31d6a1e2404d94cf080244ec0f8810b02fe2f12411d153039a4a3c64241cd8b0205bc95d8485097a23cc8ad90ad217a2c3c81b86af09de1a040e6842d098a100441181f102fe321c5e2c0330ef52f0e42293e301d52f0674b8b031d692efe99a83f8977b31bc5818c7a97771c5c4c243d98f120f625dccb031f052ea61488ba91e61279e15784191aa2279c7578ea91d7d2ec6149809e884b406c69543cda81a0f342124ba7974e028c6e04baf806a015412791c6975b0d840dd818113521efc4f84235a3f2111c21f866916ae086411a414587c606040a28bac8ba7174c24388b0975b43cc92c4bab82ee46025d4c03d1d212e9e0c0877a974301545d04ba58b360efa270c57109c12e86a7d917e973f03dc0904b9d8afe51f25cdc185030233ca004c251050a002400080b08013094415a828500112e662798ade972f15cc3ed428f851e2efa5b7d17f021e557a356c1271c6a42c46968127824e2dba0b5c573120618243ed412782d6049a310c485011a183420d8ff10c421fd437386ad0fb9049e66e81270ea62e5c6244b7796ee154a5cbc67f0ce616040b7846f1a7618546b48d1b05c216ec6aa4b7d8cf63b8a3a9c4430b021db40b7804102324514a6d9409231e4eec07343e59ac20f9469c4127824e38d485881271a5914c65ab843f26b628a2093c12716dd12063638770824f42c40938d3085c300dc8bf87950fee465424041278a62160409382e087cb0f946a442e19a4a338462882550c2a0fe468d80370dea3552093c16f0b02451408c83df03de05fc1e7812719ba04640208485056a49649c0879b04fe1f1c170824904a244048c287531a352dce2cf8b7c8a63359c5cb816f0b024aec1688b730d020734298844514561af46b645318d0205bc2c0846f0c8e23cc25e90bd22b62c3c24a939f0a62093489b84010a2a35b25cbc2d1024d150e2b28542840f1594512400981620b7400482070f852df620d860d16fa3fe24a4cc31129209325c8c41b0c1a3fc45bec7fd0fea20d43ee8fbb09c632aa2a7c6750b0211bc2768487284e222c499854f0ded2dde165855096e7406c33c8d24824f160480d8d25228a05bc0934b318ae611bc24384ed26f615440cc908509922cc444b922696df406c67f4b6d80a642ba5aec17f227d28560b18a1495ab025456a4b099da62c247714b1782c62c5a5adc16f28cd2d668598ef2840f1ed41034b538b3e20525a8c6d31acd2ad60b18ab48f9b01043e64b4b82f2285223ac17908e924f648291708f9b1004aa9816d0232067c49e87cc968b) (q (ReplayFast.packedGroup 6 0x8e47b7867515ea0b2477d819f1e0108e630682311096244c2cd824915e23d3a10fc2d10c8e086c7b4420f824e03dc6958015041e3bd4aae85ac841f34ac00a81270c8e083caae8ed9043704640b785770a9e279a107ced523a6006c77b857b023244ec33c848708de05bc340816a833f15ac59640f784da535a00ac1271a5616ec00a80f7033e547476b8c8700662324783419f8b763b5c0cc819f03930724019917f11921e543c490bf1f31072665e82b5090a023465d8cb9197e2ea42728231109600142f08800833310fc5ab90af0232007404383e104322c1c4ef4113a082412207bc5bb2a6a42f40ca80f70b823b5c643803322fe0fe4464879504921e2448d830f013103de85e95350b76080476b80f7197a3e6415b90be81ef03dc65c8557197e0a2c56c809c81ef00cc464401588da34ac09380150d02079433c85bb08da55843238113047201440e4820f222a44a42cd935b095a4f4c0cc856b144a125c323888301ed083e08985bb08da55843238501041e15ac24e888f092a093405482138daa1c22107c5bb022608e42369561033207220f2c68b0d0e55e20e4c6470b7611b40288cc30ad632f435e81c9124e44548948c05092e166c9ad84ad27a603de12680f6839312744a441138472140423685bb090a15ec33c86812ac2079497385c3022606642b581c9146629244f284dd0d7a4b945e2840102da4d220f2c5010c8e130408981990ad6292435e81c913ca4b94200816d2892145416581f083930a54178906d0d7d06660198501039206642009449208a50fa0e4c033052a066677983c51e51044e0ca8cc30ad6044c0cc86bd197906665138b0b176e05b40e48c8e822715ac280829520da323c374958b191903de07b8620820f4f8c80092e681ef12142a1406781ee019a069c56b0cf9005623685bb00a20054069811325ce10d441285c30d0255840cf8f17093a066426288bd29a2132c34780ed020e1c2410a8861005d067e2c086f4822716ec069846d097a067c21786811f1e5584089419f8b7612f49e984c1222a5134363849d0d0219e40ccc6471e2e300c0cc840102da4f1428a4199946a3c4a069c5bb047211b4028827f052a034c97384350b86087c0cc8c890d0221fc0859561093a156a0ccc58102de1a0421640d38b7608e402884bd0982322406993a327c6401c3638585081a2b6c0f940d38b7612f4069842f0d023e3c089caf71455034e25e82950532121432391150d021c3c24e82f101a6042c06e93491789034e0fa81f301ca0cc49788372802b08e423685bb00a21214323857b090e19e49b590bd0d02558412e85eb085e084c644811307ee0bcc06987d503ca005407740d3aac201441fa8a870ab6034c0ed82150332041c1728272833313249cc84f48227558412e85b30b8642f402881990216044c78b8bc5269242f40b6939b089d044e08980510052085410781f901de0bd40ec8555059d06661fa913b03e6156c069870f0332067c10d82f50dc622bc4528839146a3ed2109c25d0b66170c85e805104320a5410f821320da0bc4173855b1e2e229422781f101de067c00e82472129113e08981d9019a13d4033844f06321f622adca87020203b212ec05125ce17cca26825d0ab60fdc179822501c603940f78199063d156e324855b03e517ce17782f10be608a407180e503e917ce0fc82110be6046c324c0dd10a607c22f9c1f3068e156e0cc90248a8728a45158a23145e135c32488aa88671834149910885c305640f84239887e2c620c9c41b090a023430682e0831700c467f4127806238ca08bd02b093d00c609385f3006208e42ad84331a56062c08b84b1292e064c2a1802b0ce6323a2a1c117292e31b20c9c4431011045e15a848514ae0ad4221867b0d9e3acc75c85431b72010487f8193022d062e75d867b1f0e062c7c7455b9dae156c695882d1039156e76b8d2b0e36156c141956511e9156e38d8eaf096243943fa8fd324b205fc87f855a8e371c6c75d91dd1f111c6e7bb95651d6108e60188127047224d44ce8d2b15f22c3ca4b871b18d92c3e745861519712be615a848514af3abc14182b91959267615a84870af624de221849f2aa227ca49ac0310be6049c6958ed51db216b60ca93291b8108e601881270b5a08e2416c82d0c2a4774646482d85060ad42429565057232ca2d6cd2b032a156c14185ad1047477456145adaaca3db22adceaf1b764ca475d4239806217cc0938238888321440a58934847334ec79b82390cea3b8c2b581951e6223146ea43f5978626740744239961e3a62018c5f3024e121411c8d2b104610cc15a844100620a0c2ad83f509ca47cc15c87871fa6467c005925902fe19cc634804f0b5a45f21fac44107ea00e430a87528ab70a0c15a84850572322a018c3f5056a12142ad80308b5b2ed41df4441856a10f45ab86690cf6166c35a85ad04621b3c220804500d224dc7688543022e36f40c98b26904734ac2428433056a208c416491f856a1214416c81d0506559415c8cbc903b207463a4823887e202674486cfa3e61e1c7e98b6d1fcd10ce2f98ed6847317cc0939535104619ec33986cf047210cc01c88090c2a3b8c8cc8ede901300e45d444338ce654d4242803108660ad42add159057110cea9a8673006200cc33d8e9f1dc6183437484691b1500c66378bbd18f6) (ReplayFast.packedGroup 6 0x51c0c094df0a2101b60b18351249a08fcab1876c8063028c6954015815606ec04780c90316025c018815f039200ec258801500aa490ca4b88490ffe05543c28ed31f8a01b4124810b10b1005664381c9031603240cf855f015606ec04b8031096200542808a81074e371a0cfc19f1e0907260dd80ab0316025c00a8ef48317062c04790231a55062e0dd80ab2162062a064c08f02be02ac0dd86ad0192025c01882010c3e07242148ed683930724643421b8bc627120e4cf0302be023c0dd80ab0d5a025c0188673033e010c06480150b0204640b7914503de19d41ef817f07ea12b48728ae50f81057e33c808e81930324339808e8193023c0dd80ab0d5a032433c80ab0376025c00a815f00660c9410d415f815606ec04b8015195903260dd80ab0d5a025c0188015011e067c33c811901920a841f083070d42193c42c816d018e4d4407585b10b7e09ac1a984c28193046405580c902be2a02064cef70b0205bc0f78675113e24ca047d0b11e12032420d819f011a183404781c904e20a5401d823924721e1c3fa93332486325a14ac0c9011e072413884b10c1a106c0cf8485011a0a54272855f247211343fa86e90da6490c62e867b18ad0a5662a94971a7d09c606481bb01561ab401d829504e23b5a14ac0ab03761ab401d8b03033e3b6a138d3330f1e1e1c41f8462811f03240dd80ab0062067c0e4808f01ee183420d808d04e248e43fa86d3052a359a138c2391ac9023e0dd80ab006203dc05581bb0d5a072401880c90c1a106c0cf824704720ae42cf8271124241043fa89b5011e375215cc0ab03761ab414ac2471e7508e61238f388393032430681bb0156106c0cf808d015e19fc3568d6524721fd45a840c9a16206ec05580151dfa119c0e481bb015600540648485190a086c15a828b0571086e0dd80ab002a3b520e4c67f0391081e1e28eea839318340dd80ab002a03240cf81c9040e08e4642821b1da908e6242808d1ab2313c69c8d5b09ca45fc56488c8840f072428081bb015600c41038401052a1a040b69449060e50fc36c87090d621abc5904207840e10cc0e44207839218340dd80ab006200540cf8485011a191c6ac8d5b09ca157c10382950d02358444d86e90e2e1af43a288691006258483a8966840f06ec0558015033e35642af84e50a021834242808d0fa21a046b0870f0e2e1af43a288691006253c24e892c839306ec05580150192191c356820704720724341817308de16040dd80ab0062067c32384050e024b7429c94c509e20c1c25f83af06be1a141898480839303240dd80ab002a1ab4103823908de16042248ad7039248b4a0988b7251908e6657821b1e6507261038449015606ec35680150192067c56b823903923cca11cc0c502b2161423791f0840f112405581bb0d5a005406484450d022f047b98581040d032685881bb015600547b780c9097606ec0558031002a355411c8f30897706ec05580151dfa06ec055803104d22b140648467086706ec0558015033e3dac272855f1e9e17c440c88350865119e0dd80ab002a3552064c1bb0156005477e81bb0156005401886ad08ce032476a82311096166c1248af0819306ec05580150d5a067c7b581bb015600c400a8ad701922a02233c0ab0376005423391531ef1119e0dd80ab006209a456280ab037600547a780ab037600c400a846723a62a04062806116b61c4a233c1bb01561ab42248ad3037602ac00a8dc4889306ec05580151df2067e858819e841f522c3778448833f06ec0558d2b024e080410784670976187c214819f190d10a601d841b056a1214046917f11921e543cd87f7107e162421444bb837602ac69584670076083c15a8127033e121425d917f05721e5413f89a1160d12ee01d8b9088cf119c33981bb015634ac10782b505a200540cf8485190a01e415c4467837602ac695820f002a067c6428033064b232477d421b806623245dc420f841e19e476b420f815606ec695819f041e557410d84b10076049c87287ff0f0a320402a8851210601b47e2814102aa09fc08582491425086e05581bb1a56083c00a819f024e086c192846700aa3b6425ac03b0af613b4237816f22864554256877d210601b47e2827f1a3e12560858b1e88cf02ac0dd8d2b041e00540cf812704360c94640420f833e06ec0558127002a34ac107867f1da9067e0dd80ab2162067a0b5c48702d5118e242853c889f058c567435987fa0d6221ad2c1162910b602884628533058414c440d8d424d1a1fcc04315e90dce23788ee866340245e1430f85a22e2a179c4670ec90bc618a933885cb11c444442cf82a617da165c77106e50ade25d84b485330254291427388361f9a12ec60d1a69002e242800a843f18fc37b421b841e0804242857b2aba086c64e8f4308de13b48aa82b70efa1e54299421baaba15ec640819504363b646e084ed284e430c76984ad167d086e0ca8485011a086c0b78b731dbd086e02a841b090a02346eb8f450c1a3fe43fc91fe841f083c76a86790af6321401987cd032a0a54200944902da50fc36c8b3503e1083e243844521823bda0cfcd2b002a049c10782b50af6121c49b82d10af60ad40218647043e091c10d819504ba19d457a82c91e1a067c783425da65237fa10dc64705a2086c781424780762c0a10fc21f00860b442bd82b50c8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1400b801505b608d2194c329077f111c31e8b568653001464342db94060ad432380ab05b647e40b082c9031206c44d442db9946158c65840b188c602c416d800906523bd2195c41513e10ca600283292a3a46d465c4329865242b47814329923e34aa16dc673001102c6004846301623bd2078c1510ada0614ab6924701e21e64848923081e312140c2832b2ad902c62b682b5002e191c05580b101e20b2424e89f6816302c469595651d1102c602793dd1e0d00262318005090a0ca40588009196a47e40a0816102ea05dc6fa8eef1ef20604273856d10d500260588329000a002411acc8523f205dc77b400981620ca42398463056a001400b8647015615b44498009053e328c8fc81610592378443c818109ce162a004c893056a32148fc816102ea378475183ef0012228c33d8f5281630ca42398463056a0014058829f203608d416d8cc91dde15b41f1856302a604a46678c690353121c0d442db846a406c0028cb9112611cc14f8005194902c6194847308c60b6c22391f9087e09fc45994e5010e014c12480b085b7118c19482db012e10940028c8885b711cc15a80050ada0efc233844723f210fc13f817511665394777808700a60f8c12482db1fcd119e002856d191e0efe1df844723f22d5c334843f04fe05042cd84ad29ca4f8402987951fcd0efe449860d090a0efc646800918d90efe023843d077e4c84256808f1906230c630432988c60ca477a44499076210441f87890f924ab4939809c865300141948d2b08ce166c11884490903001465f4467a2b62d5c65c4449a15a3e2a1ecc2b5002e191c05582c9055625344eb43298ada0ad400b864701560b244fb849d13e50a8e4498c4d05162b649bf428d830214449229258845f02ac15a864703930b24234822e828b121c4ed4127802e001464040c996023b4a002c295000a0154a10877d0fee1e2401b8485021e1dec0c0817f15ba366c5d080c9002e05140938d2a828b21fc954892121ca09fc0a0814f0b3612b476992871e8241346eb40c9852a001402a94210efa1fdc3c48037090a043c3bd818102fe2b746cd8ba1002e00540648127824e41849448f40824f00145d08037090a043c5d340c9806e34ac9549049028209fc5a188cb25b2164a002c015028a38c406480050392051430a9023002a389a002c28d0b7607248bf87950d361e74064846d0156049c0a286ad002a0a8c46494e7000a38ec1948da885472bfca458e76851b07240a280150c2a387a0e4c015002e051471640c9828a049c0644145890a043c0e484bb051a45fc3cc9091028a132c8fa82a3092e043c9eb937309010516146917f0f361f1c25d81c9021e005426584f5056a11cc055829f07b2112423381451dc913d6265828d22fe1e6484884bb08e607249b9829f1dc9132e146810f175e072474344bb8392049c694449794062aac0bb8f51028a37ba240ca0315563782233cde121e237d2224c4730ba50f667bc90f11ea10a3622481c9821e0f64146956703922dbc5d790231d19072600b83d9051a049c2128f37021e12149eb856d002e280c769815323da243c0e443d988da0a341ec85bb1756119c15a8b6f22fe1e6c3e384811f5a43c414f8f5e890345fc3cc909116de4dcc484446788ce2eac00b8ed888cf043c24293d70ada11b40348017002a0a7c7698153039205fc236829f033e4c2c6e0844d82c2031409c8ab128a50f66146804b021e049c21283d916de45fc5d787950f2e1e64746869b10de42441df80730b363a2c46a92091d1d0f6600b8ed9021e005c24293d71d06121401a910f121e1dea146c12707b216ec1468b6f1a610f660348017015600540878647051a0ad45b78baf1d1a10f44bc89f3261651fc166428d824e005c6924127802e0054019844d08ce049c720828d119219cc72c4127812e02ac09391b507b1119e087848511560ad4231c0171dad113600a844d1c650f6604b80ab024e16ec0198017002a0f644648e2c889b005c242810f0cba22ac15a8ed88893005c76a4117890e045a219c67b0b0e28942b385710ada3eaa214d1c918c1005e2148017190d10a62148295021e00c401984850ef606042198dc688530a54087803100661214214865d2402443c3bd877d1e1e05fc3c484f9271e0262219c033090a5282214c0330cba043c5974325821e15b4ab942b9812e0544209401780d20ae419280170cf2282c0184325802e09a432385bb16ae10fca8e85c3010e401c1928f20802f19fc3238031052a10a40a8856d002e18343d1861f04d24fa46e28913142a3b9200bc269008616ec5ab8669087e166c2e18087002e2c0480383251dda038c3f744298c8e00c4214861f251e3bd2214c2690b762d5c21f85c3010e401c19290ad1e210fd60a782930dd6242a1f0c14f20ba2ec215cc2b91e450d4e0d889b0857319e415c8031251e3bf42e48e86857300c415c846d009e177432390ad16ae19a421f86a3231222e42c883c506a63c221e2c43f0cd217740689389064a220c44a435380620a542e4860d002a021c04185ff0036230453f84971d761a0423587a30b0e13e46dd4325887e17744e28eab0a610ae665f85c918e90a5600a8e3284e345a488a4067812a019c528423989f22a149ed41c9a426436a0cfc979093a25fa0c5d1651de5057e3dc91bb2499032600a8cfe811f) (ReplayFast.packedGroup 6 0x5c7a3856d02a22c049238ed31e9a230ca718144802f42b421f8b5708da01040628095012e19fc0e1884d00be20c4131806d27bd002604a8017016212240048109192a19740478f3282133204087865d10fe41043308508801302c400b8009192a551c0e34009811a042474d800919310426333856d02a219746378c9d05221684a9186e90cd63b8a058c005002e328479a808d0cba3d1a047c46f09e622c44b1861908d5019e236809500ce216c482861922e10236236895c80cf11b4869804f018a216c30c85c70d6e03b4a3f8a5300cd005e33780051ee211b400b895d1f19005e002865d1981005694a8c7d250a3b22005c1810f421eb45a24009821e0a4443f4005852a002c00b80150c8e02ac0588a0302120014164901b1db20ad46e4818113521efc4f8867511450016084800b0162280c0048017002a121432380ab0ada12c41648193056a0a3400291f9028202340478dfa800b0024258856d03260a34084800518c1064e0848009002e20446e04109801602c40048423002a02ac55581612036280c23f91f90212121c1f74109818a0584023829909464c2ca0b844c816300242318d2b0162192c6e340b188c602ac0588d2b056a002c0028017002a0254062810902c651ac0c98041035213cc9169061290a49342b99417036e039c18e805f03fe0e3423b41a981623c0a0c9c64705923224a42857f0ae61c9464985a919150426062864701560b2415a847103263c0c279906102ca22c47ac9257249a14bc2438493095204240db41939912320c0b2814f131902c60588d2a811f06148c69245016502360c989f70af223aa02dc48708d5002e0478097084a023c005808d056a0014242805b199247e4223816102ea09fc7048eef03020f8c9c0405b811e002c04682b50012005c00a8647015615b4258828d00b606a40938473053e3bbc16483e30ac6064c70841a980b6023c00b91f9088e05d4153412782c247e2047c009011a023c695864b001600140938dcf09e641840bf92590f2a1e2496f827f160e2c5c6474127801202340478d2b0c96002c6ff906102fe49643ca878922b24b7a047c00b1e26002c04680090ada12c41468dcf011e016c00580090846005405580c5024e3bbc1838ab502c650dca359441256213e427d92eb0c0e1a4c08a86b1063e0d449e485e9075d049e00484b10ada002c04682b5002e005432380ab06c20f8c2b181271af60b240c9c9f713e215e420a408f811a15b400484b1051a002c6ff80170c8e02ac1648017011a0ad402d800b011e3bbc0b1879305522abc0a88d32811f023415a8017002a191c055836107c60abc187808e824f054c424408f93ba0f344eb405b8902002e005901b00b6002c004808d000a005c32380ab08e6023c8fc816102ea0b2477482b501560f8c5d68df881e30f8c6f2408f856a023c3af925918ee1e6c14f87c70c99023e0bf8181030a319c9448cc480b7002c004808d0c1a108c0028015090a15b4258808f024e00ac449864700b647e40b081751b85016e239805b053e31940d48eea80b711cc023809118be31e44538c7102c20314a35848709f22ca40c9846a80170024046860d056a121400585011a5600ec37882310516212c1258d8b08921e3c2d293f504de1f1c9a286cb281e209a005c009011a191c055800b1a5600ec02d400b8012023430684850ada12c4047800b048e339a005c009011a049c0788423002e08cc1178ab509c613e40058787258a3592119c3d90119049e2728a3681e30024002801701e234ac01d875281e30024306808d000a12142b684b1011e03c41238c4481e3001404682a3001212c42b6801701560ad420d8647018a058ca3580f10b9a05fc164858b131a27dc4fa85050af24bcc4fe40f1800a0a8c0b18009096200ac00b80ab002a0ad432380f1089e0b24271898d146e054462a40f1800a311c0788c78811b049c80d80170012049c0468005193e47e47a2819b902205846ee408d824e406c004801728f2049c00b808d088e47e413f81751da63b64306856d0dde2444a75408d824e02342438473008e00243068017036a108c0028015090a191c64c856d011e318c0b09289018a13e4594846b201a064e303861c811b025c046842502820024002801708e647e464d8c9909ca12c40a981931da64dc4637408da036002400b9479011a121400b80090c1a106c002819b23f205840ba8ed3046608d479d859f1db22ba41394235802e110ca048fd70216014c90a8eda8467002400b828f1d31066e64d92491931049e00b8edf046a34ac2378127002e06d419484870ae613b4235832b0282050c0a789031da6370411980c5249a165c958913d03350cae00b8235065234ac00491ff25521e3c41a832b095a1fac7698c7f1dc619ec79d432b90920022194c2351a560024306846f0836005c242808d065205040a1814f1da60cac74185a705224a54949878f0f0e12b441a87dd0c56138ca08432b802e005405581691b810ca605582351a56002430681270836005c00a8485011a4aa43c387dd09c60ca42568adf1db647246ea4329801221246954235802e349400b8ed901634fa4004c00901620ca411a901b1ed108d600480b1046a118c50182b5002e005432380ab0ada0b244fb857911460caa1f7ca0316350b6e06288ac846b118c00480b10652)) (q (ReplayFast.packedGroup 6 0x8be33484b9098211b4438822e836b01b4695815110a23bd20c4c14729de204c539406d801206240368d63036a3e2a033c46d10b618644fd806683ff00540dac28b038e32e2036c06d001202ac0c486670cc205e425e89030362064c17d8dff046631820c9c0ab03620b446288d671736066c12a947f205e26920c4c06d215a3c4c004806d031219a421f90ad08da064c33384890cd64f8c24f855d078e06040a192cb0f1a3e3c848909c82bf12240af849e832742b469641898cd212e45ab86b5087e42b42368489093e19ac438858680db00240da8189032607fc6648d730a1601b20ffc1ff1a5a1bc43c5886f262a32e20c9cf8b1dee064c3b9828b038e420ca838c7683ff355c1198cae8327314c01b93151fd61df468e87f7232650da0c4c009015605e40c982d3031207fc1e28272831302ac0d88189130e35540a18dec878b07fc14581c7085232ea169c667088a46b2139c0ab032605e413987eb095a281c4244273815606c417d8e1115ba31a20dac1b51e2635a477e86670156064c0bc846f0912002416882d309da15cc13942d39bfe47247c942c58516213c78841b5836a00246b1828b058a199c7c442c5909e3da20dac48900120b44055846f02f2064c0da855d0cce06f427682738fd62e5c13984b70df6092c39182c50aa6507484288bf20d21ef2162c6fb02f20104168909f1fb606bc18e80c3022a1ef416280e7060e17b413b82d2837b199c2b38009037a0d561458f91109e3daa0dec5710ace19ac6bf41b580120b44055817908de12240da84ed0ae61fac5cb8273096e1bec125872306aa154c1e2941d210a22fc0de4355891211bc0c98179008206bc1aa80c3022a1e4c18380e6878b13b446c87bc86ab1bec0bc8041213e06bc06181150f7a039c47b83070bd90d4e5cd8350836b199c0558193015606c40da818106a106d600480ab036a06c41a8c9b7093a26c2195c4c529a25002194cce71bda47fc6fe430f815606c40048667130e06040dac185036a06220c9c19301810c260628095009e27ec18394410b6607ec44a822885df1bbca8142b59296204c18842a383021dbc4db429587520e8c4dd82eb13550a4e020811d06860202147ca4d0e32283a146c2ab129a2772139c4ed0ca909be2b6819e81bf122406f822e84d309849bf42638ae2445a125c57309da43449bd4247a1224cc211ac3e328b508ce14581c6836b33cc70893e71c1d05d615588a3082a2e32004c175203600240da8d2483ff314456e8d64818311bc244809509e605940629061245a493443b8355282e1ef406080eb28b215fc4cd41938ae611bc24480950325066e087896c82eb002400281ff036a05d47a38d4508e64de44088dde82eb06d476c800903fe06d4692823302ea066c8fc4175902215b48fc8667028205d40b08ed31bb61bbc5a9423383fe06d46cd8c808463359431d8d6c83ff07fc0da8ed8845f12240af8c1283ff07fc0da80051dc211cc335953111d6105458490e6841b1b5421641ff836a002469c80051a8a15b43338d410cd611b477195611479079622a861b0c3245c421d41b78dde1ba40c541b5801219bc05181a9800a35aa0c9c905018100260048f3d001219bc0028f9e818313cc04a87bd2a7d02c6634865d1c1100567c58cbf041a3e4a004ced7251e00540588015001203040c9866f0cd22d5c23690ad035216cc79b81b5095a491c49e8f38835319a4256866f1e6e15b40a184e706123a620c9c66f036a19a42568b570d6a11b424490ad0972375c17e90c90ada491c2358dd909c613dc9919169052236d2060c009018212f4064c0c9028601b464340c998c2043c019806d221e05044818dca81830304064415f8cd6161a060c15f018232220afc56d190e04260a1810f00662e4c5a240c98012372432e8c60802b002400a805b800a3dc200ac015000a016c06481431dc210fc2368269010e22cc4c940c98b7610fc6ef8e171fb209a400f83c5010d016e00a90ad0cd212b4002805b1bbe0bf47a38ea10ada139c184405ba15a19a4256843f08da0014055867f1172016c0c083530302121c24f855d0192042c8f5808700360bbc23585451062269a064c1810286002c00b82911d91016e0028dbf1c160a449238a591c26220c271805a802b005400284bd00be0a4c0648f950fd63bc2064c0050ace3804660810f1085017e00281c719810056002801500be382c66580c1828601b6019911280bf001402f92851921017e2b680970f0e1e2c3c68fd110de3fcc02f800b1d5a144408580c1095a099202fc00527b231aa00ac005002a1e347f9878b10de3e3402780050ada054402f806d0016043c660406d800a31ac6df8a971c2d017e21e867b225212b428892551c39005e82e809c8013002400b805f016219bc5ab90ad1e6e16cc2cd806c80bf005c004805f016319bc76a408f88de22c202fc4890082031404a866f08da2d5c33490ad098212e402f8e9b252a21c486487871e8211ac7e991bb241a014c426405f8cd213042568b570b3610fc236866f0082031404a856d02a22c049238ed302c64ac433381c311722a34363858d028a20bc7a440178012001400b8eff16ae42b42cd85b300be3d1c036c9fb0ada0544064405f96ae16cc23681e5087e09a404388b302bd005e00480051ee20254002846d16ae19a4856859b095a) (ReplayFast.packedGroup 6 0x282451086d122dd02b6433871c8003036c00a8361000600241688005015606c405880df00024c2ca3f89b7059a161c4d4872f05661d5c4de8719135a05dc4d382d5016e26ba000c0050006005406f80db0162042c071814101ba07443348001000a000c00a80df01b602c405581b1001226dc4d981a30b0d00063d58fd30f5a1e2405980ad090600047098fa92a2235f20d1c0050346269c0b482d5096226bc1518df683470e741c883a9135e26b44dd82950f960d2a0cdc151002d038e0028003002a036c05880ab03620024071898682ef1a141c68393070e26f44d589bb135e0bac3e78c0a81c70b4405582c901c626a206dc1632156036ca208163002a000c00482d101560aa423481c91316038e57e815115dd036e0b1946b018a025400a800300120b4400280ab01c64c2ca3f82cd01b608fc2e681a3105604842ac830302ee013478a819b028a1874a02858f0451066e2b6849b0932264c0a88afd13ed05de16882a908d207244ee82d7137d036e055800300120b44071930b28fe0b340b18015000a505c06d9437095a05dc57e8aa115dd05de00289a9131a06140df8fa91afa0c9466840db85a20aa423480db134d038ea358095000605dc2368b5701c653a40a240e382ee0054001800905a2001433480df01c610fc0b184330d0628943b78763076a0c241544177822a03140b192b1008251ac04a8015000605dc303819b09f2493489e831f0c3a22440a284990109066e256800503522a847c641778082058c062801500060024168943701de05dc11f838d071e11a44c582d108d202ac0e489e113d61434577417782c6005400180050156037c56584e3035205d402d8151284612c4a8193230c463e7a0bac0051f1905a67d9828b1ae904162bc8fa281bf159c2b68fa881b7061478e4015802a11bc47c4015800602ac00a80db036200140588179020a0bec06f8e12820b35f406fc56706a1036e0bc846f0fd62e5c25b870109da15cc2438b770496473484240c19bee213c70b401582f211bc00482d1015648b4830801501820e2c7ed8b970c850306a35922d012a05e4237800300120b440608573028a2e5c30e94050726163c9d88469131627940e589dc8183000c00482d1015605e4279924d002a4184237800502d216aca0b864308d20aa408286ab01b603045c784d71729036e53880c187d63caa058c181030a384a00ac46f1739000e0048003002a0b4406f40158012000c05880150cd60304239848d02ee0244482870f08e6228c0878069205225dc06d930b06b601dc1318ef281630054001800905a202ac0608473091a02c42448415005a1efc38f8579211902c606081750006002433580b0832706dc4ac417788e602440bb816a8163228c80d80b1222d05d6001800905a247e40bb866b114610540ba8a190ae215b478b417580060024168866b082a228c87040c18006002416880c101bf19ac20a40c18006002433588a301810326168894d15650306168828c816315c42b68ccc80cf05f48938990802b0024001801500ce02c406494e7015606c477583e31b96060406040c98012000c0588eeb00ce00540558b3d1df203240c08dca81934c5401b877d0f021fdc8488427290237ea058c015021e000c0048567030a4fb43cb879910de42440ea83e32246199c7ad4067802a01a4001800905a202c4775957f00ce05d433380c9011a037a0bac0670012000c0588eeb07c6005403483250789037e0ff8d6e819301a400481c70325019e004800301623bac1f182d12afe0054064806701be366c1928d5881bf071c6b740c9801202ac0d880c1038e2e6a060c06905a226bc882819a81630054004810f0006159c0c293ed0f2a1e643c4909103aa0f8c77790bf1a95019e23784891161005678480030012005403380df203605d465c4067802a000c004806702ea32e425e808d01923122033cb570b3642b4781856d00ce02c40a8893e802b000c00480ab002a030459e8c611916320c0dac181159903068fc817702c23c0c0588ef91022372a058c5d11dcd00560018009002a030405881b526fe098477582ef196106d662a85d1189905d664585d119050306168904105123132058c015015632246458c851892030421440158006002400a894d00ce4dfc1308f0480db4dfc1308eea80cf34bc2e88d26802b00547818009000625340a082d10156030403384430cf605d2033c003001234ac194835515a63b9a00ac0030012253478180ab018206f4001830f0cce02ac0d8866d06a6213c3ac40038a8e0024055806d0a0215b411781b50006054400a866b045a019c058818102121e841e38cda845b532432e8cc2802b054428080090cba005414594c9013a09843358cd280070024168822f036a199c236806d0ada19acab0800318b236046c3810f04aa1af41398a2a8007002411781b500da0f143358667079a0f6400183eb07de08b43d687b1211e207ca7783cb0e950fbe280906e8007043c2b6800319f50f666228c5d030206221e6c0ab00cf199c03343c580120b44333846d0ada14040af8d6718a2043c12a8273833e51fc817849d139508be0368009036a19a4256822f02a209cc1e2866b1b9e06043d08fa1078f1eb453943c58516532452c84e70cd6374a139c43f163908be0da806d0a0200241178d690cd6339c0c081891ad9))) (q (q (ReplayFast.packedGroup 6 0x38e3c487f72092490c22b40c18f22267c06040df806e0004026816f01821ffc87284ad0a5613bc06d887f021603a407580c32a15036e13f92d9160d030601b87910f0a412496a916304fe125458340b380021604026930302de50049d180b301d101be01b80550f221e1482481132552458c037827f0282125205bc03700aa1e443c290490226458c037827f02e61252059c0c325d902b6237888080ff01fc69580ad0cce2b44058c66f1e7902b66958667000200ec75489210ffe1e4499980af1dad028623784ed0ca22cc203fc07f0142323a055c16f1205028603f8d2b01420a2c42786671919028600080af190101fe03f8d2a812b50ec7c5407f812a01fc000928f01422a0468f8de927fa2a2203fc001015619bc03f4095800203dc0568001015e04640508a811a3e0aac058857b0cd60fe453a84ad1512050404a40b1800202bc84184b1058a2c4476940ad800202bc055807e81430464026816d0d420c1c50880eb10f6007435883f3161901fe08c858102de11bc8a281ef0cd60f3c03f82ab012b205c499407f82de04640269401060e28444da8013005206e44408619162501b60b692ae80bf4d74607405b806642fc12a8aa2802f13b42b9847c802b19441258551112e1284913400b812a13cc23540019c660004002c0051e15002610e846a800713cc04a846b12d2107a000c6630012000c00080150016017c00281751f3e15b415a805a8017002c239800102c2005c24382da802f002c0238161014201b4004807f07c6005400180050156037c056829909c602c466c80171f7d02c600285d1116a334447f881a815b001466580171f5101de20a807680ff0004001805e80db049c005405f800a3bc200ad01b0017002c004800300020054583805e802f043c2b3818527da48440ea40158002000c0048005002e01b403f8b07002a02b47d98e190ada06043d087ad062102b600480050006000400b806d00fe2c1c00a9127013a1e3484880b7000a0c4470586ef1602540c2cd8b571bed00567b18deb0ada139c4628a59002a3d5203fc0051b0a35d467c8d530ada0ad2036c0170002000c004800500da42b40d48b0700fe3e7c0a783e3000a02b405884db10923dc2058c14f013a1e34848878f103e0f8c002831103a603040bf867b26f6387438a8746815b02743c69091000a073c9988181018219ec70e407f960e00146f58eef1eaa06040a192cb109e1e347b390910cf6228c7b08ef280db005c00080030012001405890ad00da2c1c03f83e3029e02743c69091218e073c2b384db10923dfa03fcdeb1dd647247aa406d800a33e46a981b51af9005e00080030012001400b848709f201b4062807f160e27e40568fb31dde15b49bf878f0f1a1fa484882cf218e3f0c0bf8579047102b6002807f160e02743c7878d106a1fa484880ad07c602cc0bf81d3016f15b47c640b3800a4f6c1a490f5070502b604a80051ec64fa47aa846d16ae17f40a2407f9b0a35d46a9856d0dde0a240a9807f01b6145a03fc15307c6206440d87e90f660e0c5ae935680db005c2438001011d005e00080030012001400b807f160e27e403680ad1f6609a47df40ad800a037c04e878d21223fcc86381851f5253ac25684b10cd23dfa036c00500da3d8a03fcd85016635d200bc017000202ac02080c502ca41842d58b9901ce190c08191d50ed6020200bc00100060024002810b015a14042b680b7002e36147778e4f160e01fc9bf40178a6a03142b685010216038c58389f926fe532400b878d02fe42442e681d701ba0f8c3348f550316518a071c56d1aa6054c11a80db895a12c43348d5e816f00040018009000a02dc0598d84816f15b42808001000600240028b0726fe09a43c68eeb21220f8c4fc81d68167354c2e88d7c815b042c0008003001200140558115015a35d40b48f6313f20f8c04e878d2122075c0e7855d01be05fc2438238815b11bc2798165245a16ac92690bb172d00062a3800080b700146e84015895a19a2005c005000634d2000c0010006005406d80050016002402d80b30ada02b405b8109198102de2b680051c3231aca64810f23da38744bf85791c2502b62b680051b0a33e462d8181021e47b40c480ad12fd02ce00280b280b7005400180051f1a15b400280090006005406d8f8d0352380400284e7118a016c7cf86690516296a056cd7d0af23622005c00b028e054467c400ba84a35d2000c00101b600540018009000a02ac056930b276a002c2b680b39aea332c0b481c680170014059800b1c3233e41198c6a8167041407140ad8002036c00a80030012001408a80b701ba19a405981770302002c2b689b11f6635d40b48f7b0886213c7d7400b8302050429a810b05a226dc005857907be0e241ce890103d604a44d689a713760edc1e886cd123202b44de41779c1633e49f48df6801726dc4d7857907d6362470e800b1f6d02ce0008115016e037433480db002a0d840018009000a02ac0d783b707ba0f3c1ea80b30ae215b47d98d7502d23edc7bd884f0cf63eba05bc0db002a000c0048005016e0414705856d01c504160c082fb130e051c6ba40e39c32382c67c8151299226642bc8e1c816f036c00a83610006002400280ab035e0edc1ee83cf07aa02cc2b8856d1aea382c0a189a30e32263a059c53501660fac082828e8167) (ReplayFast.packedGroup 6 0xee2116c1b72046059c02593dd1052293c13c872f0459086e0db902302ce012c9ee8829149e09e4397821b1dd608b659284150e5e012c9ee81b700b6024423f848b124a404c31986410c7a472c7e4849d052e3a542a680bc843706dc0b388290c8e408c02593dd149e09e43979013091611fc04885351dda1c5c126863d048a4c745b88b7527c6177c5bc4167836e11fc30f809102ce1a1c3468617043608bc775848b20461b5423586dd045a191414e95770cc619cc77981a304f2293c7768ef10e2e2dc411989070732176c5bc85df16e908ce5a7880b0d822de2116c22d02cd08be30b847f054a1be4322822da04619cca15421b891e249205fd3ab06be0f5405f4167a036059a0e4c48b16823f2a0b3c1b702ce280c339821b043a072433a8b24839338bc774902329ea293c13c89c50cea127477984150391086e3398a03036e059c309845d1dd607fc10d80a31da5086e8118613043a086c641421d8c66111a10dcef105a201a413c93350d4a086633a8ef283ff4a4439681cf87b602f20b3c1b708fe0244245846b02ce0df427d81cf29ea3ba477586910d1606dc81186750cc619cc4b28ef303461c9413c8a4f0b96158477681ef093a09143608b5483df2a6c1cc8aa6836727bc03181b30535073e0db848b02e24fe40088403063a19e4245866313dd059e23f8091036e122c23581671dcd068e0db848b209e47e4960805d2132068c21a813316810726475856f1691059e0db848b08fe54b49a093f902ce004427f80b90a8a4afc3398444838f2d3c3998b4c838719cc99a41bf8d323fe20dec5fb138905de36a87710dba05da007c6b104250036007800d294506e6a2591a8831b024c4674001800206320dbc0011b3106d6186894683630a4c18f41af93a20b644f440f7a50a1e3484880f68353007400880e6824b1c0409241a391da01748fc803f03b2160c0404189831211aa0ccd4892042109a0cac2130daa51120c5ca7d24a9062623281810aa1061634784f7030224bc2a8418189ee05de36d846a82eb1a4430e837c82d318348a340cba0b629ca011c023019646ec506414588de14a2094cb591dd5049e94887708227241ca534109a916243445a4105a9d62434a45410383220aec2a58159080217bc0f640f78ada432a071c2872675037e247952e81b74dcc8669242819f360c2d08d228183198c77e40b3889643ea058d2c51c650286374856f2a4501fe04b841305723f7a037c71107f500164a88a22800300040024061a8763e32000c6630001004e81788a080030004858801280b74f8c800931c80ab526c1ae846a8037139c0a692bc8027199c02d8f9900c201bc05080130066015400d80010cce016c0ca82551f8a1df43c48dff2a223e2a030c66700b602c2009c013003600042bd866700b611b43358d872502018403f8d728143004c00d80010af6199ca9a805b08da33543358cdb0d7a42f4664807f8ad65584524405b8002006c0ca866f00de01fc06780330cd6016c0508f11217e1e347f980b31f3902860508ee280b7006c000806f00fe033c335866f0af6016c77186bd01823b62067c01b00de004c00095350cde065403f8c97019e32241458a270dd215ac04e878f0f1a20d47f9916d230d033e00095350cd6324a03fcd3100fe006c000857b00de19ac35e8d2d01831ba42b58094816f272c4e884d909a6137c4e389c9283a25ba059d57b1b9902866ed80a11e8502ae345832e8143052c374856b10e501be00d801300c342f4000401b9e12199c69580a10036016c783401b802619bc69580a109120004030806f00363232037c00103323232030c0130cde34ac050848900020184643828b0cd60fe40554061990e006e2368045087e01bc45c81c3023242bc043801b00c209dc23583352142290a055c05116ae10fc06789df145628a410c821a814319bc76b407f8cd635b2037c43f2181004e0378efd00de01fc009866f0cce02ca009c06f1dfa000405586670cd615ec03780131dee3c042b586e91df61af404a40138cde0004055866b08de211c050801b02de04642bb91011116004c19d834c8157199c0378efd0cde01fc03780ab01673db4642805b1e6102ae03780ab1ed202dc7be866b1f0215ac37480b2816f19ac7b986e90abe3db4059c6bd270e127404a40ab800212242c090c10cd605bc08c804106560cc40558f7d1f021af49c68a4081573db434e8f72812b292c9d98a4880ff34a4037c00100fe0154695928f012a01bc05580b7016603043ff948e816f15ec02a846f09da455425a877d266e3afa055cd2b012a01bc000828b210650ec25680ab1e0502ce071877d032a4cdc6de93291d8d01be04a807f1a564a3c79e928f00021dcc05b80db00de02ca06dc7ff1ff2490c3338f42816f015425a8e988167110474d409580fe34ac05b80b301b6037c8ac809481bf036c7c980df0f2a1e248ac904881bf4be4432817f20c237fa06dc0370002037c04a8b07018205b43ff80da81bf00042c0846f0cce037a059c03700021dcc1459333210650ec3c384ad1fa602cc75e8ebb25f21604237928d1b7502ce01b93330f1621bc96a82490516420c43f87871fa6042c8ed859b095a50ec00080b31f0e013497c916b1b9102ce33380b2816f4a3c79e87731d3202dc03787ff24863cda05bc001016e1ffc7fc86671e75)) (q (ReplayFast.packedGroup 6 0x122c36a851f0e160b241294193862e488209fc0930e5a1b6c4a0400388f6000a09cc13f057e04e20b4c033037104de4b5897f039625da081cf6900e2358a069cf5100e23532046c6810119028e1b1837b06fe0dc45e740958abe13941af408d8cde06dc245806305e2069418f82331042028c046867f0e5619e491f8c8701a60254081813682b71bb43748eee826f15942c38e3d0e2e04dc73286bd29c104de08585650e2e308c1be895312ae13442f28e60812b06dc2b2923f190e06ec0878587026e1af4a7087171f1a02547cf41378aca52f47cd40d38cfe028c04682330cf2034c2c38e631f0e3e4435e85711f2602563748094826b30ac54740d38466023478781b70916064405e82e7122a0074203867f0466028c04681a50e5619e4069849d09360dcc09b81ed0a1e04d43878eeb03262fc45d1836517bd04de0db848b034a064448a801d09360dcc27e849d017a0b9c174801102b619fc17885d9011a08cc33c9009066e079c09b8f931562511c80a843716aa0e22069c1b7032205740f9870f2012034a051c169014635b20b4c1b7011a08cc2458821034a1cac91f8c8702d206dc0818e6882d33c7c0dd85871f1e10240a882da811b05a40518679011a06847d04169811a06dc81e81a504661cac33c81691f3e3e4c989826082d319fc051838702d2359c2b2807104c23e120b4c1b7070e159433f848b08de002c30580a3207a018c33c923f190e05a40198071051e0d6c08783f524ea067c7aa8eb70ab22d2a0b4c1b70d7a1594237848b0016182c051903d0cf20e2c6aa81b70e2e48fc64394cd0b3e3fe413f87fd107e1dd440f81690bce25143a4438b836e48fc643835b1abe043c2cf8ff90ffa1fec41a880f0c4a1384373953a870f19fc0518233070e0e267be80711af10e1e0db846f0916002c30580a3207a08cc03186791aca06dc91f8c870cfe00cc0388e57021e15c41fa819f24ea3bac2ac8b4b1d650e0e0878bbb1f3d0df638b927d15250d6e1ad8d0e83433dcc0388d6c80c706dc03181a101710dce049813f0dc252920d2c1b709160af40d280bc86bf00cc469435d8f6e3aa4a3d8ec6825b04b4556435b9cba01c473e435980924b3206fc23305ee037a1aac49d06aa4d742668a3886ab133c2698a3286a713345354351856a0eb2116c22d036d091e087824681bf037c0db434d9a3e1dfc699434ba4c6132217bc1b711fa06dc27c81a702020bdc0db834b034e13e409f82c3091e0d5c436849b10090d2e0db81a7091e02f2197d353036d0b4e71d876119fd0afe1ca91b684671a040db829d091e069c05e82bf0cf20b4c24d823285a706dc04981a709f2007409f8063091e094c37081750992196214ed439036d0a660798e3280ef15cc23784ed01e601dc80d8e3d1c5a33fc71d803b053908ae0db809324c615cc237848f09da19ec0c48299099105d6049868f02e901de19780770456108c169422b86e606da03bc34b1c6e19bc333866b0cc63c7c03b8d1f1dd63c6c78c86eb045501de04981b7069a124405c819708de19ac78f92a1077243042c080bb0cce2bb403b434d836e124486086670846513a1a5d01b1a5d0cbe78780f31c69024e04981b686571b948d14329819a0384295431b8ad62a0a188c3e721a900562b984ed090e11bc3358014861f487c8d2430da98e2142184c6a70d8d0a76306829c80af015c1f642fb82a203da177c4ad05a10b6e0bf80f68547545436b8fca82b3122c151819102b2183cab7415d8322057216acd9d11610b46236843d27a10b3e2bf92da859b09fc470846885931a1ca2242c5834e24a215dc15115d50ae65db93b311c505560aa855f07350ad6370835e85671a042b9866f05350a8e2458191017a0364a308a7684a7024c245846a833b080410d412d84a60954710411184a6095474c410da34202c202cd36d2509000601995110f1621bc3c38fd1029609548918fc5153a0444086800700b204b41e087a9000103ce0ce81b6800303cc000429b88de121c2768189030a05d4125829b09910a761458d9f1b150a6e18d87268497121c1254299912e2c120b9c17306b10676592819d0afa123c931943305321c841ed907e853315f40ce92f7091e2c8a14bc33b12860de214ac48b20be20820e3c1c70e821cec5bd42938ce616ec10d428f8aca09820a2c48b0126087c0a2428da54255bc05d828787fa05b484a82730b0a07d203bc0770a2909ce1fe848b02da4254181850f03ea03ac0d4900d200a4bcc9d6426989164302130c717043108fea7981a7100a0f5c05e8439058d08e633d8090846b0c7403189ee846753cc36f8804835b06b47ae422d88e6122c0d394f32a660f4c05e421b88e654c402380a30f3d073e39381ad039d0866526849d145d07c606982970cfa15947d282551e81049e00f865f082209ec8758397243102460b9846f0b021a0c34f853924de1014278876d00ee049c0f8407782e6217c0fa900927124b72025d4e7036e059c1b0847f0122122c02a8219263a012c96680e523ee404c414816706c2190433a8076843318f4809416782ce012c9fc8167077e086c10c412fa4a202d420189ef025e08f4017421b8e5e059c0db901300964b349ee9023091620a423f809104f2293c10d822d1dd6198c31986410c7a09348e5931d1f9214749f1849d1ec6157c54d422f87b6) (q (ReplayFast.packedGroup 6 0x2dc817897e80df009413c902f12863082000c001002711b4027849d086d000623690d3012619ac86b81b7012600945d984310cce0bdc079846d09164f8c260800100964b348098547042603949c1876700aa0b2a000c093004a06dc5ab8667176610c426084b927c611b444e80f3190e122c05a8013082a22fca7e86630426000403d80c70252009408d941b00dd01ee13f81028003009407986630cce0bdc29a8b57190e034c77180cf00f636a473980011cf5034e0128b5701e6004c45f94fd082a02d40698129a7060e5c47882a881a700940db809308da122c5ab8667176610c4260821301e6004c20a80b509724f8c256889d190e040c069811b28364cd208dcb3316761cf459c4103804a089c2344013812606dc33384c127c611b424581030cc6084c00980cf06d6194432d872305e602f2067c025119a3b8a009c1b7004a040c13f8663016a2d5c3338bb3086212e4236889d01e6321c0098ee31b0634446bb8d8704aa15b411380cf16d1004e0db8093004a11b424582f70cce2ecc21884c10206198c10980b527c603cc009836b1a12340432d856b1239040e01280b516ae0bdc3338bb308624f8c25680f3190e040c08d80131a16342468086bd0ad609545b54013804a2d5c6438571021e004c2058d411ae20fac52380dd15c1004e01293e316ae1af45b58c27152201bc2f0947f0026549409a411b804a3b8c6c18d111aee33ec0878255028e15b455280dd14d9040e17b80f3190e040c734807b804a3b8c019810f00f61e2c43791231f3901ee04f8a6500f5040e01982f701e6034c08194c714ca1e34848811b05fe36a208dc0330635040e17b80f31cc20fac081840b0ae209545a44103aa52035e123878c81a7009401982f701e60bf4a94878b0f1a20347f980d31e86390c08784e081a7009404982f701e6034c2b79255264a2a0c271955b1bb9034e18d8da8816b06dc049802516ae0bdc3338bb30862130425c93e308da22740798c870916092413c84510bea156405a814102fa0354331889104260ad413d833b03ca1a4c16694910c22014c83d836b04b6031e6888d77021e09ba05ac025036e03cc5ab866708a215642fa827908da22740f28693292208ec4a181a9036e195c7e540af9b063ef473d81691f610266012812c811b00941544045836e01149e64089804a408c13c89c2804b19e401240718a3207645434031823601b2012c099004a06dc24582f103da046c8d74025836e026424582f103da05cc079866f006202bc01291af247e321c0198097011a02240d28287299e234404f86810f1a01c47f980b5020624c40d040b58062025c09480d280e306dc91f8c87006200cc03882071ee9022604c867f0d0202d41828088816b06dc24591b0811301342038267068e40041988a8b127500960db809903da122c178846d0cfe1a04ab091af212a0c5c2038025267e52ba012c1b70916023404c81ed08da03cc1789095235e101c340867f2ac207443378025003a031c7e5808921a6035c1748346811306dc47494e309fe094a012c093036e122c04c80f303a211b4178808d03da425401282b5235e101c18b86810cfe5584027866f049a05cc018809700da00bc3878089055a199455c8ef3052e0de44c582f501ca02d4894849d03e507460db80990b0207b424582f102de4aec8d740999c6619bc785808d1b8e06dc049923f190e043c0b9860d0c8e00c4245803302860acc04c878b0f1a21bc8488daf00a602e40bf80f703a215742b886811f2e0a6c7c742b3836e48fc643803100660afa0d6d36d2a5105ce0b981ad01e63e4a0d6c1b702e60c3c91f8c87006200cc159878b10de399c0a18f93035a03dc6d7817f13fd0ace0db830f247e321c01880332636399a0d6c09302e606b47c54189836e024c245857309da06220d6c2b31f2505ce3378f9f036e024c29a817309163dbc23681ad1cce07b434083b903730a3c7d041ad836e48fc0b98f6f0cfe0c3c0188c870286159c0c190dd01ee1eac7c5915b11e612f4403868120020d542a04173836e122c17881730372498c0d6831e837306dc24582f102e606e415e831f01f646bc33786810e560ae20dcc1b7091605cc178808d247e02f446d925303721a0415ccf93036e19bc91f8c871cce0e0c7d0417385b61a0433f830d057205cc0d28fac85733ed40d2c581034905ce18680f305b605cc2ae85651f4e06960b792ba82e71af4186866f0d020c4c079872b06560b6c2118f13036e024c3378681062603cc39584070cfe122c018808d08de1604134944f1f960b9c15a82b902e62dfc777889b029219f40d28502865703cc340866f05b602347048e191c363844188c5812a110c360db867f0d0248fc643808d061a36a470d8e15021e15c435e819f068a4d7a186c67f0d0206dc91f8c87006238ec7908143065647f41868e8f0b36257c777430d836e00c491f8c871c763ca4987810f0ae20c4216dc08d00620c340db830f05b60fdc203848b05e246ba187c08d1bfd0b6e0db80310296139c2808423247e321c019848b03da0bc492184b125724af48d790950fea2a242ae82871fa207cc777817f06de45ca15fc143061d01c601880711efd08ce78f8f8f29463e8a02fc05f0e722fc20f6c1b709162cda0f3ccef1a0e358c92e8d54837306dc245808d0d723f2a0d2c093036e) (ReplayFast.packedGroup 6 0x40078045190e166c2b780d5006646743c7883529da0bbc0db8025000216d40078045190e00cc8ce878d1fe6054428081690a2e4a0c7a58b0926a6377206ac025036e003c14980010b6a166c6a194ed10663fcca778ce905a212b40c5863b02821fcc69f40d3836e0094022848b28fe4c2ca7381b280db2d8c354900701a603540368b6080a306dc1a58820801f01140078c86808b10fc022400f812606dc000846d091603d471980f3001e10f42dd85b90b6a19ec134951f0252084c0de8a01049e3b0a007c0690002014400785c1266a04d2028c1b701e6122c4108069000211b41348581085e05cc09a90010d521d7499a900b0a51003e0db80f3091620840348001026a095499a80510b86003c217815d02e6401c0bb8a3312f61354518417782ee1334268897e82ef28fc26d897c82e70d5451f8a3109b229020aec069026a095499a8051093a003e0db80f30916000423692bf225216140079001025228047ce4135836e0094079848b1042000409a89c500de17fc8178005800a25e209ac1b7004a03cc2458821000210bc09a806f0bfe40bc24e8a86826b27244e384cd09a2133c4e5896f13a21614804412d8126544a093c0251e7d041e0b692e281eb009476b407b804a3ce2036c4d116c9003e049800e80cf009420a88a300cd004e0db81a901ce526405c40018026000200cc245036d00060db846d257e10f4000848b16ae01b40258675025a041c09a80191e4a06dc012848b000211b40368b57257e10f40258675025a041c09a80c7158e01441228c8704aa03d42fa806f00f6250c09392a30c820a841ab82ca826b06dc0128675048a321c13c9335026a3e744e589d501ea4e8c80c86c90d824ecc4e089c306421a544e982eb06ee0ef209ac025036e321c99a82790cea091409a89cb13aa03d439d873320324ecc5a64135a66a19d47468d670236272c05b86412032071a083c1b7004a122c2368001257e01b433a812d087a3b8c00c81071e7504b604981b7049a06140e74019812606dc012806d08da4afc21e800109164b9c33a8ac700a22d5c09680b511f6039400c864100ca0dac3f2812681cb06dc01280e4825b06dc012848b000211b403680c70cea4afc21e8ac700a22d5c2fa806f00f6250c09392a30c820daa083cb57020e00940888c86820f11b4096810721a504b60db802508da4afc21e8b5704f2122c03686750002091409688e501e904b60db802504f210ec00889ef062a1b245b1411b850626fa083c1b7210a498c9e940d381a629b206ac4db09aa2d7a069c35314d102be0128b8080db013c0db802509160004063846d257e10f45ab806d0d0610ec84280af054e404c1a680d306260d5c6018025069a0a9c64393a310be1d7446b867081a740e460140af812606dc012848b0002031c23692bf0876421421e806d015e3f2c4f7823d062a00bc81c80d5259a034a057c1b7004a024c2458065000211b495f843d00da031c84280af06260b1c05e868307fe151c18182a9020e1d74a148350820f009406940af804a40e42a380d280db06dc000848b00a201b405783070169040e0db809309160a8a05ac1b7004a08a490c81f913dd02be0db802500da11b49738051257e10f4000848b048a02bc06380b5259a0aac072c67721d627ba05ac1b7091602d4a8a80e52431031e0db8025046902d60db8093063e019481f80d50dad02be0db802500da000424583150626231c4f7406d836e0094049846d25ce014400092bf087a122c3418b5708a217d481d908500de40bc4a1827b067601b403d92a3055605dc01281b7230211b49738001257e10f4245868316ae321c3f1877103fe03cc719810f018d01ee01281b700de000424589ee80df06dc03282371f9501b60db8093004a080c2289085207617d4124848b190e0c5419d8335068227bc00e8053254609fc036807b047e0ad405783a900dd02be1d7814104b62a64063407b836e009424594410365000604981b7004a2d5c236848b0002004c33380b500f64a8433580bb0cc60ee4057827920221144817827b00a24b9c807833b032207d406a82b500da024c012833b0c120aac1b582971de502be01281b700f6198c05a80af00a255bc08183052255040e0db8093015e014403d846d0cd6004c333810725ce198c9508001091655bc18083fd045248640ae934303f602e47e582b503b20adc32983af01560022057c0250cc602d423481b7000201ec24580130cce11b433580b516ae06dc4108663015e06dc04980250cc64a8464393a3201240649d981f303220ad446b82a90ce102be01282a91805026601283150632105a03dc093036e02d4009866700022d5c236848b017619ac331915b21a61304ab082130252026408580fb29fa0dac03d8f1e8133024c0db80250252198c86984c1042612b4ab08c870206046c12480af06d602a43f28417066615c4169809906da4e0c47840af804a3b8c12a80ae823706dc41081b7004a043c734836b02361f9420b833b09be13545b34129812606dc55d822f0179046e0db802506d607bc3f2936e820706dc41080c681a70aa42348c02818f26044bf84d312f902d60db931d23020fc401281b72302004c3359013232e4e0c98e80011f9223943b380bb0cce2d5c643820506d63c7c03d810f1c7d01ee0128ee3190e3e3c2af8f9d04aa))))) (q (q (q (ReplayFast.packedGroup 6 0xa7c15f896f26160d8c80d80f11385016601a80591e2200d400085c11e4201b4236829f006a00040078045190e166c0358eec80db00d402b8d3080d715b414481530dde4dcc41e87ac80b300d402b901b1acd015e01a8059008a321c02b82551e0d015e02b84bd0972000421784ad00b200d40078045190e11b40fd81ff022209c406a85c106f2045a02bc059001e01146438033006a00042cd81fb04ae04442e0828500d607fc03681510ada0c9407b8b010f1e1e2c3c683bb106a21bc7f980b300ae36ba035c1350002166c0228c87001e016401a81fb022216cc2e0828500d601ec1de812d12061eec33581411f9e049a035c10f0066159c03581ff077a0c641f0818302fe4184149406b8ace054407b8b0103060c644fd829280b3003c0228c8700662a7c035805903fd01b66438033233a0a1c1a9809a80d701ac02c800f008a321c000813521be1df43c4806d0b82038a036c4bd006a011400081d105a601b42bf9001027a0c32071cc87077a0c6417b933a80d700d40fd805980b2003c0228c87097a01ac09689030fd649ec0a081ac80d701ac02c84bd001e01146438033000204d40a780e9021601cc3be87830f121f1c0719333042a3bbc75f82cf0cc20a0c57382e30286386a10ac4bd042903a60358059097a000409a80e9042b16bc2de912f23860b02074c059009e12f48138035008a053c0e8800f0376321c09a821502f203a4061c01d01860e2a10ac097160e089c0878a66829f016425e804f012e003c0228c870002170410a82d5204e4bd40d68143029e378a0d6cb0703590b5600085c1009e00d400781bb008a04d4a3f82a3078e0cdc1de8235044508560008059097a013c00781bb008a11b409a801f042a4c6416a9253017101ae02c84bd009e0004169806b0732534410a931880d70164000846d026a028413b858f00d615cc09681850cd61872169c00108da04d405082770b1e01ac25e80350d4648ec91384c4814313b4253406b897a000409a8377244e0f2a02ccf03001e011402c8c86806b011464380010b3601ac0508035001e043c3448033233a1e34848815105fe16ec33d8ec2804b00941a641b7804a0b4a03bc02500ed024e0498328802b024c00a4159836e00940ac427384e606da0d9c025036606da097c025036e024c09741c9804a07240db4111804a04421e8c0930dc10ad604982b4839f073c0db43cf804a27bc0db425384a606da048c02501210a3614681b684d309a40db41f1804a07c21e6c02522550a5614a81b6817f02fc0db42c5858a06da11cc025047106360c681b6828b05140db429b81260a6a0c2c093030906060498180832b024c0ca43cb904206da08bc025022d044e01281128427024c109405581260152106c093041900260498008815b024c05643c781262e7a0b5c09302d50f1601283e48783009458443bf804a553a1dec09308e90ee601294a6876f024c0128a8c873700948f4424d812609321ccc0930ba90e56012885487231d9c0db438faade06da1c5c403036d0e2601288ea870f009449142fd804a0bf203cc02500f100b6012802c83d700940f54383804a24e21bec025120d0de644e81b686ef024c31a4373804a11a21b8c0250d3d0dbe04987d886db00943eb4365804a1f7a1b1c0250fc10d7e049860886b71f940db435581262262120c0930481036606c81b686a700942844351804a173a1a5c915036d0cae049888c85cb0b940db421f8126087a190d269036d0c6e97b81b686330094769430f804a42d2186c0251dc50c16aab81b6860340f40db41e183c206da17bc0251a3d03ee07d81b685eb54540db42f3804a5182178c0930fd90bbe93181b685d7231c0db42e9a45e06da173d4c3036d0b6e91a81b685a346bc0db42cda26206da165d443036d0b1ea2781b68587180c0db42c18126221209dc13b036d0afe012911c857b4d640db42b9a57e06da15bc0252705038604980e08567024c36a42afa4f206da156c0930dad0aae95081b6817702ec0db42a98fe606da153c8ed036d0a8e012902e854340140db4297804a1a0a032c065036d0a4e0128dd4852300946a14287804a3d12142c0251dbd09ee0128f4a84f3009469e4277812611aa066c093019909d601282c684df00946744267858606da12dc2c1036d091e012840e848b009420a423f804a105a11dc025082108d601282aa845f00941534227804a0aba103c0251da907fe0128f3683f7009479d41ef804a09da0f6c02504f50796012827480bb01740db41d1804a09e20e3c0251a2906f60128e9c805f024c01740bd817a06da05cc0b9036d06ae7e581b6834f069c0db4191832206da0cbc197036d06960d581b68343009469f418b804a34ea0bbc0251a0105a60128d4082bb123c0db4135891606da035c045190e0284035824f087a06f4000406b852616ec6894035852616ec21e8135006a23cc68e4035826a0284149800f008a321c000859b049e057414293d5021e00d4171867b1aed00d601a87c30f8a1ed4035415d826a0a4c00085b5087a23cc6b941358b7601140508c870002003c2cd93d51d76043c34440d5804a05a479c40a1804a2df401280010b6a3cf42dd80010b36003c14980d527aa199c0128ea11a8a3d1c14881510141035614980010b6a16ec21e859b01aa23cc0128d3d1e8a543474d40d58e5e) (ReplayFast.packedGroup 6 0x140407985351206028c0878d0512d201da051c90301e25074237818d293600b405189030ae60004276850101e614d453d8a6114f205dc0e5941500ee3412078c9030ae611bc3ed84ed02ba03c40d1874d06bd068e237818d09da15cc07886db05ca1bfc232417788de06344b4815282130c2481c9226805b00b400a809281fb069407e82ae802b46b40008015125619cc115409389da057402e819b08de15cc17782f50082042408e809300520ab2084c19b08de0634329805d02ba0bd402095490101028e23780f3048a15d448187db096e1d44125402d805a028a064c0f319fd00b6079802d0192062c122815d06b6091c19d833301e605f489380010cea02be084804d015d042607580e710f61ad40da80af846a02bc4c540c981e6057402e804105ea0c3c123833b0101028e0bb80f302ba028c02e8d2d000202e4064817f1a92340c92e8cea819303cc0be9127019234b40008108819303cc67c826f1b520f8c33180c8821301740ae80b902fe03cc694925d19fd028e079817d224e028c08482791a9a34241f1810f14c50426079810919fd028e079817d0692000469682ef04b20cdc0848d031b523414051801a821303d400080f302fa449c084856d020a2b841f18d4882ef05dc696418b867a096202bc0f302ba25ac02b899082ef03cc0728cfe820b036c93384e719d503962b680f3224e05f40728105133204262bc8066820b03cc0bb82910cea19cc1868389048a0cc40b486bd15c5039607991270316000407980e51a0636a468284e70962083a072c0011a9615b4084810509ce12c467640b5809a02cc07282110169067618a831304e905ee021817b02ea02120cdc13500ba0a820cbd54901c9065602e804101720a840428381010501a603481ec831301a40f2418580d20742041c083190d02160428c86810302046434087810e321a08fc11f190d045608a8c86823b0474643418384d6321a0c0c25f190d05ee1368c8680fb01f464341758886321a08cc119190d00fe01f8c868083010464340438086321a02ec05d190d019e0dd806682e712740b9416b8ae60a6a00ac2f1002901c628e807082bf11740ca411b823603d20a9c46f02d5053e60a80f4828f06fc07a40c3818a030a044c089049904f62378188825b03a486f40a38dce028a093c675047104964e7805e82430a0402f41118f5e017a07bc46f172d03c60ae855081070174041408580ba0212040c05d010103a612a80f481c706ec1c340d5812e212428340d3867608fa05bc04d15a902ce02680e504520c1c11a409b8b1e1712044c181039d01ee9d193e32012547c9df8a8b01d901b60c888e680d74bc49d780bc80bf0004103405b88de049202cc1bb05fa09e40a3826e809f04d417283ce809700e40258d2b0402086c239821d04a6198c0d1404b809642c4719804b0a8e42c4643824f0402013c0b383e30ce604d40e8808912de015e1ad830e809f0674025cd2b00730004a608c87057a0ac40278443007236847b6403980725304643804b009e110c141813525be1dcc8ee878d1f32424400186751bfa3e740a19330809f017402082bd056202141248ffe80975304643804b08860b9a025c0392982321c153817f050600044118f690ada066a01cd4c1190e0174020813505ea0af4153803905060804000804b009e03cc0f082cb06960a5408c8197088601bc0f781b1066a015c7b48f6b1bda157c54184ad01d60774543405781e600e402b8f891bfa532c7c84057840201bc1cd84590282127450d404f8096017402082bd054e0a0c0008e611ca64e442218e6508b23f840fb94c680970804719804103c20b2c2c0844300de0e6c8a2404587620ebc183808c806b0ad41d74017837600d40e08a19002e25fa01ac9af12da005e1ad833d047d003e5178bef00bd0006036804b043601b4236813500960a7c007820d0001003e80d806c800301b400781bb08da015c00b815f0002011401a9013057e46040278c87093a19ac1c8805b061a0adc0f84057802e01b4027800f03760114643810f00f6159c069819e802f015c027818b00d6013c01a800f000211b409a804b2026460408b842f002e026c2a38175045e083402c8579030a4ba202cc04b0376016c18682b70712016204dc04f006a07ea035c04f006a01b40259181013601ac0fd409b82f60052035c04f08da01b4335830d006a016c00781bb2026460415b804b026a151c10d8389041a01661e088de809f00d40228c8700b2074499a806b009e271a035c035008a321c02c933503a2000421789c4809f12b401a8045190e016499a81d1001e06ec09a806b01f604840278345013644a2035c00f008a321c01a805903a24cd40e24059808a321c02c8255001e00d40dd80010b36043c89187830eea01ac2b685e7033e1aeca3f82a300da11e404dc49d016d01ae0078045000216cc2e18057037611b409a806b29ce026c8dd89fb018a02cca9b83d1245a358a059d30b261a53441ab82c481370114643800f021e000404d85ff12f22604217897b09b2067a04dc059008a321c007810f04aa25ba035c00f008a321c087805922461e0484887830f8e095400085c3006a01b4809918100d609fc15f814105c625bc86e9007203602dc78b85791e1d01b602b8d2a80d7003c0228c87021e016412a80350376000423690132302)) (q (ReplayFast.packedGroup 6 0x4d405c81c9014204f2041d4b70326020c04380432951028609a8549014201442508144825f19cc097819a82670cfc0a5412f833a1b22034c06500ba4a8c875833500d100fe09a81ab017200fc9668fcd025e028c1728133071505ae0308e3282bb1d749d9414f88de000409a892b058e066c32980ad00160e2a0a5c35b047d034e1ad80d280c3038c2c0806100ba04d408c804102de07d4040806f05ea0cec168411782ea000408b41058082041209fc1350e0618c431c8599043d03c6020808080c3038c030809b8ce6026a030c00f1a5601e403040e39e0603cc0718675027e01741a58471026a02e4094866301e2052c2b5800100820464040806f009e138c0a7803b257205042518a550d0e0c1443d414f81e601741a5814b0ad635ac1308d6482973c7c6b6855f09620e9c701413f81c619d40dd80f5216204fc69585dd23ba05742588851029e05040a5805306620d2c0b586bd1ba505762ee813508e203cc33a812902ee1af40b5866327c61b248089001062a0c4c0ae8ec9051e3b120bbc6751e2d05ae000892b1455038e00780e31e2612c403c816a81e304d402e80b905ea066c01f80f12599038e07180f480f7010c03d805d026a0bd408c808100de0b42071c0e3096205dc695828b02d505de30f800e82d7420c69540e38c3e03f407180f505160182071d0b11a5a017409a81190082020403782f505a201ec07141618082046404140e38ee63aea030c1bb01ea4b7c3c5886f0f1e1f1c84184ad012e0524074813f00c205840798135046a0f2c07189de82c306ec07a92df0f1621bc3c787c7029203a40308097027e000411a892b13bd01860dd80f525be1e2c437878f0f8e052412491db0b36420c256813f00c2256c99a406186c203d496f878b10de1e3c3e38149049e09248ed859b210612b4a1d80010cce19ec0b0806101ea476c2ce813501e601ac96f878b10de1e3c3e38149049e1e1c41a9083095e12cca1d808b083605dc0b58ec1043213a496985650ef105de0798ebc82d7022c07a8ec109d21c5c3bc92d282c304d4079806b02da0e147688ecf1d960c44763415da12a520a0a4c2dd1f8a0ac402981aa827f0a64339813f0cc63e6a09fc673026a11c433a81291e320a3c7924127806e047e2b5875a81ff0cbc01640f980de01a2030c135001e024403c806101f201740cd804305ea552408240f981ea03e412e8ff71a6103e69f38ac280c303cc09a817b001e024403c867b00d603e40308d63248612c43fd8ff30461018607a9049145e01843c3878f106a022c20d92d301fe08cc38b8f8681ff1e1c045841b0dd208ca07cc135001e03e2048c0ff012203fc07e80a504d216040078079046a045c30089e90412420a08bc135058e06ac17a95491256010c082c119010103fe3338269125603fa07ec00f1a55024609a800f04d2024407cc60501f1029605280fd02f6024407fc38f00f7010c03d40fd84d204d4007809b0c0a199c07cc5f9016902960078079046a0292072c65b027d029669483011b8a3b940a4816f131501ee08f80b6801f003c33380470a8e003c03d80e5216204d406392cd08e6029433d8089048a0e2407c810f0ae225dc50c8259068a149450e40f9801e19ec78640e5a16238ca071c60102e501ee09a805d033600fc0ba82f50cce0126aa48084801f406c10d90b108e6000402483590406039407c866b12560ae41c8855d00f60004495870f048a038c000892b001e38fa07cc0e5000203e4495829708e60ae43b48019026a031c1ac902d04060124858816101860e2c03281b30626096403480fd16aa4cbc71c40fda2ce553407640f981ca0004239892b022d03961ac8049026a01740cd82f501ca40b4024813500ba02e4051819b019e0b6a078d54903b2020200dceef1cde396c6d48e7f02b6006a072c3cf2a9208f40668080819f047405bc1830101026e000892b04d101e613f8a3b004b34ac1df8d2b000201e4012837304fe026c05b8f13019e490c9f487ff036e1e4495581591b9d033e09a80ce816f026c09a802506e609fc05b80cf80ba066c1e7823720f102de09a80251e4e02dc71980f3024e3c6c03581b8816f34ac0008079007600941b9827f02f24b643ff87910f0a4c3ca108dcf00a602da04dcd2b01ca19ac067827f06e6026c78d85650cce226c51e8f208137000404d8667125646b2072c00100f234ac78980e51e3603cc9f481b681cb34ac000807909ca039492f81b681cb0004146802481bb017408e810280b7016c0b5409b88de0634000813500ba066c0bd804305ea194c164809b032d03261e880be81770d1412c40a3862e03fc07c83550102082c1db409384a6013c329829680ef01bc1e7405780c602ec18f4055800234a2016c0df01e600b40ae805500ba02e40bf800103cd015600080f3005a449c02a810f00ae358c07280f5020a357c6a48ced11521eb4847894b0181015e0168055021e03cc0be91270ada09e46a683e300ad015600080f31a12340c6d48d0500361bb43d38d110cea3432016c02d012611bc0c680770192043c02a80dd293625a4012823514dd0156064846f0ae600b491380a3005a024c064810f08de15cc079815d004a08d402a8a6f170e2e1407e825909b20d145c440a3831a03cc0ae89890c6e0154122838917062f542b8839480ef024c237818d0002) (ReplayFast.packedGroup 6 0x43c85b803903ae3dac757855d00e609240028033012e0634276860b0069016e1458ffa806b013400290490f1e20d400186271b16166c3738887079900ae047816b004300047184017801e33fa00ac0c90765002e2378135011e0014001801701f6406c12c831506260d04010800b002a01e4458898b137e06cc07486670cd9002e0108017000a023c09a80fb04b20d0419b8313062a062c1d580f508de04d40018079056a27744df800b05ae275c32982f28043005c002808f026a03ec12c83370626062c80d80030042023429d804d005600d448180c301dd00d62378135097e432413b800b0a3600d2015c005011e04d407d825906820c4c18a846f000609d41e782eb017a016ca5b800b0b1e258a010d01b000608d200bc017000a043c0488135011e000c80d808d046a00843239441060e06a461081ab05ea07240149549235a03dc05985f906e10086001901b012208d4046808f19fe09fc57980032036024411a808d000204d40478e5d060e4bd429d8c21097e432405680c2802f024413f846f000204d404780050006005c04d86e7056600844b983a5042e1acc4b7870b01d215fc33d866b0eba396473b897f1cf2260401b84d90331008604d896b0122023c0158375004225da015c09b002e024400180a10056054c7798eeb0aca067a015c0a30bba02841cf897712f200ac3008980805725e400280f50002023c001819f00e21d0c26c8e811cbe39fc01590628147028404793b31302028c000800512f201c41b840a39de61af472640a18002023c00280030cf61c047778e49028e393204dc96b012211bc0008005130603dc04d897306fe02842bf867b12560ae2050c46f026a023c0028129130a02844bb80a304890286365850106461cd420e409b81ee260c00b896b012211bc09a808f0a02028404d836106f609144bb40a181ee11bc0008135011e15fc33d866b057214bc16393a309e20bd405c929106ca1dc204dc129238a26144c087310d961a5c77986f3072e21744bb87f1065a302200bc091000a03d42378135011e140404d80a106c2005c4bf857302522614051897707d6029c4c186cb014a0e348e2897513021a5c0fe40a5813611bc09a801712fe15cc0948985014a029e04780910136028400b897f074a148407540a593061b2c00280f5011e024405080a312ee0fa41f583610a0210744b940a386c203d4069814b067e0e5c1cf896f130225cc4c180e9049e18b200bc08f013602844b5809108de04d42ae81cb026e005c010814b0fb653140c9409b812211bc000808f0afe19ec33582b9026e0b1c010852f0fb613cc0e4409181ea11bc00180a70122026c4a68970814309141c4897681370244002808f01ea11bc053800100062a64583898b0142026c4ec80a30cf609144ee837502d63922051c005011e03d423780a700062a64583809b13b2262c0508001014609144ee83751dde39244278e4c8147023c2378001026a15fc15c89e5058e02e426f89e902ba14bc29687db09e6064c81c409b800a023c07a846f014e000c54c8b07013615fc33d89e52746029204dc005011e03d423780a700062a6458380a1000204d41228153238a277409489e913da1ce40b58e5e812311bc053809b012200140478a99014602841838001011e05ac71240a381ea0804127811b00de0cd40c44091800a023c23780a701362a6407a809106c204d44ec80e501460804127811b00de034c0c4818513ba0ed418983430bba27a40c384df0e7227944f685730e9d0396237857f0e020ae44f283b510be029626f89e88147026c048898b014227642808361064e0be43e987a502ae048c05183b50e0a029436289e909be27942108abe814b04d404780a5137e0d0c4f484d709be278c4f2857303260c82052c249068e277c30086c0814704d4047814b067e27a426f84d709ba27944f189e10ae6131c19040a1821e001204dc9710123000c03c408f8006000404880610002000c77e8003001e53746aa800501ea42fc3c7878b0f8e21bc0a4824f1d5d01c6333892a800b010400280f300ba014409a846f0b02066c05c82f5247a0394047809b010201bc05080a303ea1dc403880928147000c000800501360204037806100a202941cd40a181360014079805108de017409a80b9247a16040478a87010201bc0cd851b0a4e2bec049409b82320012047c00500ba04d405c858100a20574047938903b214b2047c00500a201f43358269033602041a18117295101f680493bf010100160028051826a00660ba8194800b017409a819b08de006407d80510572053c03e8005010f0f3c0e48083847a294200cc01900a315fc2b9805d026a0bd405c819b08de000c24e8083052e194c00540198336017409a82f5017211bc001800f057200141e58019011a010c0518081029e552200cc07913ca25c426a89e2800b11bc09a800300f2003c0c6865324fe067402d8051021208d46014003810e0004339892b0cea04d40478663235a0f2c0638019000a000c0c940058d9209640024019800219cc043892b026a46b41e58a2308f619d43318089145e006418d80bd017226c41dc819d003e14fc50b86c9027e118478f408f8136021e043805d026a0bd40cd86632a920412043c05d08f6023c38381350cea021c255800a811f028409a808e8143017433a80878cc6))) (q (q (ReplayFast.packedGroup 6 0x11e001872f000a01e407a89b90df2007c71983eb001604d40a081431b920aa47878569008e286480a8a5d0295011e0018586808b000c0008ef7007a03d400f8e330dce000409a856f02a24a141e4878d09c6139c8488a7302fe02e405e801d0272371201ec0050016007c3738001026a017405c817f007a017c71980450ade054453987ad211e144c271813500ba0bd4021819b04fe01e41bb82e5032d01160018ef6807b00e400f8e330dce011a005c003003e00140008135001600dc1a8804500ba02e40bf8e33007a012402cc15101964aa2024c00b1a36000c01e800500f219cc0058351000200dc1e18d30807b000c00f8005001638cc03c867306a2000401b86e7008e071c0b4803d0b46000c2b78815023e016427280ff0341011e2b7803b02a212c49619174808b000c005800506a2000401b807908e21b9c09a863104ee138c093400b800604d4002807908e20acc00f827f0e5e3f34a0f81670022002c1a78361035646dc1b4403980063c0a00fc003000a000407190b1003e00de0888e86803f001403c8639000a09fc03c801f035604d417a8663006301340cb401f8e5e0014858803700f209fc02e801f002200749aa93b1006216dc07c40378006038c13f8001026a1c3c46e8471056641548358663044a4a8c03b401b92aa37ca00cc13500e1002607489c4800b000c00480050e5e04d41ad836d0032038c000801b0c3e00dc01c800307fa42c409a835b00020b44037831b03be0234075840d009a1ad443d4039800642c41b6823b05da0cf40ac8035015d00de858839d0469006e001872f026a038c000801b073a076c1be80bd01820ee200dc72f026a0d6c1b6801b006e077c19e80fb01b20c7a01bc00301c603cc000813501d601b480691331dfa11c4319827680370d6c0f481e303d606a405c40098036126c00180050032002400d847308e203cc00081350e5e013c035828d0469006e004801901e604d43978129143a0064004801b0d0e1a2c39780f3026a04a401b8a2d145e1cd450b4037800603cc0008601058e1b240d5834b062a13fc049401b8e5e0014360801b0ce600ae00782348037000c39786c506260c543608019000219cc139400980320014397800900061a9c09a82050c82460c24d82128013000c3978135003203cc002820520da0e4c015801b0336002424c81608013000c32080ab0012194c0af401b800600643978005040a41b41c9802b0002022432080e31dfa02ac09a80f3011e1b9c02f801b0012182c31488370f2242fc6aa401b8936145200cc003000a1cbc01c8045011241b404d872f08e600dc0338047045a0bbc0448019143a02ec50e80f5093a447c00d4019826a1cbc02e819b003202e403e804880371274001872f2a3e4efc07a8001145a0284339801b02b61bac72540a18e5e47149f18a2f26061cd499a8b4680cf022439780668137000c2398089026a1cbc2c3812900cf028c0274045800600e4397804500ce161c050809b1431028e001906c814315ac00185710aca39aa04dc0010e5e0e0c1c4816a80cf037c001872f01ea019c14c404580720014022829901ea0fac131407d86d6151424d865304a500660208135003201f2024c13500ba0bd40cd849d0091011602280030e5e161c00081350a2a013c3538755238a3f8c1d48393062e03ac0d4838b094a130a048c05d008200bc11e83ce808b000c09a80c30e5e0004094806b1176023c229847129e2011404683a3009a0244394900d01da52dc32d80bc81230f7413380bc811f4d3c55480bc809f013c5108a1f0e662862027c04f14be1d04526404f8e6a1cec5254039800a04d439782b706b609140a580d306da0e7c19f833d0072013c04780030e5e161c07880f504fa02a412785711c4d023e09a80c318410226152800e809f000c3978005056e04d40698245073e052c19f833d0072245c154835b06da02640008547035203ac25680f101ea09f4074824f0816023c43d80e70d6a06d402780a9048619cc044908300fd023e001872f000a0adc154813501a609141cf814b067e0cf401c89170a8e03c407a827d01d2102c127835b06da06a40d582b1000203ac30384ad01320f7c026804f015219cc16f91910f86090c3fb808921ca01fa044c00319fa15bc2ca404f826a02e42a2804f011900e609a814b067a0d6c1b682b7000600040d480eb0356403474a4035800623446ab8ced029a3522002c03913da00144ee873b006a2792002c03913da001409a872f02960cfc4ef89e90e6e12744f24039826a1cbc01c8071806e04a201cc49913bd00de09a80890e460dbc32d854d017900160018001026a1cbc07980e300be00144f688bb00d604a4155838f08e24a644f585d707fa0eb44ee833506721cfc0d740058006038c07980010e2a00d44f280050ad63dd433387171ef500d624e89de80570644522813b0322116c05c400b87420912002c9e513da1cdc39d873313d2277443189ea800703d400280031e11001601c901b000625342128037006a00ac002800b02824aa43c6909102ca01c47824037806a00140058141109212b401b846f031a489c30586e7121501c686e90b707c6378a01ac0350002406c6aa40358002000c01a8f6e807305e40054035801605e402f8005217e1e34848878b10de0a2c015800b028211bc0008f4f07c6) (ReplayFast.packedGroup 6 0x102a035c00308ad01a609a82f480cf000c2854065800e074a002c0051a2101660018fac80af000c762404f80023db2026c00300023dda025c00703a9006e000801a809300146e940478002000c758403d800a3a4a01ac0031c5100be09a80b8805b00140308e3e8053000400286752162397a012c003006e018407a8d631cc2408c087804b1d7500460088038803f00140018f168033000c0ff4011801200440868009000e000400883251c6100460018001000a19d400c400980f2002400690830962000c789400d80023bf2004c00f1ad1001e00f8675001e001c0dd801f0012003400883e30cea04d402f804100ba00a401780c3005a00e401282ba805300a40068041001200ac078803d006a039a01ec003001a00a401580f1033608f400381bb003e00240088675026a017405c82f5008200040be813100c60b344a180b701da089c80687e3156d004e0148013006b47848ef402b8082045406e4011803e19d40048319003e003409a805d017201040cd8007037619ac007802b010e000c0dd8535005a069c1618b0720b10036003800901ea0f8c00f81bb01ea000433d86752aee003c00890bf0f16407c01a8b0701d2003201ac0031ea6490c7af40118002352454c81471a9d003607a90bf0f1e1e2c3e3886f02910026001801f0002001c2a38009001a03d40088185266a19d420c89cd08be0d7494281510f1e1e2c3e3886f0292000c1ae845f0a0e12c406a40118cf6007a006c01f0cf604d402e80410336002400f803d001a004404080350199004609a8010807b0c0c01e80f100de07ba01ec13500ba066c1958035847a00f2006c003001a04d402e82f50082066c0048547003e00041ef887b023a00d433a808d2aa900d60208044801b010409a830b001a03140b1806301ba039a006c30b003e1bf4343813500ba00242a383df017e0eb433a808c8013001418382010a8e0d8409a8007037600d40068a99008e28144bc80fb0176096451583410012418a023c01f0cf60004495800d803e0c1c026813500ba066c0bd800d05ea011caa480910102251c08080d10eee05ca023c66b003d011602e82f5008d00d600f804d026a001c01a805d0336033c17a8039008a011e02b801c808b054409a805d01720bd402680cf033601142bc82ef0cd60ba40819549047a040404080cd01a226644ca84cd132d011602e81bb0cd6072201ec66b079d003609a805d05ea066c026800d010900de00180011ded00d60018001006a3da40038033a50a1e2c4378033026a0bec0bf93eb017100d600393e9007100c60018f10804f001469b401f800a001c1c485470002007c69b4023800600146b08d7724ba33ea00fc003000a3c5c00293e91e01007602e8083079d006e0028f72800f38cc0038003000a000400cc0e31e01001e7198007002b04d4082801180ba0bd40cd800d8cd65522003c0031c66161400880e300020f7c00c8007001a0054074867b003500562c281f5021600cc33a807300f24482006ce330b0a0f7c00381f5021600448ae801500e9001e00183df1c6604d400080e3002219d42c2801d02fe006402f80f3028205b48ae8b070f0e3f4477c80071bea3bbc7bc917306ce0252003c0031c6603cc00080e30cea0f7c2c28019026a004400e817f028205b402f915d0f1e20d43c38fd11df2001c6f78f5109d604ac1b392d30cd63dea003c0031c6603cc00080e307be161400c801102da3be401984e5000e05546f04007800638cc079800101c619d41ef8585026a004400e817f028205b402f8b0722ba1e1c77c878d1fe61e2c43780332116001c006866b039a3d5200ec0190066017c04b810703e602e458380350216014c43e809e8033064417040158006004471980e300be21d401986750116000407980e905b2027c335867b1dfa1e1c7c28f7d29463dda008ce332162000c71980e300a9002e29b80058e5e001403c8663001604bc0028011003a002c00a819a80171cbc002807908e200640058011003a04d407a801f01ea00140058011003a38cc1f5872f00f211c400c90e1009d007e0698133038609f200ec0030002038c03c803702e204847434011800a09fc09a801100f2198c339806903560bd401840158016001409a872f00f211c43318019033a052c50e4011800a09fc00581350e5e01e423886630b7e16dc00c801f003a004411081ab01720f3c0ce802301320df40ed834b0029008e39786c30045007e397800500f211c400c800b0cc604d40379097079e017407c833b1439007609a800504fe01e433180c70b6e11c4397801f079e00748768845007a0d6c1998027047628440a5403d8e5e0064011c00b1439007e0018135000a09fc03c872f08e216c42db85bf00ca0c540fc81ab005e1b0c1118023003e038c397800500f211c400c800b04fe198c8168001060e2b0401a8113024a0f1455e401f863611c409a8b2b10ae18bc13b400b808a1cbc02383152096007c04c800500f211c400c803d04fe002c81680f50a2a127488f8cfe808f000c0228135000a01e423882b30e5e09fc00590150cc601a41e74045800a19cc03c403d800a09fc005902d003e1b9c09a803d01ea38cc1f58045008e01642b7815101620f24ab9817f0f1a138c08580b9017a3fcc00e8517095a000c09c8264808f011401e80f5003e38cc02380d72551)) (q (ReplayFast.packedGroup 4 0x34021801f0006033c011831d0302096c11e8241010201c408080cd01c21ddc984402380120004335806e803f001c03d400d801e006c006801f00c2008c0368aeb0061008e427801a803f001403c400d800a01e4002800d000a006c0308067151212c401c401b800a03f2007c005001d002e82d8064800b19d4000c01b00c2007c00080050016003a000c01f005e001c0048001004600e400d80610ce600fc14e803d152a0122011c01f004d00060088007002e007c02180cf0066408c01180008067007c017c00f004d007e00d80611c66006c9f4801e805b15b4032401782fe005a014c2b1002100960048068802f00240174011800e066a004c05d000f001c008801b005a001e33d80f50012005c0128007009d009601280178cf600e492187ff0f0a00a403080090c3e00cc0968016806700a4004861f001e359a014c0f500721c340044011802200e401980258012187c0078054802300e42b6810f008900260048011004a00a402580530cea006a029c16701b603d2025c029004a043c2b68055008b490c3fd87ff21221e14025942102fe014c01740299a5600a433a802c802704d40094023826a0112000c0010045007609a801c80b700042834007800e016a038c1350169018e09a806280df04d41e740038006000403f406d8006) (q (ReplayFast.packedGroup 3 0x8200bc0370017001400d800725521e2c3c6901f21220064005801708b23fc40288058802f0054006801700ae00d42b380648017006400d8005002a0034954878d1fe6002c258918d085639d42d38e2a80330034002800f0036005c00c92a90f1a4244719802d00d5006600280790032006c00280150076027c3c68ff30962463421581bd0b4e09ea00fc0630005005606f8003800219ec001400d800e00540004003800e000400a800f000a006c014801f001a017c02d80030046011c0268251031d008e007800500360034001801f0043016c010800b8036005c2b6800b0139007e0128011001e002400280070036) (ReplayFast.packedGroup 1 0xc008800700020014021866b0039001600281410006007c0048007001a009400a804114a20314015810301e24abc00940058016005c0078005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30693 : (runProg 6 (evenMask 217) (s30693,get4 s30693 0) p30693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6415 := (m.poolC false [20, 34] [58] 0 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h35 h36 h38 h44 h72 h74 h85 h99 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6413 u21 21) u35 35) u85 85) u99 99)
  have u89 := (R (R (R (R Z6414 u21 21) u35 35) u85 85) u99 99)
  have u59 := (R (R (R (R Z6415 u21 21) u35 35) u85 85) u99 99)
  have u123 := (R (R (R (R Z6416 u21 21) u35 35) u85 85) u99 99)
  have good : Claims4 f s30693 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,(R (R Z4826 u8 8) u72 72),Z883,Z883⟩,⟨Z1646,(R Z5761 u36 36),Z1646,Z1646⟩,⟨(R u120 Z2690 120),(R (R Z7368 u35 35) u99 99),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R Z188 u72 72),(R (R Z4008 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1106,(R Z5014 u36 36),Z1106,Z1106⟩,⟨(R u37 Z1972 37),(R (R Z6806 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 (R u104 Z2905 104) 120),Z7488,(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩⟩,⟨⟨(R u91 Z554 91),Z4464,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1344,Z5165,Z1344,Z1344⟩,⟨Z2329,Z6934,Z2329,Z2329⟩,⟨Z3200,(R (R Z7596 u21 21) u85 85),Z3200,Z3200⟩⟩,⟨⟨Z726,(R (R Z4748 u8 8) u72 72),Z726,Z726⟩,⟨Z1520,Z5441,Z1520,Z1520⟩,⟨(R u104 Z2476 104),Z7031,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3355,Z7762,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3757,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z929,(R (R Z4858 u8 8) u72 72),Z929,Z929⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5820,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2758,Z7399,Z2758,Z2758⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4048 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1139,(R Z5078 u36 36),Z1139,Z1139⟩,⟨(R u121 Z2093 121),Z6827,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2953 57),Z7510,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4564 u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1394,Z5213,Z1394,Z1394⟩,⟨Z2367,Z6956,Z2367,Z2367⟩,⟨Z3247,(R (R Z7627 u21 21) u85 85),Z3247,Z3247⟩⟩,⟨⟨Z761,(R (R Z4766 u8 8) u72 72),Z761,Z761⟩,⟨Z1542,(R Z5470 u36 36),Z1542,Z1542⟩,⟨Z2554,Z7113,Z2554,Z2554⟩,⟨Z3443,(R (R Z7795 u35 35) u99 99),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3825,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u91 Z979 91),(R (R Z4880 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1860,Z5866,Z1860,Z1860⟩,⟨(R u120 Z2794 120),Z7424,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z406,(R Z4152 u36 36),Z406,Z406⟩,⟨Z1193,Z5100,Z1193,Z1193⟩,⟨(R u74 Z2163 74),(R (R Z6854 u35 35) u99 99),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R (R Z3099 u108 108) u123 123),(R (R Z7537 u35 35) u99 99),(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨Z671,Z4640,Z671,Z671⟩,⟨(R u91 Z1428 91),(R Z5353 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2404,Z6978,Z2404,Z2404⟩,⟨Z3280,Z7673,Z3280,Z3280⟩⟩,⟨⟨Z781,(R (R Z4786 u8 8) u72 72),Z781,Z781⟩,⟨(R u27 Z1565 27),Z5506,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2586,(R (R Z7320 u21 21) u85 85),Z2586,Z2586⟩,⟨Z3545,Z7851,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1019,Z4909,Z1019,Z1019⟩,⟨(R u101 Z1898 101),(R (R Z6766 u21 21) u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2887 120),(R (R Z7455 u35 35) u99 99),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u74 Z500 74),Z4258,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5141,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z6892 u35 35) u99 99),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z3149 121),(R (R Z7576 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4723,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1500,Z5383,Z1500,Z1500⟩,⟨Z2438,Z7000,Z2438,Z2438⟩,⟨Z3303,Z7720,Z3303,Z3303⟩⟩,⟨⟨Z810,(R (R Z4804 u8 8) u72 72),Z810,Z810⟩,⟨Z1615,Z5674,Z1615,Z1615⟩,⟨Z2651,Z7343,Z2651,Z2651⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3668,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z909,(R (R Z4838 u8 8) u72 72),Z909,Z909⟩,⟨Z1650,(R Z5774 u36 36),Z1650,Z1650⟩,⟨Z2697,Z7385,Z2697,Z2697⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4016 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1110,Z5026,Z1110,Z1110⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z6812 u21 21) u85 85),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u121 Z2932 121),(R (R (R (R Z7492 u21 21) u35 35) u85 85) u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z560,(R Z4516 u36 36),Z560,Z560⟩,⟨Z1351,Z5173,Z1351,Z1351⟩,⟨Z2342,Z6940,Z2342,Z2342⟩,⟨Z3205,(R (R (R (R Z7602 u21 21) u35 35) u85 85) u99 99),Z3205,Z3205⟩⟩,⟨⟨Z739,(R (R Z4752 u8 8) u72 72),Z739,Z739⟩,⟨Z1529,Z5451,Z1529,Z1529⟩,⟨(R u57 Z2490 57),Z7036,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3373,(R (R Z7783 u35 35) u99 99),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,(R (R (R Z4863 u8 8) u36 36) u72 72),Z933,Z933⟩,⟨(R (R Z1735 u36 36) u38 38),Z5841,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7405,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z298,Z4088,Z298,Z298⟩,⟨(R Z1144 u85 85),Z5083,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u121 Z2106 121),Z6835,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2974 121),Z7518,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z640,(R Z4580 u36 36),Z640,Z640⟩,⟨(R u27 Z1398 27),(R Z5272 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2376,(R (R Z6961 u21 21) u85 85),Z2376,Z2376⟩,⟨(R Z3260 u123 123),(R (R Z7631 u21 21) u85 85),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z766,(R (R Z4770 u8 8) u72 72),Z766,Z766⟩,⟨Z1546,Z5474,Z1546,Z1546⟩,⟨Z2563,(R (R Z7294 u21 21) u85 85),Z2563,Z2563⟩,⟨Z3463,Z7835,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z989,(R (R Z4886 u8 8) u72 72),Z989,Z989⟩,⟨(R u37 Z1880 37),(R (R Z6718 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2824,Z7434,Z2824,Z2824⟩⟩,⟨⟨(R u65 Z443 65),Z4162,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1197 u85 85),Z5108,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R (R Z2220 u99 99) u108 108) u123 123),Z6871,(R (R (R Z2220 u99 99) u108 108) u123 123),(R (R (R Z2220 u99 99) u108 108) u123 123)⟩,⟨(R (R Z3103 u108 108) u123 123),Z7555,(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨Z679,Z4662,Z679,Z679⟩,⟨Z1447,Z5366,Z1447,Z1447⟩,⟨Z2415,Z6982,Z2415,Z2415⟩,⟨(R Z3289 u56 56),Z7678,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z790,(R (R Z4791 u8 8) u72 72),Z790,Z790⟩,⟨(R u27 Z1572 27),(R Z5548 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2590,(R (R Z7326 u21 21) u85 85),Z2590,Z2590⟩,Z3551⟩⟩,⟨⟨⟨Z141,Z3888,Z141,Z141⟩,⟨Z1027,Z4943,Z1027,Z1027⟩,⟨(R u101 Z1903 101),Z6776,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2892 120),(R (R Z7460 u35 35) u99 99),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u74 Z507 74),Z4286,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u120 Z1234 120),(R Z5148 u36 36),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u37 Z2290 37),Z6920,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3172,(R (R Z7582 u21 21) u85 85),Z3172,Z3172⟩⟩,⟨⟨Z707,Z4732,Z707,Z707⟩,⟨Z1505,Z5397,Z1505,Z1505⟩,⟨Z2445,(R (R Z7006 u35 35) u99 99),Z2445,Z2445⟩,⟨(R u120 Z3307 120),(R (R Z7735 u35 35) u99 99),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z819,(R (R Z4810 u8 8) u72 72),Z819,Z819⟩,⟨Z1623,Z5693,Z1623,Z1623⟩,⟨(R u120 Z2674 120),Z7350,(R u120 Z2674 120),(R u120 Z2674 120)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3742,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z914,(R (R Z4843 u8 8) u72 72),Z914,Z914⟩,⟨Z1654,(R Z5787 u36 36),Z1654,Z1654⟩,⟨(R u37 Z2714 37),Z7389,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4024 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1114,Z5039,Z1114,Z1114⟩,⟨(R u101 Z2000 101),(R (R Z6816 u21 21) u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2942 121),(R (R Z7499 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u44 Z585 44),Z4542,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5178,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2351 u38 38),Z6945,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3209,(R (R Z7619 u21 21) u85 85),Z3209,Z3209⟩⟩,⟨⟨Z752,(R (R Z4757 u8 8) u72 72),Z752,Z752⟩,⟨Z1534,Z5457,Z1534,Z1534⟩,⟨(R u121 Z2523 121),Z7072,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3380,(R (R Z7787 u35 35) u99 99),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3813,Z35,Z35⟩,⟨(R u27 Z941 27),(R (R Z4868 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1753,Z5851,Z1753,Z1753⟩,⟨(R u120 Z2781 120),(R (R Z7413 u21 21) u85 85),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R Z323 u8 8),Z4096,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1148,Z5090,Z1148,Z1148⟩,⟨(R u44 Z2128 44),Z6843,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2978 121),Z7525,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z647,Z4592,Z647,Z647⟩,⟨(R u27 Z1403 27),Z5318,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2380,(R (R Z6967 u21 21) u85 85),Z2380,Z2380⟩,⟨Z3265,(R (R Z7643 u35 35) u99 99),Z3265,Z3265⟩⟩,⟨⟨Z772,(R (R (R Z4774 u8 8) u36 36) u72 72),Z772,Z772⟩,⟨Z1550,Z5480,Z1550,Z1550⟩,⟨Z2574,Z7303,Z2574,Z2574⟩,⟨Z3473,Z7839,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1002,(R (R Z4891 u8 8) u72 72),Z1002,Z1002⟩,⟨(R u101 Z1890 101),(R (R Z6722 u35 35) u99 99),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2834 120),Z7442,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u74 Z489 74),Z4180,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1201,Z5125,Z1201,Z1201⟩,⟨(R u44 Z2227 44),Z6876,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z3118 57),Z7565,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z686,Z4668,Z686,Z686⟩,⟨Z1476,(R Z5373 u36 36),Z1476,Z1476⟩,⟨Z2429,Z6989,Z2429,Z2429⟩,⟨Z3294,Z7691,Z3294,Z3294⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4796 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1586 91),Z5596,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2618 u35 35) u59 59),(R (R Z7330 u21 21) u85 85),(R (R Z2618 u35 35) u59 59),(R (R Z2618 u35 35) u59 59)⟩,Z3568⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z3976 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1034,Z4955,Z1034,Z1034⟩,⟨(R u104 (R u101 Z1934 101) 104),Z6795,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u120 Z2896 120),Z7477,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u74 Z511 74),Z4314,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u120 Z1242 120),(R Z5152 u36 36),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u101 Z2310 101),Z6926,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3180,(R (R Z7586 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z711,(R (R Z4736 u8 8) u72 72),Z711,Z711⟩,⟨Z1510,Z5407,Z1510,Z1510⟩,⟨(R u44 Z2454 44),Z7023,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3313,(R (R Z7739 u35 35) u99 99),Z3313,Z3313⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4815 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1634,(R Z5715 u36 36),Z1634,Z1634⟩,⟨(R u120 Z2679 120),Z7357,(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3747,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,(R (R Z4852 u8 8) u72 72),Z922,Z922⟩,⟨Z1658,Z5797,Z1658,Z1658⟩,⟨(R u101 Z2738 101),Z7395,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4040 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1134,Z5067,Z1134,Z1134⟩,⟨(R u120 (R u104 Z2049 104) 120),Z6823,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u57 Z2948 57),(R (R Z7503 u35 35) u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z602 74),Z4552,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1387 91),Z5190,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2359,Z6949,Z2359,Z2359⟩,⟨(R Z3233 u59 59),(R (R Z7623 u21 21) u85 85),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z757,(R (R Z4761 u8 8) u72 72),Z757,Z757⟩,⟨Z1538,Z5463,Z1538,Z1538⟩,⟨Z2537,(R (R (R (R Z7098 u21 21) u35 35) u85 85) u99 99),Z2537,Z2537⟩,⟨Z3386,(R (R Z7791 u35 35) u99 99),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z970 91),(R (R Z4873 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1762,Z5856,Z1762,Z1762⟩,⟨(R u120 Z2790 120),(R (R Z7419 u21 21) u85 85),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R Z348 u72 72),Z4126,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1170 u21 21),Z5095,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u74 Z2152 74),(R (R Z6850 u35 35) u99 99),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2982 121),Z7530,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z666,Z4614,Z666,Z666⟩,⟨(R u91 Z1424 91),Z5324,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2389,Z6972,Z2389,Z2389⟩,⟨Z3271,(R (R Z7655 u35 35) u99 99),Z3271,Z3271⟩⟩,⟨⟨Z776,(R (R Z4781 u8 8) u72 72),Z776,Z776⟩,⟨(R u27 Z1554 27),Z5492,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2581,Z7310,Z2581,Z2581⟩,⟨Z3495,Z7843,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1011,(R (R Z4896 u8 8) u72 72),Z1011,Z1011⟩,⟨(R u101 Z1894 101),Z6728,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2840 120),Z7449,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u74 Z496 74),Z4226,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1212,Z5131,Z1212,Z1212⟩,⟨(R u44 Z2235 44),Z6881,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z3138 121),(R (R Z7572 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u74 Z698 74),Z4672,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R (R Z1495 u85 85) u89 89),(R Z5379 u36 36),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2433,Z6996,Z2433,Z2433⟩,⟨(R u120 Z3299 120),(R (R Z7699 u35 35) u99 99),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z804,(R (R Z4800 u8 8) u72 72),Z804,Z804⟩,⟨(R u91 Z1596 91),(R Z5663 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2645 u99 99) u123 123),Z7338,(R (R Z2645 u99 99) u123 123),(R (R Z2645 u99 99) u123 123)⟩,Z3574⟩⟩,⟨⟨⟨Z176,(R (R Z3995 u8 8) u72 72),Z176,Z176⟩,⟨Z1038,Z4991,Z1038,Z1038⟩,⟨(R u101 Z1938 101),Z6801,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z7484,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨(R u91 Z544 91),Z4362,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1328 u10 10) u25 25),Z5160,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u101 Z2317 101),Z6930,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3193,(R (R Z7592 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨(R u74 Z716 74),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1515,Z5416,Z1515,Z1515⟩,⟨(R u104 Z2469 104),Z7027,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3341,Z7756,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4820 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1641,Z5750,Z1641,Z1641⟩,⟨(R u120 Z2685 120),(R (R Z7364 u35 35) u99 99),(R u120 Z2685 120),(R u120 Z2685 120)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z896,(R (R Z4827 u8 8) u72 72),Z896,Z896⟩,⟨Z1647,(R Z5765 u36 36),Z1647,Z1647⟩,⟨(R u120 Z2691 120),(R (R Z7369 u35 35) u99 99),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R Z189 u72 72),(R (R (R Z4010 u8 8) u36 36) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1107,(R Z5018 u36 36),Z1107,Z1107⟩,⟨(R u37 Z1973 37),(R (R Z6807 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2907 120),(R (R Z7489 u21 21) u85 85),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u91 Z555 91),Z4478,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u74 Z1345 74),Z5170,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2336,Z6935,Z2336,Z2336⟩,⟨Z3201,(R (R (R (R Z7599 u21 21) u35 35) u85 85) u99 99),Z3201,Z3201⟩⟩,⟨⟨Z728,(R (R Z4749 u8 8) u72 72),Z728,Z728⟩,⟨Z1524,Z5443,Z1524,Z1524⟩,⟨Z2477,Z7033,Z2477,Z2477⟩,⟨Z3357,Z7763,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z930,(R (R (R Z4860 u8 8) u36 36) u72 72),Z930,Z930⟩,⟨Z1712,Z5822,Z1712,Z1712⟩,⟨Z2771,Z7400,Z2771,Z2771⟩⟩,⟨⟨(R Z295 u72 72),Z4054,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1140,Z5079,Z1140,Z1140⟩,⟨(R u121 Z2096 121),Z6829,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2954 57),Z7512,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z618,(R Z4568 u36 36),Z618,Z618⟩,⟨(R u27 Z1395 27),Z5214,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2368,Z6958,Z2368,Z2368⟩,⟨Z3257,(R (R Z7628 u21 21) u85 85),Z3257,Z3257⟩⟩,⟨⟨Z763,(R (R Z4767 u8 8) u72 72),Z763,Z763⟩,⟨Z1543,(R Z5471 u36 36),Z1543,Z1543⟩,⟨Z2557,Z7132,Z2557,Z2557⟩,⟨Z3446,(R (R Z7796 u35 35) u99 99),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z980 91),(R (R Z4881 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u104 Z1863 104),Z5868,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2796,Z7428,Z2796,Z2796⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4154,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1194,Z5101,Z1194,Z1194⟩,⟨(R Z2164 u108 108),(R (R Z6855 u35 35) u99 99),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R Z3100 u123 123),(R (R Z7538 u35 35) u99 99),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z673,Z4646,Z673,Z673⟩,⟨(R u91 Z1429 91),Z5354,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2406,Z6979,Z2406,Z2406⟩,⟨Z3283,Z7674,Z3283,Z3283⟩⟩,⟨⟨Z783,(R (R Z4788 u8 8) u72 72),Z783,Z783⟩,⟨(R u27 Z1566 27),Z5507,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2587,(R (R Z7321 u21 21) u85 85),Z2587,Z2587⟩,⟨Z3546,Z7852,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3882,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1021,Z4910,Z1021,Z1021⟩,⟨(R u101 Z1899 101),Z6767,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 (R u104 Z2888 104) 120),(R (R Z7456 u35 35) u99 99),(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R u74 Z501 74),Z4270,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5145,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2276,Z6917,Z2276,Z2276⟩,⟨(R u121 Z3150 121),(R (R Z7577 u21 21) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4724,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1501,Z5387,Z1501,Z1501⟩,⟨Z2439,(R (R Z7003 u35 35) u99 99),Z2439,Z2439⟩,⟨(R u120 Z3304 120),Z7721,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z813,(R (R Z4805 u8 8) u72 72),Z813,Z813⟩,⟨Z1620,Z5675,Z1620,Z1620⟩,⟨Z2656,(R (R Z7344 u35 35) u99 99),Z2656,Z2656⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3670,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z910,(R (R (R Z4839 u8 8) u36 36) u72 72),Z910,Z910⟩,⟨Z1651,(R Z5776 u36 36),Z1651,Z1651⟩,⟨Z2700,Z7386,Z2700,Z2700⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4018 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1111,Z5029,Z1111,Z1111⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z6813 u21 21) u85 85),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u121 Z2933 121),(R (R Z7495 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z565,Z4522,Z565,Z565⟩,⟨(R u74 Z1352 74),Z5175,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2345,Z6942,Z2345,Z2345⟩,⟨Z3206,(R (R (R (R Z7603 u21 21) u35 35) u85 85) u99 99),Z3206,Z3206⟩⟩,⟨⟨Z742,(R (R Z4753 u8 8) u72 72),Z742,Z742⟩,⟨Z1530,Z5452,Z1530,Z1530⟩,⟨(R u57 Z2499 57),Z7056,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3375,(R (R Z7784 u35 35) u99 99),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,(R (R (R Z4865 u8 8) u36 36) u72 72),Z934,Z934⟩,⟨(R Z1737 u38 38),Z5844,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2778 u38 38),Z7406,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z300,Z4090,Z300,Z300⟩,⟨(R Z1145 u85 85),Z5085,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2112,Z6837,Z2112,Z2112⟩,⟨(R u121 Z2975 121),Z7519,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z642,(R Z4582 u36 36),Z642,Z642⟩,⟨(R u27 Z1399 27),Z5279,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2377,(R (R (R (R Z6962 u21 21) u35 35) u85 85) u99 99),Z2377,Z2377⟩,⟨(R Z3262 u123 123),(R (R Z7632 u21 21) u85 85),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z768,(R (R Z4771 u8 8) u72 72),Z768,Z768⟩,⟨Z1547,Z5476,Z1547,Z1547⟩,⟨Z2568,Z7296,Z2568,Z2568⟩,⟨Z3469,Z7836,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z990,(R (R Z4887 u8 8) u72 72),Z990,Z990⟩,⟨(R u37 Z1885 37),Z6719,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2829 u56 56),Z7438,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u65 Z450 65),Z4164,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1198 u85 85),Z5112,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R Z2221 u99 99) u108 108) u123 123),Z6872,(R (R (R Z2221 u99 99) u108 108) u123 123),(R (R (R Z2221 u99 99) u108 108) u123 123)⟩,⟨(R u57 Z3106 57),Z7558,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z680,Z4664,Z680,Z680⟩,⟨(R (R Z1469 u21 21) u25 25),Z5370,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2418,(R (R Z6983 u35 35) u99 99),Z2418,Z2418⟩,⟨(R Z3290 u56 56),Z7679,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z793,(R (R Z4792 u8 8) u72 72),Z793,Z793⟩,⟨(R u91 Z1580 91),(R Z5550 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2591,(R (R Z7327 u21 21) u85 85),Z2591,Z2591⟩,Z3563⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3890,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1029,Z4944,Z1029,Z1029⟩,⟨(R u101 Z1904 101),Z6777,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z7474,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨(R u74 Z508 74),Z4288,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u120 Z1236 120),(R Z5149 u36 36),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u37 Z2291 37),Z6921,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3173,(R (R Z7583 u21 21) u85 85),Z3173,Z3173⟩⟩,⟨⟨(R u74 Z708 74),(R (R Z4733 u8 8) u72 72),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1507,Z5400,Z1507,Z1507⟩,⟨(R u44 Z2447 44),(R (R Z7007 u35 35) u99 99),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R u120 Z3308 120),(R (R Z7736 u35 35) u99 99),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z822,(R (R Z4811 u8 8) u72 72),Z822,Z822⟩,⟨Z1626,Z5696,Z1626,Z1626⟩,⟨Z2676,Z7351,Z2676,Z2676⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3743,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z916,(R (R Z4846 u8 8) u72 72),Z916,Z916⟩,⟨Z1655,Z5789,Z1655,Z1655⟩,⟨(R u101 Z2729 101),Z7390,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4026 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1115,Z5041,Z1115,Z1115⟩,⟨(R u104 Z2042 104),(R (R Z6817 u21 21) u85 85),(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7500 u21 21) u85 85),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u74 Z592 74),Z4546,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1379 91),Z5180,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2353 u38 38),(R (R Z6946 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3210,(R (R Z7620 u21 21) u85 85),Z3210,Z3210⟩⟩,⟨⟨Z753,(R (R (R Z4758 u8 8) u36 36) u72 72),Z753,Z753⟩,⟨Z1535,Z5458,Z1535,Z1535⟩,⟨(R u121 Z2525 121),(R (R Z7082 u21 21) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3382,(R (R Z7788 u35 35) u99 99),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3814,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z945 27),(R (R Z4869 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1759,Z5852,Z1759,Z1759⟩,⟨(R u120 Z2783 120),(R (R (R (R Z7414 u21 21) u35 35) u85 85) u99 99),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R Z324 u8 8),Z4110,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1156,Z5091,Z1156,Z1156⟩,⟨(R u44 Z2131 44),Z6844,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2979 121),Z7526,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z648,Z4594,Z648,Z648⟩,⟨(R u91 Z1421 91),Z5320,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2381,(R (R Z6968 u21 21) u85 85),Z2381,Z2381⟩,⟨Z3267,Z7646,Z3267,Z3267⟩⟩,⟨⟨Z773,(R (R Z4775 u8 8) u72 72),Z773,Z773⟩,⟨Z1551,Z5481,Z1551,Z1551⟩,⟨Z2577,Z7304,Z2577,Z2577⟩,⟨Z3475,Z7840,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨Z1005,(R (R Z4892 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u101 Z1891 101),Z6725,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2836 120),(R (R Z7444 u35 35) u99 99),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R u74 Z491 74),Z4182,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1202,Z5127,Z1202,Z1202⟩,⟨(R u44 Z2229 44),Z6877,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z3132 121),(R (R Z7567 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z687,Z4669,Z687,Z687⟩,⟨Z1477,(R Z5375 u36 36),Z1477,Z1477⟩,⟨Z2430,Z6990,Z2430,Z2430⟩,⟨(R u120 Z3295 120),Z7693,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4797 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1590 91),Z5606,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2641 u99 99) u123 123),(R (R Z7331 u21 21) u85 85),(R (R Z2641 u99 99) u123 123),(R (R Z2641 u99 99) u123 123)⟩,Z3569⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z3978 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1035,Z4957,Z1035,Z1035⟩,⟨(R u104 (R u101 Z1935 101) 104),Z6796,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z7478,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R u27 Z518 27),Z4322,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u120 Z1245 120),(R Z5154 u36 36),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u101 Z2311 101),Z6927,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3181,(R (R Z7587 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z713,(R (R Z4738 u8 8) u72 72),Z713,Z713⟩,⟨Z1511,Z5410,Z1511,Z1511⟩,⟨(R u104 Z2463 104),Z7024,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3322,(R (R Z7740 u35 35) u99 99),Z3322,Z3322⟩⟩,⟨⟨(R Z828 u72 72),(R (R (R Z4816 u8 8) u36 36) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1635,Z5735,Z1635,Z1635⟩,⟨(R u120 Z2680 120),Z7358,(R u120 Z2680 120),(R u120 Z2680 120)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3749,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z924,(R (R Z4853 u8 8) u72 72),Z924,Z924⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5799,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2740 101),Z7396,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4042 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1135,Z5072,Z1135,Z1135⟩,⟨(R u120 (R u104 Z2051 104) 120),Z6824,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u57 Z2949 57),Z7506,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z603 74),(R Z4556 u36 36),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1388 91),Z5191,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2361,(R (R Z6950 u35 35) u99 99),Z2361,Z2361⟩,⟨(R Z3234 u59 59),(R (R Z7624 u21 21) u85 85),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z758,(R (R Z4762 u8 8) u72 72),Z758,Z758⟩,⟨Z1539,(R Z5464 u36 36),Z1539,Z1539⟩,⟨Z2541,(R (R Z7103 u21 21) u85 85),Z2541,Z2541⟩,⟨Z3388,(R (R Z7792 u35 35) u99 99),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3820,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z971 91),(R (R Z4874 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1763,Z5860,Z1763,Z1763⟩,⟨(R u120 Z2791 120),(R (R Z7420 u21 21) u85 85),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R Z349 u72 72),Z4130,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1180,Z5096,Z1180,Z1180⟩,⟨Z2160,(R (R Z6851 u35 35) u99 99),Z2160,Z2160⟩,⟨Z3052,(R (R Z7533 u35 35) u99 99),Z3052,Z3052⟩⟩,⟨⟨Z668,Z4622,Z668,Z668⟩,⟨(R u91 Z1425 91),Z5325,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2392,(R (R Z6973 u35 35) u99 99),Z2392,Z2392⟩,⟨Z3274,(R (R Z7656 u35 35) u99 99),Z3274,Z3274⟩⟩,⟨⟨Z777,(R (R Z4782 u8 8) u72 72),Z777,Z777⟩,⟨(R u27 Z1559 27),Z5493,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2583,(R (R Z7311 u35 35) u99 99),Z2583,Z2583⟩,⟨Z3508,Z7844,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3876,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1013,(R (R Z4901 u8 8) u72 72),Z1013,Z1013⟩,⟨(R u101 Z1895 101),Z6729,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2841 120),Z7450,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u74 Z497 74),Z4246,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1222 u8 8),Z5132,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2236 44),Z6882,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z3142 121),(R (R Z7573 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z699,Z4688,Z699,Z699⟩,⟨(R Z1496 u89 89),(R Z5380 u36 36),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2434,Z6997,Z2434,Z2434⟩,⟨Z3300,(R (R Z7701 u35 35) u99 99),Z3300,Z3300⟩⟩,⟨⟨Z806,(R (R Z4801 u8 8) u72 72),Z806,Z806⟩,⟨(R u91 Z1597 91),(R Z5664 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2646 u99 99) u123 123),Z7339,(R (R Z2646 u99 99) u123 123),(R (R Z2646 u99 99) u123 123)⟩,Z3575⟩⟩,⟨⟨⟨Z181,(R (R Z3998 u8 8) u72 72),Z181,Z181⟩,⟨Z1040,Z4995,Z1040,Z1040⟩,⟨(R u101 Z1939 101),Z6803,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 (R u104 Z2902 104) 120),Z7485,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨(R u91 Z546 91),Z4378,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1329 u25 25),Z5162,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u101 Z2320 101),Z6931,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3194,(R (R Z7593 u21 21) u85 85),Z3194,Z3194⟩⟩,⟨⟨Z717,(R (R Z4742 u8 8) u72 72),Z717,Z717⟩,⟨Z1516,Z5417,Z1516,Z1516⟩,⟨(R u104 Z2470 104),Z7028,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3351,Z7757,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4823 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1642,(R Z5754 u36 36),Z1642,Z1642⟩,⟨(R u120 Z2686 120),(R (R Z7365 u35 35) u99 99),(R u120 Z2686 120),(R u120 Z2686 120)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3665,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z898,(R (R (R Z4828 u8 8) u36 36) u72 72),Z898,Z898⟩,⟨Z1648,(R Z5771 u36 36),Z1648,Z1648⟩,⟨(R u120 Z2692 120),Z7383,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R Z190 u72 72),(R (R (R Z4012 u8 8) u36 36) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1108,Z5021,Z1108,Z1108⟩,⟨(R u37 Z1974 37),(R (R Z6808 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7490 u21 21) u85 85),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R u91 Z557 91),Z4480,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u74 Z1347 74),Z5171,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2339,Z6936,Z2339,Z2339⟩,⟨Z3203,(R (R (R (R Z7600 u21 21) u35 35) u85 85) u99 99),Z3203,Z3203⟩⟩,⟨⟨Z733,(R (R Z4750 u8 8) u72 72),Z733,Z733⟩,⟨Z1527,Z5445,Z1527,Z1527⟩,⟨(R u104 Z2481 104),Z7034,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3359,Z7764,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z931,(R (R (R Z4861 u8 8) u36 36) u72 72),Z931,Z931⟩,⟨(R (R Z1733 u36 36) u38 38),Z5830,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7401,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R Z296 u72 72),Z4078,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1141,Z5081,Z1141,Z1141⟩,⟨(R u121 Z2100 121),(R (R Z6830 u35 35) u99 99),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2955 57),(R (R Z7513 u35 35) u99 99),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z621,(R Z4572 u36 36),Z621,Z621⟩,⟨(R u27 Z1396 27),Z5215,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2371,(R (R Z6959 u21 21) u85 85),Z2371,Z2371⟩,⟨(R Z3258 u123 123),(R (R Z7629 u21 21) u85 85),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z764,(R (R Z4768 u8 8) u72 72),Z764,Z764⟩,⟨Z1544,(R Z5472 u36 36),Z1544,Z1544⟩,⟨Z2558,(R (R Z7139 u35 35) u99 99),Z2558,Z2558⟩,⟨Z3456,Z7833,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z982 91),(R (R Z4882 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1868 u99 99) u108 108),Z6715,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2804,Z7430,Z2804,Z2804⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4156,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1195 u85 85),(R Z5105 u36 36),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R (R Z2217 u99 99) u108 108) u123 123),Z6869,(R (R (R Z2217 u99 99) u108 108) u123 123),(R (R (R Z2217 u99 99) u108 108) u123 123)⟩,⟨(R (R Z3101 u108 108) u123 123),Z7552,(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨Z674,Z4652,Z674,Z674⟩,⟨(R u91 Z1430 91),Z5361,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2412,Z6980,Z2412,Z2412⟩,⟨(R Z3285 u56 56),Z7675,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z784,(R (R (R Z4789 u8 8) u36 36) u72 72),Z784,Z784⟩,⟨(R u27 Z1570 27),Z5508,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2588,(R (R Z7322 u21 21) u85 85),Z2588,Z2588⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1025,Z4914,Z1025,Z1025⟩,⟨(R u101 Z1901 101),Z6768,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2889 120),(R (R Z7457 u35 35) u99 99),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u74 Z504 74),(R Z4276 u36 36),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1229,Z5146,Z1229,Z1229⟩,⟨(R u37 Z2278 37),Z6918,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3155,(R (R Z7578 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨(R u74 Z704 74),Z4726,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1502,Z5390,Z1502,Z1502⟩,⟨(R u44 Z2441 44),(R (R Z7004 u35 35) u99 99),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u120 Z3305 120),Z7723,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z815,(R (R Z4806 u8 8) u72 72),Z815,Z815⟩,⟨Z1621,Z5677,Z1621,Z1621⟩,⟨Z2662,Z7347,Z2662,Z2662⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3727,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z911,(R (R Z4840 u8 8) u72 72),Z911,Z911⟩,⟨Z1652,(R Z5780 u36 36),Z1652,Z1652⟩,⟨(R u37 Z2703 37),Z7387,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4020 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1112,Z5033,Z1112,Z1112⟩,⟨(R u101 Z1998 101),(R (R Z6814 u21 21) u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2939 121),(R (R Z7497 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u44 Z574 44),Z4526,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u74 Z1353 74),Z5176,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2348,Z6943,Z2348,Z2348⟩,⟨Z3207,(R (R (R (R Z7604 u21 21) u35 35) u85 85) u99 99),Z3207,Z3207⟩⟩,⟨⟨Z749,(R (R Z4754 u8 8) u72 72),Z749,Z749⟩,⟨Z1531,(R Z5454 u36 36),Z1531,Z1531⟩,⟨(R u121 Z2516 121),Z7058,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3376,(R (R Z7785 u35 35) u99 99),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3810,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,(R (R (R Z4866 u8 8) u36 36) u72 72),Z935,Z935⟩,⟨Z1750,Z5845,Z1750,Z1750⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7411 u21 21) u85 85),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z321 u8 8),Z4092,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1146 u85 85),Z5086,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2117,(R (R Z6839 u35 35) u99 99),Z2117,Z2117⟩,⟨(R u121 Z2976 121),Z7520,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z643,(R Z4583 u36 36),Z643,Z643⟩,⟨(R u27 Z1401 27),Z5282,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2378,(R (R Z6965 u21 21) u85 85),Z2378,Z2378⟩,⟨(R Z3263 u123 123),Z7633,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z770,(R (R Z4772 u8 8) u72 72),Z770,Z770⟩,⟨Z1548,Z5478,Z1548,Z1548⟩,⟨Z2570,Z7297,Z2570,Z2570⟩,⟨Z3470,Z7837,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3859,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1000,(R (R Z4888 u8 8) u72 72),Z1000,Z1000⟩,⟨(R (R u37 Z1888 37) u38 38),Z6720,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2830 u56 56),Z7440,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u74 Z486 74),Z4170,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1199,Z5115,Z1199,Z1199⟩,⟨(R u44 Z2224 44),Z6873,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z3112 57),Z7562,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z681,Z4666,Z681,Z681⟩,⟨(R Z1470 u25 25),Z5371,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2424,Z6986,Z2424,Z2424⟩,⟨(R u120 Z3292 120),Z7680,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z796,(R (R Z4793 u8 8) u72 72),Z796,Z796⟩,⟨(R u91 Z1584 91),Z5569,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2592,(R (R Z7328 u21 21) u85 85),Z2592,Z2592⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3891,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1031,Z4945,Z1031,Z1031⟩,⟨(R u104 (R u101 Z1932 101) 104),(R (R Z6793 u21 21) u85 85),(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨(R u120 Z2894 120),Z7475,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u74 Z509 74),Z4302,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1238,(R Z5150 u36 36),Z1238,Z1238⟩,⟨(R u101 Z2304 101),Z6922,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3174,(R (R Z7584 u21 21) u85 85),Z3174,Z3174⟩⟩,⟨⟨(R u74 Z709 74),(R (R Z4734 u8 8) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1508,Z5401,Z1508,Z1508⟩,⟨(R u44 Z2448 44),(R (R Z7008 u35 35) u99 99),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3309,(R (R Z7737 u35 35) u99 99),Z3309,Z3309⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4812 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1628,Z5700,Z1628,Z1628⟩,⟨Z2677,(R (R Z7353 u35 35) u99 99),Z2677,Z2677⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3745,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z918,(R (R Z4847 u8 8) u72 72),Z918,Z918⟩,⟨Z1656,Z5793,Z1656,Z1656⟩,⟨(R u101 Z2732 101),Z7392,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4032 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1132,Z5065,Z1132,Z1132⟩,⟨(R u120 (R u104 Z2043 104) 120),Z6819,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨Z2946,Z7501,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z593 74),Z4548,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1380 91),Z5181,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2354 u38 38),Z6947,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3211,(R (R Z7621 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z754,(R (R Z4759 u8 8) u72 72),Z754,Z754⟩,⟨Z1536,Z5461,Z1536,Z1536⟩,⟨(R u121 Z2529 121),Z7084,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3384,(R (R Z7789 u35 35) u99 99),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z964 91),(R (R Z4870 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1760,Z5854,Z1760,Z1760⟩,⟨Z2784,(R (R Z7417 u21 21) u85 85),Z2784,Z2784⟩⟩,⟨⟨Z343,Z4112,Z343,Z343⟩,⟨Z1158,(R Z5092 u36 36),Z1158,Z1158⟩,⟨Z2148,Z6845,Z2148,Z2148⟩,⟨(R u121 Z2980 121),Z7528,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z654,Z4596,Z654,Z654⟩,⟨(R u91 Z1422 91),Z5321,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2382,(R (R Z6969 u21 21) u85 85),Z2382,Z2382⟩,⟨Z3268,Z7650,Z3268,Z3268⟩⟩,⟨⟨Z774,(R (R Z4776 u8 8) u72 72),Z774,Z774⟩,⟨Z1552,Z5487,Z1552,Z1552⟩,⟨Z2579,Z7308,Z2579,Z2579⟩,⟨Z3489,Z7841,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1008,(R (R Z4893 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u101 Z1892 101),Z6726,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2837 120),Z7447,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u74 Z492 74),Z4210,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1203,(R Z5128 u36 36),Z1203,Z1203⟩,⟨(R u44 Z2230 44),Z6878,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z3136 121),(R (R Z7568 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z691,Z4670,Z691,Z691⟩,⟨Z1483,(R Z5376 u36 36),Z1483,Z1483⟩,⟨Z2431,(R (R Z6992 u35 35) u99 99),Z2431,Z2431⟩,⟨Z3297,Z7695,Z3297,Z3297⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4798 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1591 91),Z5656,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2642 u123 123),(R (R Z7334 u35 35) u99 99),(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3570⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z3979 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1036,Z4959,Z1036,Z1036⟩,⟨(R u101 Z1936 101),(R (R Z6797 u35 35) u99 99),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z7480,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R u27 Z531 27),Z4326,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1248 u72 72),(R Z5155 u36 36),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2313 101),Z6928,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3183,(R (R (R (R Z7588 u21 21) u35 35) u85 85) u99 99),Z3183,Z3183⟩⟩,⟨⟨(R u74 Z714 74),(R (R Z4739 u8 8) u72 72),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1512,Z5411,Z1512,Z1512⟩,⟨Z2464,Z7025,Z2464,Z2464⟩,⟨Z3326,Z7754,Z3326,Z3326⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4817 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1636,Z5736,Z1636,Z1636⟩,⟨Z2681,Z7359,Z2681,Z2681⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3750,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,(R (R Z4856 u8 8) u72 72),Z926,Z926⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5805,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2748 u85 85),Z7397,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4044 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1137,Z5073,Z1137,Z1137⟩,⟨(R u120 (R u104 Z2054 104) 120),Z6825,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u57 Z2950 57),Z7507,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4560 u36 36),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1390 91),Z5199,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2362,Z6953,Z2362,Z2362⟩,⟨(R Z3237 u59 59),(R (R Z7625 u21 21) u85 85),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z759,(R (R Z4763 u8 8) u72 72),Z759,Z759⟩,⟨Z1540,(R Z5465 u36 36),Z1540,Z1540⟩,⟨Z2547,(R (R Z7105 u21 21) u85 85),Z2547,Z2547⟩,⟨Z3390,(R (R Z7793 u35 35) u99 99),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z973 91),(R (R Z4875 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u104 Z1856 104),Z5861,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u120 Z2792 120),(R (R Z7421 u21 21) u85 85),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R Z350 u72 72),Z4142,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1182,Z5097,Z1182,Z1182⟩,⟨(R u74 Z2161 74),(R (R Z6852 u35 35) u99 99),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u44 Z3069 44),(R (R Z7534 u35 35) u99 99),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z669,Z4624,Z669,Z669⟩,⟨(R u91 Z1426 91),(R Z5330 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2398,Z6976,Z2398,Z2398⟩,⟨Z3276,(R (R Z7657 u35 35) u99 99),Z3276,Z3276⟩⟩,⟨⟨Z778,(R (R Z4783 u8 8) u72 72),Z778,Z778⟩,⟨(R u27 Z1560 27),Z5494,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2584,Z7317,Z2584,Z2584⟩,⟨Z3512,Z7845,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1016,(R (R Z4902 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u101 Z1896 101),Z6730,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2847,Z7451,Z2847,Z2847⟩⟩,⟨⟨(R u74 Z498 74),Z4250,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5135,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u44 Z2239 44),(R (R Z6888 u21 21) u85 85),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z3143 121),(R (R Z7574 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z700,Z4704,Z700,Z700⟩,⟨(R (R Z1498 u85 85) u89 89),(R Z5381 u36 36),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2435,Z6998,Z2435,Z2435⟩,⟨(R u120 Z3301 120),Z7718,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z807,(R (R Z4802 u8 8) u72 72),Z807,Z807⟩,⟨(R u91 Z1598 91),(R Z5667 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2647,Z7340,Z2647,Z2647⟩,Z3577⟩⟩,⟨⟨⟨Z182,(R (R Z4002 u8 8) u72 72),Z182,Z182⟩,⟨Z1041,Z5005,Z1041,Z1041⟩,⟨(R u101 Z1940 101),Z6804,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2903 120),Z7486,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4432 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1330 u10 10) u25 25),Z5163,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u101 Z2322 101),Z6932,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3197,(R (R Z7594 u21 21) u85 85),Z3197,Z3197⟩⟩,⟨⟨Z721,(R (R Z4743 u8 8) u72 72),Z721,Z721⟩,⟨Z1518,Z5431,Z1518,Z1518⟩,⟨Z2471,Z7029,Z2471,Z2471⟩,⟨Z3352,Z7759,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4824 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1644,(R Z5758 u36 36),Z1644,Z1644⟩,⟨Z2687,(R (R Z7366 u35 35) u99 99),Z2687,Z2687⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3666,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z906,(R (R Z4836 u8 8) u72 72),Z906,Z906⟩,⟨Z1649,(R Z5772 u36 36),Z1649,Z1649⟩,⟨Z2693,Z7384,Z2693,Z2693⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z4014 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1109,Z5022,Z1109,Z1109⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R (R (R Z6809 u21 21) u35 35) u85 85) u99 99),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z2931 121),(R (R Z7491 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4506,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u74 Z1350 74),Z5172,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2341,(R (R Z6937 u35 35) u99 99),Z2341,Z2341⟩,⟨Z3204,(R (R (R (R Z7601 u21 21) u35 35) u85 85) u99 99),Z3204,Z3204⟩⟩,⟨⟨Z737,(R (R Z4751 u8 8) u72 72),Z737,Z737⟩,⟨Z1528,Z5447,Z1528,Z1528⟩,⟨(R Z2484 u108 108),Z7035,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3372,(R (R Z7782 u35 35) u99 99),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z932,(R (R (R Z4862 u8 8) u36 36) u72 72),Z932,Z932⟩,⟨(R (R Z1734 u36 36) u38 38),Z5840,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7402 u35 35) u99 99),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4084 u36 36),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1143 u85 85),Z5082,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u121 Z2102 121),Z6833,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2973 121),Z7516,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z622,(R Z4578 u36 36),Z622,Z622⟩,⟨(R u27 Z1397 27),Z5221,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2374,(R (R Z6960 u21 21) u85 85),Z2374,Z2374⟩,⟨(R Z3259 u123 123),(R (R Z7630 u21 21) u85 85),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z765,(R (R Z4769 u8 8) u72 72),Z765,Z765⟩,⟨Z1545,Z5473,Z1545,Z1545⟩,⟨Z2560,Z7293,Z2560,Z2560⟩,⟨Z3458,Z7834,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3839,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z985,(R (R Z4883 u8 8) u72 72),Z985,Z985⟩,⟨(R u37 Z1879 37),Z6717,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2806,Z7431,Z2806,Z2806⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4160,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1196 u85 85),Z5106,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2219 u108 108) u123 123),Z6870,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R (R Z3102 u108 108) u123 123),Z7554,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨Z675,Z4656,Z675,Z675⟩,⟨Z1446,(R Z5363 u36 36),Z1446,Z1446⟩,⟨Z2414,Z6981,Z2414,Z2414⟩,⟨(R Z3288 u56 56),Z7676,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z787,(R (R Z4790 u8 8) u72 72),Z787,Z787⟩,⟨(R u27 Z1571 27),Z5535,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2589,(R (R (R (R Z7323 u21 21) u35 35) u85 85) u99 99),Z2589,Z2589⟩,Z3550⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3886,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1026,Z4937,Z1026,Z1026⟩,⟨(R u101 Z1902 101),Z6773,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 (R u104 Z2891 104) 120),(R (R Z7458 u35 35) u99 99),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R u74 Z506 74),Z4278,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u120 Z1231 120),Z5147,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u37 Z2285 37),(R (R Z6919 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3158,(R (R (R (R Z7579 u21 21) u35 35) u85 85) u99 99),Z3158,Z3158⟩⟩,⟨⟨Z705,Z4727,Z705,Z705⟩,⟨Z1504,Z5394,Z1504,Z1504⟩,⟨(R u44 Z2442 44),(R (R Z7005 u35 35) u99 99),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3306,Z7728,Z3306,Z3306⟩⟩,⟨⟨Z816,(R (R Z4807 u8 8) u72 72),Z816,Z816⟩,⟨Z1622,Z5688,Z1622,Z1622⟩,⟨(R (R Z2673 u36 36) u56 56),Z7349,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3729,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z913,(R (R Z4842 u8 8) u72 72),Z913,Z913⟩,⟨Z1653,(R Z5786 u36 36),Z1653,Z1653⟩,⟨(R u37 Z2712 37),Z7388,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4022 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1113,Z5037,Z1113,Z1113⟩,⟨(R u101 Z1999 101),(R (R Z6815 u21 21) u85 85),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2940 121),(R (R Z7498 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u44 Z583 44),Z4528,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1355 u89 89),Z5177,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2350 u38 38),Z6944,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3208,(R (R Z7618 u21 21) u85 85),Z3208,Z3208⟩⟩,⟨⟨Z751,(R (R Z4756 u8 8) u72 72),Z751,Z751⟩,⟨Z1533,Z5456,Z1533,Z1533⟩,⟨(R u121 Z2519 121),(R (R Z7069 u21 21) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3378,(R (R Z7786 u35 35) u99 99),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3811,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,(R (R (R Z4867 u8 8) u36 36) u72 72),Z936,Z936⟩,⟨Z1752,Z5850,Z1752,Z1752⟩,⟨(R u120 Z2780 120),(R (R Z7412 u21 21) u85 85),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R Z322 u8 8),Z4094,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1147,Z5088,Z1147,Z1147⟩,⟨(R u44 Z2119 44),Z6842,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2977 121),(R (R Z7522 u35 35) u99 99),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z645,(R Z4584 u36 36),Z645,Z645⟩,⟨(R u27 Z1402 27),(R Z5317 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2379,(R (R Z6966 u21 21) u85 85),Z2379,Z2379⟩,⟨Z3264,Z7640,Z3264,Z3264⟩⟩,⟨⟨Z771,(R (R Z4773 u8 8) u72 72),Z771,Z771⟩,⟨Z1549,Z5479,Z1549,Z1549⟩,⟨Z2573,Z7301,Z2573,Z2573⟩,⟨Z3472,Z7838,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3861,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1001,(R (R Z4889 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u101 Z1889 101),Z6721,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2831 u56 56),Z7441,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u74 Z488 74),Z4178,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1200 u85 85),Z5116,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2226 44),Z6875,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z3117 57),Z7564,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z685,Z4667,Z685,Z685⟩,⟨(R (R Z1473 u21 21) u25 25),Z5372,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,⟨Z2427,Z6988,Z2427,Z2427⟩,⟨Z3293,(R (R Z7688 u35 35) u99 99),Z3293,Z3293⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4794 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1585 91),Z5587,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2593,(R (R Z7329 u21 21) u85 85),Z2593,Z2593⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z3974 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1032,Z4954,Z1032,Z1032⟩,⟨(R u104 (R u101 Z1933 101) 104),Z6794,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z7476,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨(R u74 Z510 74),Z4308,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u120 Z1240 120),(R Z5151 u36 36),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u101 Z2307 101),(R (R Z6923 u35 35) u99 99),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3178,(R (R Z7585 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨(R u74 Z710 74),(R (R Z4735 u8 8) u72 72),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1509,Z5402,Z1509,Z1509⟩,⟨Z2451,Z7022,Z2451,Z2451⟩,⟨(R u120 Z3310 120),(R (R Z7738 u35 35) u99 99),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4814 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1629,(R Z5714 u36 36),Z1629,Z1629⟩,⟨(R u120 Z2678 120),Z7356,(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3746,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z920,(R (R (R Z4849 u8 8) u36 36) u72 72),Z920,Z920⟩,⟨Z1657,Z5796,Z1657,Z1657⟩,⟨(R u101 Z2734 101),Z7393,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z247,(R (R Z4038 u8 8) u72 72),Z247,Z247⟩,⟨Z1133,Z5066,Z1133,Z1133⟩,⟨(R u120 (R u104 Z2045 104) 120),(R (R Z6820 u35 35) u99 99),(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R u57 Z2947 57),Z7502,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z596,Z4550,Z596,Z596⟩,⟨(R u91 Z1381 91),Z5184,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2355 u38 38),Z6948,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3219,(R (R Z7622 u21 21) u85 85),Z3219,Z3219⟩⟩,⟨⟨Z755,(R (R Z4760 u8 8) u72 72),Z755,Z755⟩,⟨Z1537,Z5462,Z1537,Z1537⟩,⟨(R u121 Z2532 121),(R (R Z7096 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3385,(R (R Z7790 u35 35) u99 99),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3817,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z967 91),(R (R Z4871 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1761,Z5855,Z1761,Z1761⟩,⟨Z2788,(R (R Z7418 u21 21) u85 85),Z2788,Z2788⟩⟩,⟨⟨(R Z347 u72 72),Z4114,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1167,Z5093,Z1167,Z1167⟩,⟨(R u74 Z2150 74),Z6847,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2981 121),Z7529,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z665,Z4610,Z665,Z665⟩,⟨(R u91 Z1423 91),Z5322,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2388,(R (R Z6970 u21 21) u85 85),Z2388,Z2388⟩,⟨Z3270,(R (R Z7654 u35 35) u99 99),Z3270,Z3270⟩⟩,⟨⟨Z775,(R (R Z4777 u8 8) u72 72),Z775,Z775⟩,⟨Z1553,Z5491,Z1553,Z1553⟩,⟨Z2580,Z7309,Z2580,Z2580⟩,⟨Z3491,Z7842,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1009,(R (R Z4895 u8 8) u72 72),Z1009,Z1009⟩,⟨(R u101 Z1893 101),Z6727,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 Z2839 120),Z7448,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u74 Z495 74),Z4222,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1206,Z5129,Z1206,Z1206⟩,⟨(R u44 Z2233 44),Z6879,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z3137 121),(R (R (R (R Z7569 u21 21) u35 35) u85 85) u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z694 u10 10),Z4671,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1494 u85 85) u89 89),(R Z5377 u36 36),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2432,Z6995,Z2432,Z2432⟩,⟨(R u120 Z3298 120),Z7696,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4799 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1592 91),Z5661,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2644 u99 99) u123 123),Z7337,(R (R Z2644 u99 99) u123 123),(R (R Z2644 u99 99) u123 123)⟩,Z3572⟩⟩,⟨⟨⟨Z175,(R (R Z3982 u8 8) u72 72),Z175,Z175⟩,⟨Z1037,Z4963,Z1037,Z1037⟩,⟨(R u101 Z1937 101),Z6800,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u120 Z2900 120),Z7483,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u91 Z541 91),Z4342,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1307,Z5159,Z1307,Z1307⟩,⟨(R u101 Z2316 101),Z6929,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3192,(R (R Z7591 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨(R u74 Z715 74),(R (R Z4740 u8 8) u72 72),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1513,Z5415,Z1513,Z1513⟩,⟨Z2465,Z7026,Z2465,Z2465⟩,⟨Z3339,Z7755,Z3339,Z3339⟩⟩,⟨⟨Z830,(R (R Z4819 u8 8) u72 72),Z830,Z830⟩,⟨Z1640,Z5737,Z1640,Z1640⟩,⟨(R u120 Z2684 120),Z7360,(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z927,(R (R Z4857 u8 8) u72 72),Z927,Z927⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5809,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2753,(R (R Z7398 u21 21) u85 85),Z2753,Z2753⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4046 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1138,Z5076,Z1138,Z1138⟩,⟨(R u104 (R Z2059 u72 72) 104),Z6826,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u57 Z2952 57),Z7509,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z608,(R Z4562 u36 36),Z608,Z608⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z5212 u36 36),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2365,Z6955,Z2365,Z2365⟩,⟨Z3245,(R (R Z7626 u21 21) u85 85),Z3245,Z3245⟩⟩,⟨⟨Z760,(R (R Z4765 u8 8) u72 72),Z760,Z760⟩,⟨Z1541,(R Z5468 u36 36),Z1541,Z1541⟩,⟨Z2553,(R (R Z7106 u21 21) u85 85),Z2553,Z2553⟩,⟨Z3441,(R (R Z7794 u35 35) u99 99),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z977 91),(R (R Z4876 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u104 Z1857 104),Z5862,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u120 Z2793 120),(R (R Z7422 u21 21) u85 85),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨Z352,(R Z4150 u36 36),Z352,Z352⟩,⟨Z1184,Z5099,Z1184,Z1184⟩,⟨(R u74 Z2162 74),(R (R Z6853 u35 35) u99 99),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R Z3074 u59 59),(R (R Z7536 u35 35) u99 99),(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z670,Z4638,Z670,Z670⟩,⟨(R u91 Z1427 91),Z5333,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2401,Z6977,Z2401,Z2401⟩,⟨Z3277,(R (R Z7658 u35 35) u99 99),Z3277,Z3277⟩⟩,⟨⟨Z780,(R (R Z4784 u8 8) u72 72),Z780,Z780⟩,⟨(R u27 Z1564 27),Z5496,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2585,Z7318,Z2585,Z2585⟩,⟨Z3540,Z7846,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1018,(R (R Z4903 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u101 Z1897 101),Z6765,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2858,Z7452,Z2858,Z2858⟩⟩,⟨⟨(R u74 Z499 74),Z4254,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5136,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u44 Z2242 44),Z6891,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z3144 121),(R (R Z7575 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z701,Z4722,Z701,Z701⟩,⟨(R (R Z1499 u85 85) u89 89),Z5382,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R u44 Z2436 44),Z6999,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3302,Z7719,Z3302,Z3302⟩⟩,⟨⟨Z809,(R (R (R Z4803 u8 8) u36 36) u72 72),Z809,Z809⟩,⟨Z1606,(R Z5670 u36 36),Z1606,Z1606⟩,⟨Z2649,Z7341,Z2649,Z2649⟩,Z3589⟩⟩,⟨⟨⟨Z187,(R (R Z4006 u8 8) u72 72),Z187,Z187⟩,⟨Z1095,(R Z5013 u36 36),Z1095,Z1095⟩,⟨(R u101 Z1941 101),Z6805,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 (R u104 Z2904 104) 120),Z7487,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨(R u91 Z550 91),Z4444,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1331 u10 10) u25 25),Z5164,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨Z2325,(R (R Z6933 u21 21) u85 85),Z2325,Z2325⟩,⟨Z3198,(R (R Z7595 u21 21) u85 85),Z3198,Z3198⟩⟩,⟨⟨Z724,(R (R Z4744 u8 8) u72 72),Z724,Z724⟩,⟨Z1519,Z5432,Z1519,Z1519⟩,⟨(R u104 Z2475 104),Z7030,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3353,Z7761,Z3353,Z3353⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z4825 u8 8) u72 72),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1645,(R Z5759 u36 36),Z1645,Z1645⟩,⟨Z2688,(R (R Z7367 u35 35) u99 99),Z2688,Z2688⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30693 ok30693)
