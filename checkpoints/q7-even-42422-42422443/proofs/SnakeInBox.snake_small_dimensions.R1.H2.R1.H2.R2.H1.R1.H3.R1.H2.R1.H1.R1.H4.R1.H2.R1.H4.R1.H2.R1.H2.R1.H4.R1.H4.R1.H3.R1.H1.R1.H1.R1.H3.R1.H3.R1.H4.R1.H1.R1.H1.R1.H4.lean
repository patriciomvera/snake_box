import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s34537 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293533) (lf 57349) (lf 57349)) (node (lf 125905424130211) (lf 9372080982320913285148) (lf 125905424130211) (lf 125905424130211)) (node (lf 17248559265) (lf 999889283538378788) (lf 17248559265) (lf 17248559265)) (node (lf 68726792429613) (lf 8117360104038119899150) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 900803497552822404) (lf 16643981379) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15772115119) (lf 9372080991117006307372) (lf 15772115119) (lf 15772115119)) (node (lf 6241820741) (lf 1062970470351863900) (lf 6241820741) (lf 6241820741)) (node (lf 8121131061) (lf 9445723842328297963546) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671546503) (lf 13423050780) (lf 10671546503) (lf 10671546503)) (node (lf 11879686313) (lf 16577003528) (lf 11879686313) (lf 11879686313)) (node (lf 1135030266232471708) (lf 8781388844198808289288) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70927023726687) (lf 8707854084876131860516) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 122606352326811) (lf 138551351017536) (lf 122606352326811) (lf 122606352326811)) (node (lf 1532059) (lf 1062947927880466446) (lf 1532059) (lf 1532059)) (node (lf 125909316706469) (lf 7231916387398939181068) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260687) (lf 8781650099156684619868) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 15503532199) (lf 8412580081105698816040) (lf 15503532199) (lf 15503532199)) (node (lf 117111478853765) (lf 12013928496) (lf 117111478853765) (lf 117111478853765)) (node (lf 69826438291535) (lf 130851414065166) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 94568470126724) (lf 1008913530995081268) (lf 94568470126724) (lf 94568470126724)) (node (lf 11611185293) (lf 1026943873765376096) (lf 11611185293) (lf 11611185293)) (node (lf 135254830145686) (lf 1071986465699643500) (lf 135254830145686) (lf 135254830145686)) (node (lf 1040503) (lf 8781388857392947822624) (lf 1040503) (lf 1040503))) (node (node (lf 828750302635278472) (lf 94569274638376) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622757) (lf 1071955126732570632) (lf 12416622757) (lf 12416622757)) (node (lf 9371954918371161129118) (lf 120955406614536) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023841345) (lf 120958090969136) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8191210140077751713934) (lf 126458870415456) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980123829) (lf 16577151002) (lf 16980123829) (lf 16980123829)) (node (lf 9003074085041038983332) (lf 127552744914956) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309861))) (node (node (node (lf 11074084997) (lf 3473779) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061833) (lf 9150593959243499175976) (lf 31339370061833) (lf 31339370061833)) (node (lf 1695939) (lf 990899682174271556) (lf 1695939) (lf 1695939)) (node (lf 1958121) (lf 8707583863400931000346) (lf 1958121) (lf 1958121))) (node (node (lf 1728659) (lf 1117010368419266646) (lf 1728659) (lf 1728659)) (node (lf 61027123601455) (lf 9372063005305799114848) (lf 61027123601455) (lf 61027123601455)) (node (lf 6241869851) (lf 9445363544462503018504) (lf 6241869851) (lf 6241869851)) (node (lf 8523849851) (lf 127554087092256) (lf 8523849851) (lf 8523849851))) (node (node (lf 18143888236557) (lf 13423181868) (lf 18143888236557) (lf 18143888236557)) (node (lf 1466519) (lf 990890333708189708) (lf 1466519) (lf 1466519)) (node (lf 123710025212065) (lf 9445777875628221857800) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358772929) (lf 122058944790596) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 123705863954585) (lf 8264898033328603856920) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592303) (lf 1112485875721568288) (lf 4362592303) (lf 4362592303)) (node (lf 1621361843598295080) (lf 8781713105571002810380) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3359031))) (node (node (node (lf 11208302727) (lf 3178881) (lf 11208302727) (lf 11208302727)) (node (lf 101716705222793) (lf 9298023798844391161900) (lf 101716705222793) (lf 101716705222793)) (node (lf 1695945) (lf 16577708126) (lf 1695945) (lf 1695945)) (node (lf 2007267) (lf 107762474844186) (lf 2007267) (lf 2007267))) (node (node (lf 14295670941) (lf 95667712540696) (lf 14295670941) (lf 14295670941)) (node (lf 131404458745999) (lf 720650710592782344) (lf 131404458745999) (lf 131404458745999)) (node (lf 12839366271999406669852) (lf 8191047997842755108872) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68727329366109) (lf 8191147092427720228900) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14832378013) (lf 125356003328046) (lf 14832378013) (lf 14832378013)) (node (lf 3825541145) (lf 738668412200583182) (lf 3825541145) (lf 3825541145)) (node (lf 1876069) (lf 7231844329804901122060) (lf 1876069) (lf 1876069)) (node (lf 3383707) (lf 9445804930211334963268) (lf 3383707) (lf 3383707))) (node (node (lf 15235063971) (lf 9371954879332323426328) (lf 15235063971) (lf 15235063971)) (node (lf 17114325167) (lf 1071955128343183392) (lf 17114325167) (lf 17114325167)) (node (lf 7449976939) (lf 8191075022739054264334) (lf 7449976939) (lf 7449976939)) (lf 3227973)))) (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (node (lf 125905424130181) (lf 9371954882630858309662) (lf 125905424130181) (lf 125905424130181)) (node (lf 565315) (lf 1112516662316040228) (lf 565315) (lf 565315)) (node (lf 13429788191944845590572) (lf 8781442890692871716878) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 106507) (lf 878307490654584856) (lf 106507) (lf 106507)) (node (lf 128655344107682) (lf 1026930677881012270) (lf 128655344107682) (lf 128655344107682)) (node (lf 14832804051) (lf 1153042459476590643) (lf 14832804051) (lf 14832804051)) (node (lf 16980582645) (lf 8707908122574102265882) (lf 16980582645) (lf 16980582645))) (node (node (lf 1253401) (lf 139648446742556) (lf 1253401) (lf 1253401)) (node (lf 434227) (lf 1112510063367127048) (lf 434227) (lf 434227)) (node (lf 69825364418591) (lf 8117360100739585015816) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457101795695841518534718) (lf 8781650068370359042084) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 122606352326799) (lf 15034024032) (lf 122606352326799) (lf 122606352326799)) (node (lf 16845856923) (lf 1112519959374577678) (lf 16845856923) (lf 16845856923)) (node (lf 134705812644037) (lf 8560081960708442816524) (lf 134705812644037) (lf 134705812644037)) (node (lf 3195163) (lf 9445777921807710224476) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3260781) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 1026930677478359080) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276495052932) (lf 999895880608145456) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13503584176538450182190) (lf 9445723835731228196878) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 9961593105863866925062) (lf 1008913531800387648) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 15906218125) (lf 1117018065336205412) (lf 15906218125) (lf 15906218125)) (node (lf 8120967255) (lf 5239505895649074839560) (lf 8120967255) (lf 8120967255)) (node (lf 2023655) (lf 8117360113933724549152) (lf 2023655) (lf 2023655))) (node (node (lf 85232590831888008332066826) (lf 13423149096) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2007221) (lf 1153057303420731400) (lf 2007221) (lf 2007221)) (node (lf 6510338141) (lf 130851011411976) (lf 6510338141) (lf 6510338141)) (node (lf 70926889590881) (lf 130853695766576) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 53328528793629) (lf 126459138850916) (lf 53328528793629) (lf 53328528793629)) (node (lf 12148121757) (lf 1044919782925033498) (lf 12148121757) (lf 12148121757)) (node (lf 131407277777123) (lf 8191345237617185357836) (lf 131407277777123) (lf 131407277777123)) (lf 3457321))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 89464347826477860678582308) (lf 9371972902526925963304) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1925315) (lf 999906877402497092) (lf 1925315) (lf 1925315)) (node (lf 1941737) (lf 8117306067439661121562) (lf 1941737) (lf 1941737))) (node (node (lf 10537345171) (lf 1135030264486920288) (lf 10537345171) (lf 10537345171)) (node (lf 12819243183) (lf 9372081021903331885156) (lf 12819243183) (lf 12819243183)) (node (lf 14832853203) (lf 8117206978352254140424) (lf 14832853203) (lf 14832853203)) (node (lf 17114833147) (lf 8560280130087163756576) (lf 17114833147) (lf 17114833147))) (node (node (lf 1279072873855819802) (lf 125355869110316) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 1368215) (lf 1044933529236733964) (lf 1368215) (lf 1368215)) (node (lf 17248821469) (lf 78074720927756) (lf 17248821469) (lf 17248821469)) (node (lf 17249050817) (lf 140750642741316) (lf 17249050817) (lf 17249050817))) (node (node (lf 123708011454617) (lf 9150359763266782461976) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228341791) (lf 1112496870838009888) (lf 4228341791) (lf 4228341791)) (node (lf 15638257833) (lf 6051225688587089690638) (lf 15638257833) (lf 15638257833)) (lf 3359035))) (node (node (node (lf 1122313) (lf 13087473688) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123428) (lf 9150539918246993887276) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5704933395) (lf 16577790056) (lf 5704933395) (lf 5704933395)) (node (lf 2023651) (lf 8707745992987516633114) (lf 2023651) (lf 2023651))) (node (node (lf 954862087250788484) (lf 13423018008) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 35737416622125) (lf 806234502379896840) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709890978005) (lf 6493974564656153624584) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599021) (lf 8117450188125295378468) (lf 16980599021) (lf 16980599021))) (node (node (lf 14832345229) (lf 123157382692916) (lf 14832345229) (lf 14832345229)) (node (lf 16711622837) (lf 882803942785318926) (lf 16711622837) (lf 16711622837)) (node (lf 59930430971941) (lf 8560009903114404757516) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260681) (lf 130856648556636) (lf 3260681) (lf 3260681))) (node (node (lf 29139809902627) (lf 6641602571436743295004) (lf 29139809902627) (lf 29139809902627)) (node (lf 70922862583857) (lf 882795691481915428) (lf 70922862583857) (lf 70922862583857)) (node (lf 8255299691) (lf 9445453619753585475598) (lf 8255299691) (lf 8255299691)) (lf 3162443)))) (node (node (node (node (lf 286739) (lf 3391845) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 9150359772062875484200) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 1071955128611618852) (lf 1728707) (lf 1728707)) (node (lf 139104127639781) (lf 8560172033800502018062) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1206980094170578948) (lf 1008913529116033048) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 59926672416805) (lf 9150611976940543574062) (lf 59926672416805) (lf 59926672416805)) (node (lf 16443482325) (lf 1112518865231642718) (lf 16443482325) (lf 16443482325)) (node (lf 16980549861) (lf 9445804907121590779930) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825410057) (lf 98966650126366) (lf 3825410057) (lf 3825410057)) (node (lf 1482931) (lf 1112511162878771208) (lf 1482931) (lf 1482931)) (node (lf 123710025195679) (lf 8781442887394336833544) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445881521099734106334) (lf 9445795905419894161444) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 122606218076303) (lf 16913072252) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980123835) (lf 720660606197432346) (lf 16980123835) (lf 16980123835)) (node (lf 134706081079461) (lf 107761535320076) (lf 134706081079461) (lf 134706081079461)) (node (lf 3440927) (lf 8707908159957497610334) (lf 3440927) (lf 3440927)))) (node (node (node (lf 872488965) (lf 3211631) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 1144024267790204968) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638012041) (lf 1062947930162167856) (lf 15638012041) (lf 15638012041)) (node (lf 17114718443) (lf 9445732842930482954254) (lf 17114718443) (lf 17114718443))) (node (node (lf 113260302033030) (lf 123158725681248) (lf 113260302033030) (lf 113260302033030)) (node (lf 15906250925) (lf 8265105231896812109908) (lf 15906250925) (lf 15906250925)) (node (lf 6510256153) (lf 6493884492663606050824) (lf 6510256153) (lf 6510256153)) (node (lf 8121032761) (lf 8117450185926272122912) (lf 8121032761) (lf 8121032761))) (node (node (lf 120407194837147) (lf 125355600674856) (lf 120407194837147) (lf 120407194837147)) (node (lf 93696104730989123072213014) (lf 806232303625043980) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6510338081) (lf 8707854069482969071624) (lf 6510338081) (lf 6510338081)) (node (lf 14167680482238421467232) (lf 8707854091473201627184) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 10625612834976808796184) (lf 138555109113976) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 864793395117523100) (lf 1071955127940530202) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 1108016365787996326) (lf 9445723834631716569100) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3309873))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 97318121824393) (lf 900815594528817196) (lf 97318121824393) (lf 97318121824393)) (node (lf 6375989263) (lf 1062957276212330564) (lf 6375989263) (lf 6375989263)) (node (lf 2105577) (lf 8781388854094412939290) (lf 2105577) (lf 2105577))) (node (node (lf 14295474323) (lf 1135043458626453624) (lf 14295474323) (lf 14295474323)) (node (lf 105015240155279) (lf 2023475) (lf 105015240155279) (lf 105015240155279)) (node (lf 16846151899) (lf 8781289765007005958152) (lf 16846151899) (lf 16846151899)) (node (lf 17114816747) (lf 8707863089876363362336) (lf 17114816747) (lf 17114816747))) (node (node (lf 10537361549) (lf 139649520484396) (lf 10537361549) (lf 10537361549)) (node (lf 1515577) (lf 1112519959240359948) (lf 1515577) (lf 1515577)) (node (lf 1153045214564941984) (lf 84671790792716) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9482770506747171569856) (lf 8781641078763290329156) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1008911880453079192) (lf 1117002668952191000) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953575611) (lf 990879885126164512) (lf 12953575611) (lf 12953575611)) (node (lf 136904835899593) (lf 8191048001141289992206) (lf 136904835899593) (lf 136904835899593)) (lf 3350935))) (node (node (node (lf 9740061028098481635332) (lf 13087653934) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8560118009301034107016) (lf 9371954890327439704108) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14698602707) (lf 15972810803) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 122056126218266) (lf 2056403) (lf 2056403))) (node (node (lf 2080563219) (lf 125354526933016) (lf 2080563219) (lf 2080563219)) (node (lf 1369121227842879528) (lf 1112485874110955528) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 139103322218709) (lf 8707583853505326350344) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249050861) (lf 120957285662756) (lf 17249050861) (lf 17249050861))) (node (node (lf 52229017165839) (lf 105565599039546) (lf 52229017165839) (lf 52229017165839)) (node (lf 12416524441) (lf 9530433550) (lf 12416524441) (lf 12416524441)) (node (lf 59930162274341) (lf 7231862344203410636812) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195149) (lf 130856782774366) (lf 3195149) (lf 3195149))) (node (node (lf 88253503491431971867082756) (lf 8265006121918684200988) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11806492703664705568800) (lf 11006271524) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1941739) (lf 8117306060842591354894) (lf 1941739) (lf 1941739)) (lf 3293515)))) (node (node (node (node (lf 1106053) (lf 3424615) (lf 1106053) (lf 1106053)) (node (lf 6912548903) (lf 7896044225443127574568) (lf 6912548903) (lf 6912548903)) (node (lf 1459212463387459588) (lf 1153057305299779620) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1135037413930598572) (lf 120955809267726) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 94568470126724) (lf 1008913530189774888) (lf 94568470126724) (lf 94568470126724)) (node (lf 1450157) (lf 9298167925027583557696) (lf 1450157) (lf 1450157)) (node (lf 122609976631447) (lf 1071984262649856104) (lf 122609976631447) (lf 122609976631447)) (node (lf 16443547829) (lf 8117306070738196004896) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805780617) (lf 116558836432926) (lf 10805780617) (lf 10805780617)) (node (lf 1482805) (lf 1112516660436992008) (lf 1482805) (lf 1482805)) (node (lf 140202699612319) (lf 8560172030501967134728) (lf 140202699612319) (lf 140202699612319)) (node (lf 9408965512754617893054) (lf 8191237171017337569328) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8191075032088930599054) (lf 136353669906516) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12550774941) (lf 792718200235491354) (lf 12550774941) (lf 12550774941)) (node (lf 9003074085041039229092) (lf 8781532961585907662860) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3293473))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128485) (lf 8265105207707556298792) (lf 57727649128485) (lf 57727649128485)) (node (lf 745539) (lf 13153894451) (lf 745539) (lf 745539)) (node (lf 17114718415) (lf 9445795893325266255886) (lf 17114718415) (lf 17114718415))) (node (node (lf 1204243) (lf 138551888470140) (lf 1204243) (lf 1204243)) (node (lf 15906218125) (lf 9371954913417183887446) (lf 15906218125) (lf 15906218125)) (node (lf 1794139) (lf 8190984947447971807240) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360888) (lf 8781532972581023940640) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 981886983952629915) (lf 139649252048936) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515671) (lf 882803942651101196) (lf 1515671) (lf 1515671)) (node (lf 70925010313249) (lf 8707863076682223829000) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304359002337) (lf 8781650074967428808752) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10625756967207516209176) (lf 6862945483724127797272) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1135009372759752860) (lf 806234503990509600) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 57731273498665) (lf 9445732841830971326476) (lf 57731273498665) (lf 57731273498665)) (lf 3424565))) (node (node (node (lf 1543626759) (lf 3383707) (lf 1543626759) (lf 1543626759)) (node (lf 128104984289445) (lf 9150395803058917769260) (lf 128104984289445) (lf 128104984289445)) (node (lf 1695887) (lf 14765416540) (lf 1695887) (lf 1695887)) (node (lf 1153052362330144944) (lf 8191147086930162090010) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 14295474329) (lf 85772107743256) (lf 14295474329) (lf 14295474329)) (node (lf 12819226767) (lf 1112467182413004808) (lf 12819226767) (lf 12819226767)) (node (lf 9224371956933029675162) (lf 6493947543058389352456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 9445804910420125663264) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805813389) (lf 13423198254) (lf 10805813389) (lf 10805813389)) (node (lf 8120639541) (lf 806232303759261710) (lf 8120639541) (lf 8120639541)) (node (lf 15772459235) (lf 8781343810401557757964) (lf 15772459235) (lf 15772459235)) (node (lf 3252619) (lf 8781650085962545086532) (lf 3252619) (lf 3252619))) (node (node (lf 6644080675) (lf 8265105198911463276568) (lf 6644080675) (lf 6644080675)) (node (lf 12819325103) (lf 1044933530578911264) (lf 12819325103) (lf 12819325103)) (node (lf 15638012073) (lf 6493974567954688507918) (lf 15638012073) (lf 15638012073)) (lf 3522881))) (node (node (node (lf 110512261111943) (lf 14228676692) (lf 110512261111943) (lf 110512261111943)) (node (lf 12550774947) (lf 9371972904725949218860) (lf 12550774947) (lf 12550774947)) (node (lf 1744981) (lf 17181892736) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 140747824168986) (lf 1728691) (lf 1728691))) (node (node (lf 10268893319) (lf 86871887822876) (lf 10268893319) (lf 10268893319)) (node (lf 11879702701) (lf 1112496869227397128) (lf 11879702701) (lf 11879702701)) (node (lf 1135030266232520916) (lf 8117306057544056471560) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980549853) (lf 130852890460196) (lf 16980549853) (lf 16980549853))) (node (node (lf 86441664369572064459407374) (lf 123158187999296) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1531963) (lf 1044933529370951694) (lf 1531963) (lf 1531963)) (node (lf 128108474425541) (lf 8560027917512914272268) (lf 128108474425541) (lf 128108474425541)) (node (lf 3326221) (lf 140753058660456) (lf 3326221) (lf 3326221))) (node (node (lf 88255274414894044026257412) (lf 9298167905236374257692) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197744801) (lf 990882084149420068) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925347) (lf 8781388847497343172622) (lf 1925347) (lf 1925347)) (lf 3178845))))) (node (node (node (node (node (lf 90117) (lf 3342685) (lf 90117) (lf 90117)) (node (lf 125906229436579) (lf 900812295054360606) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115288670369) (lf 999889285216452644) (lf 106115288670369) (lf 106115288670369)) (node (lf 1639378441399517284) (lf 8191147080333092323342) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 900812293645844612) (lf 16644595832) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 102266259734690) (lf 8265006131814288850990) (lf 102266259734690) (lf 102266259734690)) (node (lf 7852499029) (lf 1112518865097424988) (lf 7852499029) (lf 7852499029)) (node (lf 8389566517) (lf 8560289133987883630618) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429708439) (lf 123155772080156) (lf 14429708439) (lf 14429708439)) (node (lf 12953460909) (lf 990866690986631176) (lf 12953460909) (lf 12953460909)) (node (lf 1826911) (lf 9445471630853560107016) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634747998) (lf 8781641061171104284708) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 88521357582479) (lf 139650862661696) (lf 88521357582479) (lf 88521357582479)) (node (lf 2056379) (lf 1062927585371848718) (lf 2056379) (lf 2056379)) (node (lf 134706081112293) (lf 96766418878476) (lf 134706081112293) (lf 134706081112293)) (node (lf 3293455) (lf 9445732885811436437596) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335431) (lf 3178861) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 9150449844055423057960) (lf 11745419427) (lf 11745419427)) (node (lf 1026937276696404162) (lf 16577331248) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 69826438291503) (lf 140747018862606) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1171471) (lf 1135014320561684532) (lf 1171471) (lf 1171471)) (node (lf 15906218149) (lf 1117015866312949856) (lf 15906218149) (lf 15906218149)) (node (lf 6510272597) (lf 1112519965682810988) (lf 6510272597) (lf 6510272597)) (node (lf 974951) (lf 9445471644047699640352) (lf 974951) (lf 974951))) (node (node (lf 1269787) (lf 95668786282536) (lf 1269787) (lf 1269787)) (node (lf 1515701) (lf 1071931486091722760) (lf 1515701) (lf 1515701)) (node (lf 9371954918370892693662) (lf 122054918258696) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023808609) (lf 122057602613296) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1318945) (lf 136354475212896) (lf 1318945) (lf 1318945)) (node (lf 12953428125) (lf 990876586591281178) (lf 12953428125) (lf 12953428125)) (node (lf 1892455) (lf 129751768203276) (lf 1892455) (lf 1892455)) (lf 3326245))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 57728186064937) (lf 9298167911833444024360) (lf 57728186064937) (lf 57728186064937)) (node (lf 1794255) (lf 990899678147739716) (lf 1794255) (lf 1794255)) (node (lf 2105583) (lf 6493992588950267789338) (lf 2105583) (lf 2105583))) (node (node (lf 10403111059) (lf 1026943873429831776) (lf 10403111059) (lf 10403111059)) (node (lf 61026184060943) (lf 9372081019704308629600) (lf 61026184060943) (lf 61026184060943)) (node (lf 8255168603) (lf 6051171642093026263048) (lf 8255168603) (lf 8255168603)) (node (lf 8389615675) (lf 129753110380576) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129505521691) (lf 116559775957036) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564839) (lf 1112510063635562508) (lf 1564839) (lf 1564839)) (node (lf 17248821471) (lf 9445795890026731372552) (lf 17248821471) (lf 17248821471)) (node (lf 17249050873) (lf 127556503011396) (lf 17249050873) (lf 17249050873))) (node (node (lf 123708011454623) (lf 9371702677753190219800) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592287) (lf 882793492458659872) (lf 4362592287) (lf 4362592287)) (node (lf 128108608659625) (lf 9445795892225754628108) (lf 128108608659625) (lf 128108608659625)) (lf 3408183))) (node (node (node (lf 10134610055) (lf 3211649) (lf 10134610055) (lf 10134610055)) (node (lf 128104984289417) (lf 9371810775139363586092) (lf 128104984289417) (lf 128104984289417)) (node (lf 1843407) (lf 15570108467) (lf 1843407) (lf 1843407)) (node (lf 2007251) (lf 8117450182627737239578) (lf 2007251) (lf 2007251))) (node (node (lf 810733705035399300) (lf 98966247473176) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 8781505959783715618958) (lf 806232303356608520) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12839492374438441861148) (lf 8707556831907562078216) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 14020102025499227619420) (lf 8707655926492527198244) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1286285) (lf 126455514972206) (lf 1286285) (lf 1286285)) (node (lf 12953526453) (lf 806241099852414990) (lf 12953526453) (lf 12953526453)) (node (lf 59930430972003) (lf 87970325725196) (lf 59930430972003) (lf 59930430972003)) (node (lf 3178761) (lf 122060555403356) (lf 3178761) (lf 3178761))) (node (node (lf 1368227) (lf 6641539521041959993372) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 1153057305031344160) (lf 17114325151) (lf 17114325151)) (node (lf 7315742819) (lf 8560009904213916385294) (lf 7315742819) (lf 7315742819)) (lf 3260741)))) (node (node (node (node (lf 155655) (lf 3342687) (lf 155655) (lf 155655)) (node (lf 6641602578041397330052) (lf 9372062969021915398174) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 680003) (lf 1062939679261089828) (lf 680003) (lf 680003)) (node (lf 1639378441399468076) (lf 107761669537806) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 122891) (lf 109964250251288) (lf 122891) (lf 122891)) (node (lf 128655344124066) (lf 1035937877135769646) (lf 128655344124066) (lf 128655344124066)) (node (lf 14295916741) (lf 1153057309057876060) (lf 14295916741) (lf 14295916741)) (node (lf 16712114405) (lf 8781695098869074690074) (lf 16712114405) (lf 16712114405))) (node (node (lf 18143619768329) (lf 92369580261406) (lf 18143619768329) (lf 18143619768329)) (node (lf 483379) (lf 999873890375589896) (lf 483379) (lf 483379)) (node (lf 105785658228184424664186958) (lf 8191147077034557440008) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358985951) (lf 8781695104366632828964) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 122608365609119) (lf 15302459492) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953542837) (lf 1152999578522771470) (lf 12953542837) (lf 12953542837)) (node (lf 134705812644005) (lf 8707655913298387664908) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277083) (lf 8781713149551467921500) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3309933) (lf 1597603) (lf 1597603)) (node (lf 15503515783) (lf 1035937876733116456) (lf 15503515783) (lf 15503515783)) (node (lf 15638012101) (lf 1112511165563125808) (lf 15638012101) (lf 15638012101)) (node (lf 13503516619794991923246) (lf 8560289127390813863950) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9961593105864873598986) (lf 1116999922857476160) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11879686309) (lf 1117019164847833190) (lf 11879686309) (lf 11879686309)) (node (lf 6510272537) (lf 5682227753418909384712) (lf 6510272537) (lf 6510272537)) (node (lf 2023639) (lf 8560081971703559094304) (lf 2023639) (lf 2023639))) (node (node (lf 85232590957989897477251082) (lf 116559507521576) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16443154597) (lf 806222408020246540) (lf 16443154597) (lf 16443154597)) (node (lf 70925010329693) (lf 140746616209416) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889590849) (lf 140749300564016) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 53328528777241) (lf 136354743648356) (lf 53328528777241) (lf 53328528777241)) (node (lf 16980025517) (lf 1044933530176258074) (lf 16980025517) (lf 16980025517)) (node (lf 1108016365787996386) (lf 8560280119092047478796) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3178801))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (node (lf 89464347826474012186542088) (lf 9298275998224501112872) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1925339) (lf 1044942872669356083) (lf 1925339) (lf 1925339)) (node (lf 15906709681) (lf 8191093043734633545754) (lf 15906709681) (lf 15906709681))) (node (node (lf 12147957907) (lf 1144037463741677664) (lf 12147957907) (lf 12147957907)) (node (lf 11879702671) (lf 135800021213210) (lf 11879702671) (lf 11879702671)) (node (lf 16846135515) (lf 8190993954647226564616) (lf 16846135515) (lf 16846135515)) (node (lf 16980599019) (lf 8707854082677108604960) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805813403) (lf 126455380754476) (lf 10805813403) (lf 10805813403)) (node (lf 2023591) (lf 1112516660705427468) (lf 2023591) (lf 2023591)) (node (lf 15101304993) (lf 8117206980551277395980) (lf 15101304993) (lf 15101304993)) (node (lf 17249018081) (lf 8191345268403510935620) (lf 17249018081) (lf 17249018081))) (node (node (lf 864779649745649816) (lf 8265006119719660945432) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8523341883) (lf 10737836064) (lf 8523341883) (lf 8523341883)) (node (lf 16712016101) (lf 6493947546356924235790) (lf 16712016101) (lf 16712016101)) (lf 3391803))) (node (node (node (lf 9740061028098481635332) (lf 10469531676) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8560081976655523119240) (lf 9150548925446248644652) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14430150867) (lf 15838576691) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 8781532969282489057306) (lf 2023635) (lf 2023635))) (node (node (lf 954862087519223940) (lf 116558433779736) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 35737416622121) (lf 738665113665699848) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709890977949) (lf 7231844327605877866504) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599005) (lf 8191237164420267802660) (lf 16980599005) (lf 16980599005))) (node (node (lf 1302559) (lf 136351522422836) (lf 1302559) (lf 1302559)) (node (lf 12953526441) (lf 1112496869630050318) (lf 12953526441) (lf 12953526441)) (node (lf 57731139018789) (lf 8707583855704349605900) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293449) (lf 140752253354076) (lf 3293449) (lf 3293449))) (node (node (lf 55528088969251) (lf 6862963500321660567580) (lf 55528088969251) (lf 55528088969251)) (node (lf 35737953509409) (lf 882803944261713956) (lf 35737953509409) (lf 35737953509409)) (node (lf 16040960235) (lf 6493992582353198022670) (lf 16040960235) (lf 16040960235)) (lf 3195211)))) (node (node (node (node (lf 548883) (lf 3457381) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 9371720700947792756776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1859779) (lf 1153011673150677028) (lf 1859779) (lf 1859779)) (node (lf 16980484325) (lf 8707745986390446866446) (lf 16980484325) (lf 16980484325))) (node (node (lf 1206988890263601156) (lf 1116999920173121560) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 59926672416781) (lf 9371972905825460846638) (lf 59926672416781) (lf 59926672416781)) (node (lf 16443416773) (lf 1071978769118249054) (lf 16443416773) (lf 16443416773)) (node (lf 16980549845) (lf 6493992592248802672672) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805780631) (lf 102265185058846) (lf 10805780631) (lf 10805780631)) (node (lf 1532083) (lf 1044909887320383496) (lf 1532083) (lf 1532083)) (node (lf 140202833862815) (lf 107761266884616) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881521099734106302) (lf 9445804912619148918820) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122606218043535) (lf 17047289982) (lf 122606218043535) (lf 122606218043535)) (node (lf 12550840493) (lf 738675004706947098) (lf 12550840493) (lf 12550840493)) (node (lf 130307497435301) (lf 8117450174931155845132) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178785) (lf 8781695136252470034526) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663433) (lf 7896161319033439420456) (lf 26940786663433) (lf 26940786663433)) (node (lf 127556839309448) (lf 1112518862144634928) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040943791) (lf 8707908115977032499214) (lf 16040943791) (lf 16040943791))) (node (node (lf 113261375774854) (lf 125357748936804) (lf 113261375774854) (lf 113261375774854)) (node (lf 11611185293) (lf 9150548947436481200212) (lf 11611185293) (lf 11611185293)) (node (lf 8120868889) (lf 7231754255613330292744) (lf 8120868889) (lf 8120868889)) (node (lf 113643749955258445950943288) (lf 8191237162221244547104) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 120409073901723) (lf 126455112319016) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515699) (lf 1112477078286237708) (lf 1515699) (lf 1515699)) (node (lf 70925010329633) (lf 8781641045777941495816) (lf 70925010329633) (lf 70925010329633)) (node (lf 14167680482238152835136) (lf 8781641067768174051376) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 10625756950164884652056) (lf 139654620758136) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1135012671697354924) (lf 1112519960179884058) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 1108016365720846502) (lf 8560289126291302236172) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3326257))) (node (node (node (lf 1006706695) (lf 3441021) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402121) (lf 8412499018511429255212) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449731087) (lf 1112518863486812228) (lf 7449731087) (lf 7449731087)) (node (lf 17248886961) (lf 7231916395095520575514) (lf 17248886961) (lf 17248886961))) (node (node (lf 14295670931) (lf 1144050653250650179) (lf 14295670931) (lf 14295670931)) (node (lf 131403519221903) (lf 806221308240166920) (lf 131403519221903) (lf 131403519221903)) (node (lf 14967070875) (lf 9445372551661757775880) (lf 14967070875) (lf 14967070875)) (node (lf 17114816731) (lf 8707908125872637149216) (lf 17114816731) (lf 17114816731))) (node (node (lf 1286299) (lf 98967723868206) (lf 1286299) (lf 1286299)) (node (lf 4362543157) (lf 1153019920293822476) (lf 4362543157) (lf 4362543157)) (node (lf 6913040483) (lf 8191048000041778364428) (lf 6913040483) (lf 6913040483)) (node (lf 3162371) (lf 9445723865418042146884) (lf 3162371) (lf 3162371))) (node (node (lf 1008911880453062808) (lf 7896161310237346398232) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12953575599) (lf 990879886938439712) (lf 12953575599) (lf 12953575599)) (node (lf 136904835899561) (lf 8559982882616152113166) (lf 136904835899561) (lf 136904835899561)) (lf 3375425))) (node (node (node (lf 1188972293469052934) (lf 13087703092) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11745468579) (lf 8486529189186280128556) (lf 11745468579) (lf 11745468579)) (node (lf 14430134419) (lf 15973376110) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 127553684439066) (lf 2056371) (lf 2056371))) (node (node (lf 5838659603) (lf 136349643374616) (lf 5838659603) (lf 5838659603)) (node (lf 1369129474381430828) (lf 882780298319126536) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 123709890928797) (lf 6493992579054663139336) (lf 123709890928797) (lf 123709890928797)) (node (lf 17249050845) (lf 122056797306916) (lf 17249050845) (lf 17249050845))) (node (node (lf 52228882915343) (lf 123157785346106) (lf 52228882915343) (lf 52228882915343)) (node (lf 16711622825) (lf 16577052686) (lf 16711622825) (lf 16711622825)) (node (lf 107598678076773038304280612) (lf 90169349013516) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244301) (lf 140752387571806) (lf 3244301) (lf 3244301))) (node (node (lf 88255274414894044227608610) (lf 1035937875927810076) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575601) (lf 12013830180) (lf 12953575601) (lf 12953575601)) (node (lf 16040943843) (lf 8191093037137563779086) (lf 16040943843) (lf 16040943843)) (lf 3342667)))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (node (lf 11342766243) (lf 900825489865179176) (lf 11342766243) (lf 11342766243)) (node (lf 1459221259480481796) (lf 882803945067020336) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1957999) (lf 122055320911886) (lf 1957999) (lf 1957999))) (node (node (lf 10470137988) (lf 1134999473395925003) (lf 10470137988) (lf 10470137988)) (node (lf 11879686285) (lf 9371954901322555981888) (lf 11879686285) (lf 11879686285)) (node (lf 135254830145746) (lf 1112519965414375528) (lf 135254830145746) (lf 135254830145746)) (node (lf 16443416757) (lf 8191093047033168429088) (lf 16443416757) (lf 16443416757))) (node (node (lf 12416458905) (lf 123155906297886) (lf 12416458905) (lf 12416458905)) (node (lf 1387139475112869924) (lf 1062947927477813256) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 9371954918371161194702) (lf 8707745983091911983112) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2105473) (lf 8560172052492199690288) (lf 2105473) (lf 2105473))) (node (node (lf 8191210140627843104918) (lf 123159664394326) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16980074669) (lf 1112485875318915098) (lf 16980074669) (lf 16980074669)) (node (lf 8707908163813707907236) (lf 9445615748240659480588) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3391779))) (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (node (lf 31338833158153) (lf 9150548923247225389096) (lf 31338833158153) (lf 31338833158153)) (node (lf 876611) (lf 13154803780) (lf 876611) (lf 876611)) (node (lf 17114718383) (lf 6051252716781923729434) (lf 17114718383) (lf 17114718383))) (node (node (lf 5570224147) (lf 963886881576763476) (lf 5570224147) (lf 5570224147)) (node (lf 1433647) (lf 9150612004428334268512) (lf 1433647) (lf 1433647)) (node (lf 6376104027) (lf 8559919828922833928200) (lf 6376104027) (lf 6376104027)) (node (lf 1153058410315284664) (lf 9445615759235775758368) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 981886983818403986) (lf 98967589650476) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2023609) (lf 1112496869495832588) (lf 2023609) (lf 2023609)) (node (lf 8657838113) (lf 8781650052977196253192) (lf 8657838113) (lf 8657838113)) (node (lf 17249067257) (lf 8707908134668730171440) (lf 17249067257) (lf 17249067257))) (node (node (lf 88521357631641) (lf 900812294651707416) (lf 88521357631641) (lf 88521357631641)) (node (lf 1135012671294636188) (lf 738678307805233184) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 66527500754985) (lf 8707908114877520871436) (lf 66527500754985) (lf 66527500754985)) (lf 3473717))) (node (node (node (lf 2617368583) (lf 3408255) (lf 2617368583) (lf 2617368583)) (node (lf 101716168319113) (lf 9371756731943835041836) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040845519) (lf 14764925020) (lf 16040845519) (lf 16040845519)) (node (lf 111830139851395718072385586) (lf 8560081968405024210970) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12147957893) (lf 86871619387416) (lf 12147957893) (lf 12147957893)) (node (lf 16040583343) (lf 693629112828510216) (lf 16040583343) (lf 16040583343)) (node (lf 1810525) (lf 7231817306008113594376) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 7231916400593078714404) (lf 2072701) (lf 2072701))) (node (node (lf 1319069) (lf 116559910174766) (lf 1319069) (lf 1319069)) (node (lf 4362543145) (lf 1112477078420455438) (lf 4362543145) (lf 4362543145)) (node (lf 15369789603) (lf 9445426597056309575692) (lf 15369789603) (lf 15369789603)) (node (lf 3318163) (lf 9445732872617296904260) (lf 3318163) (lf 3318163))) (node (node (lf 10699552943005363372067) (lf 9150548914451132366872) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12819325087) (lf 1044923082466983968) (lf 12819325087) (lf 12819325087)) (node (lf 136904835670185) (lf 7231844330904412749838) (lf 136904835670185) (lf 136904835670185)) (lf 3547567))) (node (node (node (lf 92919001325701) (lf 14362894422) (lf 92919001325701) (lf 92919001325701)) (node (lf 15772115117) (lf 9150620983040286703660) (lf 15772115117) (lf 15772115117)) (node (lf 6241820755) (lf 1044956066809086003) (lf 6241820755) (lf 6241820755)) (node (lf 9224480056518695862450) (lf 8560280126788628873242) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429659287) (lf 94568469331996) (lf 14429659287) (lf 14429659287)) (node (lf 106114751783081) (lf 9127223304) (lf 106114751783081) (lf 106114751783081)) (node (lf 1008927827197329564) (lf 8191093033839028895752) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16980484317) (lf 140748495257636) (lf 16980484317) (lf 16980484317))) (node (node (lf 88521357615255) (lf 125357211287616) (lf 88521357615255) (lf 88521357615255)) (node (lf 1414197357364863026) (lf 1044913186862333966) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 128108474425509) (lf 8707601870102859120652) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162383) (lf 130857722298476) (lf 3162383) (lf 3162383))) (node (node (lf 88255274414894044227608580) (lf 9371954881531346681884) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953526433) (lf 990890335318802468) (lf 12953526433) (lf 12953526433)) (node (lf 2056427) (lf 9445471634152094990350) (lf 2056427) (lf 2056427)) (lf 3195229))))) (node (node (node (node (node (lf 155653) (lf 3162463) (lf 155653) (lf 155653)) (node (lf 95119098552453) (lf 9371702681051725103134) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197695649) (lf 1044925280483172388) (lf 141300197695649) (lf 141300197695649)) (node (lf 1639370194860933164) (lf 8560081961807954444302) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 900812294652502150) (lf 16913031292) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 128654538801314) (lf 8412580084404233699374) (lf 128654538801314) (lf 128654538801314)) (node (lf 7852433477) (lf 1071977669606621276) (lf 7852433477) (lf 7852433477)) (node (lf 7852564533) (lf 8707863086577828479002) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429642887) (lf 136349911810076) (lf 14429642887) (lf 14429642887)) (node (lf 864788446912544936) (lf 990890333439754248) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 69825498701911) (lf 7231916385199915925512) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457138711704186634747966) (lf 9445723847825856102436) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 122606352326807) (lf 14228717652) (lf 122606352326807) (lf 122606352326807)) (node (lf 16845856923) (lf 1112518859862933518) (lf 16845856923) (lf 16845856923)) (node (lf 130307766132933) (lf 8117360102938608271372) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326223) (lf 8707908158857985982556) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597575) (lf 3195245) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 9298023796645367906344) (lf 15503515811) (lf 15503515811)) (node (lf 954873085387358340) (lf 990888681219186736) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 69826438094895) (lf 8560280120191559106574) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9961448981879698046982) (lf 109964250579008) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1417357) (lf 1135030264822464608) (lf 1417357) (lf 1417357)) (node (lf 8120885333) (lf 1153051258992459884) (lf 8120885333) (lf 8120885333)) (node (lf 2040055) (lf 7231916398394055458848) (lf 2040055) (lf 2040055))) (node (node (lf 50029859676187) (lf 98967321215016) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416622757) (lf 1112519958971924488) (lf 12416622757) (lf 12416622757)) (node (lf 9371950412022486253726) (lf 127552476479496) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023808577) (lf 127555160834096) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 18144022470681) (lf 138553498501216) (lf 18144022470681) (lf 18144022470681)) (node (lf 16980123821) (lf 990890334647713818) (lf 16980123821) (lf 16980123821)) (node (lf 61029942616103) (lf 130851279847436) (lf 61029942616103) (lf 61029942616103)) (lf 3375401))) (node (node (node (lf 1155205) (lf 3408249) (lf 1155205) (lf 1155205)) (node (lf 57727649128457) (lf 9371954888128416448552) (lf 57727649128457) (lf 57727649128457)) (node (lf 1925327) (lf 1112510067393658948) (lf 1925327) (lf 1925327)) (node (lf 1958065) (lf 7231862351899992031258) (lf 1958065) (lf 1958065))) (node (node (lf 14161207443) (lf 1035951072684589152) (lf 14161207443) (lf 14161207443)) (node (lf 61026049777679) (lf 9298276031209849946212) (lf 61026049777679) (lf 61026049777679)) (node (lf 6376087579) (lf 6493893499862860808200) (lf 6376087579) (lf 6376087579)) (node (lf 8523833435) (lf 130852622024736) (lf 8523833435) (lf 8523833435))) (node (node (lf 51129237069837) (lf 117659287601196) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564823) (lf 999897532962947084) (lf 1564823) (lf 1564823)) (node (lf 15101321377) (lf 9445804897225986129928) (lf 15101321377) (lf 15101321377)) (node (lf 141304224751809) (lf 129755526299716) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 123705863938201) (lf 7822194189957278826520) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523358271) (lf 882803943993278496) (lf 8523358271) (lf 8523358271)) (node (lf 16712016103) (lf 9445804899425009385484) (lf 16712016103) (lf 16712016103)) (lf 3424567))) (node (node (node (lf 11208351879) (lf 3277185) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160329) (lf 1026930677746794540) (lf 128105521160329) (lf 128105521160329)) (node (lf 1843401) (lf 15570722920) (lf 1843401) (lf 1843401)) (node (lf 2007219) (lf 8191237158922709663770) (lf 2007219) (lf 2007219))) (node (node (lf 954848893111255172) (lf 102264782405656) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1450033) (lf 720650715156185096) (lf 1450033) (lf 1450033)) (node (lf 12839492372788973043740) (lf 8781343808202534502408) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17249050875) (lf 8781442902787499622436) (lf 17249050875) (lf 17249050875))) (node (node (lf 14832345229) (lf 136351119769646) (lf 14832345229) (lf 14832345229)) (node (lf 12416622761) (lf 1112485874513608718) (lf 12416622761) (lf 12416622761)) (node (lf 59930162520133) (lf 8117288045344570212364) (lf 59930162520133) (lf 59930162520133)) (node (lf 3211529) (lf 127558113624156) (lf 3211529) (lf 3211529))) (node (node (lf 1859747) (lf 900812294920142876) (lf 1859747) (lf 1859747)) (node (lf 1581121) (lf 806241101328810020) (lf 1581121) (lf 1581121)) (node (lf 8255283307) (lf 8707583856803861233678) (lf 8255283307) (lf 8255283307)) (lf 3293509)))) (node (node (node (node (lf 286727) (lf 3514795) (lf 286727) (lf 286727)) (node (lf 8412526040113757855906) (lf 8264916056523206393896) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 811075) (lf 1062947929356861476) (lf 811075) (lf 811075)) (node (lf 15906726117) (lf 8117450176030667472910) (lf 15906726117) (lf 15906726117))) (node (node (lf 221195) (lf 954870333587488792) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 1117002670428586030) (lf 1417261) (lf 1417261)) (node (lf 134705007206597) (lf 1044957171353976926) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114389) (lf 8781713113267584204826) (lf 16712114389) (lf 16712114389))) (node (node (lf 1677910025) (lf 94568603549726) (lf 1677910025) (lf 1677910025)) (node (lf 417827) (lf 999897532694511624) (lf 417827) (lf 417827)) (node (lf 105784551419033653416149022) (lf 8560081958509419560968) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358756543) (lf 9445777891021384646692) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 87421577519247) (lf 15436677222) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953542829) (lf 1153019920428040206) (lf 12953542829) (lf 12953542829)) (node (lf 128108474179749) (lf 8781442889593360089100) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326235) (lf 9445795936206219739228) (lf 3326235) (lf 3326235)))) (node (node (node (lf 873787397950718084) (lf 3342701) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 1117002670025932840) (lf 1384489) (lf 1384489)) (node (lf 13490495625) (lf 1044933531652653104) (lf 13490495625) (lf 13490495625)) (node (lf 13503584176538449985582) (lf 8707863079980758712334) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 81605370723245044522893318) (lf 116561655914580) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 97318390243469) (lf 1135043458961997944) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120885273) (lf 5903588682303826657288) (lf 8120885273) (lf 8120885273)) (node (lf 8121131113) (lf 8707655924293503942688) (lf 8121131113) (lf 8121131113))) (node (node (lf 85232590957988797898440714) (lf 117659019165736) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 466983) (lf 806229005090111500) (lf 466983) (lf 466983)) (node (lf 53332690051105) (lf 8191345235418162102280) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889394241) (lf 8191345257408394657840) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 53330676293661) (lf 139653278580836) (lf 53330676293661) (lf 53330676293661)) (node (lf 16980025501) (lf 1062947928685772826) (lf 16980025501) (lf 16980025501)) (node (lf 9076870068535266394278) (lf 8707854071681992327180) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211569))) (node (node (node (lf 1613957) (lf 3375485) (lf 1613957) (lf 1613957)) (node (lf 97318121824421) (lf 9372062974519473537064) (lf 97318121824421) (lf 97318121824421)) (node (lf 128657491869890) (lf 1044942877702815812) (lf 128657491869890) (lf 128657491869890)) (node (lf 2105581) (lf 8560027925209495666714) (lf 2105581) (lf 2105581))) (node (node (lf 14295441555) (lf 1135032463510175844) (lf 14295441555) (lf 14295441555)) (node (lf 16040468655) (lf 135800423866400) (lf 16040468655) (lf 16040468655)) (node (lf 14832853147) (lf 8559928836122088685576) (lf 14832853147) (lf 14832853147)) (node (lf 16980599003) (lf 8781641058972081029152) (lf 16980599003) (lf 16980599003))) (node (node (lf 10805813403) (lf 136350985551916) (lf 10805813403) (lf 10805813403)) (node (lf 2023575) (lf 1062947927746248716) (lf 2023575) (lf 2023575)) (node (lf 141302345474209) (lf 6051225687487578062860) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249018049) (lf 8560280149878373056580) (lf 17249018049) (lf 17249018049))) (node (node (lf 1008894837821505688) (lf 963880281621315608) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4228243487) (lf 10738393120) (lf 4228243487) (lf 4228243487)) (node (lf 15638241481) (lf 7231817309306648477710) (lf 15638241481) (lf 15638241481)) (lf 3440955))) (node (node (node (lf 1188963496369373188) (lf 11543273516) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8560118005452542083208) (lf 8412724198492798189612) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14698586323) (lf 15839158380) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 9445615755937240875034) (lf 2023603) (lf 2023603))) (node (node (lf 954862087519273092) (lf 117657945423896) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 35737416605737) (lf 1112479277041090568) (lf 35737416605737) (lf 35737416605737)) (node (lf 139103053766869) (lf 87970057289736) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050869) (lf 8707745998485074772004) (lf 17249050869) (lf 17249050869))) (node (node (lf 18144022454287) (lf 138550545711156) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526425) (lf 9529876494) (lf 12953526425) (lf 12953526425)) (node (lf 64328745918533) (lf 9445453618654073847820) (lf 64328745918533) (lf 64328745918533)) (node (lf 3326217) (lf 127558247841886) (lf 3326217) (lf 3326217))) (node (node (lf 29139809902597) (lf 7895981168451274506268) (lf 29139809902597) (lf 29139809902597)) (node (lf 70922862469153) (lf 882795694904606756) (lf 70922862469153) (lf 70922862469153)) (node (lf 15906726115) (lf 7231862345302922264590) (lf 15906726115) (lf 15906726115)) (lf 3244363)))) (node (node (node (node (lf 548899) (lf 3359079) (lf 548899) (lf 548899)) (node (lf 8412526040113757855876) (lf 8264925063722461151272) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1613893) (lf 1153019921904435236) (lf 1613893) (lf 1613893)) (node (lf 15906676909) (lf 8781532962685419290638) (lf 15906676909) (lf 15906676909))) (node (node (lf 1206988891270258698) (lf 774711499381112872) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 59926403915789) (lf 1008916280579457088) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098999269653364932) (lf 1062977067421630568) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980549813) (lf 7231862355198526914592) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893321) (lf 105563719991326) (lf 10268893321) (lf 10268893321)) (node (lf 1466531) (lf 1044933528968298504) (lf 1466531) (lf 1466531)) (node (lf 140202699612375) (lf 8117450172732132589576) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881521099733975230) (lf 107763951239216) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122608365592719) (lf 117661971955796) (lf 122608365592719) (lf 122608365592719)) (node (lf 12550840477) (lf 806234503587856410) (lf 12550840477) (lf 12550840477)) (node (lf 134705543946405) (lf 8191237151226128269324) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211553) (lf 9445804944504986124382) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630585349) (lf 3309935) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061861) (lf 8265096200508301541416) (lf 31339370061861) (lf 31339370061861)) (node (lf 745551) (lf 1071953475719815216) (lf 745551) (lf 745551)) (node (lf 17114718439) (lf 8781695092272004923406) (lf 17114718439) (lf 17114718439))) (node (node (lf 113261375897743) (lf 126457260564582) (lf 113261375897743) (lf 113261375897743)) (node (lf 15906218149) (lf 9150593983432754987092) (lf 15906218149) (lf 15906218149)) (node (lf 8120967193) (lf 76974940848136) (lf 8120967193) (lf 8120967193)) (node (lf 141303956283577) (lf 8560172043696106668064) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 837756402579759250) (lf 136350717116456) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564857) (lf 806234502648332300) (lf 1564857) (lf 1564857)) (node (lf 8657838173) (lf 9445723832432693313544) (lf 8657838173) (lf 8657838173)) (node (lf 14167680481138641207360) (lf 8560289146082511536176) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 10625756967207516225564) (lf 139654889193596) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1135012671697354908) (lf 1153006175592538138) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1908841) (lf 8707863078881247084556) (lf 1908841) (lf 1908841)) (lf 3375413))) (node (node (node (lf 1543577607) (lf 3539325) (lf 1543577607) (lf 1543577607)) (node (lf 101716705222821) (lf 6862999537914772619308) (lf 101716705222821) (lf 101716705222821)) (node (lf 1827023) (lf 1071964475467087940) (lf 1827023) (lf 1827023)) (node (lf 1908913) (lf 96767358402586) (lf 1908913) (lf 1908913))) (node (node (lf 10537345157) (lf 1144052852273938499) (lf 10537345157) (lf 10537345157)) (node (lf 11745419407) (lf 1112466082901360648) (lf 11745419407) (lf 11745419407)) (node (lf 14698569883) (lf 5903651732698609958920) (lf 14698569883) (lf 14698569883)) (node (lf 17114816699) (lf 8781695102167609573408) (lf 17114816699) (lf 17114816699))) (node (node (lf 14832345243) (lf 102266258800686) (lf 14832345243) (lf 14832345243)) (node (lf 3825639465) (lf 1153057303689166860) (lf 3825639465) (lf 3825639465)) (node (lf 7181492323) (lf 8559982881516640485388) (lf 7181492323) (lf 7181492323)) (node (lf 3195139) (lf 8560289157077627813956) (lf 3195139) (lf 3195139))) (node (node (lf 1335331) (lf 8265096191712208519192) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 1112510064977739808) (lf 12953575583) (lf 12953575583)) (node (lf 16712016073) (lf 8707556835206096961550) (lf 16712016073) (lf 16712016073)) (lf 3408193))) (node (node (node (lf 1188972293469052932) (lf 13087801408) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 12550791341) (lf 9150611975841031946284) (lf 12550791341) (lf 12550791341)) (node (lf 14698569875) (lf 16577839214) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 129752707727386) (lf 1859795) (lf 1859795))) (node (node (lf 10268893331) (lf 138548666662936) (lf 10268893331) (lf 10268893331)) (node (lf 1369129474381430824) (lf 882803942382665736) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 139103322218653) (lf 7231862342004387381256) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664527069) (lf 127554355527716) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 52228882882575) (lf 13423345728) (lf 52228882882575) (lf 52228882882575)) (node (lf 16711622809) (lf 990890333842407438) (lf 16711622809) (lf 16711622809)) (node (lf 107598678058756990325784612) (lf 8117306059743079727116) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3260685) (lf 129757942218856) (lf 3260685) (lf 3260685))) (node (node (lf 88255274378863047984037892) (lf 1117002669220626460) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575585) (lf 11006828580) (lf 12953575585) (lf 12953575585)) (node (lf 16846282987) (lf 8560027918612425900046) (lf 16846282987) (lf 16846282987)) (lf 3227993)))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 1335429) (lf 1335429)) (node (lf 11745435815) (lf 7896071247040891846696) (lf 11745435815) (lf 11745435815)) (node (lf 11953940565910645915652) (lf 1112496871911751728) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 69826438324327) (lf 127552879132686) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11543879812) (lf 1135014319756378152) (lf 11543879812) (lf 11543879812)) (node (lf 15906250925) (lf 1008923977697722454) (lf 15906250925) (lf 15906250925)) (node (lf 1108007568553951382) (lf 1153049059969204328) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298276040562678857908) (lf 8560027928508030550048) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12416393353) (lf 138549069316126) (lf 12416393353) (lf 12416393353)) (node (lf 1387172460663054386) (lf 1112518859460280328) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 8265145767599913156766) (lf 8781532959386884407304) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841401) (lf 8707746005082144538672) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8191210140627843104910) (lf 136353804124246) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16980074653) (lf 1112496870435356698) (lf 16980074653) (lf 16980074653)) (node (lf 9003056068993060733092) (lf 120955675049996) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3195173))) (node (node (node (lf 9463472261) (lf 3391859) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999397) (lf 9298122875837170237480) (lf 57728185999397) (lf 57728185999397)) (node (lf 876635) (lf 16577495108) (lf 876635) (lf 876635)) (node (lf 9372022478413690945710) (lf 87971265249306) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1237139) (lf 1008922877850550356) (lf 1237139) (lf 1237139)) (node (lf 61026184060967) (lf 9150621011627589025888) (lf 61026184060967) (lf 61026184060967)) (node (lf 6241869907) (lf 8707493781512778776584) (lf 6241869907) (lf 6241869907)) (node (lf 1121531563521933496) (lf 120957017227296) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 981886983952621714) (lf 102266124582956) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564851) (lf 12013633548) (lf 1564851) (lf 1564851)) (node (lf 15101321437) (lf 8707908112678497615880) (lf 15101321437) (lf 15101321437)) (node (lf 17249067233) (lf 8781695110963702595632) (lf 17249067233) (lf 17249067233))) (node (node (lf 123705863954589) (lf 7822176175558769311768) (lf 123705863954589) (lf 123705863954589)) (node (lf 1564735) (lf 1112479278651703328) (lf 1564735) (lf 1564735)) (node (lf 66527500738601) (lf 8781695091172493295628) (lf 66527500738601) (lf 66527500738601)) (lf 3506485))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160357) (lf 8412580083304722071596) (lf 128105521160357) (lf 128105521160357)) (node (lf 14966972559) (lf 16577691740) (lf 14966972559) (lf 14966972559)) (node (lf 2023669) (lf 8707655920994969059354) (lf 2023669) (lf 2023669))) (node (node (lf 14295441541) (lf 92369177608216) (lf 14295441541) (lf 14295441541)) (node (lf 16040452239) (lf 693629117391912968) (lf 16040452239) (lf 16040452239)) (node (lf 68725718605853) (lf 84671522357256) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732019293) (lf 96768029491236) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14832378013) (lf 117659421818926) (lf 14832378013) (lf 14832378013)) (node (lf 4362543129) (lf 738668407637180430) (lf 4362543129) (lf 4362543129)) (node (lf 15504007331) (lf 6051252709085342334988) (lf 15504007331) (lf 15504007331)) (node (lf 3416479) (lf 8707908145663846449220) (lf 3416479) (lf 3416479))) (node (node (lf 11208532131) (lf 8486511163792654336024) (lf 11208532131) (lf 11208532131)) (node (lf 17114325179) (lf 1112516662047604768) (lf 17114325179) (lf 17114325179)) (node (lf 9150634525732254580904) (lf 87970459942926) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3178821))) (node (node (node (lf 110512261243017) (lf 15033983072) (lf 110512261243017) (lf 110512261243017)) (node (lf 12550791331) (lf 9298276000423524368428) (lf 12550791331) (lf 12550791331)) (node (lf 5704933445) (lf 1044956071842349148) (lf 5704933445) (lf 5704933445)) (node (lf 2007157) (lf 8707854079378573721626) (lf 2007157) (lf 2007157))) (node (node (lf 10671546515) (lf 102265050841116) (lf 10671546515) (lf 10671546515)) (node (lf 11879702697) (lf 12013600776) (lf 11879702697) (lf 11879702697)) (node (lf 1135030266232520860) (lf 8560027915313891016712) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872513900345131228) (lf 8191345250811324891172) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88521357615247) (lf 126456722931776) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564859) (lf 1112516660839645198) (lf 1564859) (lf 1564859)) (node (lf 130307497681093) (lf 8781388846397831544844) (lf 130307497681093) (lf 130307497681093)) (node (lf 3211535) (lf 140753327095916) (lf 3211535) (lf 3211535))) (node (node (lf 95119098552483) (lf 9298275991627431346204) (lf 95119098552483) (lf 95119098552483)) (node (lf 17248559289) (lf 990882085961695268) (lf 17248559289) (lf 17248559289)) (node (lf 1941613) (lf 7231916388498450808846) (lf 1941613) (lf 1941613)) (lf 3244381))))) (node (node (node (node (node (lf 286725) (lf 3211615) (lf 286725) (lf 286725)) (node (lf 125905692598437) (lf 1008916278297755678) (lf 125905692598437) (lf 125905692598437)) (node (lf 9445602264933327044768) (lf 1044925281490239524) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1639378441399517228) (lf 8707655914397899292686) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 900812294652502148) (lf 17047249022) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 128655344124076) (lf 1008916279371497518) (lf 128655344124076) (lf 128655344124076)) (node (lf 121510330785989) (lf 1112519964609069148) (lf 121510330785989) (lf 121510330785989)) (node (lf 7852433461) (lf 8781650062872800903194) (lf 7852433461) (lf 7852433461))) (node (node (lf 7895918115861830975622) (lf 138548935098396) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466419) (lf 990866692798906376) (lf 1466419) (lf 1466419)) (node (lf 69825364451359) (lf 96766150443016) (lf 69825364451359) (lf 69825364451359)) (node (lf 115457138711704186634616894) (lf 8707863092075386617892) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 105014166282383) (lf 14362935382) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325083) (lf 1071955127135223822) (lf 12819325083) (lf 12819325083)) (node (lf 130307766132901) (lf 8191147079233580695564) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162395) (lf 8781695135152958406748) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335443) (lf 3244397) (lf 1335443) (lf 1335443)) (node (lf 11745419399) (lf 9371810772940340330536) (lf 11745419399) (lf 11745419399)) (node (lf 1026930679425286276) (lf 1112510066051481648) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13503584176538450182222) (lf 8707854072781503954958) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 9961593097067773902854) (lf 954870336271843392) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1941677) (lf 1035953272043389028) (lf 1941677) (lf 1941677)) (node (lf 5839167513) (lf 1153052358504087662) (lf 5839167513) (lf 5839167513)) (node (lf 2089207) (lf 96767761055776) (lf 2089207) (lf 2089207))) (node (node (lf 85231410240267290920763402) (lf 105564391079976) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1482917) (lf 1153019920025387016) (lf 1482917) (lf 1482917)) (node (lf 1843297) (lf 129751499767816) (lf 1843297) (lf 1843297)) (node (lf 70927023611969) (lf 129754184122416) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 35736342749213) (lf 139653010145376) (lf 35736342749213) (lf 35736342749213)) (node (lf 16980123805) (lf 1112510064575086618) (lf 16980123805) (lf 16980123805)) (node (lf 13208400238713586335782) (lf 140746884644876) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3424553))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999369) (lf 8486529186987256873000) (lf 57728185999369) (lf 57728185999369)) (node (lf 1794243) (lf 999906875724562483) (lf 1794243) (lf 1794243)) (node (lf 17248919785) (lf 90170288537626) (lf 17248919785) (lf 17248919785))) (node (node (lf 14161240211) (lf 1117015865977405536) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 9372063007504822370404) (lf 11879702695) (lf 11879702695)) (node (lf 14967087323) (lf 78074452492296) (lf 14967087323) (lf 14967087323)) (node (lf 8523833403) (lf 140748226822176) (lf 8523833403) (lf 8523833403))) (node (node (lf 51129505521677) (lf 123156845821996) (lf 51129505521677) (lf 51129505521677)) (node (lf 2023615) (lf 1112511163147206668) (lf 2023615) (lf 2023615)) (node (lf 141302345490593) (lf 6493893502061884063756) (lf 141302345490593) (lf 141302345490593)) (node (lf 17249050849) (lf 130855037943876) (lf 17249050849) (lf 17249050849))) (node (node (lf 123708011454621) (lf 7895981166252251250712) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228341807) (lf 882793495881351200) (lf 4228341807) (lf 4228341807)) (node (lf 15638257865) (lf 5903651735997144842254) (lf 15638257865) (lf 15638257865)) (lf 3473719))) (node (node (node (lf 747680011046158471) (lf 3309953) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 6789194545579406164104) (lf 7896161321232462676012) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15034073288) (lf 15570231400) (lf 15034073288) (lf 15034073288)) (node (lf 2056439) (lf 8560172040397571784730) (lf 2056439) (lf 2056439))) (node (node (lf 954862087519273106) (lf 105563317338136) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 26941189365801) (lf 738665109102297096) (lf 26941189365801) (lf 26941189365801)) (node (lf 12839492374438441811996) (lf 6051252706886319079432) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067180253) (lf 107763145932836) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1810589) (lf 139649654702126) (lf 1810589) (lf 1810589)) (node (lf 12416622745) (lf 882783596854009870) (lf 12416622745) (lf 12416622745)) (node (lf 59930430971973) (lf 8191075021639542636556) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227913) (lf 129757136912476) (lf 3227913) (lf 3227913))) (node (node (lf 1351717) (lf 8264898035527627112476) (lf 1351717) (lf 1351717)) (node (lf 35738356162593) (lf 1112485875990003748) (lf 35738356162593) (lf 35738356162593)) (node (lf 7449960547) (lf 8781370833098833657870) (lf 7449960547) (lf 7449960547)) (lf 3342661)))) (node (node (node (node (lf 548871) (lf 3375461) (lf 548871) (lf 548871)) (node (lf 8412490009117514285188) (lf 8412490009113151242280) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1614019) (lf 1112518861339328548) (lf 1614019) (lf 1614019)) (node (lf 16980484331) (lf 8191237152325639897102) (lf 16980484331) (lf 16980484331))) (node (node (lf 1155085) (lf 963877532842246168) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 8486529190285791756334) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832804037) (lf 1062971565098647603) (lf 14832804037) (lf 14832804037)) (node (lf 16712114357) (lf 9445795899922336022554) (lf 16712114357) (lf 16712114357))) (node (node (lf 2214797321) (lf 95668115193886) (lf 2214797321) (lf 2214797321)) (node (lf 417811) (lf 999873892053663752) (lf 417811) (lf 417811)) (node (lf 105785658228184424664121374) (lf 8707655911099364409352) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140203773386943) (lf 8781713118765142343716) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 105014032031887) (lf 16644636792) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953542813) (lf 1152999578523328526) (lf 12953542813) (lf 12953542813)) (node (lf 134706081079493) (lf 9445525676248111906828) (lf 134706081079493) (lf 134706081079493)) (node (lf 3490077) (lf 9445804943405474496604) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3162479) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 1135017068535447592) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595131529) (lf 1112516663121346608) (lf 128106595131529) (lf 128106595131529)) (node (lf 13503584176538181550126) (lf 8781650056275731136526) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 95668115988614) (lf 117661167542358) (lf 95668115988614) (lf 95668115988614)) (node (lf 11879686285) (lf 1144050658216755320) (lf 11879686285) (lf 11879686285)) (node (lf 8120967253) (lf 6051162634893771505672) (lf 8120967253) (lf 8120967253)) (node (lf 8658034793) (lf 107762877497376) (lf 8658034793) (lf 8658034793))) (node (node (lf 85232590957989897410068490) (lf 123156577386536) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 516135) (lf 1112473779751305228) (lf 516135) (lf 516135)) (node (lf 8657838175) (lf 8560280116893024223240) (lf 8657838175) (lf 8657838175)) (node (lf 70926620958785) (lf 8560280138883256778800) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 53330676293657) (lf 139653412798566) (lf 53330676293657) (lf 53330676293657)) (node (lf 16979959965) (lf 1112518860668239898) (lf 16979959965) (lf 16979959965)) (node (lf 1108013067185963174) (lf 8781641047976964751372) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3260721))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (node (lf 92919941079177) (lf 9372080988917983051816) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449862223) (lf 1044942873676283972) (lf 7449862223) (lf 7449862223)) (node (lf 1941681) (lf 8707601877799440515098) (lf 1941681) (lf 1941681))) (node (node (lf 12147990675) (lf 1135033563021803622) (lf 12147990675) (lf 12147990675)) (node (lf 97318524477583) (lf 135801497608240) (lf 97318524477583) (lf 97318524477583)) (node (lf 14967070931) (lf 8707502788712033533960) (lf 14967070931) (lf 14967070931)) (node (lf 16980598971) (lf 8560289137286418513952) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506840682651) (lf 138550008840236) (lf 121506840682651) (lf 121506840682651)) (node (lf 9076653869361316282518) (lf 1071955127001006092) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 17248821409) (lf 6493947545257412608012) (lf 17248821409) (lf 17248821409)) (node (lf 17248821441) (lf 8707854102468317904964) (lf 17248821441) (lf 17248821441))) (node (node (lf 1008911880453079196) (lf 1008916277895102488) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8523341855) (lf 16577200160) (lf 8523341855) (lf 8523341855)) (node (lf 15638241449) (lf 84671925010446) (lf 15638241449) (lf 15638241449)) (lf 3522875))) (node (node (node (lf 1188972292462395396) (lf 11677491246) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8560118009301034123400) (lf 9150593961442522431532) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14295916691) (lf 16577822828) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 120956614574106) (lf 2056419) (lf 2056419))) (node (node (lf 2080579607) (lf 123155503644696) (lf 2080579607) (lf 2080579607)) (node (lf 11215908654132681343016) (lf 806241099449761800) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 121510733455517) (lf 8117288043145546956808) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224653533) (lf 9445615761434799013924) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 52229017165851) (lf 139650057355316) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711688377) (lf 12013649934) (lf 16711688377) (lf 16711688377)) (node (lf 64328745918501) (lf 6493992581253686394892) (lf 64328745918501) (lf 64328745918501)) (node (lf 3178765) (lf 129757271130206) (lf 3178765) (lf 3178765))) (node (node (lf 55528894308389) (lf 9150359765465805717532) (lf 55528894308389) (lf 55528894308389)) (node (lf 11806492703664705568816) (lf 1112496871106445348) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16846266603) (lf 90169483231246) (lf 16846266603) (lf 16846266603)) (lf 3260747)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154452519) (lf 8412499016312405999656) (lf 3154452519) (lf 3154452519)) (node (lf 1459221260487139394) (lf 1153011673151234084) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16980484269) (lf 9445615749340171108366) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887652997285959254020) (lf 109964250382376) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879686309) (lf 9150593972437638709312) (lf 11879686309) (lf 11879686309)) (node (lf 6376054867) (lf 1071984266676387944) (lf 6376054867) (lf 6376054867)) (node (lf 16443547861) (lf 90170691190816) (lf 16443547861) (lf 16443547861))) (node (node (lf 88520954929289) (lf 13423067166) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466515) (lf 1044909888327450632) (lf 1466515) (lf 1466515)) (node (lf 122610245099679) (lf 8191237149027105013768) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445881518900173848766) (lf 8117450194722365145136) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 7010483411371519295630) (lf 123159530176596) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980074677) (lf 738675009270349850) (lf 16980074677) (lf 16980074677)) (node (lf 9003074085041039229124) (lf 8560172032700990390284) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277089) (lf 9445804950002544263272) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483134469) (lf 3342703) (lf 2483134469) (lf 2483134469)) (node (lf 26940786647049) (lf 9150539916047970631720) (lf 26940786647049) (lf 26940786647049)) (node (lf 876623) (lf 1112519961656279088) (lf 876623) (lf 876623)) (node (lf 16040911023) (lf 9445777878926756741134) (lf 16040911023) (lf 16040911023))) (node (node (lf 927837191354310790) (lf 136352865214584) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 130303739076749) (lf 9150593984532266614870) (lf 130303739076749) (lf 130303739076749)) (node (lf 1549304248956256280) (lf 8117197971152999383048) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1153058410315284712) (lf 8707745996286051516448) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 981871590655615122) (lf 138549740404776) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515687) (lf 806241099718197260) (lf 1515687) (lf 1515687)) (node (lf 6510321697) (lf 8560289124092278980616) (lf 6510321697) (lf 6510321697)) (node (lf 17249067261) (lf 8707863098672456384560) (lf 17249067261) (lf 17249067261))) (node (node (lf 10625756967207516225560) (lf 6346382606463792283672) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1135012671697289372) (lf 738678303241830432) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 66527500755045) (lf 8781650055176219508748) (lf 66527500755045) (lf 66527500755045)) (lf 3391797))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 97318121808009) (lf 8264952087519248678956) (lf 97318121808009) (lf 97318121808009)) (node (lf 1958095) (lf 14764703795) (lf 1958095) (lf 1958095)) (node (lf 2105521) (lf 8117360110635189665818) (lf 2105521) (lf 2105521))) (node (node (lf 12147990681) (lf 1144052856904466556) (lf 12147990681) (lf 12147990681)) (node (lf 16040452263) (lf 806222407751811080) (lf 16040452263) (lf 16040452263)) (node (lf 16846119067) (lf 6051225685288554807304) (lf 16846119067) (lf 16846119067)) (node (lf 16846250171) (lf 9445795903220870905888) (lf 16846250171) (lf 16846250171))) (node (node (lf 14832345243) (lf 105564793733166) (lf 14832345243) (lf 14832345243)) (node (lf 3825639449) (lf 693632411363393550) (lf 3825639449) (lf 3825639449)) (node (lf 15504023779) (lf 8707556834106585333772) (lf 15504023779) (lf 15504023779)) (node (lf 3227907) (lf 8707863109667572662340) (lf 3227907) (lf 3227907))) (node (node (lf 2617548835) (lf 9150539907251877609496) (lf 2617548835) (lf 2617548835)) (node (lf 17114341567) (lf 1044923081459916832) (lf 17114341567) (lf 17114341567)) (node (lf 16712016041) (lf 6051252710184853962766) (lf 16712016041) (lf 16712016041)) (lf 3440961))) (node (node (node (lf 92919001325703) (lf 1638595) (lf 92919001325703) (lf 92919001325703)) (node (lf 15772016813) (lf 9298185928430976794668) (lf 15772016813) (lf 15772016813)) (node (lf 8043744303020015894674) (lf 17181335680) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859763) (lf 130852219371546) (lf 1859763) (lf 1859763))) (node (node (lf 10671562903) (lf 139648178307096) (lf 10671562903) (lf 10671562903)) (node (lf 1369129474381414440) (lf 882780301741817864) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 139103053717661) (lf 90169080578056) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980549869) (lf 129753378816036) (lf 16980549869) (lf 16980549869))) (node (node (lf 52231030431759) (lf 116561118134336) (lf 52231030431759) (lf 52231030431759)) (node (lf 9150449853405299277976) (lf 1044913185855266830) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 130307766132963) (lf 8191093036038052151308) (lf 130307766132963) (lf 130307766132963)) (node (lf 3293453) (lf 130857453863016) (lf 3293453) (lf 3293453))) (node (node (lf 88255274414891845003001860) (lf 9150593952646429409308) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115691323553) (lf 16577232932) (lf 106115691323553) (lf 106115691323553)) (node (lf 1958123) (lf 8707601871202370748430) (lf 1958123) (lf 1958123)) (lf 3277145)))) (node (node (node (node (lf 1597573) (lf 3228009) (lf 1597573) (lf 1597573)) (node (lf 11342766215) (lf 8265006128515753967656) (lf 11342766215) (lf 11342766215)) (node (lf 125908377215173) (lf 11811577904) (lf 125908377215173) (lf 125908377215173)) (node (lf 69826438324271) (lf 129751902421006) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11544002701) (lf 109964250480692) (lf 11544002701) (lf 11544002701)) (node (lf 1417381) (lf 1117010368754810966) (lf 1417381) (lf 1417381)) (node (lf 135254360342678) (lf 1153057309863182440) (lf 135254360342678) (lf 135254360342678)) (node (lf 991351) (lf 8707601881097975398432) (lf 991351) (lf 991351))) (node (node (lf 101715631349897) (lf 139648580960286) (lf 101715631349897) (lf 101715631349897)) (node (lf 11363716797751741530148) (lf 1071931485487259656) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9371954918371161194654) (lf 9445615746041636225032) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023841377) (lf 8781532981377116962864) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8191210140627843072142) (lf 125359358771296) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953493677) (lf 10335182874) (lf 12953493677) (lf 12953493677)) (node (lf 9003074083391570215076) (lf 122055186694156) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227941))) (node (node (node (lf 1122437) (lf 3424627) (lf 1122437) (lf 1122437)) (node (lf 57727112224777) (lf 8412724196293774934056) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175328519692063621130) (lf 990899676335603763) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1958125) (lf 8560009910810986151962) (lf 1958125) (lf 1958125))) (node (node (lf 1269907) (lf 1008923977362178134) (lf 1269907) (lf 1269907)) (node (lf 34637904994319) (lf 9298276029010826690656) (lf 34637904994319) (lf 34637904994319)) (node (lf 8255152219) (lf 8781280757807751200776) (lf 8255152219) (lf 8255152219)) (node (lf 1153058410315186360) (lf 122056528871456) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1286173) (lf 105564659515436) (lf 1286173) (lf 1286173)) (node (lf 1466535) (lf 16577036300) (lf 1466535) (lf 1466535)) (node (lf 141302345490653) (lf 8781695088973470040072) (lf 141302345490653) (lf 141302345490653)) (node (lf 17249067201) (lf 120959433146436) (lf 17249067201) (lf 17249067201))) (node (node (lf 106113677910169) (lf 7895963151853741735960) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592315) (lf 792721498770374688) (lf 4362592315) (lf 4362592315)) (node (lf 1621353597059760168) (lf 9445777877827245113356) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3522869))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (node (lf 128104447385737) (lf 9150449846254446313516) (lf 128104447385737) (lf 128104447385737)) (node (lf 16040714383) (lf 14899634270) (lf 16040714383) (lf 16040714383)) (node (lf 2056437) (lf 8781442897289941483546) (lf 2056437) (lf 2056437))) (node (node (lf 14295670937) (lf 94568200896536) (lf 14295670937) (lf 14295670937)) (node (lf 131403384938639) (lf 1112473779482869768) (lf 131403384938639) (lf 131403384938639)) (node (lf 12839492374438441861204) (lf 8117261021547782684680) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889492573) (lf 8117360116132747804708) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10805813389) (lf 123156980039726) (lf 10805813389) (lf 10805813389)) (node (lf 8120705081) (lf 806234502782550030) (lf 8120705081) (lf 8120705081)) (node (lf 8634112179769926238370) (lf 6493974566855176880140) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3547567) (lf 8781695121958818873412) (lf 3547567) (lf 3547567))) (node (node (lf 1351843) (lf 9150593950447406153752) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 1112518861070893088) (lf 12819226783) (lf 12819226783)) (node (lf 1925227) (lf 8117288046444081840142) (lf 1925227) (lf 1925227)) (lf 3195205))) (node (node (node (lf 756688309476966532) (lf 15436636262) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15772016803) (lf 9372062976718496792620) (lf 15772016803) (lf 15772016803)) (node (lf 51132995625029) (lf 1112516666074136668) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389599349) (lf 8781641055673546145818) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429642899) (lf 105563585773596) (lf 14429642899) (lf 14429642899)) (node (lf 12953460911) (lf 9127780360) (lf 12953460911) (lf 12953460911)) (node (lf 1135028616763703452) (lf 8707601867903835865096) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2089087) (lf 8560280132286187012132) (lf 2089087) (lf 2089087))) (node (node (lf 105014166282395) (lf 136352327729216) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819325083) (lf 1062927584633184270) (lf 12819325083) (lf 12819325083)) (node (lf 130307497681061) (lf 9445471633052583362572) (lf 130307497681061) (lf 130307497681061)) (node (lf 3244303) (lf 140753461313646) (lf 3244303) (lf 3244303))) (node (node (lf 99517145063587) (lf 9372062967922403770396) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953460897) (lf 1112510065246175268) (lf 12953460897) (lf 12953460897)) (node (lf 59930565189677) (lf 96766553096206) (lf 59930565189677) (lf 59930565189677)) (lf 3277149))))))
set_option maxRecDepth 524288 in
private def p34537 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e5a85cc02701d140b62fc90b88ff740b43fd4425881e1092890c24500e5447e3b2911d90961dc288dc3ed12e944668708978a22f103c02784268fff1ffc41987e2a22b131c27d511386d6074a888c0210161443e3698714a21b00c412280931fbb3f7417b4a4b9496290c3918a4ea2170b641a7510980ba441e01f807ea20b1d9403651038d56018c25050ed89fa13ec367869321d917d633785f50b5e18f2880c98312f21c8c4bf50ff8a72138a87ec2dd0bee0a1224fc6ab093d43ee0aa84fca1f31dc4425876521ef043c03650f58bf619ea879c1df0511206642388188f671f443d9483d907a196a878c023041d43be011820aa1830b742fb90c0a1db1224875d0c90cf543a62b086048ed320cc3b450e78072159c3ac50e5881e10a2871c53709c143862328974a1bf091486ec10f00e5436e0b7853121b3043c0d947678322421203ac8430ece01ce03a800100e5435e240903aa1ab123424390c2a1a7123c867c40f219d43463ba90950371433e0268428a19b146c3558103093d432e0ef8210a193104c2fc844ca18f17ec862c5f90cf51e1e3c388490f25414e2639052a0731aac81c50c38bea17cc33d50c18516008c05b50bf84220c941a750bd89a217d422650bb8a96119a85cc1e5051542de2a09008a12f011c84b50b5882619ea859c4c7212142c60ef8282a15f077c10550ad82320202855c44b051542a611b8d72a14f103c2169062a14b0a847fd50a388f21392850c47901d1427e02e8f9a8ef31f443bc509d88f20394084806ca137008c059509987da06d284bc2a1014142564198796a127212c3fd50918bee1132847c4c70a41423616e908b8bee406a844c05d0161421e2fb828aa10b02fc841c4d3026d420601880928a4b1aac3538524a0ff1aac353851aa0fb077c01645ad867e19dc2d6507b8b7e106a169c2d3016541e6018806e8f1720cc3c546e58dca1bb433d507784723f8a83ac04f20e70a7c0ef820ea0e341a4049506f85560c12836c82b100110161fc8405069d41ae18b8315005941a67cf8606a0cf08dc0f84fe1806209147f0506585ba02ca3d8c8090f61418e026848f084941860c18187069d417e7cf860490572024415452386e2048228fc5230886147a82ec44508961472318c6390c62113282dc0ff0939205635383dd10291c563538714a0b301b43bdc77b10921d8a82bcd5f028a3aa282ac339066a0682829c54109f91fce3f9843e9fd71a947f5505190861d9a35fc6a506de175435f504f8d4a1afa826c47909f1412e3be8825909620927e0c6a51f81409e813831ca0930dd47e04859828e395a42bc85910ad411e2628173025141161a28406a08740d404950418efa1f7e42587dea07f1bec27e503d9f421dba81dc409206f00e481b80909fd7176c7f5503988d6127a81bc419206b1de43e887e68f73211c3dc47c990b21f223dbc5c90f6d33560a28cd48f6f08842d7475d8eba1edc18e5033833a0c727d6c6a50ba61ae23dfc6910c261bf23d2c3d5080d092612483311f5a1e923afc75f0f7d0c76184831c908b1a9c36487108f5320e43d4419da04a21120ccc199068a0672818c1b3205f1dc4816c84b0f291f663af87d8a05739ec6d581411d91206e41c881a90771a9434783690d711d863b0883b0cb540a62ab85aea04f1f54812c8510f6d205636a87148f831d843e083308f4f211c3d3463790b22052114c2290c6e16c21e3c3c720471b0c1bdc30b06f540863648712a03f17c480d501d82ba074a80dc1df050940662668136a02f1aac07d846b09394056352868b13ad404e3378598a01f1a94807501186623eb43e94fe78d4a3f9a2d0c6a9044a15742d6459b8b3619842d04a23944e287c3918a22a01f0dcc34686bca01b0dc4090834904d9402e19a834304d940260ae848f09f5401e0c09005817e04da801c0490135400634b85969fff0dc4137415982b220827fec0d91043011404d45bf8fca16fc3adc75b10410ade15b8ffb808e02727fccfd91fef3f6c7fac8270fc3210c3f04ff3808a059404d4ff186de1afa7f7c6a51fd53fb6024809c9fd70dcc35f481d8b822094425881c8a2b1aac318844d08e21454369849d068a1c524edc65f0ce21252156c2ad013909c611085b084d709ac19b827093af0dcc35e49d593aa275c4ed84a313bd3fa61ba86be9fcf0dd435e4a3793b228ec52084a3146d27664ec8a39094a28d24ecc4a9095e28ca4eac9d313b212944ea49d3895212bc4e94fe58d161ada7f1c037051e3f860498fdf85e23f763b8884b0f593f6e2048567006a106a3acc0930ee61d643f0841a9fb3159c3024fd78eea3f5641987fe9fa710242b8803b08353f46236867a9f9f00cc11f806e9f9b17c42264fcb8232038a7e4c7e50f4320243d0437f86fe05fc09a4fc7858602a27e2c4d308993e7601b8f9d012702240494fc3803a3ee27e0c6890d753efe154809c8153022c0544fbd807608e42b581f49f7711647db4fb9853602727dbc2cb01653ed6011801d04c6020a7d9c08301020dc41344fb186da101a7d7c85110793eb642c87c09f57095c0414fa984be020a7d3c76f1f4b21243bd4fa3822e0d3a7d0c8490f0d3e7e41588090eed3e760fa87730f3f210c3cf4f9b88b202ca7ccc44508cd035606480d5005908261008209005908161a983ee83fb11240fe82050059) (ReplayFast.packedGroup 6 0x1e1c0d9520980a643e23c5c4c102da1e2c0945207823a0d82902c02304213f168618fc4a40705c429891fd240306cc84a8780a3ff1d8c7d291fc9097055442551fd88a205c405351fb814e3e9c048510583be44128fcc367024147de0878864a3eb00e42b391f3a3a602428f8c5f71f8947be1428289043a0f6417151ed8a56137a8f5c77b00dd47a614780928abf07942af51bf8d1e46fa8f3c58522a147961b58268a3c70b1c14251e1890220e28efc45102e602aa8eec0e30d3603928edc18908ba42228ecc05d20cb117c83251d785f6072a8eac039051e47428e9d035083517b62f785ed0cf54746821918ca39f1d6c2e051cd8ef21fca8e5d1250cf617bc22651c9868a40828e3c2dd0515201e3e38806a38b103c226438989ae0e2409d51c3809a109a8e0d1630ef601aa8d6c451235946fe1b486ba8633030423b40ed80620a3c11b90810eee1dcc3d090510fc241e40398419001a042423c81f10632039e076801b01cd46f6151820ea3770a3c11b9081223e41e28dcc5f1053a0a128dbc031047e46348a29078a36b15f42c7841f224a13fc308c611089946ce26a867aa3630b7480f51af82fa45828d6c173014d46ae2c990d2a353094403f51a780a601ba8d2c6c90e31204e1ee86d50e3115ce2b988130fd50cc640d8330a3470aec17851a1a0c202c405a806305a20d3a8cfc0b100c60d3a8cec64b0b39458e2299162a337091403791450831466605c812ca32f0b2c80f5195898204b28c9c4bb09c13e8e08f8fa2a2db12ec8b651918ef202428c7c76f012146362b5841aa317036421251898b1e186434990e4a30f00d48c2c7e122ad460e30288270fc2106a8c0c34f22ff03f4080802ca2fb3e94053478b8f161e04053517b8dbe182a8bcc6970b3d45de0108080a2eb0a6c895517389821f0a7e2c45b1f8945c6212916f8d2e16628b6c52909c145ae36f8606a2d300cc11b806ea2cf0d8403f516585363fb204cc0450131458e0298fc68b5307842d45161829640128afc3f10f961f528aec2cb0169456e25d87f2a2b300e48abc48108314556245867a90bf1c241bd87cf8f9e217a8a9c43d09c5451e0a5884aa26716042ca867a822f045c12851078096451a876c8350c55439e7d084c10252004c3e150c18082430286bc22d00dd430612b807e87ef0fdc899507b80620242823c119220d40ee01c8418a06f014c05349d385264202433c11302360d3a2d4c57b0b52157a432c05300d9214602980a8909f1114142484b817e0392424c4c90996160433d47d182e61f44423c00b014d210e2f082c30c5909461288261069d2106029876f1f4a02a240fc817103e1b8a41fc45f218109260188248907b0c4c8764639881241ea28ac6390a2917d633385f49073022481b48338112435a406c40921cd1f6e044903a8eb310243ac47d1811a411a359c4b513a5169e35185a68833102420c441d8812107220bc409082d106e204841a8d3f1a7c35947078d421c1a381c6a10e051c2635087088e0b1a84382412f811a04ba093c08d024d04b6046812c825702340954129811a04a2055c08b01550c6e184831a863f0c2418f40a581160292056c08b0159029e04580a6840b0efc10240918112024204ac0890129025e04480968f9f1f6c3e7465b908e196a3cdc8470f351e8e3e887a28f1b1f443c647858fa21e123e3c84b0f8d005e42580168f3b212c3ce478f901a1e3a409c839102520be428883c83b721440ed481f90a2213a408c85110211f2e42887ca901320244334805906621923fbc8330fed1d5e42187568feb210c40f47f190861fd23e1c8490f851d4e42487528fdf212441747ed9092201232dc83f0cb51fae420865a887f1fbc21f47e98fda10fa3e3c7eb087d1f163f8843e8f871fa421f43318f8e0cc23cdc7c506611d563e1833083b71e6c0ed40178eaa005a3abc757002d1d4e3a98016a2a3010c21350498d4a412235fc74d0d7d1ede35487b6a0b711cc82d50218d4e40827d6c3731f5908a63548228a0531aa48144fe98d4a3fa27f2c6a51fc93fc63528ff093af1a944eb42718d5209c2388c6a70e211c6635387188e271a9c3894477882211da35ec6a50d791ae635286b88d6f1a9435b47178d4e1c5a35dc6a50d7516be35485ae8b671aa42d945ab8d5216aa2d8c6a90b61157e209855e8847103c2114427881e109a24dc6ab09351276355849c89431aac2504429881e10a216fc45f05bd16b633685aca29f1164844501f8546407a80ac5d32029453623c84fa84f3009c13c813aa2970a5c80d51498d5e17028a3c34f02360c9407151458fbe1d92882c297041d1dc6049877110964412214c04f091a16542145125899644928a1c2c9070e40b28a0c04120f944fe14b820aa27b156c016513b888613ea167c2cf069d20d64048834a27315e42c4867aa26f1c0431642d388be0b4a89ac15d0232074a899c40306c144c60ef912f8096083a3acc039052a15c43ac512d81161d943be806d014e04240b581cc86c3017c030834e849341e403683610491418e01e809a8edb103c83142638fa21db2043c263010b021400c8086a25717dc16682849f5f043c29b81b8842b0cc432d8faf0f85083610a801d04190b7e03282df016544a623684d8a24f06341a75125899219ea891c0390eb11e5e132834e8f13212c3c447698ed2)) (q (ReplayFast.packedGroup 6 0xc9c1dd53818e02264a878c01921e14dfe14d936aa6fb01048824fb9807a3ee29bdc46513454de62ab85aaa6ef1c043578aaea6eb1abc4c75373902a18f29b8d345070202fc225813aa6df13040b6812aa6db00f404e536b808a02729b4cfdf01294d9e0ad81d2a6cb0ffc80e536382fe072a9b0c16d036a1e543c987891f4a02ac052843526bf002c094535d818605ec09b535b864e082a9acc29f20354d5e0a98766a6ab056c20083baa6a7093c0ee820aa6a30514094534f856a17c4999534d8b2215fc33d534b88ba02c29a4c219268f154c2d3534587020a1a9a1c6fb0a96058430c84fd268316442bf9124a67f0a8c879533d8bc217a42b9484f8596027400c801d109e02ca15cc2b9013d4cee260814302514ce601e9337854a027299ac053236d4cce0ef838105114cc6225860f09fd4cbe29e8466a65b0a4c049532b87da06e28a6c13f22994ca620c87ff09bd4c9e05881d100c60194202532588d61276081849ca647051c990c4e323234644401531f818e11da966d2cd012d4c760a28832a6371f8420b5319a07a024298bc1470f834b3404a405780ae1f0298ac027003a03a285cc04b2172084a989c1df04254c4601a91f6837314ec0dc530f82824a8a986c0fb093d4c2e1a2833502411dc60298770a613012c0749307804e0842902d20500fd4c1616182f080eb01d43b9530382e640da980c22d00e54bfe22c80b0a5fb1bec37c8596a5f7059c07352f989e21a4c37e4df5a5f237b46fa85671bed4be697c856b0ae238ca97cce130ad2384206ec0dd019a00b297bc49d13a94bd689992f3809e4392978c05322fa01ba977c161076d1dc60188770a5db03dc0d052eb9c3a05cc73952e98802073a07ac0f901ea00b2973c03901254166029905901514b965af805315d10b6e16b82db069d4b8e0b092e18de6140296fc15d0a01450622391408fa33e847d284510fa14b762b091f2a5b7014c65a51f3807247ca96cc0ff005935e62dd898e95470c540f29124953f251c4a284a912992a766bc85711b75274602980a4939f0f7c1ed9086939b273454e89cf0952274254ec4ad09562a8a4e6ca9d139a12d454f469f8d021a7a96bc7c91099410e01c904308314b560298d06a5a7012c07152d1817a038a8cdc0352335351e7028d47101a37f255bc447156b0d04033906a9567159c2b48bea93ab27543598ab1956212ac2538ab495632acc2588ab68d6712cc35984ad156143b602580e701ca0c4487652cf8526181a928d2510ee946168c28772a59b3f5c27052cb85e61eb43d5911d1f4a024c00080a4a59305041498094a58f112c099828aa58b040407b8080a58704fc07152c180724a0295fc45908cd4af6380850ea0d341a404b52bb89a6060428e52b98be20a2295bc11b0806074a95ac481256710643ff84e0a56305f405842178062014c42880a720f201b41e680ef05ce085c12452af823a4ab619180e2a5571ddc3c180930002029a954c13b254f009c14452a5828a4a8e01c8090a54302fc94fc38102754a76105820f0b9620ea2edc5db13ad174e2e982688d9b00b48358223069d1b2e36586cd08994a6e00c802304250b861709299830e02d2937c0370ad249ba891c40922454a5e2fb914a95571b043824aa99d621b7c75b4aa78e420f141f84a2b8c621c4a514caa7145a28ac2db8a28954f2aa42de85bb154d2aa655585b915514a563648714a4c7022c0b984c524c6029a949c4c708b61132948c037251f0a54049528d8ad23e7282ec3e30e310ab602382ac8f77111482e851b07c61c4a3d4c7a90f75490e9219004a517053c26684faa513112c27d5287808a0594050515589264552942c4d302a24012941c0312503051c048527f8db613f28bed17d0ec549f623c927b828a13042705279887e49de7ea84dea00f052c803523fa2da12ec91f527582d614823d1c7a3105949ce4128604a4e300c4937c6051f3e024a936c4c10f8d49ae8ee867a834f069c17952699f4a1eaa29fc53f09f93f267e4841aa4cf134c0cf5265806a455a931c7850fe5471e2fb91c6a1db02f41a747c5a1da1f12930c00d00dd3ef601d8fbca4bf3f240fa525d806a496e24090e324b31ffc20c525784c601ba0c9c193016149560118284a46f134491b524189a2133c9205253807615c420e509d806a427420c52519faa438a927d0e30ff21ff47d087e10252001420c5203821e480a8f3c42f23cd493616180aaa497492c20c4fc788a63f1a925c7ff2325492636f853909cd1a7e1ac869e9f7b46347e48fbca48f13f427d86930d9619ea922c4fb0dab11e420c43dd8daa0f74389524387b604ea808d01107dd49062be858f0cf548fe7ea843ea47b1df44129228a477464c8fe92398f0a200a91bc5fb089948d60b69036a407014c90152338982438e24090e2a46315c4914522f8ef2025a916c34f023a4422915c103094148a62f08604a44f01747db479784a61e5a912c6910b31488e2638fcca443113c3e142cf81620b3c059521fa3a6025a8dec1df2379442e16a910aa43b129c0d9521b832606541a742cf87be0b3a239c473093d464e2969192a433055405f813aa42f131c27c52158eca447483d4499893211da909c1090365484605c8128a41f0cd40cd520d82de1314094520b80c601941a75127831e449a2f6c5ed08991e1e260816d0252) (q (ReplayFast.packedGroup 6 0x51b60a6817d254f17c4953546b804e04d2a34cb9926c63092a33c5f10c314c4e0258327262551960258212896f1abc25b531988ba062405a4127861e0c2c01c81412632049aa31c321041951861a7919f00c602f4220802ca8bf197c337859ca33f41848cf545d8d56040c1a74ba3974647ca7e4c14123e52e465c8936317a12e8e0a38141174507de18683091f9207da89bc44f226d516e08a9108a44f1164913545997f2161c63d5451828e47ca92fc03b24bd4e160a593848ebf1c7c3af526388a2498a3c5c1430f151e1e0a18786a1cf023487353ed908a4fb29a8c14526a149be14a926ea86300d487b50678066419a0cec35903394dbe0a1936ea78f151c9e346b382121aca957c03f255d2ade19f8ab6a31b00ec8c6542d806646320edc30d03b54d4e151942c9f6b10c47da5349854e50c29a1c04126a51c1e1e28706a42b0f2c90a533f8b724d22999c29f26654b8e2a692e285c3117c170509d8be24cfa024c0490849157e2fc855ea0b703ec81c45a98be616a27d6c6ab20b5307e3458fac973f0c1c5c98acb26992b4684e85f1054e1bec30c85610c9e307c8f4830715a22fc49a78b9f28a24d0c5e554578ad647a601c91e8a8ab26cc4c1872b13695146187830b0282514284ed09d18ad514e07b819ea8a305b4951903d024d513e266814f09f9513636d84fea8970fb4179544987a60b8aa23c363080d50ee2f894398df618628f4d1e9051e1ddc3d09438a2af1de4951509da2b21f747d091e1173e455c01f91590fce1de4951813f25821f747d091e11f4a42746388453082a511c16180ab02d650ec08c9384a88f02fc8ab803f22b21f9c3bc92a3027e4b04204803901160c3c18687dd0ea601441838bcb183e2b4408c83ff06fe46a40bd81caa88b12ec2865443828e494692892c0a54f0e049538134a88302fc1bf83ff02964a841c0829908964fc414483b1050e05ec011801d06461b32a1dd3a517214fbe29592bca3c30514a1d509da13a1904631515780722bec204808b061e0c340299156a13b10248f080390812022c187830d213a01448abc7530fba455a8dbc6990b2d42760a3813f26c64fbc01c840901160c3c1868afb173e014c8db80bf0ea62fc43b187dd009642729f7c415060e00fc5688b9f179602fc08c837f00fe4fbc0718251064e307c8ea8bf0a6c70514952903d28750fde01f90ad0232052c08b83f726c550fe1669344a87b00fc08c9146a8770c3c1859194a74b02fc9d24541898e150427d535b80964d6aa1cc30d061200dc0fc514da07645349515437885a4542833c30d0612419a918c291246150d6266815709fd0dfe0a6837e822f50d40408117010550d6030805f1f460944042543385320df41648282a86317c41be8286a85f0a5404b483d88aa14f441e50ad807e42b27d5c0411f5550b6020825f03be161c107542b85863f8aa14c2a926d9509e3e983f0a84b12048b654238fba1f9c7d28263042d44b6029912ca843032c0165187a30e1dcaa0fc479208521363b0884d0dc55076149880ca837113485ac41121694e4e9c98772a3ff014c8ff90f6a4af091492b8fda91e312d447854198d1a1adaa0bc06b001a07d2a0ac40f2121504e2b091c2a82310ac2c69116a81f1584211500789a6401aa06c42b0b0a109aa05c5f10509497e92f841aa81312e43f4429b8536027aa03c0bf0279501601891f6a8071144053540188f240ea92bd2570fcd4ffe215876ca7fb11ac24d53fb838202029fcc4bb24414fde0268424a7eb10ac8e153f3851e025a9c8c45527214fa602e914f258a427a382c3cb0d8e0dec3e78704833b4fa40ce869ea7e302fc09a53ef8296044c0bd9384a7db1c5c40a83d7076d4a5e1669296863b1a1418e47c98f921ed22edc68d0bb54fae341831c8baf175c7f753e98d020c7a9f3c74506de3f029f2c0f7032d4f8e34486b6a7c30f8438b47078e421b0438353df830a062c8d4475f8d820f143da90250ebe215c3ea88550e0e0fc429686e2a51f00e4947903524a54d462609351207a02529eec6f309f9485636387068d1f00c4029921500dd10d634793dc825310d4094405b80b2016c3cd53dd86d21af221ac435014d4f6e828806aa07f058481f53d98fc21fa29ebc41126194f5643e802ca7a7041481c53d192f21afc4d152c587be020404192c5023a08741a753cf88964a829e6c9a3095623ca9e5c6af0a6a268a9e4c68d1fcd4f1e386818b0a414f164c793c39fd23fbc04253c18f0a202a9dfcfeb1fd201fa934c0ab24d20bca9dec14701294eee020832104b6082a9dcc2f106b60bca9dbc169212d4ed601b91e8a53f133494f53838de610040b09382a767059c27e53b18df219ea9d7c17325e147ae8f59162a737131c22a939aa75b050404853ab899a055c80253a9869e442c1be8282a74f08dc14782f6a74b0e0409a4687863a1a1c34184e4a543054c950405780aa015a9d1c327009642ba9d0c05500d54e7e0a08e68a73b0c8412e820aa73714f4290482182a220829ccd16305864e5a9b9d373210d4c0e2289302a72f49a4178539582c620828ccc37923314e4e82890dca7231514233538f8e92074a9c6c465125d1d763aa86850eb918f62fb863ca7171124016538980a604240b5917da2fa01b29c3c1190109213e157884ea70b02fc8b084d52032477424a80e4a707) (ReplayFast.packedGroup 6 0xa5c1445185a30a025aa88c431010f0464043550f8ae252047e9550d83a64f9c280550b81de4202a84c6690b2d03be22980530ede1dcc7d29051014e02a4077806caa0f074c07b81ceaa0b0a34a7355038556309226ec0890fca1f743f3882b0f861de430484dd012d540612c91230ac244be0ef8297225d53fe7d19166a847508c20c54e9828a1a3a1e6c7df29d10b162409042849305ac15d89d081df03bc1e682c50491453688e87df229953f60a390fea34305040b791a0a1ff1b7c87f54fb807213e427e8479027e2e7a313c6a10d46189aa7cc4cd21f553de01f93e8a2130c9c8844fa980ba3ea287ac28b205a43d290bc53d242d53d60a092dca9e7025c2b091d2a9e308dc03a93b48e0f4cfc38386288a1b113c286521d89464872a77c141036553b605e80eaa9d74cf4a6554e98836539e2b09312a9cb059c28054e394aa393a970c16725c153862f08fd8a9bf104c0f0802c898717a426187c29fbf3f7c99654dda11a33caa6dc14123e953661478ef6a67b179c99e54d78bf60a12a6ac17d298d4956146906505ba17dc92a54d386c60d3aa68c5612245533e1898315210d3ea60208fa8a99b1f7493254cb889e2b3aa64c0c10929531e9998381029a112c09c47c58bc21f12a62c0b10042038c1b181caa9870c9407346e58dca0ed2a60c6ab0d4e147aa5fc01920c952f63cb8fa3010952ee1dd8275076952e620d8ff50c1152de2f093f8a96b05ac9d554b3870619eaa58c3790259498601392d2a4bf00d47e98571052208dc3f3925f04c64982a57c4c124b952b611693b28f5f42543d754ab87ae1c5aa52c539294952a60b784c50a1d529e3ef9264a94b0fb436f8734a9471f9c13190dca94308b486e453f898e14faa4fc16b025552762f08606a937084401380eaa93303ac0138212a92f12046985495888a02caa49c325261152463ef841b291f1584910548d82161d52a45c1df053e0c841095489848a36ea9e7d3cf2665521e22f86a70d5218f616e863ca90b1784a3e5459823a5162a41c0051f424ceaa40c7e51056182a74ec5710ace3a72a3fc5712601030e061802ca8fb00ec2b88291230551ee1888315042151e618b831101d151de002933aa8eb0c4418a86650cee165c1085473807e045405e80e4a8e30d0c0cd546f817a4b4a127c25b049e0d3aa36c4910cf551a60a9813a942b0bb41748a14a8c303dc1a75459864a4b4a9d9c1df2765515e1ed83b4a82f00b405e910aa80f045405e8106a7670a7c9ad536382ce13ea998c29f21194c062f09182a49f12042608143249d488614f9312a4330c9c97d51b1898246c28f4c7a120a2505a888d1110c1546c60a184e0a03303dc0619018a3430fb429981b4a327077c1c0829f050514360b784c50a19444617b88250f59442605f815325a52b3e0468acea1af134ca03458b8b1619ea85cc57105221812826d247089940d61f682f69f93133490c4c8980ba01048354c7b80ba10ca61ac311062a084a614c05121ae43c20c9c0630325138e260814509c53096193815b177f0ffc1dd40af80962efc106929b0426093412a80af062a467a5dfc311064a46841a482cf80ca0b3a5dac2d101692ea60be813897474cc430c4b9f812e40d420c40af85a2061c0574b99898212ec6704b9182324422568c14723252b3e26287c2959b0c9c85c820d02124c024f5c20d25360bf4059496f898a05bc095496d862e0c4c09d496b81fa03dc96948739d32051471d4127854e049a1d6c4790f81049e568812716d90c3e29e830d898e4eca184c14f02fa444480c4127824e1164327830f06160c3401c840901120c242a586fb02c2140427e847908da112c25c84cd0996106482186190fba3e843a98051016205ac0978b99051e2e7a184c9eb0ac247cc4f5864f08b2049c1d6856123d22b345678591175216d42f8813f064e46c4309830926aa2e441dc83bb12da21cc1e883fb089a1ae436c896b0e261c744b749eb8c9e116409383ad13d62b3461a4b9199124d8c5da4acf97f24d8c5c94acda8da049a4f5c30b06120a3ca33893b072e24f21d6c307159e51a40a6817d017e02c41bf801900460194a30886707f6072a093c4590c9e0eb42b089eb1722049c8f94acb82ce13fa093c5610df647a452a81270afe16441838acb02822b34892909d1f9a0e0c208934c959715fc2c883071596449484e8fcd070610445cf412780722edc5c98141024e02440b7877318021f8429e84c7209a10725c8c561177e3f2452ac4cd254127ae1d6856113d62e8c5c849eb93d60c2c0a9838111f927ae1d685610072193c52a91e928de1dcc3f0841d08f227ac9108bd094ab2efc6129469028e4b040a987750ece3f54a128c28875b50ec1d68a55186b31ec9b19313172529561d6946f0eea3f5452a8c352443051c9a78bb698f74c4c5fc4c35a69e2edc0a98767180212ec29684e30db6519a4f4c0bf02a627a252ad34f17f127ae09f814717f202fc4f4c04b064e03aa1d6cc3506160c24147945728ce31ec910814713d20e741d68a5493d30c2c18489e9072e27aa910c64917ad31ee3248c7a986b193c5df943b0c9e10240448c2528d24b040a381530ece1dbc3ba8c291faa12ec29684e30db6186431f85df244230d28d9c4d723652ea65d4936328b12ea65c9858717513f267e48b98a8df4d3c5fc92c1176d)))) (q (q (ReplayFast.packedGroup 6 0x49422c806d101a0a3416580b51f360064011805100ca018c6149079045a0c1410583d529a61a64a84406d842e04947ed87e704c6159c2da85fd007210542cd82fb23ea262c232899f035606b4036897b00a20bfc7cd42fb842e04947ed87e51056069416582991f36008c14285df1fb1069605782951d2d04967ed87e704c61f742da85fd082a47d4406813f051a049417d81a50ace3f6c3ee87e704c647d4406828d024a1f9441580af0812371c7ed87e704c6014c83c822d101a0a348fa813f0b6a17f420a94949b8f04fc94b914b2326379c2ef844b1b8e54840a294cb0db6377c6f0853d09f906967ed87dd0fce098c8fa880d051a049409f85fd034a16d420a82fba94252520d2c5671fb61f743f3826323ea20341468125027e1f9441580af082a16d42fe81a500a641e41169494834b16d42fe9495064e4a5c17d8de707761b6ca9041258eb23e940578409034a04949888dc8824b04fc6eb805326e2022471d81250c8a3a82092cfa50bc2114c05381250f8506963ac80af00720aec7858dc900a621940d280a49b931d646e44f0b8576375c42882cd08a63a8276ac04b28f6008c03190be842f3b54a768039042e024c3b990512246158478580511f753c2e83c822d1e153b5610b94ed29ce3b5401c80930ee6414489185610096437411691049dab00e43ac80af05ca2f6c5eb8de32a164a5c76a54e7a9da085ca8054d38622534a9d4d0512861085e10b94eca74700e4897832726b61584013841b25a61f9c084826310c9085e14685fd2a46085c16581df05060c4c9d44217851a085ca7391f2879b52b43474217aa46085c1468141028e54ac0298039274608b403783cd0ec954ae6e98a551c49548e1469522907b133441e552384b24e8aa76c7592881533687c80909b9305040a38dc914aa37c210bc28d015e17f4a7682170caa2f64a664217a9da0a343ac80af0072548c5ed8bd71bc64a5c76a8453079a085aa91d51d29db02bc3ac8e96959b0aac56654cd85964ea68a585f9275152560258327225e4d6c01381e1200203aa9d4c1df082a012c9108327276615848008597049a09548f9865d275204fca765481a542112c9a2537d821e14ec0a090f183663c3681780909e170a5c165914b21e2525264fc71d033917fe37f91010e4a1c9c4d140af8c8a02bc2ff86571efd17fe78580af0bfe00e498094810caa11647cd80b500ca3c3483782550cae327a786c0af00723c2c32a85e11e19327e64e8c9f20c1460e189831505153c3632b8f0d23054c062f0856723053e4e9fc94cc9e170a5405786551e160a3432b8f929e17195c77d40af8c8a17fc01c8f0b2a4602bc980856726f94c062ff84590caa325c64d94811f3602d4032906104aa41ba057cf0b2a4600e498085670ac217fc22c8655055631a40575523851a3c2c32a871b1f2717f420a8f92a9030b2c2ff4f0ba90219542ff80392a463c2c8c195298bbe549e1658f9b0046549614c8284aa4700e4a83d3012a0b15c42b38ef4a9731b6ca7d5481852a17fc01c946f0ace106c3ee8ef908b210242f082cb263202d40be8e4729963bcaa37c2952883195477a54238ae252e29bed1830bbe0b2c8a5506f87fe41ba786c5710ace3c32604c29918113c2e2b885671e1545f684085e122f94c4e5d88bb3069d473636f949ca2570a64895517d8ae2417a877c023003a020221fc43f1faa1392860c6710df93e4e612815b07fe0c9c1d886cf06264ecc9108cfd06fa095434885970dfa19a42a59507069d3bfe1cb82889c9b095c9be4b19a902106a58acb19162a0d3a6fac3ff0a96073c1db94f907b6152ca8381cf20a6068267ec24d18130b1c18245ff8bfe3024a6882ab2625326636d8df898e3074c2328084981337d42ff865718124a5c2b3828d064e056c5df86db0072106c3f2882b2a421f9c13187dd1f4a1d6c1ff8249193231c46a24c998096046412b90ef218131c667e93b2981317fc94b80390cae19542ff8df52a0a106c3f18fd50fca20ac3ef83ff051a056c1938bbf0db6079c30184370bc232647cb8c71042e30226fcc54b09f937d601c86550bfe37e42b3841b0fca20ac14683ff02b60c9c5df83b10db6548494b8313064e056c9d98b8904aa09341be8df49bf32de45be81df2766056c193943304aa09346fac86728de0d3a124c05310ca41e4084822d039609241824c0780a645f22ffc6570caa37d42ff8c072245302669f811903a6149c2a585451f0e3e4c36f84810976137a603c15b07fe17fc01c8089081215c42b38f0d2086024c23c87771056301c2f084530c0e37e436f8efe8bff00e42ff841b0fce098c0ad83ff052a17f420a859b181217f420a859b08ca262a67ec22d229130264bd81d3133e042408c88651fd2340c602c72f135517fe0ad83ff052a159c2ff8c09225a39346028453180f19147854c05852a02242048c051dfe4a9426091cc980b0a546028c0700720224204854b1bf244d423c942319f944b69508447288137e62a584fb226a12e467e87c7225937d632a85fd082a37d489183ff007217f420a86551bea106c3f2882b0b36195c14a8dfb131625ec2328645133e37e439695218bc2180a930c32724c1547e013801d01d5085e3b2877d042d547612c93b2aa370c4418983b0aa3310f426f551785320c12a8ac431270d4986930935aaa27) (ReplayFast.packedGroup 6 0x55e2ac1c0570fa5560615d82c32ae555fe11c82f0aafb060409e557b8be2460aa67c2bb299d55e62f882e3230555de18983110df605841dc5575862a0c4c8e35573862a0c4c8438ca0aae3556c0cb556f8f72217203dc07b00ee00b2ab6d557172955ae632823917e555a614692b8aacf0a9c95cc31506264ae2ab2c10f11b90a861509563867e0cf418a831305060a242fb82e2a8f32c8411b8c10a15742ac09e5267809a123ca3c496d867a0d041898317026a499c4b6429d862a0c4c14e92b8aac30a5c9c4555f8576421a9c4c25727115576026802c957b017455e420586a6409c102555b82ae555aaacc33306820482aabc4cd12d95556072836701d5160e2c191caaaa7050473740138282004aaa8c6af0e6948363c981b280273e84a658013241951a605f838528d1553e23c89e89faf3f5c27345a184e24de42d0820eaa9b0b2c10b554b8282398aaa4c0c101d5551e20781670df61db424790d3236a110c27f554586da0482aa1c80510514dc69b8877297471bec5d155418be24712a9fc45d2445435e0c890d6aa5f02fca3450ff8982050c87f522fa45e20b2a96c16b22b9545e36f9520aa17195421947a38f46181255ec40f008641aa4f0cfe91579202e5608fe913c11e363c6880aa9c7439c3fc54cd808610b49f454998ad24cea52bca57141a07bc53640fb81f61282a4bc3ff2421516e2b58f84832711740c953b18cd216729d1cb2f165a0d3a8dcc2cb23714e260208e3aa6e31f8420e533b94e6283c2dd8a74a53f12ec2408145256549d60a3950aa45b050473f52118596545a651cca119460d3a8e8c701134d3e36a2d922c974700e488e87df0122106c20c813f174537d607b819a9b8f167434c86972629335637d94f898e31bcca7c46eb8dd64ec24bdc15b064e0ec241cc48901820392124c32704910e2666a81470282337a124c04b18e1069612495230b6a25ec0d2952f12f60aaca9185b5107254bc4bd952305560e220d2c257034925ee1249523007247444bd4c29a4ce04ea612c6ff24e9301629a84b6959b0954126834e84930924a9185b5159a54b41468415027e54fa423c16d108e4cea566d5230b6a0a34a978249180a20e603680390812309461491f3012220e42b0877308f24144566949698530c9c025806d007204fc61493710eca1f7c638c41b0832158423c9498985333c40a38d30984b0c9c0368039082a059c61494950fce08b412a877904c6469c0488cf10282338c9d58dc722113016a91828d2a5e09241c4c5b5082a056c1ff8c25064e54fca4a83b1049a1b3c1c4804b18e2009c1098691180931c60758693180b195c37e438982b60ffc19383b12a3601b401c8c290fce098c9b88b1d0a96073c9b283db10cd092603695232a5e0924602897b231a15ac3f391f30ef231c41c492c11d8531c6761814114aa39d21c4c13f051a0e247654c05980a4cd42b58cf1274647ca602c03919fe3a7c02994cd028e0504a718f0092f701b477b4249aa4601b4204815b07fe092401f8119039605ac4bd8c05242247cc41c856b08f250f47274c0580da25ec0a28c6f225a39d24bdc1192a72056c2da84150b36152c638854f1e023fbc7c6856b0d5e26aa124c3ff02b654bc146952300da00e44bd91f3012215ac3b7877319fe3e94828824892f754bca91806d12f6051494f814500da4cd4607912d1c9d25eea97952300da25ec69893351e0125ee1ff815b2a4616d420a859b2a5e0a34036938919fe15ac2a586571bea267c4bd8d4327ce30129c4c06d00724cd41ff86450a963c3c9b281cf08a64e22a9fc25729292e8e2b084791745031e063813aa5df1b34113834ea18b13340b0838125de04ec37586f9004e031c8628288aa7b05143e853e7a0924f9c0e9553b807e51cc0758317069d54e60ad83ff03a52ae62978701157154de5b78b730cf554d618082fd050954ce9328f66aa63078c145552f80da387aa96d2dd1c9954ae2288c06aa47193c32a806d1ee9445629e9114aa17050473e5501828e20caa79c0bf29db052c0714c7182320ffc63854e7828a38f2720cecb028a3902935c1e501ee49aaa69c16d26754a961cb80ea871300fc0a081471cfa320464180bf254252041c08389255e112c26a82c9058e0a241a781e5022a49aa908c4c1028a102495288390ede11e47d0921101c9534626992a0a94304548b3546f84c643da9d1c141028e338c52a8d30a6e300e49d1822d234d4af6335849499ab3354677529f963a44b4671520788a613140b992bca17f1bec5d14f0b807e020c9038084834b0aac01c8415292a44bc09f94f280db3c2c03681a529a239327ddc15320093c2e32a81a5101a1d6477a4e3b86220c5410543f388ba064405841a580da37240d28e3b0ace00e420d87e70ef20a548fa92c10282391c52a8ef0860b0b241f983049c7701b4a378dc984ae4eca6e3c96b024130a620d84190ac230a2092c157253d01b66e48dc7007204942b3841b0fce1de403692c11a4137266e3812523ea05040368a5519b9371e057806d19d930a623c804b05560c9c0b3949885f746fc1064125824a01b46924125aa3a049210bc2992901049610b806d0072049404b87730fc23f4c67b412580da02bc3ac8124842f01b40d5c29519ed04966738141028e335c52a8cf880db17f401c8415042e16d47ed87e704c6)) (q (ReplayFast.packedGroup 6 0x1b7c6c5502b9b5a364c2b88d749c8349d47204227a056078c1138282ab9b57346d682911ae958fe8d9952ea057078c9c582889c7f40acb1f8d55028e38fab1fd63f20550b3e1a582ceaa97552c758563f828605146b4563d9962362411f8d6eac771abc6aa563988921862b1bc1c90e9e101a4ffc0690241241648389090e3a24122deca130b7a29e24fac7290e3e27fa4f2c9e513e939ee73d86af1d0106fe0df83d5033528063918a0093f727dc4fc871d13f558d654e8d96ac67094478549f3852e42c24f2c9e50b7627ca564c7230e522b22b18cc29032d58be38e8a44ac4b28342de8a6e958f1c7c5264ac5958e2b1438f8aba985330a409a52ff80ca4bfaa10c4a310f5036e06d9420843f087cb1252d7a5ae0f2ab16c6df2c59474629791d0ac5b1abc55645d386e6174aae2c1192b8948360b687d1241957f601895fcab7756ec401562b8a6a1b7c271562982d6500aa95c1712a55474e01a91d321014346941814721a1589e0b8924cac4b086c01656238da21c4285fc167217d58861939342ac1315c4b04561f843a0b8aa6bc04f03be452c14b94d70bf2587689992f50cf61a6c109522f807248bca70470d8e1a0f7c2905103a20602c20fdc5f1050d07ce019806a800f07ec00381f29ffb15c42b48f4c80933ff4024561b881e10caa0dd41b1d69404e32f90128ceb19d433784d89d3b105474e941b1da5508e01d9422ac3319d43308494ac2f05c40b68e82a837506c74f856b1d6d506e2b385691d29495e1df83c112a912867d6802d020a12828e2c1ef1de9400e32b8655209d1e1e01a92568bdb103c92085ec8ed3050c3c3816d000a06cc3b491f68deb058c80146e78dce183c37a941aa34b08fc347503388aa15140c48193016a40cc8d2849e8bd717ac22d91c4ac2b01342078455085a50dc21286972482122c2f65613898e123c9b1508982fa4222b08c199122d58360a0960cac1f4c2c6fa560d8fa21dbc987560b82de0504818930eac130a549b85607881a07643a955d789ae135489c559788de11b409d542da34e1d943ef942ca34b19c426795d70a4140ce28e851f09a2575a811c31106ca0d3a34fc3e123490f261e490228d031a04819869eaa270cdc1a48120a54f08dc1228ef495331c9454c430585320c1267ec29719f92ac615392a68d671acc558484388a6210aa0ac4572829490e05f924287970f2cacb54cd957a5332a1fc1df2a253ea62188fa8a80f017ca0344738bee50fa07fc0ff08e546d620791b4a48f112c92356058da21132b01c77d223a4ed29edc75b0ed53e7611b8031276a3e743b9800d27b5580629b87c0a90705b429b84810982438c95994830ff157fe05f924303b957f69049282abf7122c89c55f9899a013424793ab201207048a355f788a2022c7d287c3001e47f2afac2df05c2467a873c3ed21c11e2e0a2845302da439c3b79281000200143c54583886a4bda2bbc5770b0557ce0609132abe319d42cc55ef852207d2a53d163294e1df2af6c6df13214b3e2f092ceabd70b0c83b4fd78902051c96085371fad45ce2f09172ab3b0a542f0959cabd33f94a0c90cea49b114c92655e78c9e06920dcc3ed021e06e2af2c42d08cd52d6a5a8c06a6f350dc21693791319578e309922486131164184543f853250faa6cc29329b145de00d9176a1e70a7c87955e186220d9483053fba29e01749fd41cb8232056c0e555df806e024a94fc529253d57767b2941d1e41576e80086970cea12528c2c039230957667298f1902e637f2aebc63b2bab0f8438955d386aa0c7aae8c3df25d9573e011801d0105573614782931e01571eae68f4495331c743918a98a6e300e49b84a9dab8e2a729b8d371012d573614a82931db5572e7a28d81052235c2ae4d5c71e8a15a46b855c78ace15ac6bd5397a72e02a2ae2c03f27094ea69d4877eab871dcc3f09158ab83116421990baab7f0fec0e955bd816202d400c822710ce53148cf523b95a2051c91d8803000256ee3bc9280a8d3135ca3455b98086505e2479417286956de2698fbaab57010c8a884250d2e56aa85bc4c7216d56d67d28fc6ab6300e42048089098256c29b1c53d26c511de33d848b08ed56ce2169390ab631f0c3b79594ab5f10b499740ef8ede3e9407755ad8be256ae2fc859881df458c077532f88aa4cbaa37d265006a014ca3787e6a167103c22d90b2ab37158486750d5a1aa566aa7ec293277a1ddc3ba882b1faa45ac21e94fc8b5f49048e242a985524daa2aec031012d0896112855d0b5d56a604a87770eea20ac7ea91530c11505e0b380bf254a3f223d4c1df282d0c7e18f87a9049541f62e58fe483bb02fca2c92bd2b4e276c020836120fa037c08a834f049e0774108802d0d2e42d283ec0bf257a569c4ed91dd216a41f295ec65d2579569e33c8665092956962c99436ab47012c193821281f303dc07c80b0ab431c744c0559f8bfe269aacec6df20e1566e2079292ab3302cc1ef80b0ab2f1b1c1bd5595828a0242ac9c05302da1e2c0028c06a807014ca015591862a0c4cac7c297050553b601f94ecab1b0c4c18b817d029604d2a76c311062e0464a76558b8cca19e41888317092a03aa7e5c03f1f9555f62698313062e55f2ac4c6fb25bd561e18a831100960842abbc2b52aed555e0af82b8829f053caab5585828a47caabcc33f067a) (q (ReplayFast.packedGroup 6 0xace079805b002e0cfc19e830f05c60ccc1a082b3048a014c939957b19450ace079805b002e16d419f833d061e0b8c339866506662c8458d82c30c9a1c4c35c8b2714a21194125c95f12ca1c8c4b340f380b6005c2da81fd061e03cc12582b316422d8c569835b8bc21814411882d1f4a1de47e3800101250ace122805324e631ca125cb8715ae2eac59581eda10207a67cf922881e7016c00b81fd054216d4187965116de03cc2b48c1125ca49ca079c5fd0b6a199433b85992ca224c202dc33f061e19dc2d94047846e4e9c390872b1499005e187833f067a0ccc1a08017008e194464b8b79162a0b0c229916300a64e5c3be9651223a42041508b48808f0c3cabc805b002e07f419f833d061e0b8c32c85cd085607b40798b1b008e3282079c33f067a0b8c0798b21164e2bd416185e103d251f456990a515d103ce639804780a60b0c93980f305e608dc02341ed970e2e045b485e128fa561c5af41e98bc24b5c0f44047a2c61df43c1911d104a20d48408047182a30341f691cd10862ee45fd87270a96257a023c0470bc2210c0f68b5321d2593a0f6c7212939011e5a68047056638ea02dc33d061e005c19f82e300b6325c5bc82c312b1016e19e8673061e1c4c0fe833f05c60c54189864900b6558c14585df03da0b0cac08b21194e092c18382a5169d0c1e590803101261ddc3d8829f28f20bda125c2eb054a2d3c01890710e4224e20f6c33f067a0c3c171895883d32ba401b90712bbe1ddc3d8883505e61c8442140f380a60cf43398713067e0ccc1a087ad0f5620947d2916313a202a46518ca702d610dc228916b19264e6c642405b8c920cf4187833f05c60ccc5c38b81171a2b5c2f0805b080e0c54189956305160a941d283a308962cac6fc803120e21b7c5ba405b861e19245c3833f067a0b8c18a83132ac60a2c7cc805b053e2d7a02dd56315ae00cc5c0805b054a2caa02dc5e1171a0c4c188907101261b6c36f877716ea20ac14f83b51f9648a4279940e802f07f419f833d061e0b8c3398315062617245448c650ca21924389828b002e2e342188f990c92194421886770ce6199402d85dd0b3e010c21292f912ea26443909454802f0cf4339871308620cfc17180171515016e33283330d75005e161808b00d219dc332830706260c444ab808512a6258c4aa8967124621bc1ad92570d4608641e587cd0f4e016c3cd824b1f8e07bc0f681e90efa26a400b859f01e6010c212905b12b92a2e2228431194e2a2c88d8be09517329c19e8341067e0ccc65184310ce6199485d86fd2bda3212544c1fd067e0cf418782e3066631942188651080e02140e48f99230517260fe8041053e38ea0fec333067e17241348313213a07f2528ca8b14a22a3430a85b7151107f61878333067e17241378269067a0b8c982807903f94c162e48333067e09a498282072ac54c16187822d0b920ccc19f826f18ca3084a1b94cf187631b4a70882d16de1ecc98254cfa86e0cfc19e83330682328c62a856713154b5e14f9562a4e70b0c22993968b930c3c2e485cf0bb21944324927304be0cfc19e82e30682019c0fec31506260c5cab181fd051549ce19f833304ce50dc19e86730e260b8c1a092731946304462a8571131549ce4d48c6d187615c45f949a99352258431189ac8b9317242d64fcb96be48c45b448118aa6205c408857498fb0c4418b8fca8d034b5c371435986b21a0260dc57118990c3e9ca830e95df2acc4d4894913560c042dd893290e321c49cb805120d501269b686770cca50dc2168599040e0124042430f8c8a0c3c6104a218c0a1584a1b430f8c8a19041878333067e306c134430f861e0c541888a2100820a7c1054a218c8218fc1878c6d0cca19dc2cc9437144249cc59a4a218c8218fc321830f18da199433b8599286e0ccc322833d15de101c18a8313144231f43bb87b1299e32745ec955f2895533e18a83132abe41da510c6650cee16645a98b492b922cc411c83ed144149ce77a880d17d531f699695df00722faa577c311062e00fc08c89d982b6038a187c6430c7e1914aba864113b20c3c5a68c952ca62e04ac08fe0861f0ccc19f826f067a0d041878aef162a2b4ca67907715d2306e14f965495df0c541898c1b16f22bbc5954c1b862a0c4c63e8b4913a61ddc3b7882b1f4a306c3024c7d80a60c5418982452abe4e5c178843724e61eb2187cbab061e2d8e2b0833f067a0ccc1a08b150ad2159c574964d15e90c3e18a831316c62d244e987770ede20ac7d2830f183710dcaaf8850975715845bc85690ace2d7cb268b68861f3e9430386db16c632748b58c7d2ab62eac981830f19192d8e2b085692b0e0c541898b3515df557c7f049d986660cfc322864104de18fcaba8b63186230b459b8aef00a642043bb876f0ee620ac7d287e11fb6306c4ec926f0c0a2f942b0964d809e51ea4ecc315062610dcb264933926a24cc2db89308cf319e41a08245126a24a4232841f093e2762a87d50f0d5e1b6c5625655aaea558ab29c63f16355946953833f067a0ccc1a08b1504722ba2b27c04728f52bbe3228aeeac9b557c054564b8b1e17b2b24c9a3134a1c744d34e8182823a02b23c061010554be269952eac8b1c7449c519da33a167ab21c3d305fe101ab20c71d12a1554e75e95531b39552eaa58d92a4eb0f5c38a4d8f9b1e) (ReplayFast.packedGroup 6 0xbf417f8a2908ca17fc49989af0b7226b2159cb49052a3252079c6570c9e19cc33280f30dfa005c146864f0cae03cc02386550666199435c833d0ce61914389831506820c4c188955b05060bf417f82cb04960ec45af8197182a2ee45ca84f502da17fc48f424b8cee199418a831104160834027859681e7005c146831506260c441d982ff0505011e1ff80f2802f011c00b864f18d907f6018907081e719cc332831306220ecc1d881610df9011e00b865518ca0cf4339830f002e195c38980f303fa0be418083030b5a011c9138afd055617f433b86650b322fcc2b4823f0566291c3118a4883fb005c079922704963fb40fe424b8bfa005c33b8665062a0c4c12585990b2e013c2d9424b8666199400b86570d7203cc22c830f0b5a489c19f831113d609b42de824b193a526460a45bd94ea284452c8a7b060f16e48e2424b802e03cc913833f0666116418889eb04da0cf4339830f0cae1c4c1258a7914b6284c2de91c48497005c0799227067e0ccc22c831113d609b433286570d720c3c2d680470bc217f4380871d0e46092c5b1830714521194b12430786260c4477a8b49191a00cc52b906921ae151429e8e3e84970ccc33286b90ce64cec53b8a6d191a14f437e40f3808e005c18786770ce6199419e83330496195432786570b5a1c4c35c85c927124db42cc9437060e31dc0798a7314f229d4311872514a60bfc52e466d834a3d122e4c299002d03ce55980f31de90ace19986650d72285c5428a9115262a3c39285bb19390abe420908084970abc125804f002e0c5418982b30b6738ec17e828285670a5c00b424b802e193c12582b3060f3d140d28b4c8567005c32a824b056631340368b488567092c02385e1055e005c18a831305663fe459c8b692102114c029876f1f4a02a415d958e8567005c327824b15ea069456942af802e1954327824b008e0abc18385b31e8a0acc6068b81266a2d322d9c0170caa0ccc18785ad0cca195c35c864f0cee1664023824b055e2bbc183c33f067a0ccc1a08c95189a2c545a4917d1de90abe026840f067e2ad2125c24b22ca005a125c0170caa07f600b830f0cee199419f83330b5a07f4626864f0cae0ab42cb8c510d7209b45f582af293107f600b86770cca092c0f3919d0c9e0cfc199824b03ce09b433281fd0d720c3c2d68047002e0c1c2b582af26750c1e01d947f1929092e00b864f060e092c1568ef4860f0ab460642b38c9e2c6a125c047002e17847fc82ad15d107f632b8016808f005c18786730cca0cf419986550c9e195c38986b9194e011c0fe824b05660a5c19e8341067e0ccc6518c970cee19942cc8c11286e15a4a878c5485670cf41a0833f0666328c64b85ad0cee19949c4859929323042125c30f002e195402392270c9e19dc332830104ae4db42cc8b4f286e069462a41fd808e005c32a83330cca0cf41a0833f061e193c6518c970cee11940fe830104ae1664608856914c907f618780170c9e195c32a8465008e0ccc33286b9192e16b433b8a292ac21662023c30f002e195c32a83330cca1ae43278c970b5a19dc18a8311008e11941258a290b3207f42cb424b802e0c54189824a808f0c3c5908017062a0c4c023824b85fa0c041414047861e005c19e8341067e0ccc3278ca30caa325c18a8311008e08fc60882ad169e01b462a81fd809e44fa023c30f002e195c65386550666199435c833d0ce61c4c0238303141a284c3918a10808f329c19e86730e26288c14c8a0d0e5e284200bd56718da4e5400b8046809300e49804017967a0c3c639865118ca178461080170cca0cfc199926f283a2fcc61d8abd04de2bf435e86792c99011e6108017061e1964159824b18ee0ccc19e84070ce61c4c33b833f008e0fb4a7e8983127e17243bb87b128960aec84f85b303fa0c1a023c33d0ce61c4c19f83330cda0c445f080470eee1f948408ae3157a3ea45e28bb90072012492940478bc20ccc19e84070cca0cfc189831110561ec496792290db615841d9829f177242e45e2943704ce2b8c35d80468b934b24aef8095027e546c14f956d17f5167e29694448497092c63b43178862119a125c6730cca092c232854b0dfa57b462c424b802e0acc1878659067a19cc3898c210cee0cfc1888317213e460c7cd85df1f3216cc00c8c730b9a10ac2ec85d521961724018859f20e2092c311871f1341172657a947d15d1167e0189071134e1ca44d9431785660c3c32c8c730576005c61084590bc20c5c41891372066317a18bc5e1223a20943ef908122d64b3c36d8467086210ac5828af528024b7a159d39516790a8619f833d06660d041898317027a14849d18b4502de1c042998a0883fb188c4be40f39566306a02dcac91589012604b8479027e54ea00bcc21002e0c3c19f833d05c655ec6364017861e07f402d801701e62dbc02485b5067e0cf417185fd0542114c159803d10e255aca3a842d12b10ace15994e11876178451042b3904620b4ada87790002024c59e42a18bfa16d419f833d05c60c5418982a10b3e010471d828b0bbe0aca2cfc03d20c651d4216842501b20212150c5fd0b6a19dc3328599182208e42b48a16809316d419f833d05c60c5418982c32ac655ec14595730bbe0acc02482a118aa51f460842b3969e49bc14f8c1081e70cfc19e830f05c603cc159957b1701))))) (q (q (q (ReplayFast.packedGroup 6 0x1124208864f1e5647543748efb150a186252cca591e5630d46d3840f1e922b2c0368f7c959729643278f2a94b331e461a8da718ee2b2c14782931df629647be4acb959619247be4acb881e3d24375802b159615842b895a31df52b2e61a8da7081e448c7a448698822220c25a84a910d24c3443d46eb8dd630d46d346eb98f231dc1468c1b088e104c208904308f231347b586eb1595313660d828d058930ee0189058986b007c99b4a598b0e2962618cf79283a3df2616c24512a5306e2078f48982b007c01293be825312043394011802200347d08fa50251304622e90bc97cb08fca16431186222dd4a59405f80be127a5f0c33920891236263840f091a121c0df4bd5829a2ef60be8ab097730e0415392a8975713e407084fc974b039ca6480e2825305b40944b9580a6466a3a2c7450b652e36268934c96f33814a918e1096eb104c89e4b63835e26225afc435201e03a25a9c45f05ba2c525a6c29324e60b0c0008fde969354648b54ab386e22aca59bc1df053e4eea59ac68b0b2d2cae9dd802728b1030e02f80c28fd34c6c3f4446d88da12521e9c3d507a602d2590c8070a1d2c6626384fc8d1b1a342d94a2bac0a28aa58ad20b016d214e37188530f724faa0dfd23721d503de07b81be95df0e0c5464ae39e9e3ff47744ac9ab9258d2562d05f2521298e021842494bf297c5314ac38886119a55ac48126512ace10e842e953715ac11c86af0f571eac20e4a938ace2c62548d0d3201210a44244a8f80724cb2546d0d310e644ca27fc4cb0d9613fa545c6db15130c9c14f9354950b0e0c9a64a818a9a4f7253fc9a513461cac4bc4a7d9fca50648724a7b9cf6263a2d8cfa50bc21f0c0078fc6845712e46fc42298b6208a41158f9a94f31c0449c4a77853e422a53ad125209929ce37d86f30cb115de15385f11f9a15dca1c4a6d8d5e14bc9bd4a65851e3e72530cac115861cac54d4a5f94ca298438e8a5e94cb1c943908a7c94c72a04531872b14fd297602694168aef1324221857694b713549a643d187a20f4c8434a598dd20ad4b1c4a578d261252374c6e90dee42d2529c4bb0dbe47b2528c1e305aa502a28bc2370066254a24ec517093929361ea819e94930e64a334a4788f2503a514c5e124dd0d6e149835a9447055426693ab2486067a50bc291046e4e6215cc151057128461c382c92155282622a844c92ab08744aa826e88df5044207804f20e6522c979943708de087c13749eb809e58724e8c6f1272a35aa378c6f105263b0a4d7d3b3017a093a1c1c5fb070643ca439c0c10096059c193848901d51bc6378828f10e63a5c2c98eae934301748a0496788aa133c2264873851a17c437882e510e64ccc326856123e638f40a2909d0be2406c1ec857f0b22077c2c3813f082a4ae41c1804b27660c9c10e89a125fa2f544b3934d216a093c9dd80c109ea03d4082805f020d26861dd836b2c8521ce1478e968de30a342f8861924420a3c146943b0de23a8c37b86e90db63a645de92b90be226b471e8873098226bc144837913421304002802f0072465474a8fa121ca1fe485149af977a00740f2867b0a6a4c8401c8e95091643924d6c38105120794b1f49a98982268629a932092fb088c1714967a13a0e0c0ef901f24424d6c1938561269a08748f980c11ffe04fc969495d88a20b0c380862e92af56640cd478780a61e1a4aac33505c5254e02991ea90e30134a06486f897645ec36f852b24ee20a2420c5cf12511fce14a90808f9b1abc3d5d1cf0fc91ea67e191748f4f014c7e74685a3720b2c0118f9a8cf310ac21346738072051426092b28b93164c91045bd80961ea22d9c36f0d7116b6193804b293513d61ef9180885f0f7ca304105820a4b6218fc68503de0c7a19ec32701d10c06180806100be52f2180c0810106094c7d1429d860231b414e8c20862b0cfc19e833306824e8c0a18b40861f051c0a08ba4860330849bf83008607178422987f2860330840368b3c85ff051c159c4812c110a8614a87c084973e9ca0140f3828205b447c4087a2ca2cf2023c42f010d005e00b804701e6092c616956718620a845f2829505fe2cda150c017051a0c541889465008e092c0798c2d002e0a3418a83110b9e012c105424b802e0a3495c82b3049603cc00b82a105222cd477a82ff808e005c14686730cca0cf4199831306220bfa150c2b305410bfe328809f02d2057c37e840707650ace125801705260a3cab48c0c8497005c14692b90566092c17cd3b30b9e4882125c047002e0a3419f833304de092a159c0f3002e0a340208e3b04be559c64a8293272a2d22079c017051a4ae407985b5008e005c14686770cca0cfc19982b318620a545f2824b04de010461a9563157a165a159c0f30b6a011c00b828d067e0ccc18a831305260a3c1598c0c81e716d40238017051a0cfc1998315062603ccab39395166a0aceab1828904961124644826e81e7005c14692b901e60a869ca8b4c81e7011c00b8291272a2cda023c017051a19dc3398665067a0ccc18a834106260c4432286550c9e195c2d687130d724dfc07981e70b320acc17c8b4f16a6011c141828916620bf417f82cb088a112c51483b308ca1bf4ab882a085f3005c32a864f26fe03cc15986650cee079c2cc83330cae1ae419e86730c8a1c4c2d6828d062a0c4c14a8ca50506) (ReplayFast.packedGroup 6 0x146a504c5f1054e0e048c4963e9363023493649ad88b6224a4bec0df0421030e36584d8803f007c0614967803e30422bbc01f0aed184600f861089ff007c27f41bf803e06fa466c01f14e9231e00f8a2a9187007c50448c1803e45fa27ac01f09e922fe00f92ee820b007c082407b803e01ea10fc01f043d03d600f80f481b7007c06d44a1803e128245ec01f2a7d16f600f85bc9177007c64448b7803e472a06ec01f01b922be00f9222915b007c84848a1803e47c244fc01f20d51b2e00f86ca9133007c94946cd803e1b32449c01f246d224600f8fc4911f007c7e64631803e18c228ac01f0a29082600f8208889b007c22640d5803e0352016c01f005922361be82d9050d222e37b89ac910f008c9dd4885816a018c1f1819a8f47093c8b3443b802a10ec3d181f491070a241ef897c85a70b4c011912a90ff548c758487d8992121c98f487b8dbe1cc243cc031006a358234dc20f041a078434d867a90ef007c05f955c8b87052c9f842218442170c8144875a2e24542434c17308a205148fd42798de24b9a09bc165250e133400f80bf008a04dc921819f04f245fa42cc7210e4a26c2279c4f309e20eea429c613299a166a341c68310a51d2e00f83e125dd1c5600f910f2c0a1c522e8cd3f04723402207c40f0532341c14c82a50ba2360a39dc4b928291ba600f84550a7a1134864907f248d174639d8299053e08b42e886e9054a0a3401f874b10b20e0405f812502a604d4a97816b1dba37fc7538f211e464a440a3852d24761dd423c90952426039242cc8591152123c23c87b71caa3a9c79084c12c01216642c80370ad221a404b87730fc2106c78a486990d205048918ea490d3448c7294859901a3b6a3dbc7b7028221623dbd0571c791d2e01f815b208e0464010808501c60e7c23281d28e770a641538f268d93008436446e9a13e0b5422c805d2b3230846118f8c8d934abc1b045db8ede4a422e8c2991e49171e1c0814d28d60a2a2e2c519221d103e14c840f053e16de9538f2488931d6478d440f85320a7c2074413a22a1154246440f847e4a9c76e4355a54e3cd4122823f1dc10c1e1458393050907be1a993ea8057051c52c4029a4a63fd485c401f90ee119401486e9003e1d0c4344029805207bc43a802b10f907be00f868910fa00a443a801f0e4e1b24443402b8e5e220a014c449003d00962e786130cb1007e2e28355003e0094183807f010601a49eb802b00521d2c20785d5086a3f9c33e84132842226446188a1043216e40f795d288270d5400f8025060e01fc04180290baa4f2443c40298052220a015c355003e009418380830b8a21fc20985c70c8616aa014c5b706aa0c1c0158029003e00949ea807f27ae12a443d45b786aa007c012830708ca020a183c885060e1944b0d8876888f120479041c983923ec2208c039243d103e345801f004a020c03f85d11fcd0efe1df915f06f50d5644288cd045a1044183864d06aa11942a1849b060e1d2c223888b11060c1c3a5871b0826103c3db88af094a22b406f9001113e16dc1ac4447916e12b4457444186720d241374355860e110423383550bb61cec22345db9122176c449888f12ce2232449c89312ce12ac45e4893917e12c445d48919122231c45f84b51181224644888930952223a223c4470822110424d8a81893e040c29043558882119c466835494c701a421948c7895a12ac4634967894e128c44848d787b24272467c3830cf51cee39d88698056007c012802910d123362ec887686f71b0c1df837a90d321a49ea435580fa586a18fc355063d1eee22587ba8023050400848c98be22ee2462c16115010c562088966861f0c3c18a48b986da58da45ad3fb257d22ce2639362916300e420d48ab88b24ac23a2c6890e8922a62168a62893b11c424e43078db60c1a453c2fd18bd03be01880ee914b046ca6248a3829e431244ec0651da922260a194828c6b156c6e344c3889e130a0fbc03b03ed0fdea7683f68b8b2214183c6e9060e3194015801f004a00a4441872927a90c1e18386bf10ed0c1e18386350b8a0c1c62a46358dd20c1c45545cb82e638f22e2c8a90b8a0dd445285d5209d171644485c50962229a2e2c89711490c1e37483070e422212183c6e907ca0c1c56583070dd2119445943078b960c1c45c85d118290c1e2e583070baa22e2183c5cb11ae1714467883b11723fac45188cd0056007c44e8211060d17162e28634912f1754a0c45cb98621ba43968c651192175c45888b51186225c2e548b18baa22c245ac561113200ac00f883b0c6a084445083071189172e60f85cb1835225e30a8c768f6f104c45a87b7112d305660a961a8d931a9c3648017216931de209840f0d16172c2cb4c6588ca21da62fc3e10c76587a455c8ab0e5222a462ac465114930c661886e891a30e840714815828a3d32289c5131029232eae395ca8c6b104c31a48c99196235c39388c891971cb439088ca916722cc468872f119131361d58efe986b0f8c8104449889200ac1c883a5051130c6395888291671cac39688c68c6b18d42d545b78b6e22ca60dc413081e00ac00f929d0d1616722dbc5b7116d2b2e45288b70e5622e2542d5a30b9e4d6a52cc17123f51bae116935a8dd330d42078da71e9229643748f7d186201b479546e9881e3d2452c8f79186a369c63c8c770dd6)) (q (ReplayFast.packedGroup 6 0x1d647785301a3ba11b4072521f8e8e4e3a8efd21f23bd4b663bb92d90edd48162f882a723dd47b6404955093d73fa48df8fef1fca4812330c3830cc2197437e466183be0a7cab183830dfa198c33089ea914715a48bd42db85b629da063c29f02c21334a638381018e4ccc45185f90386491a62dc32723d9133ea3486fc893f133c24f405998b6016297ec3fb07ea0d3a88dc14526a2001488d405980b23da2285c181029b05340e74497a08611e496f421580722a4a0bbc03727e505d6285817702ea125c10a52ef895a142a972c155200947fe01a91fea5b31ec441a8fa500b14b5e14882931ae13bfe77f93aaa59b3dd48ea8ef6814f172c0534157899a055c96693aaa5a31bcc54452cda486514c8844eff899a012c0aa92431dfd00a62f08028a17b0d3485e5005a00a490ca39819ea5630d0419f8067113d07760ee8e74a553120491d478d828652a43c6896ea53b254c94ac77d00121f1a3c2c4090f0a458a949c4090f0a589a946c3810769141e28385b0a50f1144015c0310055141e4218507249949de11c85692bdd41662b49228a02f48ac8814fada54e4162075cfad202e03aa17bc04f05ed49b613b844ca4b7198caf85257821e1dc2110d0290442591a91bc4bb20dd405e80b80e2a34305ac2e348cda78251121e7c29304724a32198c4910912233202cc2930bc20b0c229835b169a3f1c421924d277218ac10c933f00b20f3c1984b2185260b123c2c7850605257608c900e8b4f3a8478181471af915568d0902f261d0fa6262816f164108d601c9322845f588c38886d30899049e161844f0e02049c83b828f276a50ac3bb876f046a08bc3d888351f4a0bcc4ae862d249a0fa435185550b4e05d4198424b849642020fdc81327c207ea911d303243f4f0490340c7829a031a46bc8d72c3d1ae638b8711066a197c35c521382b60464930520d88be57d27e2d55b1f89174695385d08dd3131c37447b7811e1eda905c141241926ce7f289b296a755d45a942cf867e0b3a062c4cf01890c4634c83108b63022c2d8433d80960cf2373c0170dcd2d4ea438b528aef559c2bb430381160c0a02dc52700b50b3e1a482cea3e35644a6b4e9d9d3a506a24cc8c103410316062849895070cec1a5826e942b28545418a1ea3db006c96951eb929a59044a751cb86c608328e2c2451b052a5e54b8990a2033684a918f429c1f44047078eb302da3992880c5cb1bb605bc6e64b8d899e2e324d9c83b1fde08322ffd1010bfe567c39789b2a33b41f45cf51959182093a8c4c4b312852e7ea2a88592b4225fa54cc9372c8a24d2500ca4b2c5e29024fec3e30e2927ee01c8b9e93eb27ec4fa8a0113f92a5e4c7871d132529865308a99157e1c8454b51838bfe51527e8c04b1fa146060ef82a3042507fe0ff802ca2ff02fc02595ff01d51dee0298451234e1dec054517da2fa287a8a2d265228a45a28beca430e4229128bac00d22d145c63b99051234d45968c39080a2bf0a3c8a8c239054e24828a0c6af126944f68038cdca26f4e4c940402b80a600aa4abc957016144c6260925aa2571304837459f8eea3f5484a876f0fda051c0b884510b3e2b4288dc00b23f5443e01f8fcca1db4874a22459fa43a167a653c2bb194d43ae025832702b6044c96847a382ba046402084cd017e4d7492194590f45416682c8cbaa1d319749d84483890611ec32d50d58ad6104210fc21f04d143162608145259907760208119287a052c9c2817f03b942f601f94a08b9705c42e550b5856a403c01395a2a15705f42e147978f2e3c2a851c6cb22a9425eae193b4a1230fb429c81b4a11756549408e3ca0e711e4837c1472c011676a2f867509b2198c2ce5059a0b208e4657506b818202fc26c47398e724a524e5c23f1dc5227629b810f1395033e0f0804b113a537c10880db019e034c6504135804204d282fd37b131d4166953963c9c770ccc19f826f1c75415e05f8017009e0aac1938feb29be160494d504d828a337258ac1cf1566074a45fc8bf1629411612b906ea0430aaca4a500f864e056c9694ffd82d605b49d58e689ff30c648634feba8d245544f44fdf823244227e8c1df1f9b02fc0164fcb81fe27527e2c87313d251a4a364c9d82d605b49d58d52935f123c27f8a8c8d6313249a64107856a50e2082c3270096077c2fb829f21e62cdc9ac934306fa0b6c27a8361135e03d4082810685ef077c1c192212be600b2121c24307d60bda356c15b0b590e16256898e827305341c281388037006c98345ef8bde3272238c4710935085635886ad04293f0e2f882a7268908f611e86b10b813ec6265844c9f5352047254f9f9dfa56dc7244f9d99f6479c7834f1b845a53a277fc8c1033d3b562408e009cf730447214dc7a00e390a22dc4c708b641fc86a4be5806a2f92653c37903f529261ce8a48994b425c6794acb9596397220bc567082d328e4338ca1a98643b264ec4d108992a0e1738a82992f0ad48984c9589ea0414a034c938bee4cca20bc481082d32362699540991312e4aa04c77a7563562464c4cd11913196266888e98bf17c415394389193055c4644c55899a22b2618c4c71159307e2fb88989837122424890c6982b131c22e844c982312e4950413d81fe04f25dcc8211c892b2e05f90831e6d29d624594692271296622d88ad11263f42515c52128ba) (q (ReplayFast.packedGroup 6 0x1e421980c58a7a1154263907f009e10a414b81df037e123420980c5242e040c16482c7159a019c857802d086a035c7e54103873a27ca03ccd4900f24d4c03c8431072e040c28e470b8a9231c2081d4110346040c16181a30c3614f43288da707da14ec54a9385150d14761cb8d8280f301e46a4448782e2327203cc079072e121c28e466f87da1abc38087328a3b19346c18da11b3e369cb13853107da1abc380878310121cca243d38f00f30e5c0d18079214e360c081cda31b22367c94984c502ae354203ccda1265e005c30d86590206152422a84c720fe01046c18da31b220b0c2b381df219211342d5848700f24e2c07f851b0a3a0f8c8ca44878cde09dc4b08b35090d19be0ef90af236e083a243c963124616ec4b241038a921154263907f085a445c454848722661c2c081851a872f193c32a90a70c36229c32b804113d6095c0208e4d052e4d0c857866f0ab21c44a1f839707162e7c6d348a784ae01042638455114d201e6d18d911b4e35444038d9e914f0a5c8014461a48a11844538d49196a35cc91ec5171b05229e4538d48993b05b46a948a7914e32d49c78d730066262e08784532a563274603495992b235ca453c8a71a91201e204880692b300cca958d9e914f195432b88a71ae504f61ee813c914f4b6c65a8da11b46369c0878071806601c2230d2452776352423086491b06118421888a7265e35cc6d182911b3e36442b8923d2c4d229e9ff846188c235223cec23905221e74000927288c336849eb90a71b060b0c6b98d91047215ac230898b12b224a4326861320fa229c54b8da688c3118444788af099a367c6a8908f0c9a369a9ebd0a727ab360c6b98d91278352146d1479d84720b0c148879ca7774eec6a453bf899a4b929ddc655214e193c6c884091ae636842b584531b4617847e9816714aa1f943ee8d5110562b3c3018d9f0db64ee629e8b18a48b221c75e81591b3a221e4439244a71333ac75b8a171d294d769ae9114820740e4081939a910f0564443422b88a6022c2f084091fa6508c3ee86db04561f0a443cd49110e23449c48cb4986b30d428e53898caa19242a5815d1b06145c6d18d730f0a50446c852699b02145c6b848d18862152c561815d007e046489a8df922ee2342443c8871d7a05646ce8887910e49167f98d62a00743249a1488782b2221c6d04785806a458c3be87df248a1e12443d0030a96221c6c18d49196a2cfc59e82450a2e254c6b9803515223642443c15d0a9644d408c8c7d07ca07340b583d51b06352408c803f08a60b0c9269269167e1e0c14687b105ea08b411c904722ce221c6b94c998ace3262801d0031b41491625c9244a007477c0ae854b256e195c80193890866263c3578da6a713195c2a5861b0eda42dc230822f07fe17fc6d351df8a964e22847c52f23bd1cde32c8017211e123439b9216a76314bc4c4479da4e60bc4006879d0f59201e2298806993310242f08c991fb5201e2978806a74708bc560539982ba1ba688a84890dd14e5e20485e11fa632663f287dd10561f0ca9084b919311eae11c856b0f551b9e26384550dce414a61acc350a3501c635780708b7f15ac11c85bf08394e3e2638455111d01c611f856900e24f6c2e041858a7a1154263939b0a36061481c8540a3330a248cc802ca7130ffc89a5385ac860cdca2453738c6a12620c5cb9d0315049614781251c9d4d961468248a043054c810527781460692595c1531655201e2628806826f04dc72c479d8f3a49da9b1c04103be0b5459b84f4a42b105c6d04fbb82a63eea0c5c017007e062a4d7c167135d25ce3e792148d93269c382897283170ffc0e5815b0232062c36493dea69705b4a77511b82da446a877d0ef2865484e1559212a68f35449488e46a683294c79c533dabae4a8206dc1df01b5462e34b81be81b7036c1055175809a462a89ec1452279141e7d2850698ef36dc8d68c7683eb45d40fa520788f2566a902c5f726e52046408934683e701440f951bda5b2274a8c0c05126953e9e269844c977f0e0c89992208b870f5424c4387a61e05b47d3414b82fa170c8d7814b070e110cade48a58162006445246c582823372350c1df0c5b48149d943d98546427480f91bd230229441ec90228ae7317c9a0888e8aa718bc99e87c70c5a18ac36285530ae518be35086a30c5d0ac60b082b10df62efc9b280df2b11201e04585e1100e481a9aec489092206fa9aac04b203e460419285bca53320cc0a28e5e85a30b4494c52359d1215ac727474b8d4e1d2a439c13f02861d9c6a8458b87064884439858a8a8305842a0520182da480491a5351828239b29a2d2971ae94d0e88291b7215d4cee1a49470a66f41fc2465333891e5392994c5cb28054c9e449915492ab013c80f85930546077c4aa820e8db344743c4947725011b5e36b86d8a6470794142531fa366458298dc04f0b26407c17e9104a61b219c9935261aa3e568a918c22d24c145fe7738a291e851b6636c844ca09748c4825924c9f770c9c8bf4b2b864e2cac7dd9243268625ac1a75111847215a4888405980b2386262bc15b18ad1bbe7d181d08a9b1bbc2a69157891e4b7a127c041049e01fa26ec4dd24a5316e240853509ce455c4014c578232316a02ccf67265a1dbc7d28777106a1ec462b80591ecd4c1e14992d901253e9e7d3924ca60b) (ReplayFast.packedGroup 6 0x178414a927112c315849fa487bab66062c43d8961160e2c0c589851708a63c9401b823f234a4bc409f814502d62ac472a4b13ab662c4caf58d24962756cc6834b0796062c1c28b8b03160e140c792803708a608fc51491a525e204fc0a2816b15952c1ead98b072bd64ed469e8b1716264b62583d5b31a1a28a46874b03ab662cd467b49619ae648f4ad98cb490f708ac03c887b12c2145c79049619a1257ac697487b9dbe33e4402c03112c11e166848d31160e2c0c98345219e023b7c5fe8bf9237a33e20c5c22b0a421e1432a818b17da193c63881a51e863d0464e86571e8a14a42f082950ad248a493888291a3e2014357870110f532762948c9d1e8a3d242b486af0e021b7ca8b95430e61327608c854f2a712fb63278bec8317193c5f68c71034a3d0c3278037200e3d142f082950ad248a4938882d0ef2025c0a2818b209931c60d28ee697db2fb462580af14523d32625c1a51e9d2fb678080af1dd12f6e79f80af1ecd1e16290822b0caa1e12573cd271a56172c691481da0da545a3c2c81d0c9e1e12550c58f0926433a3c2cbdb0cae1e1477a803717d91e16af4878508ca263c3578ae71df51e163c2898f13121abc2948f728f0b2a843c28ae698171abc9bd4bdb8c9e151432b95e9154200dc5ed8bed9ef256747ba4bdba7962b9e5148f7c95433bd49e58efa903b013440e9511281a19e42b08ef11a423d9c2f0829524e120763278ef1103a3d924c5cd2f1a5a4ddc69a481d94523d9a290c0170456193c03c8521103a01e4045898b196a368c6c88d9f0bc210247c9498b910e15142da859b0866195c6d395c90a6a2a8240ec0791ae6114c0459511103a44046cf84bb1b4636442f08569081212043f4481d82321514a9c45218a4235cc40e88868b97172ca8b48878caa368240eccb5047e195c6d386af1b4615a440e95168f0b1abc29a937a8a430134a8881192b6610b445495ab0a3a195c43a93c327fa0d1c1fbc9cd07ee19d4231844c827b4aec09e85208b9741b452940ad9f4a3e840568ca7025511269ec9252845711243c2822b27fe136c4438ae71d2e262c75382790ede3e94926816b2756172c9c78ebe931700e45ed898b1d852f6e3ac8eac95cf4ffc74a80370c922f0a3c2c22b0b6a136c443952327fe3aba115c64909b6221c32a8ae70a9605749ff85b50f0a2f6c28b822b1e4d2f6e26d888708a6145c00b8f1d0fe61dbc7d2903702d64eac37495d88f0b00c4229808b12c610245ed82c322c61e143be878318161f7c41a88b10aa740ec23e84850aa52f6e2048053002e3b8c2f08a551c86498c3748ee095cf192446893ff15ce2e8e01b8af79a0e349c57f8afb260d08ae14a822a95e734145798af7260e346a224c4db110e11245d18ec117b63a5c5f4ceaf23aa3a9a5edd0a717af33b401889611d4d123674e8965006e12345e3cbdb17ae3b4c9838eaa891b3a744b2803717864754756829509192f0e5e38bc31d6e4c1c7524ba38c9e136c4438acd9d2e2ade7608a291d852a560d28eae8893136c443845302ba2a5455b8acd0062112459a89611e4a00c411f933525e205ac9c793ab2bb12cd601889611db9112659a85171746112479d4ba3a66a28a478e4b358062114c0458ef512c632644b08ee2959b2adc5668ba3166a341c5f68d24966b152c0ae803f023244d441c81cd0c9a0f940b5883b0dce126c4ea8479166a3cac78a903b0fca202479287338d5e3c8c380852f0e651b9e2a584c708aa41fc3734ba399ee152c0ae8119226a07341f2816b1dba0b0c92692cb1dce1df41468ba2959b2adc0ae8acd006e2fa46258c71162e2c4c9838d3c98e347543ce8d1a9897114c0458d0d1a0a343c2b5939697db47546894be98a96057408c9135039a0f940b5866f166b0b0c14792ca8cdf19bc7934aeba0a6487c32c4acd956e2b34573ccf50072248a566c54b0c3644d42008658956f152c0ae804d091e1db486990a7201244ec55b8acd0062258476e8f2515ce308c8da4ae794523c9a566c54b091e562485390d30ac2341c1ad8d26952b152c0ae84db110e114c1588acd07fe54e40e7810902d62a52158c54b05612b368ef8acd034a344a566c54b02ba429cafc90b707fe54e40e792ed20160c1254ac031180d20ee41d941901cd2a1e14a8770940f3afc0938ec693170d6c2b88bc717864c1a4b2ce9306b63a7a4b1cbed17d23b6c9838eec92c34a9c4a9492399e633fc5758ae7260d229e38088f6900f312c9838f5c8cdf0a542468f148a3b010c21688750cd2045a0b2cff300f104de9bf816503462e6c72991ff026e131c22a935c896f00cc02982372381123601d95068827014c209446189a6223a03cc0791b3910a62b0867880f3491423080791a91035e298866e80f310a406b8079196a262c01a91ab1b2110a69c780d781ae35221cbc53b096d035e1cb807901ae504496d8cb51b063644209d3a922c50e5e32a80d780f2035c96d8fc70efe41446d090df1969035e06b876d072e152499781df03463bfc4034397a65e077c0d18d9f02e214c45038eff0331040e21a9015215d035e00b8d8300f2068c06b810285fb013c24790d3040206fc25089d4837f03d409041038866013c0ef84a108ca013c081865714fa0bf40ef8297009e4414857841f13aa03d48fc410393e6452c22590d3083e13e41ce84fa81af)))) (q (q (ReplayFast.packedGroup 6 0x62c24681750a1e3a5c11585171d5e3a9c3238a068853548c757422b82ea08ac093850f1d2e00dc75e84530a2e2f0c2148ec28a2f1954246450f891a21c41158127031612340ba8ebd1d2e00dc28785e910f61a8c28b8eac8d47285c75345e99d7e3b0c01b8453052a33b402982af10d238f415d82168a1f50dc32a8ec30ac20d6c75344498812114c04585e1089112360938175159a3a5c760864f2bd63a9a0c5c1270456062c246850f0c92114c2f480370d462f0c39984290a423ab2399cbd117a63b2c9838ea88d4717a42da86a30e66114c2148eae8e67548c75b46a38b6a21fa2f4ce9517762edc74f8039260e01b4749450f824e35742468d6100f212040c5850f0c9235aa287c0290a1d12360c586490456049c0c5848d0bd21ccc351487b95ca2b84678930719d11cce32887331d8600dcace8ec68e6733bc5818eca8d4717a45dd8bb71d3e339c01893070caa3a4a2f4c651286e22a48f385610caa25942e585e906b63b0a2f4c037002e2f047568f2b0bc20a5436f906914ea1eda2e5cecb06b63aa2246c18b024e19246ae848d195a35ac50b850f8caa357a246cb3116661154a1b88a90af24c9a0c5c22b024e05d40c58e97091a193c2878be91d6a3aac290c6f10589143e7648eb123aa3aa2246ca95091910a624084dc831705d4093822b03163a5c5eb864f156d062e22a94370ac23a5c0c58ea706b657ac5ee8bd91da60c069209540831750dc21684550c9e119c80985430f7e57a475e8ec11d8658b476341759ac6049e115818b085214840ba850f0b96049c1809097060200e43248bf51dee2fc498343018586114c1808c2519ea00c4324896286030b0c2188651166a3bac5f78beb1dde423c722803f2b8a05fc18041279de217a43288f63006e186c02c81271ed517a67788037187e310c98386491e9d172e0ba85cb1ae5179ea538cb48b9701e46c88481005216fe3248da28a1f08ac0c584290a42143a26ec409006e178414a857109b916963288f2a8a1f05d46c18edd1e2a143c3248f268a1f00dc54d41758b9605d44028bec82eb172c0ba850f0b4a0a3caf582c51e8516962878ee7090240ec3ee8fa5249a05acae28b128a1f07dc77891d51ec907de7a695eb1dd105d603c8d91090235cc6cf84bb0a52368401d840908a6022c11c856b03ee10743f485bf0f561f742f385e90d46169430e87ed02ea143a2e5cd831e2a3c842e5848122b21f943f188091faa3c8c25d8529284a137c792813f028a1b6c1538e5507020edc1f284010e663caa290c429031608ac43d8c0d17fa2fe46388521294e425c01c86491245148629085171a411486324852098e30b0c2298ee7184b0a3c1578d1297f301e45fc8481294e32bc01d92db083241047e34bf997f235c2606c429031608ac6c18f151e42401c98e8e5497fb11542a2831695370a54a3f487b8852062c1158a9b10f52fb603c8bed17f200ec28b8481005232ec65e87ab0d5e19346604bed9ae212045f64bf98a2e32ca5f6cd711dea2e546574a9b9536401c589828f16362f9e8ea82c51ec92c6eaf58f4296273b9c723931d1de12a6e03c8d7327aa19346c884811b4200ec54d8da690f710a40c5822b10f52c1e41981451b8d21ee6c18f210b9619347958535200e3c540948e548cdf20ec7e580e48b9719bc76e4429831608ac229887b160e2c4c2e582c317ce10a41478bed17f212ec9da82af0ede3e94a9e85b1249a05ac3248ce3163a2c6c0268bfd22c12fe65f38871006e145c3c24bed851e0b0c22982af1a4510a65f68bf910e20b0c229842900a600c41578869051a0a4c727804d2542558c6078bfdabae19e25fcc8710a412fb66018cfb180200c498386491e0d2f9e161842b286e22a432885610d2e15e41ad8b3523ce010c0348f9d181e3034788908f0602393c0bf931e8b972c4c115818b10f62c1c00b85cb17ce3c8c79092d5006e21a46118e55009a4cf433c4be788563b7c7708cf317ce014c01888691c86013433c8a750849172ea1b88a923ce19442b084791e563b745f68bf90b963c9a5fccf31158b178414a8ac497db00dc7968c2b1e6e178414a86df20d2051453a8e589627062c43d8b07162627644024ba3855e34da402c2c308a6201414795eb055e3492402c80519ed2cd69da876f1f4a3f1c02890ac962f3bccaf58f6c962708ac0c5887b160e3c844ec845325aa2c4c7918edd006e341c792823f10d24bc43478e5502d604fc5584b139dba3c9c5148f24960f01e46b98b071626360c4388cb5142e368a589d4371152479c328856108f2360c6d38d9f1b460a444374b079ae6276491e8cb4954b1c04522443b801210ea4ecc043085a04648bb8085043e0d944ec4961a54e24a243dc18b045656cc43d86510c922c1c4b08aa5006e2e8c28b8f2b2b3a3c9a552c6492b66114c2148031154a0b0c8b182af0efa0a4c88e90072b2a393a552c54508aa192421586511dc63cac29a86df154910a6679892319fe00bc214835a92c32c1c22a85450c921944ad989611626145c2a284550ca219242158b071e56363c29a8aa5954a1b2c3df86fd0d26108a589c453196232f466085e1052245ac4118fa50fde16c49268843097230924b0c6490ca256cc6b78caf1af635fc8b1877d104a2584a8b4b078c9256cc03c8521006e1e1428b95b30c9200dc3c28f311607) (ReplayFast.packedGroup 6 0xabc34dcb0f16164c1a1e6c0ef002e3cb4615857a818f038405181a3248a00e41e680c70b174cb43bb876f106a141a063c3cd01c21784204858b00a6498c0638647a79e395a063c4530116057464c8c2f018e396a2c5c3cd01c2028c0d192450072178420487851a1a2bc42b388b10fba532c0638cd8879b028c0d1924501c203bc22983cd05860a4c4068ba2879b114c0458d0b1e5a3cd40ae8c98853703840d180a3024e03bc08b8647079a1784204808b05364fe43ee84170b16368214dc29b1b3d191e0d180a3024e0f3405181a3248a045c09380e10bc21024077820f0536191c2b388b10fba3f7ca658e548c8f028c0d192450b17083c792429b841e3c8a08bc0e10bc2068c051840901de022c0578655248a367c9fc87dd242903860ac80e081ff057c14d40e18346028c0708f450346028c09380e1022e03bc229869b0b1603fc323805300621b9c43487c50d9d03fe2c5869b01fe068c051812701c2045c07784530d4600c437386ef0ca21eac3e2c2c305260aba3d5c1a30146049c0708c1d1e56031c29792231ca51bbe61f8c43260e3c5a373cc49188e4c1c78c46a395ea345457c857a8d37195407f458b8346028c0708d9081ff17840d180a3024e038408b80ef01fe1a6c351864700a600c42c58f1910d21b3e9e78e528d47114c0458d95196636046cb84bb22c64a5461646478c8e341234dc0ff09b6068c051812705570ffc155865702b6540c193897b0d9e1bf4349869124c1199643188810f8d03fe0d180a301c2045c30d924501fe199432c81a301464b4409346659a2a162c78b40ff81fe028c0d1924501c2045c219865717b63d242a593b081ff028c0d19245024e038408b80ef0c363d2c68b854b0b163c6432b82971eb626cc07f411782b2068c05180e11e8a19840d180a3024e03846c881171e2919860d180a3024e095c90940ef82b203ba2a9c03908120b0c229808b22c630b43be87830fbe20d42a9841a8c57178431546479a3618b6a568b4c8b1700c461684d7989e201a17cc61b0d41062e146858a81df028c0d180e101de062c17c84d68b170424918457b8b1615ec91040ef8146068c0ac80ee8a0f114c28346238b9219822f3c03b0f5516c61489110880b013420245ab806e567206dc04b01b5029e22880a6829756340a5414f808227aa063c14f018d0d061a090bc8b433fa441d41d18cca07420f1c1e323c50b3e19b82ce880b559c504438ba8f61a6a067c669019d082e22985b081ff077c1ff838328661c4c2ff40ef81fe038411580ef0a8a115418b82e50c36082c107838b200e1a8498e8e748717186c172803903021a8402c420f80720d6c2b38c6318ce4c1a105c2e50c36045c3508f44822f0d6c5a68561045a315a077c22b079a005c11580ff01c2045c07795e70072186c105900709021024229808b08321f7479391731ca9082e0ef85450082193484e901f05463cac4f583dd11ae083c105861307161682077c0ef1e29045e00b80e1022e08aa0c0c11902ba1b9c575411781de4e6479040ff81c208ac08b80ff00f2179c6c840ff81fe2ce4abe85aa81ff11542a280410c36077c6c885ab0302134c95d813d003e530407f93c7005a018420286ee8b5701e40ef82e50c3616ac3168da28b571204229808b0b5613046a845ab8bc21024a4787e8822f038408b84d70caa360a26bc4332721045e00b80e10456045c1e6c25f2a29045e6c180ef84ae193c0208297268619a408b40e18456186c26b941101c203bc3239411009e077c25083cd0bd24ac42d586230062458c616877d223a274c7ba46239a4a0b0c229808b1a4634846938af709760d6c5a680090b721f122d5c5e90586114c2a590d3091e2a442b086a506b61acc61d8b1c879b005c2d585e9279e0f322d5c54b18462a42077d4110c3656cc4aa9007216e56cca0881e7079a16ac6928c6318ce3dd407789d28b5716ac57d8aff1a4244f4693829325b202521e6cd071e4239540a283cc8b5700c46164403898e4cda163c9ab11e2267a070c4d70456005c070424d8d961bf20e8c65d0cc6197c24992f4820750647f292f281c30744a08804f091a03841098657049a188c02781df0942186c2c085ab052e040c2b0931b08f2122c20f82c70e2e2b9c229840281eb03d403345a18a6a298228bc9d501fe03a20e8c48d2822013c30d829703be038408182130942195c2d081d1049a145c311c4650849145e14b804f0206114c30d841f09160b1c38b898b080726344c78987132612b43118c3a858f0d1c16491f0849b077c02784a128220a5c0708103049a27541ff811303be33f4033887701aa073c97695d107b627ca126c41f1f3227348f1811300ce03720e8c54b091e0574afc8a9113aa0d1c1ff81d0842703842ca931b08aa42dc44986570dfa540a070c1df052e013c88292f30426093424580d301be03840168067069a04048eb91f083a34bb40e74117a08a2cdc1ff825703be302427a8257058e0b24a7f8fa3022e100c23281d089af08ac30d941109ae145c323d5a512a9145e26b941100f2368c6d085e9279e145a2f4c42d0a1d145e2f084530116360c6a88cb522c60914260929c8a1f257401090ac89af4c6c043807909b60aac1ff950312f6195c36786fd0cba198c34992f4891b10b412b9386827b0604269813c8273135c09c422b824e)) (q (ReplayFast.packedGroup 6 0x128461d952b180e0aec0b68e7118c221f48f8464784a2043c043803108a616ecafe8c0702da39ba2ddc05f04a2043c043845318760aec8c942c9aa3a017a130c10f0a6e434202fc25100be043c043803108a6028c16482610b76191c325952323fe2f9460381a502da4e3c725464b84a2043c0438031018e114c0518c0702da383c9c78e688c8f192c2dd82c900be021c128845300da191c0b68e451452399a325c5bb04c20b2402f808704a216d4a9186530c963144734814124063d5c34dc1670dd1194e043805f0b6a548c2dd82c904a2114c323816d1cc1191e0188053206e47ec3be8141223a1fcc72245bb84c2094402f810f010e00c422994b484c30b24128805f010e170c32382610c9e16ea130c08700be00c40298251018e114c03682610cc247ec0b68e668c8f170c164825100be021c06384530b6a548c33086530c9e191a329c03100a6114c8fd816d1c8a398c2d586531cd9198604781472a95191e0878f4f2b2639a22e1c0c7042f028c10b45bb814657f4625421785320e049508153089625b4144801d042d0b2602f85bb0592094408780870062114c603816b02da4eac3278e748593017c2dd8251010e57f43278f66842f0a6405f92a1042e51a40a98381089613541648c2927e20a241a6926a8b7716ec32a808704a2017c0878a871de916ee043801704a2017c087803108a628a4afe91f70ee230eca958c070eca0a3415d816b02da44747d48f9f0122131c29e8455027e100c27d45af80d2372402f42fd80be372406380a30b5e3484a0881d113ae095400b80c50eda119417e45afa766017a270c1e90129017e2d7805f0b86138432a864f1a791386043825108a616ec29b84e12882195401b92810ede3e947d088470eea3f540a3864f1d1253447ae94251f2113860a394371152195423c86971dea48ecad6803725021dd47ea84e10972113422a864f1f21170e02f85c30caa017c69245c38caa021c2f0808f1dea4a4414a87771056288488045bb8caa3d922d7c655018e021c128805f2a4629547a18d25014610b4ad796172c21017e327805f0b8509862f08a291dd21e2c722405f810e16bc02680170b6a021c12884530c36429ca1b88a9085a496c8b795ab0cd2156c0669177010a020402f826100a20d8477b8f67006e051c8fd816b02da284473a40cd915216d406693c900f616ea02fc08704a228a42f080c7010a020480a805f139a118c7788657089a1e2c2a884d31c8d170e0518087034a3d142da917f010d16ee21685b5125235e49bc45af9a4e28a467b4251818e09442d780a3010e548c75a808f2a3a08aa2d7c64f0b5e16d4043805300d2023c051822b00960944063845303be4ecc116825520f21a3c0df8763027e3e9442882bb22960c9c91085f92002039a2d7c0a3018e021c047822b1b9233b2128c5bb010e023c051822b04a2031c0348ebd0b5e4ecc78d8e3c8b77021c04780a30456005c0638bcf15dd09460638ced010e023c05182510455021e9bf808681eb44cc88b4087810e028c03c80f50aa651bc6c845afa0ae4424230c34d0676048207ac461010e154c05180790a6e043c0278069018e16bc14d951303be03d47e645af810e114c05180790aa6043c29b82ad1aa1154e0638d6288c3021c1e6c453014601e4115810f0a6e0ab46a894d112b10ab60a19200853723a423288ee810f0a6c2a98461079a021c05182ad00f222242c5d34f1955154e14d951d05360ab423080a300f2021c65e8cbb0ace105c3f2882b2a2e195c66044619b920a6a1e6c29b055a031c6e48cac860b15c4a8b40ad9f424d7c056429ba6fe021c327829a85f31154230429b814601e4240822b1112368c6b9844909724a846a84087810e0ab414d8dc919650a6e04382ad196a09460258257115210b404295cf01be44fa0f1cf0b2366490a043c655010d077622a8892810f021c9bf8d90810f021c9bf8cb482eb11542d74117995603860a1816d29c646c200fc6690ab6007c8a19632810f22a421694370c9e1a5cad6804d010e45bc334855b05320384a19952503c6098464a825081c30c1478540c7818e03840d180a3022d049e8c8916c818f031c051861b01c21a8406381a30146555c0ba4117811e049c17c80c681df16ec49440e18c9e031e0ac80e101de068c051812703ce031c08b83cd09020a6c0ee85290aa6529c33993cf19c5154e1e680ef01c2068c051812703ce031c08b829b03ba14a424085530ce64f3c72e455381c249dc14d43cd81c2068c051812703ce031c08b9245034a0f3401c8af718d6154a1e6c0a3034a3c9a0eec0a31a72323c2a981a51e6d045e06381a30146049c070841501de045c26d848105363dbc294867303b90a6e0638da2822f198406381a30146049c07080ef0c3649147938039008201646368c6f0a96077c08c815d0f4644d42e181cc818f068c051812701c21024077808b0bc20a6c08b80c7079a00e42c593f90ede1f7499692651a0d162e01c858b294e1a6a2c5c5e108a656c49e78e58879b03840d180a3024e0a6c08b80c70902178420480ef08a6022c1e684bb0a524fe493c87dd0dbe105c9328cc10ca232ea1e6ccb9294e361a063c0e10346028c9228039018e0f342c580e1018e0f342f084091a0e014c9318647002e308c2bd43cd8146068c922803901de114c1e682c30526) (q (ReplayFast.packedGroup 6 0xc7e2298171119a589a06bc05f0c36028c350804d281a0c7ca1b88a90afa11e420984b7167a2cfc8aa81dd1b3e589c3c188090c9a035c6d344b7a4762c5caf5845517e62fdc1804413863e22a423c804d281a368477a923b051e2c5c837845519110c7e026940d0825045e9ca811684334ce469841178152021c02f80c7022e16ec7a28219014618b403c4219814601e410c8f4f1dda3ff401b828f249a1df488e8a55273e025a10cc0a300f20b0c22992d706b62d340d3862b043216e477a803709ad086605180790b862d3422982c325ae069c31582190b4608b41ad8561096e16d421885dd063e005c32891bf02ce028c52a86e91c1e066496589e307da4d422e1c6ef006e3ba20d3c831106e20d488e87b32556069c04a45bb8152045c6c880a9022e3d1414982c308a64ef43bb88350c5e30e496c44b7996633d401b8af2822f021c051811700f2161c2b0835b096e021c6934587a1a650dc69044b7a14e3d9a08bc11703a212dca1b85610b0222a423c848b0a6e017c063861b0146077c283829f27660e0cab191ef2266177c637845306b6038459744b7822e504402f80c70883013414f93b324420e0c71d844115061604899852322aa030419e4117822e12dca1b88a9091615842c38da322de19dc334847924762c5c22a918b09725364837458786b635cc3ce8da0896f045c29b80c7096e50dc2bc88a90916124c23c8537018e028c2838da32476161c2d7c16d236248e49264587975a2ebc74281dd2271141e05f8153070225b4b1f834d068e30a225bc8a908f2114c2f080e1286e15841ad88a9091612dc6a68b2d165e0a4489c922903ba208c6a987ef0a0d12dea1b856106b622a424580a302a651a44b68b3f2271045e08b8413810e201465a4117818e14dc26d804d010e114c2158679084a158423c8413022e32f467f8ce3051e446a08bc4530bc20d6c08b4413a542134c12840a98152021c02f86f526723412054c05f01523c5417e805f214e3c82054c05f1b0602a402f861b01461a8402f845308263b6c01b92810ede17c47d28fa1108e394c25b8f190aa711547d344b78eea42543b787ed028e14dc0b890ed2475104e02f82fd0607308409b8c232c2904de454847924763c8a054c05f010e028c0548079026e3c5402f8c2105fa429ca1b88a9184e16041c1915485fb017c0438d06826f308409b8f1d1db63c5c948876f14aa394c0a087d10d363c6209bc1370eda3c82054c0a9018b017c6c140a980be021c05482fd018a3c9c0e88c210bc21e2c66c8b9b286e22a42c0848b119d0bf69e780a8849311548c540a9810e017c0548f15026f10b42158d0f19e628a468640a980be02a409b80c59e3a03147294137809a109c2128479091648ec09b81dd1e4e30842f0878b1736390c89c8a291cb504de79b8e59018b17843c540a980be3c540268427084a11e491d94d118423b8479b8c2b145229d479a4087826e021c12480c500be031c05182fd011e491493287dd0fce3e94131805308a602a415d901f1d263f3c3248eaa85fb04dc02f82490c36028c350822a826f031402994310eca1f7c88e803508a6043c603816d02d647fca3784130492017c05182fd00f20ae409b42fd8ee24a8c458903b051a04fc2b08479217e3cb48428e568493092417e8087818a031c22980a30586529c043924485fb031c124805f1d4d0ab60ef8fc902aa20f477f429789b620cc9e787b68493031402994310eca1f7c88e803508a6043c603816d02d6098c8ff946f0826017c124813727564a1479641378146017c062841328de00d4229810f180e05b46108415026e395a124c0350812028c03c92a3210204fc1468acb04923f4c73d8302818b0bf40638297055a03141548d6085fb031c14b805f055a3a940628d6100d242949c442ad8dea0a5c0628552852f0a5c8528586852f0ab408784b70b0e0bf40628453052e3ba4ac98bb8855b0ab42c3c2fd021e031402f92691b02458c3bf9051295a01ca156c2fd021e031402f8453052e3c5c29b82ad1042394a292c45519190f3602f8f2085fb1bd408780c500d2017c06380a300f214dc17e94110536544c7ff93b285fb03141e642978146059626d8164818b017c06380a3011e00c4062829704560bf47528bc3185a254c75a822d0b0e325a17ec08f014608ac8d582fc852f031402f803108a6043ca958c3b180e0b0c0b5816d052e4eac72942978062114c603816b18760b0c14b805f271e3c8a14bc05f27fe186c14b84c70a7a11542928736852f017c79140c580be031c22982970b5e031475245af811e028c115806900be186ca08895505fb023c051822b282200c402f80c7178e30b475342978062017c229810f2bfa47dca958c3b180e1d94161816d223a3c5c7968e5708aa134caa08f310fe64f3c76f42518ca215444c485310a7614dc7c140c58586021e37882ae80bf0bf42d780c504a2017c04380a32bce16d421982970b6a195c68f89b326e90bf602f8251018a16bc04395232a3a3462128c05f018a16bc98d8d2700be03142d7808704a2031c2f082fd0f16170c56f82c98706077c02780172766488417b82550b0200840df915506790316128810f010e00c402f84530146031461d8c07057605b480f81a50b763982062c2c900be077c128810f010e00c42d784530146005c0278647018a) (ReplayFast.packedGroup 6 0x35e818809480ef0114afe8d3a803f035c00f813b00ee372478a40778c8a50dc21690a7282207447908581002e02fc0a3910902a63fac7f386a9185e279403b82088277007c06b813b02a3191478a413b88ae00fc00b80bf0c8a50dc45490a70926122c09d8edf184e4a4444890c30ede3cb42268fa5236647f40288b74827722a42498479286e10b4322803f017e028c0a3923b02a64abc09288752b56087c35e85570aa6279479a4125892615e4283401f81ae011400f81251b923c7a092c017286e16040928c371fd50496a0894370b0207442168257010a573c06691751936078a00fc0d7008a3d1c00b80451152429c23c801f1dca3ccc14a8c1120dd007e2169437007e195400f887481af085c09280d702763414afe8a551e2d04ee320844081af049410b8a5501ae3b7c02c8d0881af57f467980d72521049602282171a222954afe8f3281c30b347d440d7abfa2284063c59f1a450316029803121f24a4452a8ee881534a4468092831e05021e1468b2a80f305b436c8795269500460a38fa1006e05b49b78011036a08140fc405f8fe6447c3d34059821e2a1a022c045014601e4922808f0456017c30d86a1008a028c03c9245011e08ac043805f018e02a402c80c501ae3abc1078ec281af035c13c8ec3179a2f2c96c40d797922f142bd40c59d6200e439940a9815250dc85385610b9502a66748cf106b615842c34079808a021c0638ced26720114051822b00be186c35080c7008a016403c8e3d1ac613043788145012a1dbc1058ec280f3011405193cf04550166063805f1d4e011602282a90152016405180d700f20e1c022805f0c36031435086491c8e475473940d781ae016429b80a9090216bc6a880c5808a017c30d80a3015b054c045c5f1054e0e047e188831561016602280a900be028c17e805900f2031402f8c21008a02a420a80c708a6186c05182a70d42022c37d81670dd2317c326864920fa0664a2f8f2b0e2224140a08e591cb605c438086af1415022e2f88e5701161edc0b6930f08aa1dbc22684b90159031601f8415017e054c9578153017e30841538a5507024a847e18ab1184e089c21793008117395cb068f2c80b302a42408537008a017c229805901ae353c0a1816d098246c43fc82a70159016606280a92582051c3ba8fd51822438a022c0a300b2023c0b280590116021c10c804526720162022c0590116021c0228537015212042d7882119c5016605480450146016426d8079011603849e783871ce9038605480450146016426d8079070e022c73a93ab017e05ac926877d223a0494973405981c202a402280a300f200e430d8058822f29341da40e1808a14dc05484810b5e022c73a80e10152120429b80450586105406380a302a625b405f803f25420e0426984d526024fc408a8a4d033e0d1c1ef895f12b640b42a880df0dc9038604580a9010e32f4a808d308117028c045808f02ca038404580a9008a021c99c81172096429467c411782d605b40b88cdf250a34b2070c08b015201142f0808708a614dc24080e100524ce4852882119ad022e05480450bc20b0c22980a30116136c03c8039151e0d6c1498b4d20e2069c3bb856d0c56210c3d8933f0d82512c40f40a1932e11944c2408b8152011430d80a3011601e401c8058811702a402285e108a614dc24080e100520284045862d1aa1022e6a68b93172e022a050c0a9008a045c24080290142105409d8fbb0972134c105876f2582367a09dd4d11aee300c600808a822f12ec94940a18152021c02f80a3014201e401c8784814302a42f08045010e114c29b848101c202846558adb15ba022a050c04529a202a42408029279e021c657831f19f5022e01c9306808b045c7f9805f0152045c02280871a1e418c798888902a23972022c117011e028c0b280a9008a12041e64045822e4ce408b808b08aa01142f0805f010e114c684853701c233640a880bf09a6028409d827b0899022e04780a30116059409f80a9010e017c8318d0b1a1212ec24084491949022e04780a302ca02a402f84470116114c02f80a90bc2102404393391a1648fc6844117822e017c793411783ee017c610811702ae04fc37444d786c2443a0abc1f7022e028c26d807902ae12de23c88b282af1f6c0544117814607dc26d807901521784204805f08a6022c08b813f0282055c25b8571052a4a4494787770ede11e441587c30c1212e4a26415780be031c05181571ca9045e05181f709b601e405485e1022e102402f80c708a6022c951876f0f8612e42d1847925ca135a2d1c0a903ee028c26d87db00f1135e791960d1ca912de770960d14aa390a0fbc05f1b06045c02f80c701ae3cc40fb8f2d096e53443db44b780be02a48fa8f2f0826097c9d944138eb23b7a0fbc05f01521784b068e5725424f3c25c8edf2bee176a08bc08700be32c4043805f015200e457b40d7aa0202a608b82a9022e017c30d80a30d4202a408b80d70826135c051807903ee12dc9c78f4089af021c26b95a52356348226bc0a300f2135c85394371152122c2d1845518b23174b2545a3962e589cb018ef089af028c4028078896f028c06b80790152589c3be911d276a3b9a06bc11700be186c05186a10152045c06b84131b2202a458d8ee68827192408b431f828e14dc0b8962724760c7c3c090952439)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22a423c8bad175e505408284b91c9e0a3c3e0420585261cec83741f78142031426d801102ca368c320864303ee05b40928da683ef2cb45978d551ab604141f686df0b6235320b2c8a10409028606280110142051c4198f45028e20cca7e86431e9105462fb90f306260412050c0c5014236444448d50822f493c6c840a1a9a203146c88153017e00fc29b84db01461204050961925420e04283930127e20ca43498115022d04960a190ff0ff64242062c011024a03146ce8f670526495c69040c5818a004405181250c8229740b3848f222a06640a880f31cea082466e4151814606641728cb51b42121c0a882452a263ffc4854125818a429c7b38011018a0494454842d214e059432084570c865064233852714f605b40a092c90eea3dac84a909883c7115c0d3846682cb429c6ce41259152122ca1b8697085a429c17280a3017e054c4b68125255e1af4a348153017e115c23385270c861efc2a8952f210622443d282571915031600881f703c603141ad8d311b5a39040b2435b870e0d6c547877320a24c44690435b996e00d4988925f0eca52446ba40c59ece0d6c6c98d15279e03121adc35b0eb20a4c92b90432a9e33e21c3cd93041234521adccb7006a4c4492f87651aea1f7c36a89e883c700440b38157070e0f340f183ad06b50f3605181991c1e23e46c881411cc10eb60f1829324ae348cb068cdc870f1904219932e86b7055c0b384571862028c0cc80f31d0a47fc67141f783ee3d9c6d18f4502ae115c6188e752c1a3dba0fbc1f71e7e07dc6ce8c5918ba041498241f788ae07dc61886410a6200441ad82931eda20347a0435b8a7614c43218db883ef307c0fb431f88ca246a0fbc64102ae028c0cc81f702da0bf20fbc011014607dc0cc82fd92360b3623289168423126c07d883883ef05c40fb8e0e83c35044220407b817e01347f58327221216040f0807b04210b260b6874f12350b0e1d783a9123a07bc48842a1807e04741b9807e84af2e7c2898a7e845714ec14d42278a76446210cc53d098e43349cd4217967a2cfc899420fa12a4caa104c29324ad07de6a98e85283a3a0a008c0111fe607da0f1ccb523fe367a0a8c10f11b500460f18f210022078c6c1933902a200440f18d8328de22244108cd883c700440a881e30411082e6cf8a531b4d0826104937f008a36b46d78cb700a650c43b287df1fa64d12104d37f28de011465f888908e632aa102c457034e57920fcd06d249105460fb81510dea3c520fbc1510022360a0f1c0111f7201143228da4810f0134215808682a30044322937f01c301146d2401180223c9c0088645008a3dea054cce32bfa39f2043c6792bf6109202ccf671a4e4a1c7b740118022038402c814123ea3c9402286411e510166008805901c202a414e804503c60544043815717360412043c29d186e397c79e84cd010e20320f1c64101c207460228f2882a31d6476e40a98152050498787751faa48cc79040a98152105472a8f212582167c79184d31f7502a679080a91db90166008804500b2050498791f50ee6414407093111a22190468640598022016422b815124ee17dc4568899099a39648ff8cd882af115c62a4151802200e407081512a023424029810f28621d940b287710fbe04fc9b24151882651bc240928f19e5038693b80108153120494740598022011402c92771cbe34442668053286247fc3b2914d0a7a3ce202cc04524ee3444a378f32802302a40088150803f344c09b85371e7d0046054801f0022016432288a9286e429c07085811e4211e400b923b1e46308c4d6915481c322a423c86451e4214dc0a084c105423b7202cc645173622a423c94370d2e005c22b90a70916395c3db90c30a6e48ec2268e59097213443e09133052a390a008c0a9003e004424780590282059407092971a0d03860a08165028233dc948876f0fa242cc69140599caa4a5c66e810f006205943b8952b027e0a3414a911501c1004605480590282004494b8156834f190c2a8415782ae059468441578a6e04dc6834011828200440b28d20826f050408780311e1a4d2a008c16d0282013429b84c10db201e43ca810f026e33dc6928037052a4a442b493210eee1dbc36f86e10f42004209bc42b19ee109414a83ac80b302a400f8137252e016209bccd92bfa395a02cc13719be01647244137abfa3372054c01f015203360228f46815302a44549437002e0114853848b02ae03340a081a7186e3ccc89981dd026d069e2168257010a45d448040cda82210b472f8e8b1f56095c01180cd0109055e05490a7115211e402281571cbe1edc7998ee50a6e13041504157a14e22a423c842d286e010c02280a30caa56ac43a855b02ae05b4b08845508ce149c0d381092a6a02120d3c16d028201e406b82951e05055e0228e511cfe0a5491d906f1d0e12e446140a981520114247813b11663dc209dc0450a6239dc694810f241502a605480451cbe344409d8f328153011405481571cfe34cc0cfc14102cb00c4904809082af01140ab9283164a0b220abc5370ede1dcc3ba8fa120a23f540ab807929a646c408480b908f20cf20abc045280a3392054c04501521dd47ea877320a23da402680450a6e051c0ab816500f2043c6944165808a339472887a71d15055e2158651084a11e48d892491d2104ee087853700f1) (ReplayFast.packedGroup 6 0x440388079008a04ec7b8407980220382038c071009a00047df80a900e200045508011003e011403c94372b4a22a423c848b0186029422a864d018a05b406380ab06061b64260879520de42441478f12818f01145a88b4f2c2903165d88bb30bd9030e32780008153429c038c001055201c2050c10f0a6e1da2038c01f00220284000938f00e10286066804500f202844198f68814301146ac88891b5d01c600082a90002007c008804500e2028c0cc80a1008a01c416640a18c9a028429d891a814302a46e240778186113200fc0010572007a015c0451a51007e00f80010a4a011400880a114aa038403b84511a5200ac7b44077808a01da050c001003e149405040ab990a321cb0a40a18142007c00880a5808a22a423c8312814356e400fc0110002007c05282f9008a02840558f511eb24a1c68e40ab808a02aca3791ff1f0102ae0228d3b255234ca052c001271e0114008801f1e8e011469491ff1ee102860228cbf1b3247fc6db401f803e004407080cd00220114a808f68803f133400080a3003e111405f81551f924eac01f924308aa4b94511945309120d3408080e306220e4ca1c401f899a223c00040118c7e00069ca8001003e0314128804500f2004405580a50a6e028406381371a51031e29b80451d1a3394a7e810f24063a4447785431d0d028629b80451b82356465f816d021e480c09280a111dd029602280a48157031400f80451ed214dc0228011003e03141288f6901c239dc02284c1025203347bd88a9052641ca050cdb70a86371203cc0790286051c6ac4079a45a36ba000c00104a2031400f8011008a028c050930b27ca01e429b80a59b5e34cc0fb925680f3011405280791d1a35641048ce4814b035c06340a180020944062801f0022011408a80ab01b222a405280f302da01e429b89171f1636bc0fb8f51086220347c3407982da04fc281810905ca246c03c854307ca0e3c1d381c926c2244c48e83bd07ae1b0c1e380a1123d03ce73f8d592a0239aa03cc91b122a150c1f68dc51d2201e47c740a58002045405580d911520944062801f002201140518197077a0f8c1ea83db014a14ec29b8f8b1b5e07dc7c78f51101a19447c340ab84a2031400f8011008a02ac06b8e7f0a6e031a06bc16d01e623e40a18dae818f3a3473f8d59028e53f448185431d2102ae12880c5003e004402280a3032e0ef41f183d507b6029429d85371b5e39fc0a089090e0a23f2052c503014a0fb40d386c8814b25c44c186c710bd02863e7870880030944062801f00220b9402280a3033201c406380012616544c48d82e30aa2243c38d82bf0e7a247c382891306b6243417488b912290006022801f018a031c12880710212028409f80d9036622a40008045003e0314063825100e2028c0cc80111236246406b855080031e4c7d28795223a02ac052845100023a1c7c095951b6d035e02280d7121a07dc1748481122a0b2473540d787460e641d789151226247416187c906f5032e0a380d68143047408a8045003e0314063825100e2028c0cc801105ca23e448d830f0142154414580cb06fa09d413e961f121a4d6c14885a681971c6c08e8115007e244c382891f0d3e1d2c3a080cb07690a2e051819900e21c6c050890f057e0a2c2d38291121a0d6c48987050e7a247a1adc81307260e6c1c6891f1222247448a81ef2ade2aaa145c29f21622434b10837d03ee050c98942519042054c05f801f00220b94051825125420e0422593f106b640b41458507003a47721adc3df2c620d2417142fd817e054c957896d0702141c9f8866903ca40b41ef84d684a3534405182512616054ca2993a484a3534417e80c5003e004417280451152031c06f842d02a6094432c89890e9e1d1c94642fd818a007c17e94d108f20114189c0e11ed248ec7b842fda9a2054c062801f008a028c06390050972038412b80cd028e51442408fd70f8218047bd4257808a3da20fbcf8b052636ba0d3c5431efd01de03b8f8082e310b447440c78a6214dc7c040c59fe6007c0518a55018a0664022807102ce05c407980c71d0d05c66db80c78a620bf2062c16711664ee424486f3098e14f422a8c350432472481c40a99d223e54b068f60814337040a08e8c80e305b40b88e8680b314ec29b8d34803f4e5400880c509b614dc050801f028e01643218071114202a40b681370db20c4c6a14071a9fa57f46954059828e136c00895fd00b20a4c0638094803f004417280a1003e190406285370c8657a40388cbd1b76370c08782450d5e069c4c7407180220b94050801f018a07dc32186411142095c029835b07da01c47d787950f32424c40490ff2c765292038c10f09b6050c71f81e100e235321adc10f0a6e1da46ad4257995633040b6812483ef004417286410a6e136c0f18da1196a043c12281a78536544c7ff938c803f028406281f7034e136ca688257003e57f466d42578a6e51bc0948cdc834f03140fb81470142069c12b8d1b255234e212bd46f24063d5a0d3c0c503ee051c0508011052602542cf81a704ae3994a378ce084af14dc09b81291a2d069e0fb80c5028e14dc26d8153034e240a0fbc0a103ee0312102d51f051107de6c8946f1969059623289028143031429b84db00220284454847903ee051c0b282050c86095c0b686d91efa0c4e3ca909084af)) (q (ReplayFast.packedGroup 6 0x152c05492b116022a42079c0a10c8a004407981371e4a00c4029886900be39546498edc826f3c940008f210a96190c79595e902531abc29789a281e7341c00086431e56115ca1b88a90152158423c8f210dbe294c400882b0c160a5461181511db902863208d9f1b42004432280a10252190c6c1852901e609ac65a8da70d5e2584af4937a81e7004405086430a52136c22b81031b4e1b7c357937b01e504a6050852909b6004432280a3286e22a4321856108f2360c09286df14a621bc4008291101235cc21693c302522d2c0a841298d5e1cc439a862310b104963218da681e7040c88b8aad0b2a0932061c29111450286320801108ae191400080a1168e2d146d98da91b0e152c0548cb9048a505432184c90936123c54895e904d628da054c42d217502860088001014232d46ce801108ae1914000854b0c86360c869848f02ba40246d384ff0a5e02a4953826b125d02a626482168143115c21690bb1b3900460088f450022028400085450c8619040548f3f1e863d2429a80c28153000405480a18c8200447a28645014200440798f431e2a029c68940f3802203cc79f81291eaa190c7ad85350dbe0492094c6431e921b7c2948f43024b1abc9e28465015503ce00084570a9642ec321815d023200fc10885a101e63d547ad86af279a2672079cf4314da3d22062d2a720f1030e36f86af015726949f189a281433644008c0010142014c00880c3018a049409480f301561f9ca99412998da4e62092c0a10022030c062878705260b1460f86411ec903ce0798765200e45a4727931d1e01031606180a3014200440d28f2701460694000875901ae04a405580c481af005c9cc40c5960e3b7a061c0a10022049406280d7026e5364061413781ae3dbc09b877d223a53648404137a606500c0b593ab1ce9035e01a800101ae030c055815b0fce4d9206bc0010a96190406b40c5806a00043ac8293265a410c162876f08f23e940628ef31de24c0c2a5928b1c8d031601a932d0ee641448d3822d0526410c3b8876f1f4a04248e9856108f20b1400080c51ec6012c98191471cdd031632080c4824b028c0d28f270eb2049476e41298fce4994790412581561f9c7ed86411e4903ce88e87df21024994ae640d7806a0004025815d01ae1f9c81d847909f613249b287710212039407380bd0b05035e01a877904c642048d3818b10c90316000854b00964c240ae8839086a031407240ab806a014c3bc8263210201bc0ef828d0dd5004605080ab0022368c92f8d728023368c00087871b422cf459f8010818b02f497b40a18142031406b8641014606949668f2681af0314320859b01ae541400080af007222c43f38779265a190c79580392a0a22c43f38779265a00040578edd1e4a577414a86df0429035ea828001015e00e432180a911621f9c3bc932d1e4a000401c950508ae42ec45887e70ef24cb42a59505116202bc79586af0fce1de401c8edd1e460a542978097157604fc44b8fe92a1903166d186410156190c54e8da11ae6369c7e982390f9902ae3228d828143028469380a1018a02aa063c6df0a6a2d22062c0c5052620343208d24818b00040578d0681870b147b340ab814232d2008c04b21d60042050c0010146077c02080a1023217dc2a5815d02ae44d40e6889907a21262054c185098e18c2050c1190096056c8758327201e562c0738ba500424af4349824f07ea515c0e5407182b64ab2008c1df053e4e7416d400180020114762863f00221bd4050401fa6f62ab2008c011000201c2008c0011d86000400f801100be3a5c000801f014e4a5c75340a78062274c1229170803f0004676863f2672000400f80718c823b0200fc0a900e20284a1b85610c8a0004055801f1d2e358c76194d9006e4cb43bb882b0c86029a055cd651d963aa474c86f104724a4493787770bca20ac3d0875b0c16001c11e85c10d5e1a0a054c0a1000250447608071014222a4a1b86970b02000421680170c8641f40f1898f14b21abc5f1401f8c8a007a053cec322f63b1a052d62b1c7902860008eaf0c7e029c05087a90152429400f8001014a014c8a28e9681531ea403880011d5233bc765925f214a3a62050c001014202a40618481018a357c75680ab251e3a4a062c0c300020312054c0012a46358a050c0a700e2000432280a9090202845ca8d5f01564cd474940a1814232b2055c001052e357a053d339014e000405180ab003e030c062c5210021030e03880011d7902ae0d286411ad1029e0388001014e02a405580c3082e1f9c3bc82791ac5030e0008d6b13a20b12055c0a7003d02a67548d651d961bc440640a78002028c0d28d6280e33fcc038804500023b12038cc1f0c7e01c432286410022029400080a71d563b3c76989d30ede3e940ab9328814f00440388645014a014c00081571c7a3a9c12290790eca1d8c88e8fa513a64c0c76840a5800233b2050cceb19e250746744071a14e01c203cc4cd089901c631f864108ae30c400886450002055c0388ea517923adc75a8eb302a23a5494883cf0ede00347d280a680e300443228001003e1bc48918e9d00e2159c5ee8bd9020901c60008ec2803f000475340119ac6000600082a9003e0044038807901420294022819f1a5102960228e7f2bfa3392050c0451ab232fc0508dae80f33fcc000938f003e) (q (ReplayFast.packedGroup 6 0x44740009595276a1a3c728813f011500060228011014e000409290b71ed1049604380cd00a60114008802b014e21c4018805f01c24a9c03787631f4a00047b48f712bf246b473b40e1808e053a066c011008a34a401580a710e2000421688a92b66046432693fd2bd205c4054c385130d029e00880451e8e02a406680a700a600ac0088045014620cc09f8145008e1a8407091bb01163942070c0a3008a004401580cd015220cc023813f09b6022c0cb40cd805600440008045019a02a4053805300220004022804700be05646be91451b1902a605380a9008e017c0298011008a053c8dd8ef8815300ac0088001008a02a4066d5571b3102a602f80a700a600ac0088001008a00d405481591b5e35f46c68237234e1d8c9c78fa51b6e58a463b40a980560044000804502b20ac46d740a7802201146948011008a3d1c04380a7008e017c24080a920761f9c3bc93b5029d02a600880451df1029e00880451ed2011c01f80010232017c01580110146152c0ae88d1030244d40e683d519aa4dcc62f408780020564070405f8056004405186a1008f193c015c125002201147bd80cd0022000402280e10056017c22a85450ca2195400b8047006204f405380a90526274c3b78fa5009a19e42b09271086e40dc0b594c103ba021a054cf331e5602a472f40a780be00042a0800100be1514066801708aa100a023c0cd0056000402f85450caa194422a80e1008e00440228d451a2242dc09e81511a65017e066802b28220384008804502e6014c32a804d0cf216242bc814f13a61dbc7d2816d02d6017c0088001008a4c0c73b8c7318ea4c7a02fd1bb1e1100ae02380e100be0044022802b1eee004402280a71e51017e07080cd00220004022813708aa151432b813d030a00c485b805f1f0e3a2c0548f9680bf00040708031002211542a28657027a011402f818b1cee02a47bf418b819a000485b80470022011405182131e0506160088001026e115406685450cae04f40708047008a34fc6a286af216e57a4699904d0a6a056c4fb413781c20334008804502e606147b88045002200c40298001026e21a40c58c9b225a3a2a0c5c053006221a4022801100be31d473b90571df1061606680e102e601140008011009a028c2a5848f02ba57e410891572512195c9f388450cde1acc1ff8771039e17fc14682952ba2406c7894173808e00aa0b6c011008a500c7b84047800203340239437085a04642e78084808f011c00080cd085a143c4ec40478002033400b842d091a011c08c90ef0a390336066812582b20002066c12500220332092c011008a3dec070818b01c2004402281251e8e00440228f7b000205740228011014606942a581850526410c23c9115251600ac0b68f70824b00440228f47000203840928011014606942a5913511a21d2432c4125808a00447a38011008a3dec070812502e6062e008804503160004057814e832f4a647994173800205cc0b08b1882e700040578173289e004405192df02ba0464468803f226a12446fc81cd0cb20fe40d08499069a2a8a0c5c293058a3da20c2c0a3008a00440d28f2882e701140088001289e05cc26394fb05263ca20b9c04500220004015816d1e720a4c24b416d802201140a78293049605cc73b414f80220742015c011005504960088001008a152c2a2854f08ca038409280a3008a00440d281371ef6120401c9159002201143f187e71faa1de499693411e5504de008825681c3004407041259ea23d14af68f6081573ffc4be40a19b5615ac6ba40678d2611b2008c63f0002056432080ab1eea04dc0508011024a00c402980670c8202ac450824520f21d9488e8e752b2a3d9a09bc6410156191479341258c8202ac6d140118022019c00086412b66349c055c067114219140508125029e00c432180ab026e3d944e9877320a21ddc415829300a645a477a8f79291e45ea09bc1371e5502ae0338001014204940a786430c8a15140538f2b0d5e02ac790414f80ce028400880012b66191445081251a0e053c69081518526413436f8535012a1ddc3ba882b1faa454c8b5414f800256cc3218d2a824b368409280670002151405086430d5e3674055c6df0a6a02aa09dc92f126a12bc25484b5125624b482d88dc826f396c0548f2e81e72afc4fb83af14dd03be33190c08153051436f89a881430044859806780ce3dbc32080a100ce02a432280ef1eea000401884511e4e09142fb877b25e20aec8d040ef9eea00c42288f271cea09149d740a980ce368a050c64100ce191422b8011000202a469340678c82028432280671e4603bc0538f6c81df019c691801108ae191400080a98bd202a2033c0a10002028c22880f30526019c4e980a7055e1dbc15d8fa5280605ac97585f70b8d019e008864508ae000403380ef01523492077c0010bd23492033c0110c8a02840798457000204dc03380a919ee4ed41e790770ede075415d953d210e0e0466e40678002028c0778afd160217dc87582f726b20b5c03340ef8526190c0a780ee826f004432280a101e604dc00084570152190c67b8d2b276a15a411c86af239e1dda054c043085a02a4ad58875023242b4042806104d211341b294f30ce904de079801101420a4c3218103026e3484077c04f286e10b41108941131e263410380ee826f013c22b80010146) (ReplayFast.packedGroup 6 0x46f245a7800238022d1c0011989167e0008b648b1b00045b44587800238822c1c0011b9915e60008dca8adb00046e745678002374a2adc0011ba1155e0008e048a8300045be45258002352228ec00116dd144e0008cc68a1f00045b8450780022dca26bc0011bd513560008cc889a3000456c4499800237b224bc001198512460008b60891300046f4448780023762239c0011bb5119e0008ca888a700046ea445180023892224c0011c51111e0008e2e888b000470444418002379a21bc0011bbd104e0008e168807000470a43f9800237f21fac0011c350f8e0008e0287bf00046f043db800238aa1ecc00119950f5e0008e2c87a3000471843cf8002382a1e6c0011c390f1e0008ddc877b000471143ad800238d21d4c00119990e460008e36870f000470843858002378a1bec0011bed0dee0008dd686b700046fd432b800237ba189c0011be10c460008e38861f00046694307800237ca181c00116f50be60008ad685ef00045c742f580022e22174c00116b50b8e0008b6685b700045b642d780022dda166c00116b90b260008b8a858700045c342bf80022d6215cc3230571053e7d085f1029d0ae6885830680370cac00d42b18562271c53584b314cd0ac615889c5095a29a2158c4a7094a2722150c6a505420d3a13fc27f00590abe4818947134e0ea41d1870312d225e442d902503dd0a5ea439575224e2d4a0c5d2830eea42540c5428b8972494212ec0210032038a128c023238d04ce0008dfe80cf019c79080011a42489c70c40b9800234d466480590a5e33bc8198d2c8143008c8dc40679a42019c05c80a104ae427c8a788bb18ba4d8a050c0a1267204cc02e8459213e10c4acc82bb05aa09445ff8bfb04ba35d401c80930eee1ec417882f3045a02147d18e990ca20fb4782425180ba1164125909f2b3210c42f08251217220b43bc8a8f16822d0ca7b4251857610c46c98c4518823f8c9da822d0eee02143d88fa305e63ac41f686511ea5092e2188043286e173c0414133800217846f88d4b276a1ddc415922921721584a1b8e0c814302840008e2502663bd4a428f4c8143000405082bb213e3862050c0010142386402e82e5213e0b541458f3e814317847ec882d0f660bc411c8ef080cf348405c824b1ece095c30d94290be2559c153888d14a211648a7909f0c9a11342e28067213a09449b183910d4a47ac645406780ba0b941458067168636ac6c98d75014236c411c89491242214c8f285d3173d0a2e021842d1f65019e22c844d229e0a2c8ed9089093a16744a2861900ce4f8c4a184a512990a2e84f82bb05163a6483b8ec885170174172803f1f6611944a3828b0a763e22145cef123aa3cfa12ecbff299a3ba212bc0011c31092e000824b0c92389a125cd210c923204641843129ed04ce63f94cc825f09cc016412b84ba518a06dcfa1025502e630d80b901b6092c698812f19f20a3c65b95570c9a33bc1f68d34825f00041258d31199211645828b0907ca0a347fd8cb7051629442f8909d0c9a22341ee8d3507da1bc48cf837106e62e7c30990b481b70a3409980db04ae0a34099805d07ca0b941478297025e11648a786490c9a29442f882692b323c14226837307da17142ff86f108ca42b214bc61b14a20f94128cb3707064d3c020805d03be00b480f909d0be222ec22c914f0c9a113427a83dd191611d426c85110d4a17fa099c001051a0b9430d81328173000414682e50c36094405c8133a6da352c149828f1c4e1a846f840b9851a02e406dd36d229e427cae688bb01b60a4c641936281b70a349b695cd1176427c8a78b4326c502e612b828f00ba0a3405c812f0082036c03f412f80ba1164acc828d2ad22ffc5288f8c8173427c15d805d08b256648a7864904ae0a3c14682e5045a087417a85f125721eb42268789017209a48f2864d06e6171478289830bfe1c042888efc817311642f8844d0972427c10e914f02d6010412d81df213a268427a8379026602e40978ba684af0a349b68d9c84a30a34128825705ea08b4145936b196d0a2e14793b319f1095e000824b1a62332422c8b0516120a343d6911d26d632dc1478cf907064d3c3268a510be205b466f844d111a345498792a30de204fc819919f2252046c65042518002092c6988cc908b20a3415d909b2815092e1468293052232dc7fd8cf884430884226423d903a4922110c7bb042a146a10bc67109a20854540851a842b1344368844c83ef3fdc0fb42098ff2208ca8b8a4714a5081e1358047148a1ae442294ab1482290c3958a1e83ef159ca9041f5a18e4c8c33d41e9a05e42420f1c4bb27dd077682e875081eb0e0c07a41d1800238ca0e5c037034f0a542b4819f83d2025a0cbc08908124f64932418b8a6e43620c2c6f12085060608794f082e707548874171864e01341c1922127660a7c2c685950b0238ec541867b22aa5522019c237006641443cf81f482db164c09b414f854e466209bc04b26aa018c1ec41258aae4812070ca4b149e290c3468727144903366df85691afd029e34c80e88147350468694fd1a5d022e9608278810f1b7c29c95a880bf023caa5866129cd014e0a394e6808f3eb4b1e40458812456a008c011083100ae6098c17109900463ff92488003028c02280110056029c0438871019a014c018804700be0384953806f0eca)))) (q (q (ReplayFast.packedGroup 6 0xe0c528888d09b219ac8cf83fb0642056ca5d40a18c921934272851308b202dc0508d06816f0c0400080f708ce348429f85ef08b2186c0bb82a70ede3e842f8844d0aa6337410395d5016d081e07b84671a420c04000853f02ee1dbc7d087770f620b9467682a703ce09ac14784590982127c6a085f107da081c226449f851e022411c9077112a284c30f86250f850c063428d0703ce09ac180828f22a234da180c0f708ce34843428d07060205dc3b7828f08b2186c117808904520a9c4a5895110da18749fc44678c7e34a2180c147093e33b207bc1e7272a0c04676863f0a8e341c07b8cbf0ba200dc147864d1a8a40d43d6911d012e4b9c3628a5d1a2503de32685471a0e119c22c830119da03dc15385f1051e00dc03c844d0d8a337404b87770ede1ec47d0820707da350411c91a3016d081e17982bb016d03de15385471a0e119c31f8459060217c4676939519820fb40f3804704d6305403c844d045e32e466e87010a6605bc1038a27140a2234274840701ee0d8c97d45478d0a119e32783a908ce079c683826b22bd0c060f380010c9e341c31f826b0602119c1d4828f0472193415381fb0ee2284a180c1e70e6e110c327826b0c7e341c2a5958908f2132c37d87351a2600049ca864d0e0a1acc44b8301197632fc65c80471982179c3808a4f0e522802180c1e70c9e09ac31f8d07054e0c02050c0a11f6d151622c850b98f63eda272d3951969127e09f8bbd20990c06326800108b208bc14781e70e6a344c2a583011a7635142e8852f14190c0614780390112102418082390ad646345078a130c721f84306861d0c4250242264301800234dc6a087010a5e29c2143d0431a250a1622c844c816f12e42258285050e008c1bc949f016d084ea5192648313051c439414f847e091476e413d8c9e03fc289813d08aa0f3c28e8507060250da09ec2a90a4a0004a8082c50de2121a045d187011503fe07f864f026503fe1548001048a14941e380d7a7264a0a000c14f03120f3c06b818900020aa4292854508aa193431f813d02a2120407f4151828a15b207fc2a902a100060a780ff01ae136c0c482130b620fe480385790002127c269c4c1028a582426b803908324acc3f185351faa3cac54584e48427401c0c4821308a606240a7858301ae4e545908524842706240a783cf0312056429282130526035c1ffc1452309084e0c4814f0b76035c0ac8525028a12042dd815902a31f6c292414f8312127cad981510e6a0ffc10980ff0312192406b84550a0e1474aa0889312aa17c418a964b0972134c195856d276a46ec0a2804d219e45543b7805103ca053a109c63f02a303fc0c481330a16035c10988a12b6606242a381510e1b190c1874547842619040c483cd0a16084c06b81890c86030a109c2130a1706242e14213842606242c342138426178401880d703120ffc14989d320e21ddc36d86df10560ef43288a890d850ffe07f81890265084ead981890a2503fe0c480ff042656cc28942138312127c3278189034a0f3a07fc64f031203fc2928213034a151a109c1890c9e170c2a28657031203fc29280d707fe142c03482130ada00c40a283bd2c56200c1958779285d151e0c483ce8a3f00e40188d1288d7131c22a907f222a11ac92343e1852652e483840d781ae0f8224fc1590a490f8612b8189a066005c0c4854708ba064c98c877f0e1a0f8424f851e8eff151c0c494c125fe1174986477da54e272a3bdd0e508651dc618783d90e02172a3b4c52925691ac63588106846b1b6c11a4763821e29923a5d26500da1f9c795877913a51d2622c91db202d1a7e34f872d0e4e293a3a3cd37246e34ba39ac7350e8e19348198d228e8f1d1c26a873507b2193c2a2864d0c92168c187853507520c3c357846709a20be42e485f1054e05d424b8619051e4f8c53747478e6a4e3c1ec474196522c9439ec52f0ddd1cee3278d068e6b1cd428984592a811cde2a5903e8e6b18fc22185030c9a08bc31f80170c9a1cd4297852916523514aa380668e6b34a43778d2a8e670b8490682df0e570fec0ad88670e12153c0e947138d8e17fa384c3fb08b2056c433832303a6039c12e89db01664be4a5d470588b242ea381cb8d24411bbe38086ce8dd719440e746e7852644744128097259e04fc93f46e5aa164cba0cac1951769119e15484668db322b436ac2dd20ca02d40118063139e4b1c0cd46a98e26065435446cf934e11944c9453f827e1d9c02941dd99de439c69a40c38526274c7f08777077a0aec41580c314ee0caa0e7c1610a96196453988c50a7e10042658ac30d8e07740e746c9889e3ca2363c1610d7e074c7f493c925c51b0e2c383cd20b20caa35cc3e10e2917be22e85ee8d67417438c86a987c202d22d9ca010b6645f2351c0671a651a7e513871f14491a667f982568d1f14c429d83d08d1b04fc99546798a4a3fcc22846778fda218233ac24d003d19be979911708ca2afc330c6930499105e3ff84168ca74f8ca0c9216860b3fd4182464b85264a842bc4647ab762b420fcc1f9239900060008ed48c5f00045bc462d800254da315c0011a8d188e0008b568bdb00045c145e980022dfa2f2c001170117760008b848bb700045b545d38002333a2e5c00119a1171e0008e2682f300040bc45c38002387a2ddc0011c2516c60008e068b5f) (ReplayFast.packedGroup 6 0x2c345888d2d20de10f425c8b9924de0a1467d85f31fd504de272810708f20a1a05cc6430c82144c17082df000a02e4ae092bd2b4e1cac90640b98a2602e42478b271652001c170845f0e2a0b7c249848b2186113416e814b0bea44a205cc0b9026e349205cc535091e02e209bc6af000e144ca0c845f09ca041c23c8005091e04dc95f81391a7234b436f8190827300146908d27282621ba09bc6af000a119420f8abb1a4e34842b486df0cde33da083c0a1000a0a3408385d31a1e42341478cfe820f0a340508293052a53742d140f7800e001469c92371a6103ce00380a1000a343c69c85551a8501664818979074e2692003d395196a000467680a101d2001c14985a326ae3374610869b1a12130414a8cf303c2510c6894007800e01642158d13208612dc0008ced000e01642158d132a02190435140a38142341a049c14723090166003865101d2000467680a100b2168c187932f29fa135202cc007000233b432080e9014234ac02c8d110bc2024c35181470dbe07e48348479005e109428f4093800e03a405080a301264a4428f941119e5028e29e80e90bc21ddc41586070db60c3202cc007000233b4320801701d21154a7e86a30a7a131c60a8221020e177c02c87771056181c36d9039242d01660008ced01d24b2409b8cdc800f04e407b8007000233b4050864300b2028c0798d091a6a0fb4357817503ba3fc482f4175a7a24afa079c00119da03dc0038643014605d468980590272186c0748503028e03cca7e80950eea3f540f1816503ca251c1d78399134a435caf486dd19ba268c157927b094a14544cd41e588ca078e0008ced028e02543ba8fd501ee001c32180a3027205d46898059128224041cc90d7009a337493e842481e70004676814701ee001c32180a302ea344c02c80e908aa02840028f2b0dbe1abcaf480f3032301342328675092610920bac80d01d1028e074800119da0284051413981ee001c074800119da02842d184d529fa1c3207bc007000233b4321865302720ea499780f7061d04e60038c150be6131c29e8455002e18c428d816708d5001e0508d0701d2000467680a10272172c5918b1f1a7e203468993570d8a337404a87770eea20ac3d887a11faa090cb0986a30a6e1304271927b0dc21b7423c847b219e158430285e30ec207843da8d010ba21a1c0034139800233b40748d2529a21b1466e922f09c2344c2b090d3219e1a8c23c912a826f000467680e9151e4ef46898a5d0d45041e19c83450692231c51540f78a76302a074c0051a4d02860028d2701d20284691851308b2457407b80670a521954692844f02d6195c69586df0e021abc0f186770e6103de28982cb0c8a34a40508d230cae34ac32a8d2501ee33b429987010142144c32b86550c8a11642728f9b00321abc0368d1314fa02dc9d140f78a264e547cd8019196a03a432286570142144c22c822f0a9619540578d1314fa348c69587010a5e2b043578d2481d3191469440db891e344a05bc4650ed9028628984e5014201b468940a189ca00046768455059602d40c886c519ba05ac7db80190caa191400296130d461304050852708ca14442128427219211e48b791b113e61fe41bc80da814319140008ced08aa195c44996130d46139416580b503221b147db80190caa005c00292bf014234ac36f853913f21bf43df86930ef5028635482cb1f6e008c00c8021059e065400082992a4a0a0c22587bb071e0e5451593d3242203a412a900c800b028428991970142407c683863f01ee001405b8ced0c9a041c19d8b29164a2c44b2183ed0e02260a083c51308b2028484e86d705464ae42f882850c7e041c09b86b10d4504de0029395197202dc6768cc10a6618fc65f8701089e028484e83790f1a162a083c0a105464ae4289816d1a2602dc2f882850c7e001409b8f730272041c2bf8591236644941c488330d4504e605b853b19d904de05082a32572144c0b68d130be202dc676863f02721864083852d026d04e605082a32572144c0b68d13213a0de405b8ced0be20a1431f857f0b2244948d986a319ba0e24960903d12dd041e05082a30be2144c31f8619020e04de37d86a281ef028400288132139028605080b719da125c31f8d0108b2001467d864d045e340c38085330d9d001605b8ced014203dc24b863f117a1a8c32680050a72340a002c0b7272a028407b8caf092e22f42f885530712337414284b90c7e1a8c18a85ef15d22bb415381371a2605d430c86db0dee138c33d87f903ca4c847d08289000a52c209bc0a101ee02dc67684970be24e5465788bd0aa60e2414284b90c7e494435140f7a72a03dc09b8ad515a617c43818284826f02dc676863f271e1a8c0a381370b92344a09bc0b719da03dc31f86a30be20a2c1424107816e33b41428619097208d207bc45509a20be42f88703089902de00080a1272a02dc65c83d919f62c3458887350c9a116415a8f731a2615cc6968327090214d43398ce102fa22ac09c91af14b64a6a05bc0010c9a02dc39b844b0992132c31f871101ee55dc0838741269903de05b854b0e6e110c22581610142125c5768ae9054e2944446919f10ce56fa05bc0a119ee18fc05b80010e760b9435086130c1e005c22c8bd500ee19ac09b40b7856a519c31f80010c9e1a8422c860d050a005c15a934f203e)) (q (ReplayFast.packedGroup 6 0x18142b0803120e21b7c00a800b0ac60114292800313a61ddc14985e11056523c302404586b6194477a4015a4421242005c587272a003c2928003015a0a4c2f089d30eee20ac30285610016098491080f280174e5429280ad0006274c3b785870bc2005425e800f05261ddc7d080450f6202ec3b99051006241c402a814707ce0fac05c82eb018e076c062879b0f22040c00581250f960f240968178824b051c0c54103897a102c018808900d61d4c0d78469262d02e614989d30eee1ec42f0882b0c0a20d401890710dc23f8405c880f0aea11fc3ed40b98c6e215c05c4055a72a1494056800313a6161c14987770f6202ec2f0882b0c0a1dcc3f08835006241c4370805507820f147f0862924ca204205dc2bd04660bc202ac0ad0b0e000c9ca852500620a4c2f09071002a040c00789d30eee1dbc7d08045105618143b99051106a1ec40ed81250fae1f4c40c885701720bac02a800b017601ac1ae879a80ab161c056800f272a149400182930062178483889d30eee1ec441a882b0c0a04943e988570fae206405c82eb0ede102c0448fa1008a1dcc828875700aa015a092c587015a17849ca85250006274c149877320a200c483886df07e20d7412080728207003c2c380ad0bc24e54292800313a60a4c3bb882b0c0a1dcc82888350f6200c483886df10b6205c3ea80b907e20bac02ac35d00e500562c39395001e149400180ad052617844e987770ede3e84022882b0c0a1dcc3f09051106a1ec401890710dbe1b7437087610cb61fac417880f10ba206c05c82c1057a499400a857500aa4434890835d0ea9031e17580c681e70c1c000837a818f0fac3aa80c582164e8205cc5e105e61c1c17840458a4a0c2c8f082cd0c460a7c1c0893c802b00c43b0882f0fa6203c2ba82451fc2443403582c1057a0d74a4683f0801f02b42c380b9272a149414985e10006274c3bb882b0c0a1584044876f27f2102c2068015089e20d43138779008a1e843d8803120e21b74370800f05c61d843da922109324e9c11b81ef03e1003e056858701724e5429282930bc2000c4e98777105618142b080890ede4fe4007877320a20b949fa80c50a3a141c2378bbe8173161c05693950a4a000c09980b9018e195407940ff88f2044a079c08906560f3414a8569047e1b0c21d94b71045031e06380e98cae0ef2063d4110e36040c380852b0dbe113c25d85e101120f3435786650e6102e61e7844f097617840cb40ad80064e5429280310b0e170c05c80c701e603a407f83f901b60514056857881ff0f34326850301fe104c15381fb0a521bba07fc44f0976065c2ef8245089e12ec018852924ca2ad416287e50fba1f9c36d828d0eb61fb413186192242158431c85c10c3a4bba074c0f30006161c2e180b9018e0f34281864d054e07ec2e4826b077a03a409940f38c9e170a074c24514f1031e32485c28173170c324800307ea03fc1e640a38dae43d2050c479018d000e0018512803b56643668f9a8013056c2a78902800f05f40a64005882e5092001d395196a028407480031a26028c0d5800719f215c420880a1000e1a8c16e85f7001204fc002838907020072002c0a1000e1a8c5848b05000600143994007817203a405181ab0006344c28f8007012e1dd47ea80f3284a33ea079c0e900060acc689401d817e471c41f9531003a55540c78296814748842b09331024a000c8f98d12800703a405080f30d46028c09280031a5100be0f0815b02e1000e1498009000610ac21184250ac200bc0cf400385260024003813719ee4bcc2b09229104620b43bc8003012d04de0e58d24824b028405c86a2822710ac9fb40f388b2002400382dd20ca190416f80190046190c87290292409036e25d87688007000c69140b9828e413409c8cec81431164004816709fe02842a592df251213ec00b8b0109921be45518c4d25f6046c08980b88143028427240b9a216036c1cd81f4814302e4689800901ee33b452a8cdd01e60504050800723e61d642b0922119f502860508d070aaa34aa079c005272a03cc65e40f78a924b8206dc4c91546442c87a40b98012001c0508005219e4ffc0b3817101b6152c96f80b90cd2578a06dc0a10012001c3b6846502ce4ffc22c933309f61b5453940b9a7fe433c22c854b25c64b7c80481cf0df2578c16e8aa30249002605c80db01ee13940028d270526507a001c003001252da05cc4e501721a8c09b8147209a33b42898139870242aa09bc0051a4e03dc14980b90d4611e409b80970eea3f548b680071a4504de09b80b90d46022400380091a46178423c844f247d04de05c8d2881ef02e423c8007014200149ca8d0b0b462bc46588c211a1e344422c85e1089e03dc3518139026e344c26e810719e604fc0a3804b19da02fc0be837f21d6064209bc0a10b461164610939519622bc409b813f028e33b405f804d115605f41bf80630323229445f4139800e0284685844f000a343c2f093951962413409bd395014232c404480071a1648fc0048126820f12ec22785e10112102401c8045296e10fc3bc87dd012e180420e40f788f202840028d0f017234442f080071a16123c6898409272a32c42d1845918422bc481d87dd2996337460d8078817304dc24780b919da139409b8513020e11e400386410e8e03dc91b8d2081ef33b408380f7000e) (q (ReplayFast.packedGroup 6 0x149202bd0a51de9002e02b800b00ae01bc2e180af079e01bc08c80572a2200fc00084db085a22a4246865727fa21d4ad595e90cd20fda037c5c3078e01bc038943700ae19142b088a908f2051c2c3823d01d101c602b800b8c8a002a037c0570cda0f3c036805780ae0f3c06380570b8601ec038800300de4592038c071079d02860ad8119007e02fcae294f306fe4abc0bd902322cd01c61e380450656120408c803f09b6582409f81512b1602fcae2943d29e605fc0bd92bd204601c48b3407b818e015c2e1806f00f60b14239407b8002012c06380570b8601bc0ad9221064e4f3c9d9829f01d6405403d82c50b0501ee0a289ed13de12b425284a9136e431408c851e80df0a4c0bc83f9090e4f3c24084d30af1015e2e180c700f6000c00581330526274c3bb877510563f5402b806f0ca20f32037c3cd077a0284089405793a61dcc82882930062443412291211fc20d7403783c101861c6c16d850f00ae509a03dc0c7115250dc23c84930ac201ec36f85350172121c378917b10523f5408284e6817322a423c9437085a000408c8085026608b42b0829322f621bc41387f50b9e45241ed407b877a50dc2b088a9085a013406380f5057e121c17486f1026e02e4321844109c228a4029807b06f504de026842d115203d41ef852907be12ec37888a9092611e43e0810585fa014a07ac001023219442a7808522ee4ff45af89cc818f04cc063800300164a0c087877320a2448432083cc818f54041e780f5034622a4a1b84790926031c0c2906f05fa04e2063c561091611e429b814705264ef48378777097220aca0a8137018e0b0c17a824881eb54040c88197020a10b4454943708f2122c2b080f505264ef48378777087a20ac30240f58bca177407a41058b760a4c9de8777105616342ed9221020a158409b8402832f540401783ce832354041fc802f0b3e308421688a9091603d20c2c5b1051e0df2079d37f01e505e6149829509ad05c6a0e85a682d314d486241398982114a09bc293245104b601b8646824f28dc1228132824b0fd4086c5310535042e0b4906300064edc92f837a8207507429240f3834a1492078c013231d031e04a87c10eee12ec41583d72452111a062c5550779011602283c700ab152c000806106860d240ae8119208e073410d910f0341011602280c5082a018488780c70436120482395e700a90116062841500c2443c078821b208e086c1c28fb50089031606280f1007212040a8812707ea00041e340f186860cfc1a5834908a210c43cb40c5818a0544063c03f00c20d0c19f834b069210dc08c91a9049e169c8ea8312818b01841a1833f06960d248f988330ad610dc1898119049d02ee029883280ab121c0c28472808b018421880450a4a121c2908472808b00f4041400d80160034007c6990a4900360058257001a4e3c2e1400dac2600342c3853d098e000c0008045001e01b42c6869a808b00c4a0e82450dce11cc3b290dc801f023c2da848707f218ac8fa81410c95003600680010016000c00780450b4e10dc22886490ca250442e3844906264e541f68291046e14947ee9080808b00349ff83cc801f19541e6400d8016003417286550c5e19e2006c00b0b0e000c00784510aae0e1c33c853d098e00d400680158bc20f82007c1330006161c32485c3272a149401885e1052641c436d800f0a7a131ca7d83ce801f002c12b400da71e0742005c50f001e0fd400083c70006003400a93950a4a00c494087751faa1dcc8288147017602b4007800b008a16d42fe80c509320b8c0c5826121ba43dc1e1822d048e0154810962b0b0503160068015272a149405d80ad0016000c01892810eea3f543b99051028e0cac28382db0316098486e90f720ae0f0c12380552c5615b205dc00b026501167ed806d0fce0f8c3bc80012506121a00ac00b002a011479586510aad01161e68015008a4e5429280ad282201b41e740158016003c00a83db0caa0f8a00ac587015a000c9ca852500621b7c005800f002a02ec94081470a721ddc3ba932110563f5425c84c12a2e492432584790ac201b4062838725e63bd2062c0c5093210ac21140c584b244ba05dc00101e6121c1c29411085100562c380ad0dbe1784001939503fa1492006c587015a4e5429285ab272a1494056858714520034164865105ad003600193950a4a003c00580bb015a161c13085250bc20a5401880bb25021ddc41580150f420034197832d0462075c1f7902703e1003629280bb028e00341e1818a802b1b842b78608801b00c49408775212a1dcc82887770f42051c14a8015001a01ac11d83ef0fae1f543cd8537036603c406286dd097e4c82062c08925021dbcb038147052a03142419316818b0a540448439097a1d4c0ec81eb105e1b84ad440bb81720f4432b83e281730004244865107090036006805504760d4c0f84055ab060fba00ac35d02164042005c587015a17849ca8525000600c44e9829320e21ddc3b986df10561ec43d090510c0a02ec0059067274e28a411b82f10582015400a81f1001a01ac08789d30eee1ec49d382370ee64144018806b06ba0a4c17882c10bc21e8483380bb20e21b7c1f887d7021a1e6a00ac03106a60054062875c80ab0bdc3288302802b0d4c1f887d70f720c72005c0ad0b0e4e5429282930bc2000c4e987771056) (ReplayFast.packedGroup 6 0x152c8e8412b8016195422c80bb082a489c07482cb016a10cc081932f1ecd03c62858704817703a404680bb01e204a60748e7481e3002c04681450002136c172829d082a116409282cf01e23244395919e81e3002c9138003011a00c406d40b7828203c2050d48700150236005884f011a02846d1408d811a00049bf8d9f0256195c09686af022e4dfc6d2808d0cae04b400081170caa4dfc09287170252152c29385e1089e1c0405b8d9d0dbe1cc443189b111aa4f8c469412ba6fe221a094cd9f0a5e269c3808da4824b002c22c82d0819f033c005411785a6002a085cd511ac6045c6ce41058016116407488851f3502de0748d50811b002c9bf80e9244e000c32a8645025604cc05b8d91081204142f0844f0e0204a43ee8fdb1ad23554299808d07d104160058409244e000c6de8fdb0fba54a409440b7801604cc32a86450256041432b8459021608bc9bf9227024a369400187011ac614bc357810f016e202a099c657025b4dfc6d3412ba6fe042c6cf412981d23544093d4cb1b4904966d98dbd0e7a36fa085c1052c26002c082932f0caa1512082d37f1b3a4dfc32a8da100164dfc082864501d2489c6a88da50dbe000c2f081f71ac6364487f88010ffa20ac3f8810f0c06481c1cb41058cae369a081c339241d040638c86d11f6103d6018864681d7236447781ad11cd03160628ed081d3553400540c793c22772062cd6700da3aca061c10f114e3dea05ccf4900da369a056c00b00c6063405840a18d0a002a03dc5930b0a09aa030cae32a0a516c780405588ca01549bd84a31331015625284a9132d012625189be808b043c10740258002358a00ac29f0255004e00b869a801b005c97e87128017002c006864907990036005863f0b0e002c15485250bfa186c0068013002a095c056813d1152569423c832b078e04b41fa40158026003400582a90a4a095c1e383cf028e04f4240803924960fd2009c0150a3a004a00ac0150002003430d85b500160aa429285fd04ae04cc056864d085a22a4a1b81192b4a57a41de90ad010a4ff419589cd00c247941478463004a18541178a5e802b193c00540138002068c006861b00160aa429285fd04ae141c1fa83cf015a12ec2948039008a4ad40508150801b002c327800d02ba152c00085b50016004c0268aa123561534853848f04221adc13581270005004e30d800b055214940998013079d003630d800b055214940068003214e0f3c327813300274754350832a801b186c034800d078e0fd4298810f00160aa4292806905364c2ca2993ab0ada582c0b783cf063e1db2005c01300f6429c3b68003002a00340058049021e04941fa930b28a614c49d5831f02de15b2024c3c70017004c2e1801700f6002c00a858727fe152c28383cd152228a419540158b8600543228132802b004c03d90d30ac2429c9ff800300160a4c4e987770ee620ac82883cd21be182c1e386db0a96455a007c29303d9002e005800e802701ec05c83cf01860f3c172807b00920314009854b02ba234408c8055226a150407480eb23ca0e8412e90468027012403d80150026055c05c86430c820e141ed83910aaa159a009c015018a012403d80b9020200e40448409018e152432881d1070a0f6c1d68a8f0bc2113c3b7907100261f0c36d8567097243ea063c2e50cb210c401f80c70a4e118c1e3904308f2059c11793bf042224043678199130e050448b85090ab5031e172865908622b0c973877710562624a7d868f0db6110496785ae802b031403d80150a7a115418b4015809201ec60f853d098e02e401c81d1002a0eb2062c04900f602e408080032086420423c8775212a031c2e1925f01ea055c1e38643021e031432091150d1a0e42062c56d018a0fd207ac45700f601242a5815d09f64b7c27f83cd09920cac2d486f90c59031e05c8003020242043bb882b0ede410c23e848508f2474c204800d0b0e031c07a854b02ba03b452a92df0db64b3c2f485ed07ae53ac229410185ca0a3414981852ac617742bd81d081eb00e420483df0b5e09e4378844f0bc21dbc8219071159e11e436d80f3a86a38f2063c00d0172000c1e6810f0346031c0aa8a2320320a6c328868e818f0fd408785312c1615b205ccff30a4901ee00582568093002c02483cf00f6171c21b81590a4a06940b8407b879e01242da807b1fe6149402281a50172031c07486db0b8600e41498a9281d7152c89a815d023207341ea8c7d000200fc3d1905503420d041b080bd03fe25aa074c54b226a057408c81cd07aa31f4000803f25be513c6fc90550342110c1a0834d017a040419894df23c9031e7f985250187069409940b99fe614940d285af090e3fcc081407b879e012400180f300f6121c2d78fdb0fce1de44e9810b0a4901ee00180f30b6a00042a5815d01720f5c061807b0621030e0ae81590a4a03cc2d880ed06fa030c821847901ed030e146938281730564292800100063f6c3f3877913a60f8c05c8f2b101a0a349c18178817305742a585b50e3601ee2d081288093002c03d83cf017214940d285a70b62536c2bc84cd02ae192c0248444817301ec005937f1fe6169a03dc0b90a4a01eca0e83ce8173002c34c407b8016171c2dd8ff30a4a47541be85dd0016171c0d182ad244253d42294071846e084a037c16320c6000a005c00b272a))))) (q (q (q (ReplayFast.packedGroup 6 0x1abc86784932bd2038456385b2820b002c00f9437008a116495f842b0c9a03a41358f2b045e007c7948f230a5e2a92074c01f029e000a06cc00b003e4afc215943704d602bc3268045045217c430c93e3126502be005801f257e10aca1b8063015e3fb406c80e91e4e007c1358ef71b4603c6147892081d3007c0059437257e10ac03180af1fda036413580e901e2041449082931ae504162b48291141d03c677a8291124103a6005801f257e10ac792800b003e50dc95f842b00c602bc7f680d904d6037c2b48a0f052a360a06fc01f1db9036600f8003029e007c2db800281a7007c953877d1e7502be00592bf219e0364031842b286e000c05780d281b3002c81c819327f9034e00f800b219e4afc215804508b208a42af943700c609ac32c871b002e034c06c91550d9617ec14286d301be03749e480f92a8a1d4206fc00b003e4afc215943704d6011432c871b125e002c95f94370006043c08884ab096a28f450c8a3b077e1afc50e40dd938627044df89b90a0a25cc1e540d980164afc867842b008a1164114855f002e1b5c8aa40d3803e002c8678045257e10ac22c865900021bac200800701a609ec36b91290509034e005801f008a4afc215865908024d9c00f800b008a4afc21586590802433c11480df02b6002c2af801708b2428c1da40a3896212ac519401d8016116400e406380160364979804f008a4afc21584590452005c86581df0abe0c9400580d3014600b4031910a8147122c24980a322a9036600f800b286e4afc21580b9009e522c13740b98016019410e8f9a808b002c00f94370c820114998826a808b41d400592550016011422c80ab0c82190ca1b800b202e000c06c80b90015036609d80af153d033600f91c51b4101264de80491381031e36c800a818b002c4fe86b9016902e6a0c80b8818723cc47784a911d902ee1a68347033502e6a5f90e4808b0114055c04d08ca109a022d0cf0c86011400b845a808b4e5400f800b286e00040228be12a8a470c21080ab07460e341cf80e3004e471a055c00b0926011424589670002007c0058459002e0f4c203833b05ba07d2022c00b0c82124ca0c8459008a18fc12680ab0172460c318863b0e1e171405a40b9803e002c1468f2b051e0a4c8468f108157002c00f8045051a18fc05c94370c82470c210848b12ce000400180ab1e5636fc6b68db116aa370c12285370716033451f40ab8016007c22c88a10c82470c2108493008a18fc12680b92832000405591831aca357c31d85351429011600f80b9286e228432091c30842506423c80010006011405d80ab1ad235946af86af0a6a091452040ab803e50dc001853b021e02ac71f8d891b560fb444e80d913e102ae00f9419286e1abc5208abb13be011c2dc95130156089406340bb803e3cac6df8d6d1b62356c0878245028614dc4f380d913810116450800100060114763801f1e5600c408780bb0ee641448908f788177025c8458e80808b00c4450800101760114029908b0eea425406181b91c79030e0188168808b22840008ebd07da011471f853b048a287a022c55d008a1dd205dc01f0062228400087b70aba1dcc3ba87f11faa02ec7978ea9021e0e5a05dc01f1142000405d853924924c5c86284b90bd6397205dc1691c7902e600f94370c8200bc13540b7a1fa002a057d2a7081d029e00f83b7288e0ee2052c00b003e2af4021805d27d250dc454834b01023ecc10080dc8123007c75286f11ac1007e0058685003d023627581bb13a9007e005801f002e11641678125017602340578091187a467c095872a8123002c22c801f024a005c000901701220b3c433800b009a11647db95270bf617e4010844b01490246005801f0caa116416792270676024413694970015024604882ab003d0246005801f0a964024225952680db1194557401f8016116407482cb1f6e02d40118063003e50cc0cd401f80da024405d86572c26007c76340a5a2aa11dc05390ce803f1954760800b0caa57a4a9385f90bf6005c3578bcf1d7a455436f8535219e1efc00f409180da02ec00584592a4e17ec7db8051244e000c046803121ee1d9488e928301220504005808d244e000c0188091002e023c07493472aa62e84546406d8cae023405d808f016e01b479f80b9001602349138003014a4a0c75740a581d21dd47ea80a521fe3982052c08d01d20292036c06d011902de05d808d00da03a4730800b08b254b400580bb244e02dc372800b011a489c0018031011e3dcc9be80c4816f02dc06185310c8a3ae2061c00b244e000c04680311d5e050408790f0816f1784757800b244e000c0468031016d02ee06180bb00023dba05dc00b018604a405d92270006023401881050ee6414476181411e8a3dbc078818b21ee05ac8c04105801604a49138003011a00c49d68ec281e3030c7b396131edd030e08b8f7b0016140c22c80c31d86049432b87150e7a3df2061c00b244e02ec7a286550252023400181410a6205bc86d818b0f263d9c869876d091e1fb432b8fe500aa143205dc00b08b20b3c07880bb05ca0a740618193032a0d3c33586a70432320a061cc6f00160b2c005845905ca0a7407882cf01d2489c05a90612c1e041432b8f6f0016045c91380031d86030c7be412b8a96057495b40f1825602ec20a8f670016195422c80f0825b) (ReplayFast.packedGroup 6 0x1ee003803301ae000a023c047000e00cc001803121ba1d9488e92811ecd011e019800313a61dcc82890dd000d010e0198003008a158403d8043008e001c0878a6500624a043ba9095028e06e4a0886511df5002e0a5800a848f1c2400541898312002a0a7c6b30015007e00f814e84871aa4005417582ea002a120c285001508fe395800a84771ccc00542358e0a002a119c251001508c63a4800a845330540054225803e1b22110d0170015087e15c800a805f007c017421d97aa002a10dc01f043d086600f91e4842742ac005421192ae002a107d1d90015082600f87b6840f007c1aa41c9803e0722100c01f17c107fe528800a83fb007c53941fb87a6002a0fcc8ab001507de881800a83eb007c79541f1abc2002a0f7c309001507b645a800a83d7007c46540f981f2002a0f2d5990015078e2de800a8327064c00541e187e6002a0eed21b0015076e452800a83b353dc00541d7a9aa002a0e8d0650015073e8cf800a839b449c00541cb9722002a0d9cc7b001506be5d4800a8357427c00541a7a57e002a0d2c76700150686830800a833f453c00540b38166002a0c7c18f0015066600f865880cb0194005419788be002a0cac01f1ca9064600f8d8a831b007c793418b803e3ab20c3c01f1e6d061600f8c328307007c799417f803e36120bec01f1cb905ee00f8d4e82f30b54005417185ba002a0b6c01f080d05a616c800a82c7007c78a4157803e09a20aac01f04dd054600f826680bb0174005413d803e09aa09cc01f1add04de00f8ee08267007c7724113803e3a4a05ac0b5001502c6058800a820b3e6c00540ff82fa002a07ac183001503a60c3800a81b3007c6c640cd803e360a052c01f1abd028e22e800a810f1164005407b8066000c021807b046e10ac420804480f71bd4a088d72808f011c37a93ff1b39013e3bb91e90ee5011ea0880330086000c02280070ac24ffc3b18ef08087007c2d2801f008a16147939411008a158400386f500864ffc320801f1dca36347998295028e021a021c6f5008a1614a08842b0ac2010c3b6801f1b0a3cc45628ede8087011400380330006158429c804300624a043bb882b2a2e03fc005801f008a16140038033000600c494087751faa03d493d8f3726ae3972021c01f0016001c37a80450b0a15846c5951710523f5487f8d4f022611e411e8a53027e1d9c6c340078086056400580430002011422c804f257e153c06280070c820b7c0744007803e002c02384590086000402792bf0a9e031402287050066000c0038659282216242e7824d014601ec6d140a3803e42a46c1407b9b4a367c6ce8da70dbe082444d8104808f007c00584590086000402792bf0a9e0314022907d0066000c00385fd00f616143098047145a28c4517871d1b4d011e00f8003008e164ca448d8a809f00cc001842b000e0334021842b006604ca021d3950085012651b868b1fce012405180d91469010e0198003000e358a019c00b00ba10b4021808304960292003c00b008a116400380330002013c21594110b121614328870520fa03141268841152e08dc77d404f80d2011409b804f0b264a9c09941378016000422c901700d20114382854b083e005c02a81330d4a3f943458743254e212427c404f8016000422c901700d201140998245254e013c2ca8137083e04e402a8fe7027a265c47584ab132904f609e84a3094e23ba09ec99b096223b202ac05513362654257899c827301a40998245254e013c23281378016000422c8045257e10942a786611fca031454b8f788267002c00f800108b2405c0228133125202e480a8fff015223a2099c00b003e000422c9017008a107c07080b9202a3ffc23289d481c324b449584a3094e129449788dd126a153c7f44033800e01142b080e10b261bc484080330ee5038676180e1000e274c3b986f1008a1584019c0331d2d0386070812ba662002a070c0450ac2001c0078ec4800f001c036800b08b2190402282df20520382003c01f000e3a9a036c01f1d4d001e00f8045000e01b42c28f2680db007c036864d1e4d01b600f8001024a01147f28f230016007c22c8001018a3cac380852f1e4a1abc03693a2824b007c7944007803e001c794411182b64ba2003c01f0bfa04440e7801f022204942a78f210016007c01880690802001c72a8f25028a069c0178edc8253007c7914125803e17f432c4117803e3c82088c00b003e17f400080450ac2116421585890ca21c1479580c5049a3c84005801f00020224a8b882310523f54b1581051856052c72c41058dbe52dc38088d481c3000432180c501c103a681480e18c7a002a06cc4a7147102be885800a8157007c792404581560112031c01f1845011600f80631846007c00592bf085650dc0318a830d4a01141148003015e091449940af80164afc2158c6900c7002c95f842b008a116400b9437015e0aa432680e100c605b4005801f0c9a08a4001826b254e03647bc892f127224cc21a8ff1209e1adc9f18925124e0d4433e89370ebe07ba06cc01f0016000c953826b0c9a08a406c892f127224cc393871f1fe24f8c51240d9a54e193477a8da101e224bc09d86171fe21a7a031c00b003e4afc215806301b23c92070c00b045e085c35440d9803e002c22c80af0c9a3cac95f842b008a50dc13580e901b2185c08282170d52)) (q (ReplayFast.packedGroup 6 0x6ac01241bda30e09e20d5c00100161bc4821801309023af2032c06502f204120d4c0b900d105d60208174820318ec0804175823e05d20cfc11d02eb05d403f419b800e298c11a417da26205f20cbc05d023a00720cac0870982493c0a1816b24ba0174058418f86d601a20c6c241008a18cc0cc410b800e042a0c5c36d13fd058e0208163029e020a0bdc08700ba02ca097c05d007e04bc059415580ba00fc05880b302a3020c559800280d301a40aa413d80d20542040c0690279000e04080028107020c001407f80fe000a042c0850005047e08f8002822b0454001411d823a000a0bac25b000501f603e800282e70994001416f84a6000a0b1c25f0005053e218800282330464001403d807a000a01fc03f00050106020800280bb0174001414b867608fa02ac46500a904ee2ea86c6811b13bc0464129800e3b9a078c0f100150496a8292348243466c0054073817e01ca027c04f045d045e06690dc8147028c12140fb8146085a07bd2d7009903964e8818a81bf028c28d408180ba0202041c05d010501fe02e807e81af028c83f40cf82d24d22066c2450015032e0038c3c80930124ae68071295e3532052c0a51ad60a446ae4049809257340a180711a99031e04787db03d502f61b5816c8157021c0a785fb0da60902039c021017a0842027c2150485002e9ca80cd00e60004094804f00e6013401a8063022e002c06d8145032901ee0ae85ac809f01cc11a81ef0a9600040268089006a01a40438415081204a40ca804f098a07d40628221086614bc32486410baa063409282250bc21c0455c87c315821f74252841880e701a4043804d0156018c036807b031a1d6406f8073032a4eac03c80ad031e44247e295130a4615640674073809a02ac0368141261e1f6c3ba8479212a436c03940ab809a045ca80806c80f7043c026808718ca19340ca81f5028214ec3ed960b08f201ce4598128809f013420486510c8619340558225024a06347ed85e10fba2b3c3858194809b001c0b14049834608240bf814302f5011e6d38f4923aa3de2022c5f1048100de0038037008a011c02e803f113e4ce459f8d911b3a01246d0918d09021f8c3fb81d1180a36946d394850c9a368a023d3950006011401b80071b22367402380711ac5011e02280371b3a001c6c88003008e19346d3848124ca1f8c3fb8c050c923682023c0371b46001c6c88045167a2cfca42823b1b49011601b81e7000e3fcc6c880471ac608d402284330c8219249e08da4808f001c01b8ff31b222cf459f8087008e0124001925f0aee368a024c43103b1011e00380371fe6368411c81a303ce021c0238da318ca3544024813d086626ec4578d9f2c1e05bc5014049810e01740f2864d1b4e1abc1f6853b02ea0a6c0e490e0808f001c6c8948524be36941078002806f001ca78800303560aec0248431006e41dc7a14037806e53c40018047009210c4147808725ce1d648ea87751eea4254632864d1ce63de40a0932a8093017401f81ab0576020c1168fe2808f00dca78800300ba00fc44f819f02d60a3c0038049086219240ec804718de0bfc62e4049806e53c4001819f02d60a3c0038be7008f3cfc29b80ca806f53c4001805d007e227c04381e50356067c01b828f03ce001c0238049000207b40e581f90462046407a84310172055c1508365009a3cfc7a08e610a52431423c80e7037a2752026c001006e01347b28e73253e3db2026c1e70172055c19d821921aa04fc2328b148093011c02e803f113e06ac0cf828f000e3af47578bcf258a10c476090d51f7a05cc029404780ba00fc44f81ab033e0a3c0f38087008e01145e792c508623b0486a8fbd027e075488788c10dd20842023c0071d5e01160e5854b11a202e410c9134808714dc94180cb0ee605ac82881f3016100ce0cb80c6805f068c01981a912f200bc4774033922a236c017c1fb06da05b200fc97912ee12bc4bf4007803e001c9ca80cc800f010c0198003005e4a9c09e8045000e24aa022c0430066000c01792a7027a011420f8928800f11e40218033000600bc953813d000e068c043804901f204840268375008e1092024c0070066000c021802f027a4a9cab2404788ca04ea017c033005d007e02180470066000c00f802f254d007e02380330006010c055802f003d011e0038033000600c489b8049008e045a024c073008e001c019808700f6123c0218033008a04f402780490a923f948a081f480f7123c00b81a3135e118490c4073808602ac023c0472c2601ec023848f000e00cc00180310346011404380d701ca042403987650ed644743d8932d08c2556407d8ef701ee29741478177206a050474740fb891e15f42c7814a81cb011c07280fa8297449418c88b681cb499c026848f1096001c0d180872a8e059c1a6834701ca066c01080b081f7011c933804d091e010c06b804502ce4bec0728329004e02f42cc86690ab2087a06bc07b008e123c0ef9219008a16042ca848f009a001c0d18033010e06fc19d8333224a3fe4226407b808e123c0268045009e01ec25080fb04064c5203dd613008d013e022808700f611342ac804f091e010c92d9225242e126a03dc4c708e1013e2478045010e184490b8220808f0114023857d0b26001c01980030062023c0d1856100f63174778828f021e013c0bb84052aa5) (q (ReplayFast.packedGroup 6 0x3f608c807881af01e402e80870162152c047811f01ae4f240dd850081af01e411a854b0d7e4072047c079029e08d203cc0170d3601e402e80870162023c07e407980ba021c0f280b100f2035c0478df481af017404380b100ca005c26380d7023a0772089c2950225052e37880a4825b02cc1088277045103f607e821080f305ec29e808700f2017404381e5016208446fa80fd82060d3407e817b002e021c02e8155007e078c0a7821b00fd023e0bd808700f301e41408fc880fb001c324807d14c6021c9978221130e19340d3808f0be2011403c84e909d6261409683390422008400c9554825b413c252898e811f023c03ec12d00fa152c0bd8649010e005c0bc814b019615ca0a5c119007e057403f821903a504b615381ff18be033c464938f0be2017400b80870c9209040588211099613240818df5069a4d34096413b9bea04b60ab812b807e01fa093c20103150496992849d09f1004e009800d1d7d03ce00682790eee20ac378949d0db6178482184790ede1024a6580f28243003401a86f10259047e3a193e281a707ec0b640bd802e021c0f2945d016102a60fd80bc801b001c015854b046a003402e814f010e01f408c803f02ba074c03f80b90432005c0f2836b039e19a432e8597244101f6043800d00ba07940bd802b0a9618fc054864d046a053c7f7807d01720004080801702ba074c10c857303fa318463c852f2c9102a60068015807e046403f400d802a0aa4006408f8c92066a03dc00714c500360d1800b005600d400a807b23aa19242a5800d054642740ef80a900824d6a006c045010e03a403280cd0002193406286490a9608d400b8081125e24e45fb81cf067200347b98505037e24b200ac02b1fe6023c0d1800b002a00d2047c08f0002021c110408f823e034c09581e70346023c01a802b0fb6410c14681c10335047e23c802b0a9608d409d805481a700ac0b081a30016023c01a80ed1ded023e7f9802a808306a41b89112805700ac020863f011e019c7b4408f800200ac326804100ba07e404380b1018a18fcaab808f0a6a001c01f811900fe02e402284b901a600e495a813f260241ac333865f03e22e92069c00100ba07e404785351b4a1bbc6cf408f9ee6369c29484810ce639e2020c02b0c9a068c005815900f600d42da91d5011e12044198121027e051402885a103f201043578e78811f16d404380010c9a031400b80850d5e0104352863f2832413c7f78fe5066e0cd40938f030e7a3bf2042c64d1ed501060038a63131d00ae0ac808f1b46023c7b3808f002e021c01580d300ba05ec05880f518de01040a7814b023e0212020c05d03f205941ff812502ea01040e541658002023c637808700ba079401c801700ca05940a281cf02ea036c0c3828f1e0d059602e81f902de0492069c4810346001c043812d02ca019407481c514c62612015c481011e068c0038173005604b406981658c820592069c59b0102034c4984173811e56142408017010e019407487db038a075c09f8baf194505be04380e900ca005c02e817503f22ebc0e7411f823e02ba047c173011e002c0b74173810e023c005805d016203d40bd801702ea018c057408f811e12040d18017010e0684852817300ba05ec0ba80b101ea075459f80ae83ab068c0478481034242940b9804102ea0a4c0e5c05d03f2021c0f28481002e046403f80b913f6073c0a28ba08343023c24081a302b205bc0b9c035052604b20b7c5fd0055052e0b9816f034100ae00b8007010e017401f81190056079403f814f0172052c0ab412da08600d2047c1a3011e04b40ac8034825b023c005801585260052047c17b00ce05c47b4402b807e0464001401580164b9c3b990510eee1ec407080cd0346002c973877320a21ddc3d880e1045a474c2b0904308f2023c03d80150d5a4a9a00ac00b25ce1dcc82887770f62038411b822d23a615848218479058a005c04386410ca204b4015806501d2005414f81cf12821aac3528465153d00ae00591d30aca021c000822f25ce1dcc82887770f62038411b876f1056410c23e8485058a022420481d503963be436784c3259e14bc01541d580023bca0e5c08900163be4261870100564b3a096c087000208bc0ad85ad1e223c3c783812d1e0105960058001051a0a4c1478651038247cc2b0815b244224040b28f110a5e3c1a0e2c017000e021c95e814b039d070609f80010ca24fb40e08f111e1e1cf478341c183be2a12093c86729250386178907905760144082407b806a00940058649008a021c093904308f206fc03d92a70102038203dc08701d20194151807a837f12740fb41278c92021c0748065051a0a3c03d8ef4815304fc96e8a4880f719344d98017000e021c5318221046a069c4c789870152149c252829b130a03e40e081c5257a076c1a740359ac6002c012807b0c3600d400381270c9a02ac5318d9f2702369a093c00b004a358c01a8da1001600946b1807b1b46521409381d71ae5049e30d84090bc23f6c6cf8d51024e1f72074c16901d202d203dc07b1b3a00d40cd407b9b4a499424087e30c7e3f546d18643041500d66cf803524ca1f8c7ea84810b7e19441054035806a10240df85bf039652142f094cb0fba106420d84790ac236746b982350bb201ea0e5c6411b4906fe6ce81ef1aa106ae29a8ab4804b) (ReplayFast.packedGroup 6 0x1c04385ff00fa1a2482491bf1f820ebc1cd833901ce097410895970929028e043871b018901f603e898313021c7c4bc407d80fa26d439689a680fb1c8439389a480b7242447f8721120d006e01980870e360e8c06980a9073e0e941b7836d00fa006c02d800f0e361544095800b1532592411b853b1d2d016e043807325a5006e007871b00660e8c04380a9074a034c1b7836d00fa24140d2839f000e4e5412e80e708f204ac0058a99019a08dc71f80b7174a038c34b801b0146592402d86490156410c02f40b7801e1c6c01983a3034a021c05483a501a60dbc1b6807d120a4e54095800b1532033471f8237073e097408282bb000e039cb0c847907ca012c05196490c920bcc8bc87ad00b61f7c055903b00bd02ae0078d5d0a7240aa051c08701620414288926c80fb021c069836d071a0e7c1d180ab001e001c07389db00fa028a055c00f010e034c1b6836f0402001c2a892750ce2276c97b408fa09e0dd41b9807e806702ac4a88033127e1c9c0478946806702ac4a88033010e1c6c069836f128225343918465128d02ae043871b013f0314027c087009e1c3c463863b0a3202d2019c0870e36000401980c512a100ce007802b0002001c37f808f128e00cc29a8f4b0c821c047a8408f88ca2502046c0b70046074203cc0ff026a01e203ec23303a101e60d780ff088602c2019c94712a21c8c393871f129a24fc3a2894e801f059c007402f800e3d12014c2932219003e017800f00f2023c04380f913fe0d9c19a818b002e0ec41dd86e914aa01cc1088df5003202d4aaa8281005100be0078079011e021c07c89ff06ce0cd40c580170dd229540968df500e6006405a955504ee52ec014c4ed0899003e0148079021e003a009c2770481003e04f8ff3011e01e46b18017000e0a7c00780131d721ba401940139ac6002c012803301da3a82007c0790016005c047807d0c361ba4055800f002603b474f400f80f2002c003808f00fa3acc75b873d001e3aec3288e9c802703cc0094029813e02e401483ab11c500a605c802f013e030c2da86f3074a239c47480290baa23ca014c8e900f2002c003808f00fa0a6c046872f095e3b6475d8ed700520672061c00700f223a404681fc8173027c003807911ea4ee405c88e3018615243288a63034d030e043808f00f2031447b80d70186239a06bc6c109b60d4c390868281734ee447a802f013e021c26d80b92772001c04385490ca2190c0d384fd036610d426580b120ba0e7c3a840b9818a46fc47b88f30e3a1b0433f86e3073e215447387d906be2a9a017c09f00f2002c043808f09b602e401788ef0a7a031447b80c311ce0fb406b88f50d8203741c991bf11ca23cc33f868081bb02e4043802f11de14f406288f701ae23d436080790016023c04f80c311ce0fac1f684db0d06238a06bc09f005e23bc1d584f101cd030e00580a901a60dbc1cf83a511ba23cc47188f5019a08dc64f402f811e02e446c809f010e149c0d680eb005e0e940698b1929f2040a05cc09f000e021c04780790e36152432881a711de03ac0d983a50e7e041405884fd1632049447b844b099a23b413a81030a0a43cc0d4820701b9027e03c809f0186035c080832301e2248405c8327027903c603c808f01ee03c407e832700f2002c0038087011e3a5495380250242194423c91bf04420ac2078c00b03ce08dc07880b906ca04f2080c079011e027c06180f70016035c043893b021a04040f3823701e202e4054813d010224fc1dd833506e616d44a68359096a1c944a389510a7a1ce2086c5490de6069c4a383bb0d7e12d44a64101813e030c06b88fb01fa24ec26d835706361ef43c78149024604041dd86f9021a1aec4a684b5128e13cc8c4410d810e023c086892106e6253425684b5128a251c29e810303ed043611683771282175435b4101810e023c069836f129a12d425684b3128e25144a1853d264a07da07ec10f00f1030e06188de81af023c03c80d701ef043c6b140d780f2002c047810f0de1030e032809f00f2002c043808f01ae0bb417388e711c203f437880f70186034a07bc00b05da239c11b80cd01ed03f603c800b046e0334032808f1ac6030cb2180f786de0d8c47988e304560672061c0070a9219441fe874d034e06cc05e80c281af2364032809f00f2002c04788dd01ae0a4c6b180f70a9219440c780ea81ef358c04380a911ce06b414d40d791b201f404f808f01ca035c03e80170dd204346da40d7811e01f407280790016005c043828f02822954727832725a61ba4039408f81ae001c047807d001a01e40058001010e08d485282411e8a06fc53185d51b220a4c2a5829f153d035e06b844b0bbe001c047807d001a01e4005854b046a42940828f4514c617346c880190bb200c414990cb20e21b6c5d540d7800e01e411a8a6300fa001c047800d1e8a09dc85282350a96112c2ef8079001619446c88031052641c436d84f900024ff444b8a9e811f0034003807d1e8a3fcc07b8d9100f2002c4e987770ee61ec482880e1046e3b9a046c64114c501e601f80790002017404780870a9605ec05881e52456040406b80fd023e05840e98751011a06320b0c07901fa01fc05c800d00ba021c0f2889f06d6057606581ce823f03f403c8001011e017404380b12456152c06b89d502f613b427b921f0319)))) (q (q (ReplayFast.packedGroup 6 0x940b88022804b14840364023801e019c766402180de358a00dc03f00ba067c0f1401980ba021c058817b007a027404d827702621132009c0071d5d0046009828d26d6004c01d8071051a1c6c00885f100ee1864324801900160204953809115310066007805300e2004401d8013051a17c430c8007008a19242ce871b00ee01f4043805d016241f428880a923050046029802300260a34046803b00e201f400d813f0032008404f8025009e00e4240801102f9009604f8013007601c403e80a5027203640c884810ae208f2010c00f010e0174058816b002600ec038807d0296573402c819501550066007801300e2014c011803b00fa002c0a58049001e004c0118053004a064c01d807100fa002c0a595cd0a720fb400b8087051e016414990d102d6303c7278109016202d405786730042006419190a0804b004c01d807100fa002c0a58025051e0a4c78385551c9d009600780710026002c01d807d0092052a00dc05300260a34046803b00e201f4043871b004a08bc00d800b029600cc00795cd028e02e200dc00f002600ec038807d010e1c6c054855100350096009805300460a34046805b002601c401d807d051a021c38d80a3016207940b580a7004a023c05483dd173d02a606980a906da04aa012c00f002601c400580252b9a016405cc1430157355c1488d4c8147003c02e800b004a0624ae6405b8e3601dc019c013007601c403e80870e362414019805a80a7004c146803b00e201f438d9481070205a40a980a68047004c01d807100fa0a3400380870e3607ac2f88045019e014c1c08289014e008c09880b080a701c4003801303d600ec14685f10c92186438d8077009a0194029828f1b2e08e47f2803b173e00ec03882191531014e0078007002601c40f580cf002e019401d828d0be2192430c90e9008a16740c9834f0e3601dc03e8d711dd2014c0488b9f120a0db41c786350511024638d8fe480fb003c1468007000200ac9ca81eb0be2011410e86190c921672038c0a30122004c1468017010e019407480710d4a01f40e78373041901c638d8077007601c45cf40a38122004c146803b010e1c6c0518077173e034c05491ca81470244009828d0e36175c17d409180761c6c03b8071233901f63528369039d01c6007806500260a347fd8017000e021c38d81fb009601c4054836b000200ac0e7804d1676199c33581d7052613640228c5280e3003c04381fb0e36004c1468065002e42bc1b180d30056057201dc00f00760e0c38d87bf244101660a381e9254500ee009828d26d600ea027c11301c900ee0078013051a023436d80590122013c06c813902fe00ec240807103220c149294071808a12e40d5404f801e024402c8013051a023403e86db0e36013c02284b900e200ec0d58d651b5e14ec03380f70172049c14d4071801e35746ba853b07da120426f8649100247b477a404f801e024402c8013051a023403e86db002e001c043871b01de02ac05295cd009e14ec24080711af635f405184e7047a1ff454e87e124ca02da051c00f027e050c6a684cf25420e0434a844b040901c60328013002e021c01d80710522017405880a3027e050c6ab803f017e55540e640a3890214ec92c84e68123004c146808d00b2028c061807d0db602440058c5b013d030e00780070e3603bc027807d0db6004c061814b1fae5732061c00f027e1c6c0058209013e069424085350aa2265a051c0590072004c146808d00fa1b6c00b80450972030c051800f0be21b6c146828f0de23f5c0a08bff11163922061c03900fa1b6c00980910147002c0d5809f801e019c0c14091801e0a3c37892a31fae1dd478190950372019a02cc00f00fa1b6c0098007010e1c6c026809103d60fb40228099051e3ba429d8261028e016402e85510a2202c204cc0071b2101f60078013000e00ac03e80991b220134009828f025102660eb800f0e36005c003808700ca02640108019013e1bdc022909d08da0e74952409f801e0e0c07480ab0dfa073c348948a8133003c38d8065010e03a400b8007013202ac12381ce8133003c04380b101ea0e0c03280e90002005c022909d09b20e743358475220d01f6146815f013101e640a8e6680ef021c04f403386de034a009c00f00ee00cc38d8087073e004c015800702b201e41d283a3071a084c03e86a50d4e311459d8b9d028a27d203ec3fb010e07ec00b8065039d01e60fd81c70386072412e80b080ef01dc0098001010e1c6c0628b9f002601dc03c865f0cc61c6c0008087018a01f44c889930e4225d203ec00f0002001c2ea81b3020a07e426c818c80f3003c38d86bb002600cc19a83370d4a005c00382a7048d01de38d80870026000401983af073601e403e817b001e185c077827700ed01f600780130e3600cc1d7839b00f2001c152861700563d14077808700021b6c02680770bbe181c416877913a63642027c00f14ad004e01982a50025006e04791828027006c019807d29a2004c02780a30173002c1f682268147003c00380251ac621e471e8eb11552017c4d4404f854e00ca009c71b009e05ec0b8871b011e021c02e80b10146004c8c1408f807e005c04386a5011e02de0a781548147021c02e80b10146004e288801302f502ae007865d0cce1bf2051c71b0c2e06640a781a680fb028c007871b0aa2) (ReplayFast.packedGroup 6 0x1642948008800f008400293950006003c00a800d0052013400081770eee1ec400c800700110066017957e802b4e540108005005e003c00a804d0052017c00c8061010a08e49b44019a72a0084002801500be003c009c0290026005e00280330a6e00c404a4015804600ac005800f002a040c99d813a802b006c00180050042002c00a800f007e064c2a180ab023a0c8c09583730a2e11e481d87e70ef2005c05792a2802f00840529505058d00560118003001e1aac19d834b0d4a1a9c0598157002a02ec2a180df00aa2b0a00ac00b0029003e00b80cb001d005e00b8019003e31a4007401f901a001200cc0050526018c00740178042001400b800f00fe029c5d78185001a06543784017800a0084007807f014e00340498bde801f006c0058016800b006c0018011001600142a1800f007a026c04e90a504e6021c032865101aa0344095821902ae0dcc00f400f802200cc00281e10002003a002c019000a367a00cc01b0016008c008803d013a09cc0ac8019118202e2002c0990022006c0058033004200ac036800d007e01cc0168223006e053c59f80270256003c6d08da3015a001481192c2806f006c0058023167e02f2018d02f0151008632680038036002c001803b002d000e01080030062003403480530091000e0058041008600fc00d8023001600bc0198031001a02d405e80830006012c01b808d045a0424147814700ea1ebc03e4043801600f404d809d000603240434041808201c405a828f005e02d402187770f6201da021d2e700610106005801b029e05c41548198806b14dc054403382d6008a017c2bb003500ae00880b080470044023401b801605ea008c05d0017002c018801b0056002c00880228057002c010d39500e1002e328800b003600bc0158021011100ae01780990ca201ec00590a5254e0204015402f8ca2008c93287e704c600bc006800b0036497c01981171ac6429474b4033805e015c6d0402f8016008c590801a8047002c0198023005e002a019c06f001a01aa011c02300b60604036402f8036008c036829300de523c8e940238016006c852806f24be016a00dc02f00460aa400d8033021e14dc04c92650fc61f9c84a826300f250c40b58051008d006e15480350c9a010a003c0070081005e00b801a8053001c0f54021804200a205ec01702a1021e043812e80e7021c039401f8042007a007c00f021502b604380ac802300443a54067801e019a02fc00f000e017a05cc087042102de00795cc816b00440fa40b3800e003c95e40b1810e0792057c00f1c8102ae00b80ae815300840da40a7801e320a052c0070b35028e00781828123003c7c2408f801e321a046c00f0022322a045c00f1df902260038f42806300440184085801e001c7a6407f800e314a03ec021036101e601081b680ef0084179407580420bba038c0111b4d01be00780071e7d01b60078d9c80d7003c75e406980223a8a030c007001e3ba202dc00f1de101660038eea80a7004460c404f801e3a62025c01117c5011e04380b08087001c0088d9a806f00445aa4033801e00cc006800b1b3a3af415b810f006e3bc2019c007001e0aa46c94023805e008c008800f0109008e017800b0046022c0178021000e008c1308eae8047003c00380110c9a008a017c00f004200bc00680331d8609847b34033a72a368a015c021034e1d3c50d4027807e04540cb4021801e00cc0038021272a010c013800b00560204953864d0b3624c456480612506051c3bb87730f624144070800f00c22b240f58481018d00ae3288032804f00cc328808700ba02c401f817b008600cc00b800707ca1934032859b008e197437683292976012c01380d109ea1ad4015404b807e0174016812f04fa0eca023c00f0086001c019864d0b3605ec0b8808700ba00fc01081a3008e0ce419d811d064604ac5d2827102a6157c1088543007e05ec02e801701f619ec060827f0629011e021817b00ca021c02e80b1007e005c05e81570d7a01fc041842f001e001c95e8054808700cc00b800700961934910804300ba05ec0b1819f03c61974a844043a766488403280330c9a19440078033000e021c01081a300d2576c1b8833d00e6150c531802116c623a2019c011272a369c007801103ea0084003803b00660124777828f1ea6021c023810f046e010a023c01103ea00840039395007600cc0248eef008a011a024c011001e07d400b80872a023c148ea8f89030202da022c017010e02da01dc01118f100ce9e7802100224e5400380331e92004400795011ed500ce0078011000e366c6d881951ab500ae376869c804700ac7a440218042008c0078011005600c60038f48804700840ad80210046153c1f280258232074a011c00f0042153c011802b000e0f94019803b004a00c4066865100f101060078f550a523d32018c00f0a9e074c08d8109010e001c00b802b0c9a044407a8031009a00043288041125e01144e9877320a201ac02880b3019602ba022c00f1eae14a47a740258042153c1f2803b03a60424011907b004a01d201dc15b004100ce07f814c804b003c01180210056013443580310c9a02240038001019a0bb404b86430ca23d143b78f5f1eaa52dc7a6402380420564007802100560262010c021272a358a010c013001e008403681bd1d790086009802102f6)) (q (ReplayFast.packedGroup 3 0x84002800b25461dcc3ba87e1212a0034007800721aa3f4c05380450121001e00380030066022c02785310151003e00680050042001c00192a30eea3f5400b8481284a4dc476885711d3500360018021272a0014019800d25461dd484a814b006a02da006c0050036002c0038021007200340b8809f0902003c06d8186801f006c0058007000a05c404f8295026e041c099400d80160044006806703a2028a006c0050042001c01c80970eea3f54240942526e204dc2b88186801302b40004007a9a20002001c001002207e2000c0030ca2002c00180150a9e000409f840100490006001800f002a0034000806f000e) (q (ReplayFast.packedGroup 1 0x2c0a38bcf0011002e003813f0016019c00480a1011d002600080090022002c01f80bf004e4ab400e4007800e00349ca80210006004a006c06f000f) (ReplayFast.packedGroup 0 0x880011fa200140018007027e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34537 : (runProg 6 (evenMask 217) (s34537,get4 s34537 0) p34537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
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
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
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
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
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
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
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
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h35 h36 h38 h44 h72 h74 h85 h94 h99 h102 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s34537 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3747,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z913,Z5192,Z913,Z913⟩,⟨(R u94 Z1648 94),Z6381,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2771,Z7112,Z2771,Z2771⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4039 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u85 Z1083 85),Z5508,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u44 Z2128 44),Z6662,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z2950 57),Z7387,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z555 91),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u120 Z1240 120),(R (R Z5996 u35 35) u99 99),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R Z2381 u102 102),Z6804,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3219,Z7554,Z3219,Z3219⟩⟩,⟨⟨Z754,(R (R Z4857 u8 8) u72 72),Z754,Z754⟩,⟨(R u94 (R u85 Z1481 85) 94),Z6158,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2577,Z6972,Z2577,Z2577⟩,⟨Z3386,Z7835,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z971 91),Z5367,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1753,(R (R Z6458 u35 35) u99 99),Z1753,Z1753⟩,⟨Z2823,(R (R Z7143 u35 35) u99 99),Z2823,Z2823⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4444,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 Z1127 85),(R Z5768 u36 36),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z2221 u99 99) u108 108),Z6702,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7409,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4784 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u94 Z1344 94),Z6022,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2432,(R (R Z6850 u35 35) u99 99),Z2432,Z2432⟩,⟨Z3268,(R (R Z7654 u35 35) u99 99),Z3268,Z3268⟩⟩,⟨⟨Z776,(R (R Z4884 u8 8) u72 72),Z776,Z776⟩,⟨(R u94 Z1539 94),(R (R Z6260 u35 35) u99 99),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2593,(R (R Z7005 u35 35) u99 99),Z2593,Z2593⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3839,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1006,Z5400,Z1006,Z1006⟩,⟨(R u101 Z1894 101),Z6546,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z7304,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4640,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1157,Z5851,Z1157,Z1157⟩,⟨(R u37 Z2285 37),Z6730,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3106 57),(R (R Z7457 u35 35) u99 99),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z673,(R (R (R Z4803 u8 8) u36 36) u72 72),Z673,Z673⟩,⟨(R u91 Z1385 91),Z6078,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2465,Z6880,Z2465,Z2465⟩,⟨Z3300,(R (R Z7736 u35 35) u99 99),Z3300,Z3300⟩⟩,⟨⟨Z810,Z4945,Z810,Z810⟩,⟨(R u27 Z1558 27),Z6304,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2673 u36 36) u56 56),Z7034,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3887,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1032,Z5462,Z1032,Z1032⟩,⟨(R u120 (R u104 Z2043 104) 120),(R (R Z6584 u35 35) u99 99),(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u121 Z2932 121),(R (R Z7353 u35 35) u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z504 74),(R (R Z4737 u8 8) u72 72),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1194,Z5969,Z1194,Z1194⟩,⟨(R Z2351 u38 38),Z6774,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3175,Z7507,Z3175,Z3175⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4820 u8 8) u72 72),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u27 Z1402 27),Z6115,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2541,Z6936,Z2541,Z2541⟩,⟨Z3341,Z7768,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z866 65),Z5041,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1597 91),Z6342,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z2703 37),Z7077,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z925,Z5297,Z925,Z925⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6388,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2778 u38 38),Z7116,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4080,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5545 u36 36),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u74 Z2150 74),Z6669,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2973 121),Z7392,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z565,(R (R Z4767 u8 8) u72 72),Z565,Z565⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6008,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2401,Z6823,Z2401,Z2401⟩,⟨Z3237,Z7559,Z3237,Z3237⟩⟩,⟨⟨Z759,(R (R (R Z4861 u8 8) u36 36) u72 72),Z759,Z759⟩,⟨(R u85 Z1493 85),Z6164,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2581,Z6978,Z2581,Z2581⟩,⟨Z3443,Z7839,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3814,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z980 91),(R Z5376 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1763 u102 102),Z6473,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2828 u56 56),Z7162,(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R Z323 u8 8),Z4528,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1131 85),(R Z5776 u36 36),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u44 Z2229 44),Z6713,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7428,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z640,(R (R (R Z4789 u8 8) u36 36) u72 72),Z640,Z640⟩,⟨(R u94 (R u74 Z1352 74) 94),Z6028,(R u94 (R u74 Z1352 74) 94),(R u94 (R u74 Z1352 74) 94)⟩,⟨(R u44 Z2436 44),(R (R Z6854 u35 35) u99 99),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3276,(R (R Z7658 u35 35) u99 99),Z3276,Z3276⟩⟩,⟨⟨Z781,(R (R Z4889 u8 8) u72 72),Z781,Z781⟩,⟨(R u94 Z1543 94),Z6277,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2621,Z7022,Z2621,Z2621⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1011,Z5407,Z1011,Z1011⟩,⟨(R u101 Z1899 101),Z6551,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z7314,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R u74 Z486 74),Z4668,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u85 Z1176 85),Z5862,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z2307 101),Z6742,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3132 121),Z7475,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z694 u10 10) u30 30),(R (R Z4807 u8 8) u72 72),(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨(R u91 Z1390 91),Z6086,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u104 Z2475 104),(R (R Z6892 u35 35) u99 99),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨(R u120 Z3305 120),(R (R Z7740 u35 35) u99 99),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z822,Z4963,Z822,Z822⟩,⟨(R u27 Z1565 27),Z6312,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u120 Z2680 120),Z7054,(R u120 Z2680 120),(R u120 Z2680 120)⟩,Z3589⟩⟩,⟨⟨⟨Z141,(R (R Z3976 u8 8) u72 72),Z141,Z141⟩,⟨Z1037,Z5478,Z1037,Z1037⟩,⟨(R u57 Z2074 57),(R (R Z6588 u35 35) u99 99),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2936 121),Z7359,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z509 74),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1203,Z5974,Z1203,Z1203⟩,⟨Z2356,Z6781,Z2356,Z2356⟩,⟨(R u94 Z3193 94),Z7525,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4831 u8 8) u72 72),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u91 Z1424 91),Z6130,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2554,Z6942,Z2554,Z2554⟩,⟨Z3355,(R (R Z7785 u35 35) u99 99),Z3355,Z3355⟩⟩,⟨⟨Z885,Z5089,Z885,Z885⟩,⟨Z1615,Z6361,Z1615,Z1615⟩,⟨(R u37 Z2714 37),Z7081,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z933,Z5324,Z933,Z933⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6394,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2784,Z7133,Z2784,Z2784⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4096,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1108,Z5574,Z1108,Z1108⟩,⟨(R u74 Z2162 74),Z6680,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2977 121),Z7397,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4771 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6012,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2412,Z6827,Z2412,Z2412⟩,⟨Z3258,Z7565,Z3258,Z3258⟩⟩,⟨⟨Z765,(R (R (R Z4866 u8 8) u36 36) u72 72),Z765,Z765⟩,⟨(R u94 Z1530 94),Z6233,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2585,(R (R Z6992 u35 35) u99 99),Z2585,Z2585⟩,⟨Z3463,Z7843,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3820,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z992,(R Z5381 u36 36),Z992,Z992⟩,⟨(R u104 Z1863 104),Z6482,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u120 Z2834 120),Z7166,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),(R Z4564 u36 36),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u94 Z1136 94),Z5789,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u44 Z2236 44),Z6719,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u44 Z3072 44),Z7447,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z648,(R (R Z4793 u8 8) u72 72),Z648,Z648⟩,⟨(R u27 Z1377 27),Z6042,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2442 44),Z6871,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R Z3285 u56 56),Z7675,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4901 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u94 Z1547 94),Z6286,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R Z2645 u99 99),Z7026,(R Z2645 u99 99),(R Z2645 u99 99)⟩,Z3550⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨Z1021,(R Z5421 u36 36),Z1021,Z1021⟩,⟨(R u37 Z1973 37),Z6558,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 (R u104 Z2902 104) 120),Z7318,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨(R u74 Z492 74),Z4724,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1182,(R (R Z5918 u35 35) u99 99),Z1182,Z1182⟩,⟨(R u101 Z2316 101),Z6746,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3142 121),Z7480,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u74 Z702 74),(R (R Z4812 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1394,Z6096,Z1394,Z1394⟩,⟨(R Z2484 u108 108),(R (R Z6923 u35 35) u99 99),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3313,Z7757,Z3313,Z3313⟩⟩,⟨⟨(R Z828 u72 72),(R Z5018 u36 36),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1580 91),Z6325,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2687,Z7063,Z2687,Z2687⟩,Z3613⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z3996 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1041,Z5493,Z1041,Z1041⟩,⟨(R u121 Z2102 121),(R (R Z6593 u35 35) u99 99),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2940 121),(R (R Z7365 u35 35) u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z4745 u8 8) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5984,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2367,Z6790,Z2367,Z2367⟩,⟨(R u94 Z3199 94),(R (R Z7533 u35 35) u99 99),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨Z733,(R (R Z4838 u8 8) u72 72),Z733,Z733⟩,⟨(R u91 Z1428 91),(R (R Z6135 u35 35) u99 99),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2560,Z6949,Z2560,Z2560⟩,⟨Z3373,(R (R Z7789 u35 35) u99 99),Z3373,Z3373⟩⟩,⟨⟨Z904,Z5141,Z904,Z904⟩,⟨(R Z1629 u30 30),(R (R Z6365 u35 35) u99 99),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7089,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3787,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z945 27),Z5355,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6400,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2804 u102 102),(R (R Z7139 u35 35) u99 99),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4288,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u94 (R u85 Z1123 85) 94),Z5736,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨Z2209,Z6695,Z2209,Z2209⟩,⟨(R u121 Z2981 121),Z7405,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z602 74),(R (R Z4775 u8 8) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1307,Z6016,Z1307,Z1307⟩,⟨Z2424,Z6844,Z2424,Z2424⟩,⟨Z3263,Z7647,Z3263,Z3263⟩⟩,⟨⟨Z772,(R (R Z4873 u8 8) u72 72),Z772,Z772⟩,⟨(R u94 Z1534 94),Z6245,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2589,Z6999,Z2589,Z2589⟩,Z3473⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1002,Z5390,Z1002,Z1002⟩,⟨(R u37 Z1882 37),(R (R Z6533 u35 35) u99 99),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u120 Z2840 120),Z7171,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z406,(R Z4584 u36 36),Z406,Z406⟩,⟨(R u94 Z1141 94),Z5822,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2276,Z6726,Z2276,Z2276⟩,⟨Z3100,Z7451,Z3100,Z3100⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4798 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1381 91),Z6062,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2451,Z6875,Z2451,Z2451⟩,⟨Z3293,Z7680,Z3293,Z3293⟩⟩,⟨⟨(R Z803 u8 8),Z4940,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u94 Z1551 94),Z6294,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2651,Z7030,Z2651,Z2651⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3881,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1028,Z5440,Z1028,Z1028⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z6578 u35 35) u99 99),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u120 Z2907 120),Z7338,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u74 Z498 74),(R (R Z4733 u8 8) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u85 Z1188 85),Z5960,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2325,Z6767,Z2325,Z2325⟩,⟨(R u121 Z3150 121),Z7488,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u74 Z708 74),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u27 Z1398 27),Z6110,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u121 Z2519 121),Z6930,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3322,Z7761,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z840 1),Z5029,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1590 91),Z6334,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u120 Z2692 120),Z7070,(R u120 Z2692 120),(R u120 Z2692 120)⟩,Z3619⟩⟩,⟨⟨⟨Z177,(R (R Z4016 u8 8) u72 72),Z177,Z177⟩,⟨(R u85 Z1073 85),Z5498,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z2117,(R (R Z6600 u35 35) u99 99),Z2117,Z2117⟩,⟨(R u121 Z2944 121),(R (R Z7369 u35 35) u99 99),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4751 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u120 Z1231 120),Z5992,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R Z2376 u102 102),Z6800,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u94 Z3203 94),(R (R Z7537 u35 35) u99 99),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z750,(R (R Z4852 u8 8) u72 72),Z750,Z750⟩,⟨Z1447,Z6154,Z1447,Z1447⟩,⟨Z2570,Z6955,Z2570,Z2570⟩,⟨Z3380,(R (R Z7793 u35 35) u99 99),Z3380,Z3380⟩⟩,⟨⟨Z908,Z5176,Z908,Z908⟩,⟨Z1642,Z6377,Z1642,Z1642⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7093,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3749,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z918,(R Z5198 u36 36),Z918,Z918⟩,⟨Z1649,Z6383,Z1649,Z1649⟩,⟨(R (R Z2774 u38 38) u56 56),Z7113,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4040 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5535,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u44 Z2129 44),Z6664,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u57 Z2953 57),Z7388,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4761 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u120 Z1242 120),Z6005,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2382,Z6805,Z2382,Z2382⟩,⟨Z3232,Z7555,Z3232,Z3232⟩⟩,⟨⟨Z755,(R (R Z4858 u8 8) u72 72),Z755,Z755⟩,⟨(R u94 (R u85 Z1482 85) 94),Z6159,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2578,(R (R Z6973 u35 35) u99 99),Z2578,Z2578⟩,⟨Z3388,Z7836,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3810,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z973 91),Z5370,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1759 u102 102),(R (R Z6460 u35 35) u99 99),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2824,(R (R Z7144 u35 35) u99 99),Z2824,Z2824⟩⟩,⟨⟨Z300,Z4464,Z300,Z300⟩,⟨(R u85 Z1128 85),(R Z5771 u36 36),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u44 Z2224 44),Z6704,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7410,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z618,(R (R Z4785 u8 8) u72 72),Z618,Z618⟩,⟨(R u94 (R u74 Z1345 74) 94),Z6023,(R u94 (R u74 Z1345 74) 94),(R u94 (R u74 Z1345 74) 94)⟩,⟨Z2433,(R (R Z6851 u35 35) u99 99),Z2433,Z2433⟩,⟨Z3270,(R (R Z7655 u35 35) u99 99),Z3270,Z3270⟩⟩,⟨⟨Z777,(R (R Z4886 u8 8) u72 72),Z777,Z777⟩,⟨(R u94 Z1540 94),Z6269,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2594,(R (R Z7006 u35 35) u99 99),Z2594,Z2594⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1007,Z5401,Z1007,Z1007⟩,⟨(R u101 Z1895 101),Z6547,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z7308,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨(R u65 Z443 65),Z4652,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1158,Z5852,Z1158,Z1158⟩,⟨(R u37 Z2290 37),Z6734,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3112 57),(R (R Z7458 u35 35) u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z675,(R (R Z4804 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1387 91),Z6080,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u104 Z2469 104),Z6882,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨(R u120 Z3301 120),(R (R Z7737 u35 35) u99 99),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z813,Z4951,Z813,Z813⟩,⟨(R u27 Z1559 27),Z6309,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2677,Z7035,Z2677,Z2677⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3888,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1034,Z5463,Z1034,Z1034⟩,⟨(R u120 (R u104 Z2045 104) 120),(R (R Z6585 u35 35) u99 99),(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R u121 Z2933 121),Z7356,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z4738 u8 8) u72 72),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1199,Z5970,Z1199,Z1199⟩,⟨(R Z2353 u38 38),Z6776,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3181 u30 30),Z7509,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u94 (R u74 Z714 74) 94),(R (R Z4821 u8 8) u72 72),(R u94 (R u74 Z714 74) 94),(R u94 (R u74 Z714 74) 94)⟩,⟨(R u91 Z1421 91),Z6122,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2542,(R (R Z6937 u35 35) u99 99),Z2542,Z2542⟩,⟨Z3351,(R (R Z7782 u35 35) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5060,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1598 91),Z6348,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2706 37),Z7078,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3757,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z930,Z5311,Z930,Z930⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6389,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7128 u35 35) u99 99),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4084 u36 36),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5546 u36 36),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u74 Z2152 74),Z6672,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2974 121),Z7393,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z570,(R (R Z4768 u8 8) u72 72),Z570,Z570⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6009,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2403,Z6824,Z2403,Z2403⟩,⟨Z3240,Z7562,Z3240,Z3240⟩⟩,⟨⟨Z760,(R (R (R Z4862 u8 8) u36 36) u72 72),Z760,Z760⟩,⟨(R u94 Z1527 94),Z6165,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2582,Z6979,Z2582,Z2582⟩,⟨Z3446,Z7840,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3816,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z982 91),(R Z5377 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u104 Z1856 104),Z6476,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2829 u56 56),Z7163,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z324 u8 8),Z4544,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u94 Z1132 94),(R Z5780 u36 36),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u44 Z2230 44),Z6715,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7430,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z642,(R (R Z4790 u8 8) u72 72),Z642,Z642⟩,⟨(R u74 Z1353 74),Z6030,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2438,(R (R Z6855 u35 35) u99 99),Z2438,Z2438⟩,⟨Z3277,(R (R Z7659 u35 35) u99 99),Z3277,Z3277⟩⟩,⟨⟨Z790,(R (R Z4891 u8 8) u72 72),Z790,Z790⟩,⟨(R u94 Z1544 94),Z6278,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R Z2641 u99 99),Z7023,(R Z2641 u99 99),(R Z2641 u99 99)⟩,Z3545⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3868,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1013,Z5415,Z1013,Z1013⟩,⟨(R u101 Z1901 101),Z6553,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2898 120),Z7315,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u74 Z488 74),Z4672,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u85 Z1177 85),Z5890,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z2310 101),Z6743,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3136 121),Z7476,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u74 Z698 74),(R (R Z4808 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1391 91),Z6088,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u104 Z2476 104),Z6895,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨(R u120 Z3307 120),Z7754,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨(R Z824 u72 72),Z5005,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1566 27),(R (R Z6313 u35 35) u99 99),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u120 Z2684 120),Z7056,(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z3591⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z3979 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1038,Z5485,Z1038,Z1038⟩,⟨(R u121 Z2093 121),(R (R Z6589 u35 35) u99 99),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2937 121),Z7360,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z4742 u8 8) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1206,Z5975,Z1206,Z1206⟩,⟨Z2359,Z6783,Z2359,Z2359⟩,⟨(R u94 Z3194 94),Z7526,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z724,(R (R Z4835 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1425 91),Z6132,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2557,Z6943,Z2557,Z2557⟩,⟨Z3357,(R (R Z7786 u35 35) u99 99),Z3357,Z3357⟩⟩,⟨⟨Z887,Z5090,Z887,Z887⟩,⟨Z1623,Z6362,Z1623,Z1623⟩,⟨(R u101 Z2729 101),Z7083,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z934,Z5326,Z934,Z934⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6397,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 Z2790 120),Z7134,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4112,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1111,Z5576,Z1111,Z1111⟩,⟨(R u74 Z2163 74),Z6682,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2978 121),Z7399,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z592 74),(R (R Z4772 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6013,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2418,(R (R Z6839 u35 35) u99 99),Z2418,Z2418⟩,⟨Z3259,Z7566,Z3259,Z3259⟩⟩,⟨⟨Z768,(R (R (R Z4867 u8 8) u36 36) u72 72),Z768,Z768⟩,⟨(R u94 Z1531 94),Z6237,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2586,Z6995,Z2586,Z2586⟩,⟨Z3469,Z7844,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z995,Z5382,Z995,Z995⟩,⟨(R (R Z1868 u99 99) u108 108),Z6484,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u120 Z2836 120),Z7167,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),(R Z4568 u36 36),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u94 Z1138 94),Z5793,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u44 Z2239 44),Z6721,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3074,Z7448,Z3074,Z3074⟩⟩,⟨⟨Z660,(R (R Z4794 u8 8) u72 72),Z660,Z660⟩,⟨(R u91 Z1378 91),Z6044,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2445,Z6872,Z2445,Z2445⟩,⟨(R Z3289 u56 56),Z7676,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4902 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u94 Z1548 94),Z6288,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R Z2646 u99 99),Z7027,(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1025,Z5425,Z1025,Z1025⟩,⟨(R u37 Z1974 37),Z6560,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2903 120),Z7333,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u74 Z495 74),Z4727,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1184,Z5954,Z1184,Z1184⟩,⟨(R u101 Z2317 101),Z6747,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3143 121),Z7483,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u94 (R u74 Z703 74) 94),(R (R Z4813 u8 8) u72 72),(R u94 (R u74 Z703 74) 94),(R u94 (R u74 Z703 74) 94)⟩,⟨(R u27 Z1395 27),Z6098,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u57 Z2490 57),Z6927,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3317,Z7758,Z3317,Z3317⟩⟩,⟨⟨(R Z829 u72 72),Z5021,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1584 91),Z6327,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2688,Z7064,Z2688,Z2688⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4000 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u85 Z1069 85),Z5494,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u121 Z2106 121),(R (R Z6594 u35 35) u99 99),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2941 121),(R (R Z7366 u35 35) u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z528 27),(R (R Z4748 u8 8) u72 72),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5989,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2368,Z6794,Z2368,Z2368⟩,⟨(R u94 Z3200 94),(R (R Z7534 u35 35) u99 99),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨Z739,(R (R Z4842 u8 8) u72 72),Z739,Z739⟩,⟨(R u91 Z1429 91),(R (R Z6136 u35 35) u99 99),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2563,(R (R Z6950 u35 35) u99 99),Z2563,Z2563⟩,⟨Z3375,(R (R Z7790 u35 35) u99 99),Z3375,Z3375⟩⟩,⟨⟨Z905,(R Z5152 u36 36),Z905,Z905⟩,⟨(R u94 Z1634 94),(R (R Z6366 u35 35) u99 99),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u101 Z2738 101),Z7090,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z964 91),(R Z5363 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6454,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2806,(R (R Z7140 u35 35) u99 99),Z2806,Z2806⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4305,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1124 85),Z5737,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z2217 u99 99) u108 108),Z6696,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z2982 121),Z7406,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z603 74),(R (R Z4777 u8 8) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R (R Z1328 u10 10) u30 30),Z6018,(R (R Z1328 u10 10) u30 30),(R (R Z1328 u10 10) u30 30)⟩,⟨Z2429,Z6845,Z2429,Z2429⟩,⟨Z3264,Z7648,Z3264,Z3264⟩⟩,⟨⟨Z773,(R (R Z4876 u8 8) u72 72),Z773,Z773⟩,⟨(R u94 Z1535 94),Z6248,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2590,Z7000,Z2590,Z2590⟩,Z3479⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1003,Z5394,Z1003,Z1003⟩,⟨(R u37 Z1883 37),(R (R Z6534 u35 35) u99 99),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u120 Z2841 120),Z7293,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u1 Z421 1),Z4592,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1148,Z5840,Z1148,Z1148⟩,⟨(R u37 Z2278 37),Z6727,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3101 u108 108),Z7452,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4800 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1382 91),Z6064,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2454 44),Z6876,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R u120 Z3295 120),Z7682,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z804,(R Z4942 u36 36),Z804,Z804⟩,⟨(R u94 Z1552 94),Z6295,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2656,Z7031,Z2656,Z2656⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3882,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1029,Z5442,Z1029,Z1029⟩,⟨(R u101 Z1998 101),(R (R Z6579 u35 35) u99 99),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2929 57),Z7339,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z4734 u8 8) u72 72),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u85 Z1189 85),Z5965,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2329,Z6769,Z2329,Z2329⟩,⟨Z3158,Z7502,Z3158,Z3158⟩⟩,⟨⟨(R u94 (R u74 Z709 74) 94),(R (R Z4817 u8 8) u72 72),(R u94 (R u74 Z709 74) 94),(R u94 (R u74 Z709 74) 94)⟩,⟨(R u27 Z1399 27),Z6112,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u121 Z2523 121),Z6931,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3326,Z7762,Z3326,Z3326⟩⟩,⟨⟨(R Z852 u21 21),Z5033,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1591 91),Z6335,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2693,Z7072,Z2693,Z2693⟩,Z3620⟩⟩,⟨⟨⟨Z181,(R (R Z4020 u8 8) u72 72),Z181,Z181⟩,⟨(R u85 Z1077 85),Z5500,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u44 Z2118 44),Z6657,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2945 121),Z7384,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4753 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1232,(R (R Z5993 u35 35) u99 99),Z1232,Z1232⟩,⟨(R Z2377 u102 102),Z6801,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u94 Z3204 94),(R (R Z7538 u35 35) u99 99),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z751,(R (R Z4853 u8 8) u72 72),Z751,Z751⟩,⟨(R (R Z1469 u21 21) u30 30),Z6155,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2571,Z6956,Z2571,Z2571⟩,⟨Z3382,(R (R Z7794 u35 35) u99 99),Z3382,Z3382⟩⟩,⟨⟨Z909,Z5177,Z909,Z909⟩,⟨(R u94 Z1644 94),Z6378,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7094,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3750,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z921,Z5207,Z921,Z921⟩,⟨Z1651,Z6385,Z1651,Z1651⟩,⟨(R (R Z2776 u38 38) u56 56),Z7114,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z4044 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5536,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u44 Z2131 44),Z6666,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u57 Z2955 57),Z7389,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4765 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1248 u72 72),Z6006,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2388,Z6819,Z2388,Z2388⟩,⟨Z3233,Z7556,Z3233,Z3233⟩⟩,⟨⟨Z757,(R (R (R Z4859 u8 8) u36 36) u72 72),Z757,Z757⟩,⟨(R u94 Z1483 94),Z6160,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2579,Z6976,Z2579,Z2579⟩,⟨Z3390,Z7837,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3811,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z977 91),Z5371,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1760 u102 102),Z6469,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2826,Z7159,Z2826,Z2826⟩⟩,⟨⟨(R Z321 u8 8),(R Z4516 u36 36),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u94 (R u85 Z1129 85) 94),(R Z5772 u36 36),(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u44 Z2226 44),Z6706,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7424,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z622,(R (R Z4786 u8 8) u72 72),Z622,Z622⟩,⟨(R u74 Z1347 74),Z6024,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2434,(R (R Z6852 u35 35) u99 99),Z2434,Z2434⟩,⟨Z3271,(R (R Z7656 u35 35) u99 99),Z3271,Z3271⟩⟩,⟨⟨Z778,(R (R Z4887 u8 8) u72 72),Z778,Z778⟩,⟨(R u94 Z1541 94),Z6270,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2601,(R (R Z7007 u35 35) u99 99),Z2601,Z2601⟩,Z3508⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3859,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1008,Z5402,Z1008,Z1008⟩,⟨(R u101 Z1896 101),Z6548,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z7310,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4656,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1167,Z5860,Z1167,Z1167⟩,⟨(R u37 Z2291 37),Z6736,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3117 57),(R (R Z7459 u35 35) u99 99),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z680,(R (R Z4805 u8 8) u72 72),Z680,Z680⟩,⟨(R u91 Z1388 91),Z6082,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u104 Z2470 104),Z6883,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3303,(R (R Z7738 u35 35) u99 99),Z3303,Z3303⟩⟩,⟨⟨Z816,Z4957,Z816,Z816⟩,⟨(R u27 Z1560 27),Z6310,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u120 Z2678 120),Z7036,(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3890,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1035,(R Z5467 u36 36),Z1035,Z1035⟩,⟨(R u120 (R u104 Z2054 104) 120),(R (R Z6586 u35 35) u99 99),(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u121 Z2934 121),Z7357,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z507 74),(R (R Z4739 u8 8) u72 72),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1201,Z5971,Z1201,Z1201⟩,⟨(R Z2354 u38 38),Z6777,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u94 Z3188 94),Z7510,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R u74 Z715 74),(R (R Z4823 u8 8) u72 72),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u91 Z1422 91),Z6124,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2547,Z6940,Z2547,Z2547⟩,⟨Z3352,(R (R Z7783 u35 35) u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5078 u36 36),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1606,Z6354,Z1606,Z1606⟩,⟨(R u37 Z2708 37),Z7079,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3763,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z931,Z5320,Z931,Z931⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6390,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u120 Z2780 120),Z7131,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4088,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1095,(R Z5548 u36 36),Z1095,Z1095⟩,⟨Z2160,Z6674,Z2160,Z2160⟩,⟨(R u121 Z2975 121),Z7395,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4769 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6010,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2404,Z6825,Z2404,Z2404⟩,⟨Z3247,Z7563,Z3247,Z3247⟩⟩,⟨⟨Z761,(R (R (R Z4863 u8 8) u36 36) u72 72),Z761,Z761⟩,⟨(R u94 Z1528 94),Z6166,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2583,Z6980,Z2583,Z2583⟩,⟨Z3449,Z7841,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3817,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z989,(R Z5379 u36 36),Z989,Z989⟩,⟨(R u104 Z1857 104),Z6478,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2830 u56 56),Z7164,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z326,(R Z4556 u36 36),Z326,Z326⟩,⟨Z1133,(R Z5786 u36 36),Z1133,Z1133⟩,⟨(R u44 Z2233 44),Z6716,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u44 Z3066 44),Z7431,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z643,(R (R Z4791 u8 8) u72 72),Z643,Z643⟩,⟨(R u27 Z1364 27),Z6038,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2439,Z6869,Z2439,Z2439⟩,⟨Z3280,Z7673,Z3280,Z3280⟩⟩,⟨⟨Z793,(R (R Z4893 u8 8) u72 72),Z793,Z793⟩,⟨(R u94 Z1545 94),Z6282,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2642,Z7024,Z2642,Z2642⟩,Z3546⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3873,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1016,Z5416,Z1016,Z1016⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z6554,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z7316,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R u74 Z489 74),Z4688,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u85 Z1178 85),Z5894,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z2311 101),Z6744,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3137 121),Z7477,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u94 Z700 94),(R (R Z4810 u8 8) u72 72),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1392 91),Z6090,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2477,Z6918,Z2477,Z2477⟩,⟨(R u120 Z3308 120),Z7755,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R Z825 u72 72),(R Z5013 u36 36),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1570 27),(R (R Z6315 u35 35) u99 99),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u120 Z2685 120),Z7058,(R u120 Z2685 120),(R u120 Z2685 120)⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z3991 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1039,Z5488,Z1039,Z1039⟩,⟨(R u121 Z2096 121),(R (R Z6590 u35 35) u99 99),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2938 121),Z7361,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z4743 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1212,Z5976,Z1212,Z1212⟩,⟨Z2361,(R (R Z6784 u35 35) u99 99),Z2361,Z2361⟩,⟨(R u94 Z3197 94),Z7528,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z726,(R (R Z4836 u8 8) u72 72),Z726,Z726⟩,⟨(R u91 Z1426 91),(R (R Z6133 u35 35) u99 99),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2558,Z6945,Z2558,Z2558⟩,⟨Z3359,(R (R Z7787 u35 35) u99 99),Z3359,Z3359⟩⟩,⟨⟨Z897,Z5094,Z897,Z897⟩,⟨Z1626,Z6363,Z1626,Z1626⟩,⟨(R u101 Z2732 101),Z7085,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z935,Z5333,Z935,Z935⟩,⟨Z1712,Z6398,Z1712,Z1712⟩,⟨(R u120 Z2792 120),Z7135,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4255,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1114,(R Z5710 u36 36),Z1114,Z1114⟩,⟨(R Z2164 u108 108),Z6690,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2979 121),Z7401,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z4773 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6014,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2420,Z6842,Z2420,Z2420⟩,⟨Z3260,(R (R Z7643 u35 35) u99 99),Z3260,Z3260⟩⟩,⟨⟨Z770,(R (R Z4868 u8 8) u72 72),Z770,Z770⟩,⟨(R u94 Z1532 94),Z6238,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2587,Z6996,Z2587,Z2587⟩,⟨Z3470,Z7848,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1000,Z5383,Z1000,Z1000⟩,⟨(R u37 Z1879 37),Z6485,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2837 120),Z7168,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),(R Z4572 u36 36),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u94 Z1139 94),Z5799,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u44 Z2242 44),(R (R Z6722 u35 35) u99 99),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3091,Z7449,Z3091,Z3091⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4796 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1379 91),Z6046,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2447 44),Z6873,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R Z3290 u56 56),Z7678,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4903 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u94 Z1549 94),Z6289,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2647,Z7028,Z2647,Z2647⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3879,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1026,Z5431,Z1026,Z1026⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6562,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u120 (R u104 Z2904 104) 120),(R (R Z7334 u35 35) u99 99),(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨(R u74 Z496 74),Z4731,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u85 Z1186 85),Z5956,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z2320 101),Z6764,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3144 121),Z7484,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u74 Z704 74),(R (R Z4814 u8 8) u72 72),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1396 27),Z6100,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u57 Z2499 57),Z6928,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3319,Z7759,Z3319,Z3319⟩⟩,⟨⟨Z830,Z5022,Z830,Z830⟩,⟨(R u91 Z1585 91),Z6328,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u120 Z2690 120),Z7065,(R u120 Z2690 120),(R u120 Z2690 120)⟩,Z3615⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4008 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1070 85),Z5496,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u121 Z2109 121),(R (R Z6596 u35 35) u99 99),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2942 121),(R (R Z7367 u35 35) u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4749 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5990,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2371,Z6796,Z2371,Z2371⟩,⟨Z3201,(R (R Z7535 u35 35) u99 99),Z3201,Z3201⟩⟩,⟨⟨Z742,(R (R (R Z4849 u8 8) u36 36) u72 72),Z742,Z742⟩,⟨(R u91 Z1430 91),Z6146,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2565,Z6953,Z2565,Z2565⟩,⟨Z3376,(R (R Z7791 u35 35) u99 99),Z3376,Z3376⟩⟩,⟨⟨Z906,(R Z5154 u36 36),Z906,Z906⟩,⟨(R u94 Z1635 94),(R (R Z6367 u35 35) u99 99),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u101 Z2740 101),Z7091,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z967 91),Z5365,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1737 u38 38),Z6456,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2817,(R (R Z7141 u35 35) u99 99),Z2817,Z2817⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4308,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1125 85),(R Z5761 u36 36),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z2219 u108 108),Z6698,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2998,Z7407,Z2998,Z2998⟩⟩,⟨⟨(R u74 Z605 74),(R (R Z4782 u8 8) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R (R Z1330 u10 10) u30 30),Z6020,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨Z2430,Z6846,Z2430,Z2430⟩,⟨Z3265,Z7649,Z3265,Z3265⟩⟩,⟨⟨Z774,(R (R Z4880 u8 8) u72 72),Z774,Z774⟩,⟨(R u94 Z1536 94),Z6256,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2591,(R (R Z7003 u35 35) u99 99),Z2591,Z2591⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1004,Z5395,Z1004,Z1004⟩,⟨(R u37 Z1885 37),(R (R Z6536 u35 35) u99 99),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2858,(R (R Z7298 u35 35) u99 99),Z2858,Z2858⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4596,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1155,Z5844,Z1155,Z1155⟩,⟨(R u37 Z2281 37),Z6728,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3102 u108 108),(R (R Z7455 u35 35) u99 99),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4801 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1383 91),(R (R Z6066 u35 35) u99 99),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u104 Z2463 104),Z6878,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨(R u120 Z3298 120),Z7683,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z807,Z4943,Z807,Z807⟩,⟨Z1553,Z6296,Z1553,Z1553⟩,⟨Z2662,Z7032,Z2662,Z2662⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1030,Z5458,Z1030,Z1030⟩,⟨(R u101 Z1999 101),(R (R Z6580 u35 35) u99 99),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2930 121),Z7340,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z500 74),(R (R Z4735 u8 8) u72 72),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u85 Z1190 85),Z5967,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2339,(R (R Z6770 u35 35) u99 99),Z2339,Z2339⟩,⟨Z3166,(R (R Z7503 u35 35) u99 99),Z3166,Z3166⟩⟩,⟨⟨(R u74 Z710 74),(R (R Z4818 u8 8) u72 72),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u27 Z1400 27),Z6113,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u121 Z2529 121),Z6932,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3331,Z7763,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z859 65),Z5037,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1592 91),Z6336,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2697,(R (R Z7073 u35 35) u99 99),Z2697,Z2697⟩,Z3632⟩⟩,⟨⟨⟨Z187,(R (R Z4024 u8 8) u72 72),Z187,Z187⟩,⟨(R u85 Z1079 85),Z5506,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u44 Z2119 44),Z6658,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2946,Z7385,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4756 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u120 Z1234 120),(R (R Z5994 u35 35) u99 99),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R Z2379 u102 102),Z6802,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3205,Z7552,Z3205,Z3205⟩⟩,⟨⟨Z752,(R (R Z4854 u8 8) u72 72),Z752,Z752⟩,⟨(R u94 (R u85 Z1475 85) 94),Z6156,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2573,Z6957,Z2573,Z2573⟩,⟨Z3384,(R (R Z7795 u35 35) u99 99),Z3384,Z3384⟩⟩,⟨⟨Z910,Z5190,Z910,Z910⟩,⟨(R u94 Z1645 94),Z6379,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2753,Z7108,Z2753,Z2753⟩,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3752,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z922,(R Z5270 u36 36),Z922,Z922⟩,⟨Z1657,Z6387,Z1657,Z1657⟩,⟨(R (R Z2777 u38 38) u56 56),Z7115,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4048 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5544 u36 36),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z2148,Z6668,Z2148,Z2148⟩,⟨(R u57 Z2956 57),Z7390,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z560,(R (R Z4766 u8 8) u72 72),Z560,Z560⟩,⟨Z1254,Z6007,Z1254,Z1254⟩,⟨Z2398,(R (R Z6820 u35 35) u99 99),Z2398,Z2398⟩,⟨Z3234,Z7558,Z3234,Z3234⟩⟩,⟨⟨Z758,(R (R (R Z4860 u8 8) u36 36) u72 72),Z758,Z758⟩,⟨(R u85 Z1487 85),Z6162,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2580,Z6977,Z2580,Z2580⟩,⟨Z3441,Z7838,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3813,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z979 91),Z5372,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1761 u102 102),Z6472,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2827 u56 56),Z7160,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z322 u8 8),Z4520,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u94 (R u85 Z1130 85) 94),(R Z5774 u36 36),(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u44 Z2227 44),Z6710,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7425 u35 35) u99 99),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z639,(R (R Z4788 u8 8) u72 72),Z639,Z639⟩,⟨(R u94 (R u74 Z1350 74) 94),Z6026,(R u94 (R u74 Z1350 74) 94),(R u94 (R u74 Z1350 74) 94)⟩,⟨Z2435,(R (R Z6853 u35 35) u99 99),Z2435,Z2435⟩,⟨Z3274,(R (R Z7657 u35 35) u99 99),Z3274,Z3274⟩⟩,⟨⟨Z780,(R (R Z4888 u8 8) u72 72),Z780,Z780⟩,⟨(R u94 Z1542 94),Z6272,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2618 u35 35),(R (R Z7008 u35 35) u99 99),(R Z2618 u35 35),(R Z2618 u35 35)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1009,Z5403,Z1009,Z1009⟩,⟨(R u101 Z1898 101),Z6549,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2896 120),(R (R Z7311 u35 35) u99 99),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u65 Z450 65),Z4664,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1175 85),Z5861,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z2304 101),(R (R Z6739 u35 35) u99 99),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3118 57),(R (R Z7460 u35 35) u99 99),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z686,(R (R Z4806 u8 8) u72 72),Z686,Z686⟩,⟨(R u91 Z1389 91),Z6084,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2471,Z6889,Z2471,Z2471⟩,⟨(R u120 Z3304 120),(R (R Z7739 u35 35) u99 99),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z819,Z4958,Z819,Z819⟩,⟨(R u27 Z1564 27),Z6311,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u120 Z2679 120),Z7053,(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z3577⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3891,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1036,Z5473,Z1036,Z1036⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),(R (R Z6587 u35 35) u99 99),(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨(R u121 Z2935 121),Z7358,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z508 74),(R (R Z4740 u8 8) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1202,Z5973,Z1202,Z1202⟩,⟨(R Z2355 u38 38),Z6779,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3192,(R (R Z7522 u35 35) u99 99),Z3192,Z3192⟩⟩,⟨⟨(R u94 (R u74 Z716 74) 94),(R (R Z4825 u8 8) u72 72),(R u94 (R u74 Z716 74) 94),(R u94 (R u74 Z716 74) 94)⟩,⟨(R u91 Z1423 91),Z6129,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2553,Z6941,Z2553,Z2553⟩,⟨Z3353,(R (R Z7784 u35 35) u99 99),Z3353,Z3353⟩⟩,⟨⟨Z883,Z5081,Z883,Z883⟩,⟨Z1614,Z6356,Z1614,Z1614⟩,⟨(R u37 Z2712 37),Z7080,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3775,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z932,Z5321,Z932,Z932⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6392,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u120 Z2781 120),Z7132,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z247,Z4092,Z247,Z247⟩,⟨Z1107,Z5572,Z1107,Z1107⟩,⟨(R u74 Z2161 74),Z6677,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2976 121),Z7396,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4770 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6011,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2406,Z6826,Z2406,Z2406⟩,⟨Z3257,Z7564,Z3257,Z3257⟩⟩,⟨⟨Z764,(R (R (R Z4865 u8 8) u36 36) u72 72),Z764,Z764⟩,⟨(R u94 Z1529 94),Z6167,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2584,Z6981,Z2584,Z2584⟩,⟨Z3456,Z7842,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3818,Z35,Z35⟩,⟨Z990,(R Z5380 u36 36),Z990,Z990⟩,⟨Z1860,Z6480,Z1860,Z1860⟩,⟨(R Z2831 u56 56),Z7165,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R Z4560 u36 36),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u94 Z1135 94),(R Z5787 u36 36),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u44 Z2235 44),Z6717,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u44 Z3069 44),(R (R Z7444 u35 35) u99 99),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z644,(R (R Z4792 u8 8) u72 72),Z644,Z644⟩,⟨(R u27 Z1371 27),Z6040,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 Z2441 44),Z6870,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3283,Z7674,Z3283,Z3283⟩⟩,⟨⟨Z796,(R (R Z4897 u8 8) u72 72),Z796,Z796⟩,⟨(R u94 Z1546 94),Z6284,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R Z2644 u99 99),Z7025,(R Z2644 u99 99),(R Z2644 u99 99)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1018,Z5417,Z1018,Z1018⟩,⟨(R u37 Z1972 37),Z6555,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z7317,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨(R u74 Z491 74),Z4704,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1180,Z5906,Z1180,Z1180⟩,⟨(R u101 Z2313 101),Z6745,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3138 121),Z7479,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z701,(R (R Z4811 u8 8) u72 72),Z701,Z701⟩,⟨(R u91 Z1393 91),Z6094,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u104 Z2481 104),Z6920,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨(R u120 Z3310 120),Z7756,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R Z827 u72 72),(R Z5014 u36 36),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1572 27),(R (R Z6316 u35 35) u99 99),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u120 Z2686 120),(R (R Z7059 u35 35) u99 99),(R u120 Z2686 120),(R u120 Z2686 120)⟩,Z3596⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z3995 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1040,Z5491,Z1040,Z1040⟩,⟨(R u121 Z2100 121),(R (R Z6592 u35 35) u99 99),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2939 121),(R (R Z7364 u35 35) u99 99),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4744 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1222 u8 8),Z5982,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2362,Z6787,Z2362,Z2362⟩,⟨Z3198,Z7530,Z3198,Z3198⟩⟩,⟨⟨Z728,(R (R Z4837 u8 8) u72 72),Z728,Z728⟩,⟨(R u91 Z1427 91),(R (R Z6134 u35 35) u99 99),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2559,Z6947,Z2559,Z2559⟩,⟨Z3372,(R (R Z7788 u35 35) u99 99),Z3372,Z3372⟩⟩,⟨⟨Z898,Z5099,Z898,Z898⟩,⟨(R Z1628 u30 30),Z6364,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u101 Z2734 101),(R (R Z7086 u35 35) u99 99),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3786,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z941 27),Z5334,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6399,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u120 Z2794 120),Z7136,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4276 u36 36),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1122 85),Z5735,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u44 Z2171 44),Z6694,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z2980 121),(R (R Z7402 u35 35) u99 99),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z596,(R (R (R Z4774 u8 8) u36 36) u72 72),Z596,Z596⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6015,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2421,Z6843,Z2421,Z2421⟩,⟨Z3262,Z7646,Z3262,Z3262⟩⟩,⟨⟨Z771,(R (R Z4869 u8 8) u72 72),Z771,Z771⟩,⟨(R u94 Z1533 94),Z6239,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2588,Z6997,Z2588,Z2588⟩,⟨Z3472,Z7851,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1001,Z5387,Z1001,Z1001⟩,⟨(R u37 Z1880 37),Z6488,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2839 120),Z7169,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R Z352 u69 69),(R Z4580 u36 36),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1140,Z5820,Z1140,Z1140⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6725,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R Z3099 u108 108),Z7450,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4797 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1380 91),Z6054,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2448 44),Z6874,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R u120 Z3292 120),Z7679,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R Z802 u8 8),Z4906,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u94 Z1550 94),Z6293,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2649,Z7029,Z2649,Z2649⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1027,Z5436,Z1027,Z1027⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z6577 u35 35) u99 99),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u120 (R u104 Z2905 104) 120),Z7337,(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩⟩,⟨⟨(R u74 Z497 74),Z4732,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u85 Z1187 85),Z5958,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z2322 101),Z6765,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3149 121),Z7487,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4815 u8 8) u72 72),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1397 27),Z6105,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u121 Z2516 121),Z6929,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3321,Z7760,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z833 1),Z5026,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1586 91),Z6333,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u120 Z2691 120),Z7068,(R u120 Z2691 120),(R u120 Z2691 120)⟩,Z3616⟩⟩,⟨⟨⟨Z175,(R (R (R Z4012 u8 8) u36 36) u72 72),Z175,Z175⟩,⟨(R u85 Z1072 85),Z5497,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z2112,(R (R Z6598 u35 35) u99 99),Z2112,Z2112⟩,⟨(R u121 Z2943 121),(R (R Z7368 u35 35) u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4750 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5991,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2374,(R (R Z6797 u35 35) u99 99),Z2374,Z2374⟩,⟨(R u94 Z3202 94),(R (R Z7536 u35 35) u99 99),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z744,(R (R Z4850 u8 8) u72 72),Z744,Z744⟩,⟨Z1446,Z6153,Z1446,Z1446⟩,⟨Z2568,Z6954,Z2568,Z2568⟩,⟨Z3378,(R (R Z7792 u35 35) u99 99),Z3378,Z3378⟩⟩,⟨⟨Z907,Z5175,Z907,Z907⟩,⟨Z1640,(R (R Z6368 u35 35) u99 99),Z1640,Z1640⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7092,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3795,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z970 91),Z5366,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1752,(R (R Z6457 u35 35) u99 99),Z1752,Z1752⟩,⟨Z2821,(R (R Z7142 u35 35) u99 99),Z2821,Z2821⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z4432 u36 36),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u94 (R u85 Z1126 85) 94),(R Z5765 u36 36),(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R (R Z2220 u99 99) u108 108),Z6700,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7408,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z608,(R (R Z4783 u8 8) u72 72),Z608,Z608⟩,⟨(R Z1331 u10 10),Z6021,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2431,Z6847,Z2431,Z2431⟩,⟨Z3267,Z7650,Z3267,Z3267⟩⟩,⟨⟨Z775,(R (R Z4883 u8 8) u72 72),Z775,Z775⟩,⟨(R u94 Z1537 94),(R (R Z6257 u35 35) u99 99),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2592,(R (R Z7004 u35 35) u99 99),Z2592,Z2592⟩,Z3491⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3837,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1005,Z5397,Z1005,Z1005⟩,⟨(R (R u37 Z1888 37) u38 38),Z6545,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z7303,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4624,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1156,Z5850,Z1156,Z1156⟩,⟨(R u37 Z2284 37),Z6729,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3103 u108 108),(R (R Z7456 u35 35) u99 99),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z671,(R (R Z4802 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1384 91),(R (R Z6068 u35 35) u99 99),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2464,Z6879,Z2464,Z2464⟩,⟨(R u120 Z3299 120),(R (R Z7735 u35 35) u99 99),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z809,Z4944,Z809,Z809⟩,⟨(R u27 Z1554 27),Z6301,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2670 u36 36) u56 56),Z7033,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1031,Z5461,Z1031,Z1031⟩,⟨(R u101 Z2000 101),(R (R Z6582 u35 35) u99 99),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2931 121),Z7341,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4736 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1193,Z5968,Z1193,Z1193⟩,⟨(R Z2350 u38 38),Z6773,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3172,Z7506,Z3172,Z3172⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z4819 u8 8) u72 72),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u27 Z1401 27),Z6114,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2537,Z6934,Z2537,Z2537⟩,⟨Z3339,Z7764,Z3339,Z3339⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5039,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1596 91),Z6340,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2700,Z7076,Z2700,Z2700⟩,Z3633⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4032 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u85 Z1081 85),Z5507,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨Z2122,Z6660,Z2122,Z2122⟩,⟨(R u57 Z2947 57),Z7386,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4757 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u120 Z1236 120),(R (R Z5995 u35 35) u99 99),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R Z2380 u102 102),Z6803,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3211,Z7553,Z3211,Z3211⟩⟩,⟨⟨Z753,(R (R Z4856 u8 8) u72 72),Z753,Z753⟩,⟨(R u94 Z1476 94),Z6157,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2574,Z6958,Z2574,Z2574⟩,⟨Z3385,(R (R Z7796 u35 35) u99 99),Z3385,Z3385⟩⟩,⟨⟨Z911,Z5191,Z911,Z911⟩,⟨(R u94 Z1646 94),Z6380,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2760,(R (R Z7109 u35 35) u99 99),Z2760,Z2760⟩,Z3746⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34537 ok34537)
