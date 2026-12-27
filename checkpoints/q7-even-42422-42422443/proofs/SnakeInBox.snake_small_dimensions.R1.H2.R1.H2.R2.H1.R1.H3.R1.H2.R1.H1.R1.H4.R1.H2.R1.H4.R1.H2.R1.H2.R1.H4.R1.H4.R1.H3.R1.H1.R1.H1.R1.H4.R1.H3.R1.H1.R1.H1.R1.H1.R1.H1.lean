import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s39933 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 7231862344203410636812) (lf 57349)) (node (lf 55528894275619) (lf 1026938375871692886) (lf 96768029671460) (lf 55528894275619)) (node (lf 7822338331541218279556) (lf 1080987067548958766) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1117024664419893416) (lf 1071944680231256096) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 1206980094170578948) (lf 3162463) (lf 6051252710184853962766) (lf 1206980094170578948)) (node (lf 11879686285) (lf 1035951069262037088) (lf 990899676335702084) (lf 11879686285)) (node (lf 14295916741) (lf 1144046260170244168) (lf 14295916741) (lf 14295916741)) (node (lf 132507124990128) (lf 1112519962998456388) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 88520954929289) (lf 16107307075) (lf 122056528871456) (lf 88520954929289)) (node (lf 1532083) (lf 8486258964412544385052) (lf 1532083) (lf 1532083)) (node (lf 51133398294557) (lf 9396215820) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056315) (lf 8781289765007005958152) (lf 2056315) (lf 2056315))) (node (node (lf 105014166282383) (lf 1008913530458210348) (lf 738675006653104154) (lf 105014166282383)) (node (lf 33539064438813) (lf 8412553054010376405022) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709958095008) (lf 10738393120) (lf 123709958095008) (lf 123709958095008)) (node (lf 14167680482238421467232) (lf 990866690986868744) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 1597587) (lf 3195197) (lf 882782497342455820) (lf 1597587)) (node (lf 8412526040113757855876) (lf 1135032463510175844) (lf 8781532974780047196196) (lf 8412526040113757855876)) (node (lf 13490495625) (lf 7379562419573154644020) (lf 13490495625) (lf 13490495625)) (node (lf 2056427) (lf 990882085961695268) (lf 2056427) (lf 2056427))) (node (node (lf 96217938927759) (lf 3178861) (lf 8707601871202370748430) (lf 96217938927759)) (node (lf 11879702695) (lf 8412417942723020161048) (lf 8590590022) (lf 11879702695)) (node (lf 14430150857) (lf 9298276032309361573990) (lf 14430150857) (lf 14430150857)) (node (lf 2023651) (lf 8590909510) (lf 2023651) (lf 2023651))) (node (node (lf 120409073885339) (lf 1144021517937393688) (lf 1441862) (lf 120409073885339)) (node (lf 1515699) (lf 8412526031313100505116) (lf 1515699) (lf 1515699)) (node (lf 123709890863261) (lf 882782497342382092) (lf 123709890863261) (lf 123709890863261)) (node (lf 70926889607277) (lf 792718205939564552) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 18144022470681) (lf 900827139937992756) (lf 999883785980395546) (lf 18144022470681)) (node (lf 4362592303) (lf 9298185920734395400222) (lf 4362592303) (lf 4362592303)) (node (lf 13134604253569890156580) (lf 974918) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3227913) (lf 5682236762817187397644) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3293511) (lf 76974404452364) (lf 1105927)) (node (lf 1333088032240467976) (lf 1134992877669023772) (lf 1062939680603734052) (lf 1333088032240467976)) (node (lf 14832738501) (lf 8486511182484352008250) (lf 14832738501) (lf 14832738501)) (node (lf 9298240007368016167084) (lf 12013928528) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 720655664502898824) (lf 3424633) (lf 8781532962685419290638) (lf 720655664502898824)) (node (lf 8781505959783715618958) (lf 9297969744653746339864) (lf 1071986461069115472) (lf 8781505959783715618958)) (node (lf 16711950489) (lf 9127780360) (lf 16711950489) (lf 16711950489)) (node (lf 8389566549) (lf 1062970466325332060) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129505521677) (lf 878294296917508126) (lf 13153992772) (lf 51129505521677)) (node (lf 3825639449) (lf 9371846795140289593372) (lf 3825639449) (lf 3825639449)) (node (lf 69825364418591) (lf 1062926485121556492) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105000128732) (lf 738665109706276872) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 123705863954589) (lf 1135014320964337722) (lf 990888685782925344) (lf 123705863954589)) (node (lf 12819226783) (lf 9298023796645367906344) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 15973376110) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 11812306956) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9740061028098481635332) (lf 3473749) (lf 84671925010446) (lf 9740061028098481635332)) (node (lf 12416589993) (lf 864790094165835828) (lf 999920075367235676) (lf 12416589993)) (node (lf 5839167571) (lf 9371846814931498893376) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735727) (lf 16576462908) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5838659603) (lf 107212853870620) (lf 90170288537626) (lf 5838659603)) (node (lf 106114751733905) (lf 9150620972045170425880) (lf 106114751733905) (lf 106114751733905)) (node (lf 6107586587) (lf 135798813491208) (lf 6107586587) (lf 6107586587)) (node (lf 2023543) (lf 8117197971152999383048) (lf 2023543) (lf 2023543))) (node (node (lf 52229017165851) (lf 900827139132686376) (lf 1048656) (lf 52229017165851)) (node (lf 16711622809) (lf 6862945487022662680606) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 1112479277443743758) (lf 1843297) (lf 1843297)) (node (lf 140203773386943) (lf 882780298319200264) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 123708011454609) (lf 1035937878545055816) (lf 1071944679626948640) (lf 123708011454609)) (node (lf 106115221553312) (lf 9371810775139363586092) (lf 106115221553312) (lf 106115221553312)) (node (lf 16711999657) (lf 1112479278651703328) (lf 16711999657) (lf 16711999657)) (node (lf 3326241) (lf 693631313797922828) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548871) (lf 3522869) (lf 8191093036038052151308) (lf 548871)) (node (lf 55528894341157) (lf 1144031966183538774) (lf 1062946280089419812) (lf 55528894341157)) (node (lf 56630687899719) (lf 9150620984139798331438) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315742819) (lf 90163980427300) (lf 7315742819) (lf 7315742819))) (node (node (lf 95118293082253) (lf 3375457) (lf 8117288046444081840142) (lf 95118293082253)) (node (lf 15906218125) (lf 131956697333860) (lf 8781641078763290329156) (lf 15906218125)) (node (lf 16443416773) (lf 1080987070233313366) (lf 16443416773) (lf 16443416773)) (node (lf 958547) (lf 5369282611) (lf 958547) (lf 958547))) (node (node (lf 10805780617) (lf 139651064135806) (lf 11812503588) (lf 10805780617)) (node (lf 11363464596172608782372) (lf 6862963500321660567580) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 68725718556701) (lf 720652909616037900) (lf 68725718556701) (lf 68725718556701)) (node (lf 8255135803) (lf 90169080578056) (lf 8255135803) (lf 8255135803))) (node (node (lf 122606218076311) (lf 1135014320024813612) (lf 999895884635029530) (lf 122606218076311)) (node (lf 35738221977629) (lf 8265006123018195828766) (lf 35738221977629) (lf 35738221977629)) (node (lf 15504023779) (lf 16577232932) (lf 15504023779) (lf 15504023779)) (node (lf 14167680481138641207360) (lf 74775381278728) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 872488965) (lf 3408193) (lf 882782497476739084) (lf 872488965)) (node (lf 6912548903) (lf 1135033563021803622) (lf 999889283538534436) (lf 6912548903)) (node (lf 1486246157188874250) (lf 1080987067951611956) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 1639378441399517284) (lf 1071955128611618852) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 927837191354318991) (lf 3342701) (lf 990888684574965774) (lf 927837191354318991)) (node (lf 97318524477583) (lf 1080950782188306456) (lf 120954869743686) (lf 97318524477583)) (node (lf 16711950551) (lf 135798813253640) (lf 16711950551) (lf 16711950551)) (node (lf 2056403) (lf 122053777408080) (lf 2056403) (lf 2056403))) (node (node (lf 981871590655615122) (lf 878304192388087836) (lf 15839133804) (lf 981871590655615122)) (node (lf 2023609) (lf 7084387479601361141788) (lf 2023609) (lf 2023609)) (node (lf 139103053652125) (lf 76970511982604) (lf 139103053652125) (lf 139103053652125)) (node (lf 70926889558125) (lf 8117261021547782684680) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 53328528793625) (lf 1035935128759353396) (lf 1071941381092147226) (lf 53328528793625)) (node (lf 4228341791) (lf 9298275992726942973982) (lf 4228341791) (lf 4228341791)) (node (lf 130307497681061) (lf 974928) (lf 130307497681061) (lf 130307497681061)) (node (lf 3244301) (lf 639588116927201292) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543626759) (lf 3195211) (lf 1071933684510752780) (lf 1543626759)) (node (lf 92919941079177) (lf 837756401773658142) (lf 107763951255620) (lf 92919941079177)) (node (lf 14832738445) (lf 8486529196882861523002) (lf 14832738445) (lf 14832738445)) (node (lf 9298240007367613317292) (lf 135804451422300) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 792721505079361672) (lf 3539321) (lf 1062927584633339918) (lf 792721505079361672)) (node (lf 106114751783081) (lf 8486340027006813945880) (lf 8781650099156684619868) (lf 106114751783081)) (node (lf 1117015867253227672) (lf 1112479277041090568) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 7852433461) (lf 120958292590684) (lf 7852433461) (lf 7852433461))) (node (node (lf 10478164998020239958028) (lf 954870333990141982) (lf 130855037943876) (lf 10478164998020239958028)) (node (lf 8120705081) (lf 9371954881531346681884) (lf 8120705081) (lf 8120705081)) (node (lf 12913288357932668993566) (lf 1071955127001006092) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 2089087) (lf 8117306057544056471560) (lf 2089087) (lf 2089087))) (node (node (lf 106113677910161) (lf 963877535526600768) (lf 87965628334112) (lf 106113677910161)) (node (lf 70922862583841) (lf 9298167911833444024360) (lf 70922862583841) (lf 70922862583841)) (node (lf 13208400238163494748198) (lf 806234503587856410) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3522841) (lf 9395896332) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92918464454789) (lf 3408215) (lf 9529950222) (lf 92918464454789)) (node (lf 12550791341) (lf 864793392700719162) (lf 1071986465498316908) (lf 12550791341)) (node (lf 5839151123) (lf 9371954901322555981888) (lf 5839151123) (lf 5839151123)) (node (lf 140203773452463) (lf 129754385449020) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546515) (lf 107214061830190) (lf 10335338522) (lf 10671546515)) (node (lf 7084346957107568115856) (lf 6641539521041959993372) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14832853203) (lf 1112511162878771208) (lf 14832853203) (lf 14832853203)) (node (lf 974935) (lf 630578723212591112) (lf 974935) (lf 974935))) (node (node (lf 52229017165839) (lf 1026927928699289640) (lf 14764998748) (lf 52229017165839)) (node (lf 12819325083) (lf 8412490003615593103390) (lf 12819325083) (lf 12819325083)) (node (lf 70925010329681) (lf 882803942785318926) (lf 70925010329681) (lf 70925010329681)) (node (lf 1148553160883421374) (lf 882780299124572168) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8265006124671624741008) (lf 1135017065582231563) (lf 1062937480238071840) (lf 8265006124671624741008)) (node (lf 1614019) (lf 1080987067414741036) (lf 1614019) (lf 1614019)) (node (lf 16175112361) (lf 882793492458659872) (lf 16175112361) (lf 16175112361)) (node (lf 3309861) (lf 6051252709085342334988) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3473719) (lf 882802293383659532) (lf 1106053)) (node (lf 99517413531813) (lf 131956428505155) (lf 990882084149493796) (lf 99517413531813)) (node (lf 12027736550504384708614) (lf 1144046258425413678) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960235) (lf 98417297113124) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891648401540) (lf 3391845) (lf 720654014295048206) (lf 918828891648401540)) (node (lf 130303739076749) (lf 139654084034686) (lf 999906878006476868) (lf 130303739076749)) (node (lf 52232641372183) (lf 1080990369439334496) (lf 52232641372183) (lf 52232641372183)) (node (lf 811091) (lf 135804450734150) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 878307490654584856) (lf 11006509092) (lf 1269787)) (node (lf 101167217918116) (lf 7379481341585722294300) (lf 101167217918116) (lf 101167217918116)) (node (lf 12839492372788973043740) (lf 738667312688955404) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599003) (lf 9127378952) (lf 16980599003) (lf 16980599003))) (node (node (lf 122606218043535) (lf 954870335063883822) (lf 84667093450778) (lf 122606218043535)) (node (lf 33538661785629) (lf 8412724190796216795166) (lf 33538661785629) (lf 33538661785629)) (node (lf 59930162520133) (lf 2023600) (lf 59930162520133) (lf 59930162520133)) (node (lf 3252619) (lf 990866693402886152) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 8707745985290935238668) (lf 4630618117)) (node (lf 11745419427) (lf 139654083887115) (lf 990882084149657636) (lf 11745419427)) (node (lf 1925325) (lf 1144046258828066868) (lf 1925325) (lf 1925325)) (node (lf 1639378441399468076) (lf 107763951239219) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 97316511015053) (lf 3482023) (lf 78070023684110) (lf 97316511015053)) (node (lf 131403519221903) (lf 9150341748868272947224) (lf 130850474541126) (lf 131403519221903)) (node (lf 15101239497) (lf 630578718045208584) (lf 15101239497) (lf 15101239497)) (node (lf 1728691) (lf 130853897093200) (lf 1728691) (lf 1728691))) (node (node (lf 1286173) (lf 963877533110681628) (lf 573500) (lf 1286173)) (node (lf 1564839) (lf 8265006121918684200988) (lf 1564839) (lf 1564839)) (node (lf 9298154428528259072156) (lf 98415686582284) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70926889361469) (lf 720650711196762120) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 53330676293657) (lf 1144021519816441908) (lf 738678305187987488) (lf 53330676293657)) (node (lf 8523341855) (lf 6862999535715749363752) (lf 8523341855) (lf 8523341855)) (node (lf 15906676901) (lf 14764925020) (lf 15906676901) (lf 15906676901)) (node (lf 3162383) (lf 8117206980551277395980) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9597689991) (lf 3178833) (lf 8781641047976964751372) (lf 9597689991)) (node (lf 11342766217) (lf 900812294115098664) (lf 1062957276011003972) (lf 11342766217)) (node (lf 14966972559) (lf 9298194943326812946490) (lf 14966972559) (lf 14966972559)) (node (lf 69826438291503) (lf 135805525164140) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10403111059) (lf 3309947) (lf 999877188910710798) (lf 10403111059)) (node (lf 132504104607919) (lf 9371846792941266337816) (lf 1071977666184069212) (lf 132504104607919)) (node (lf 1794139) (lf 98415417982984) (lf 1794139) (lf 1794139)) (node (lf 16712114357) (lf 5682227753418909384712) (lf 16712114357) (lf 16712114357))) (node (node (lf 121506840682637) (lf 1035935127282958366) (lf 14898937926) (lf 121506840682637)) (node (lf 12953526453) (lf 9298194926834138529820) (lf 12953526453) (lf 12953526453)) (node (lf 140202699579599) (lf 76974404853772) (lf 140202699579599) (lf 140202699579599)) (node (lf 70927023726655) (lf 738665114269679624) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 106113677893785) (lf 131954483134528) (lf 8117450185926272122912) (lf 106113677893785)) (node (lf 11806208975238779568160) (lf 1135039058768003112) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1108016365720846502) (lf 882803943590625306) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3326235) (lf 130851279847436) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7379454313395251101828) (lf 3539287) (lf 120955809267726) (lf 7379454313395251101828)) (node (lf 128655344107682) (lf 131954281414720) (lf 107760730013756) (lf 128655344107682)) (node (lf 14430134419) (lf 9298276011418640646208) (lf 14430134419) (lf 14430134419)) (node (lf 8855513644349823500462) (lf 107764152582212) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1253401) (lf 109960827043851) (lf 10335813658) (lf 1253401)) (node (lf 8855301943827497287824) (lf 8486213928416270598172) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16846151899) (lf 98415418540040) (lf 16846151899) (lf 16846151899)) (node (lf 2023639) (lf 792711608869699592) (lf 2023639) (lf 2023639))) (node (node (lf 52231030431759) (lf 1144021519011135528) (lf 15838740588) (lf 52231030431759)) (node (lf 1126004372998078618) (lf 9150368773764572102686) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555735073) (lf 135799216144398) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023841345) (lf 8781532959386884407304) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1351843) (lf 1008922877850550356) (lf 8707854082677108604960) (lf 1351843)) (node (lf 55531042054213) (lf 9372080991117006307372) (lf 55531042054213) (lf 55531042054213)) (node (lf 16712081609) (lf 98417028759584) (lf 16712081609) (lf 16712081609)) (node (lf 3457321) (lf 720652911562194956) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 999895883695505420) (lf 1204359)) (node (lf 8412526040113757855906) (lf 1144037463741677664) (lf 882795692287361060) (lf 8412526040113757855906)) (node (lf 44535120453641) (lf 8412553066105004310580) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943843) (lf 90167940087844) (lf 16040943843) (lf 16040943843))) (node (node (lf 1215988393071165446) (lf 3408231) (lf 738668408912248846) (lf 1215988393071165446)) (node (lf 61027123585039) (lf 6862891440528599253016) (lf 120952453726278) (lf 61027123585039)) (node (lf 14967038163) (lf 1135039062526099552) (lf 14967038163) (lf 14967038163)) (node (lf 2007267) (lf 130853897093190) (lf 2007267) (lf 2007267))) (node (node (lf 85232590831888008332066826) (lf 1026927927625547800) (lf 130852890460196) (lf 85232590831888008332066826)) (node (lf 466983) (lf 7084360458003596869660) (lf 466983) (lf 466983)) (node (lf 123709890928845) (lf 96766419460108) (lf 123709890928845) (lf 123709890928845)) (node (lf 17114816699) (lf 129751499767816) (lf 17114816699) (lf 17114816699))) (node (node (lf 8191210140627843104918) (lf 1116999921649516590) (lf 8191237158922709663770) (lf 8191210140627843104918)) (node (lf 95509714830349899919622172) (lf 9298167906335885885470) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 64328745918501) (lf 13154803780) (lf 64328745918501) (lf 64328745918501)) (node (lf 3547567) (lf 8781713103371979554824) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 990868890010042380) (lf 13221568645)) (node (lf 1384489) (lf 1144052856904466556) (lf 8191345250811324891172) (lf 1384489)) (node (lf 1794243) (lf 9150449853951027707962) (lf 1794243) (lf 1794243)) (node (lf 139104396091565) (lf 11811733555) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 88520417976457) (lf 3506547) (lf 882783597659455502) (lf 88520417976457)) (node (lf 16040583343) (lf 8264952076524132401176) (lf 120954869743696) (lf 16040583343)) (node (lf 14295834777) (lf 806222407751811080) (lf 14295834777) (lf 14295834777)) (node (lf 8121131109) (lf 12013535312) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537051025421) (lf 131954482839580) (lf 15838576700) (lf 33537051025421)) (node (lf 9076653869361316282518) (lf 9298023790048298139676) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701911) (lf 999876089398845452) (lf 69825498701911) (lf 69825498701911)) (node (lf 139105067180253) (lf 8707583853505326350344) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10625756967207516209176) (lf 1008913531397734458) (lf 738678308409212960) (lf 10625756967207516209176)) (node (lf 17114341567) (lf 8486340035802906968104) (lf 17114341567) (lf 17114341567)) (node (lf 134706081079461) (lf 15839158380) (lf 134706081079461) (lf 134706081079461)) (node (lf 3293455) (lf 639588121490604044) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208351879) (lf 3293521) (lf 999876091680899084) (lf 11208351879)) (node (lf 101716168319113) (lf 131952939237420) (lf 122057602613318) (lf 101716168319113)) (node (lf 184724396580936) (lf 7822320312737077985344) (lf 184724396580936) (lf 184724396580936)) (node (lf 140203907735787) (lf 135802839924796) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1677910035) (lf 3383707) (lf 990869991937769486) (lf 1677910035)) (node (lf 132503030833321) (lf 1080987066072563736) (lf 132503030833321) (lf 132503030833321)) (node (lf 6241869851) (lf 74771488727048) (lf 6241869851) (lf 6241869851)) (node (lf 16443547861) (lf 630578718649188360) (lf 16443547861) (lf 16443547861))) (node (node (lf 120957017759884) (lf 1144021518340046878) (lf 14764703824) (lf 120957017759884)) (node (lf 12953526441) (lf 9372062967922403770396) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161194654) (lf 9530433550) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 115457138711704186634747966) (lf 990888684172312584) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 123708011454621) (lf 954873085252239432) (lf 882793496485330976) (lf 123708011454621)) (node (lf 106115624272048) (lf 1080962878158569516) (lf 106115624272048) (lf 106115624272048)) (node (lf 16712081639) (lf 990890334647713818) (lf 16712081639) (lf 16712081639)) (node (lf 3440927) (lf 792718206208000012) (lf 3440927) (lf 3440927)))) (node (node (node (lf 106507) (lf 3195229) (lf 9530507278) (lf 106507)) (node (lf 59927477723173) (lf 1135017066924834888) (lf 999906875724578884) (lf 59927477723173)) (node (lf 64327672045637) (lf 1080987069293789256) (lf 64327672045637) (lf 64327672045637)) (node (lf 16175194349) (lf 1112510067393658948) (lf 16175194349) (lf 16175194349))) (node (node (lf 1261038684137005078) (lf 123154966773827) (lf 107762877497376) (lf 1261038684137005078)) (node (lf 483379) (lf 6420223628153316507676) (lf 483379) (lf 483379)) (node (lf 1810525) (lf 639588120886624268) (lf 1810525) (lf 1810525)) (node (lf 1693419988264583224) (lf 639585919246123016) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 88521357615247) (lf 900827139401121836) (lf 8117288053041151606810) (lf 88521357615247)) (node (lf 68723839311931) (lf 8486313008707584557086) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101321437) (lf 10335182874) (lf 15101321437) (lf 15101321437)) (node (lf 70926889590881) (lf 999873890375745544) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1351717) (lf 1117009268907638868) (lf 8781713116566119088160) (lf 1351717)) (node (lf 11953940559313576148996) (lf 1080969475362652206) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117024664420122824) (lf 1112511164489383968) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3408175) (lf 8781370831999322030092) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 90117) (lf 3391797) (lf 738667309400621068) (lf 90117)) (node (lf 29140078370853) (lf 131955758227542) (lf 96768029753380) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 9298167915131978907694) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117024664285675688) (lf 98418103189540) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 1206988890263601156) (lf 3211615) (lf 720654009731645454) (lf 1206988890263601156)) (node (lf 15906250925) (lf 131956428898400) (lf 107760730112068) (lf 15906250925)) (node (lf 121510330785989) (lf 9372081006510169096264) (lf 121510330785989) (lf 121510330785989)) (node (lf 974965) (lf 107760730013747) (lf 974965) (lf 974965))) (node (node (lf 10805780631) (lf 16107724944) (lf 129753110380576) (lf 10805780631)) (node (lf 1466531) (lf 9150341751067296202780) (lf 1466531) (lf 1466531)) (node (lf 68725987057749) (lf 16577036300) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523849851) (lf 639585922467348488) (lf 8523849851) (lf 8523849851))) (node (node (lf 122606352326799) (lf 1026927928967725100) (lf 882802294323183642) (lf 122606352326799)) (node (lf 68723570860077) (lf 8486340030305348829214) (lf 68723570860077) (lf 68723570860077)) (node (lf 6913040483) (lf 11006271524) (lf 6913040483) (lf 6913040483)) (node (lf 116061638510497148659564608) (lf 999873890375827464) (lf 116061638510497148659564608) (lf 116061638510497148659564608)))) (node (node (node (lf 1597603) (lf 3309885) (lf 76970512056332) (lf 1597603)) (node (lf 1368103) (lf 1144039662764933220) (lf 882795695508586532) (lf 1368103)) (node (lf 13490495625) (lf 1080969475765305396) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 1112510065246175268) (lf 1941613) (lf 1941613))) (node (node (lf 783713206245908614) (lf 3195245) (lf 738668412804562958) (lf 783713206245908614)) (node (lf 12819243183) (lf 8486204919017992585240) (lf 999920069864292422) (lf 12819243183)) (node (lf 16711868629) (lf 1135043461646352504) (lf 16711868629) (lf 16711868629)) (node (lf 2023635) (lf 16576938054) (lf 2023635) (lf 2023635))) (node (node (lf 102815008776339) (lf 878288799225069596) (lf 1441872) (lf 102815008776339)) (node (lf 1564857) (lf 8486313007608072929308) (lf 1564857) (lf 1564857)) (node (lf 139103322218653) (lf 882803942651101196) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889607261) (lf 7231817306008113594376) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 35736342749213) (lf 954870335466537012) (lf 990876586591518746) (lf 35736342749213)) (node (lf 4362592287) (lf 9150620975343705309214) (lf 4362592287) (lf 4362592287)) (node (lf 15906676963) (lf 2023494) (lf 15906676963) (lf 15906676963)) (node (lf 3326217) (lf 5903597691702104670220) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3342663) (lf 990868890010124300) (lf 1006706695)) (node (lf 10920724715757726105608) (lf 756691608480841758) (lf 1071946879858491428) (lf 10920724715757726105608)) (node (lf 15906480325) (lf 1080987068354265146) (lf 15906480325) (lf 15906480325)) (node (lf 8855504637150434525356) (lf 120958090969139) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 792713258540826760) (lf 3449251) (lf 882783600880680974) (lf 792713258540826760)) (node (lf 106114751783085) (lf 7896044216647034552344) (lf 129750962896976) (lf 106114751783085)) (node (lf 16711753881) (lf 806229004821676040) (lf 16711753881) (lf 16711753881)) (node (lf 8389566517) (lf 1112518865097424988) (lf 8389566517) (lf 8389566517))) (node (node (lf 51131384602653) (lf 878296495940796446) (lf 120959433146436) (lf 51131384602653)) (node (lf 8120639541) (lf 9298113862040845713436) (lf 8120639541) (lf 8120639541)) (node (lf 12913288357932669026390) (lf 1062926485860220940) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 139105000063196) (lf 7231862342004387381256) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 88521357598865) (lf 1144021520219095098) (lf 1062946279820984352) (lf 88521357598865)) (node (lf 17114325167) (lf 8265042157312772997160) (lf 17114325167) (lf 17114325167)) (node (lf 61029808365639) (lf 1048627) (lf 61029808365639) (lf 61029808365639)) (node (lf 3408153) (lf 9395732492) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9740205143286557491204) (lf 3490133) (lf 87970459942926) (lf 9740205143286557491204)) (node (lf 11879653513) (lf 1008905282241953844) (lf 1062970470150537308) (lf 11879653513)) (node (lf 6107603027) (lf 9298113881832055013440) (lf 6107603027) (lf 6107603027)) (node (lf 132507191861423) (lf 120952453562419) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 5838725143) (lf 107212988088350) (lf 11812421658) (lf 5838725143)) (node (lf 132504104607913) (lf 9298194924635115274264) (lf 132504104607913) (lf 132504104607913)) (node (lf 8255135771) (lf 990890333439754248) (lf 8255135771) (lf 8255135771)) (node (lf 991351) (lf 8190984947447971807240) (lf 991351) (lf 991351))) (node (node (lf 18144022421519) (lf 954870334661230632) (lf 122060555403356) (lf 18144022421519)) (node (lf 1531963) (lf 8486258965512056012830) (lf 1531963) (lf 1531963)) (node (lf 53332690051153) (lf 96766553120782) (lf 53332690051153) (lf 53332690051153)) (node (lf 1148555360443678942) (lf 74771488800776) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8264866511433774596240) (lf 131954817695755) (lf 87969520730144) (lf 8264866511433774596240)) (node (lf 565315) (lf 8265042159511796252716) (lf 565315) (lf 565315)) (node (lf 15503794345) (lf 87964957171744) (lf 15503794345) (lf 15503794345)) (node (lf 3359011) (lf 8117261023746805940236) (lf 3359011) (lf 3359011))))) (node (node (node (node (lf 286739) (lf 3359031) (lf 8707601870102859120652) (lf 286739)) (node (lf 88255274378863047984037892) (lf 1026943873429831776) (lf 1071953479344177188) (lf 88255274378863047984037892)) (node (lf 12027736550504451858498) (lf 9298194936729743179822) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 8255283307) (lf 98417297031204) (lf 8255283307) (lf 8255283307))) (node (node (lf 112711552868493) (lf 3440993) (lf 8191075022739054264334) (lf 112711552868493)) (node (lf 97318390243469) (lf 131956831551590) (lf 990899678751719492) (lf 97318390243469)) (node (lf 134705007206597) (lf 9298167937122211463254) (lf 134705007206597) (lf 134705007206597)) (node (lf 1007715) (lf 12013142086) (lf 1007715) (lf 1007715))) (node (node (lf 12416458905) (lf 878287699444989976) (lf 11006345252) (lf 12416458905)) (node (lf 93091568025198314593337380) (lf 7084324429206577840156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12839492374438441861204) (lf 720652914179440652) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114248139091603012690067514) (lf 11812274184) (lf 114248139091603012690067514) (lf 114248139091603012690067514))) (node (node (lf 105014032031887) (lf 1144021519279570988) (lf 1062946279418331162) (lf 105014032031887)) (node (lf 68723839311925) (lf 1080969474288910366) (lf 68723839311925) (lf 68723839311925)) (node (lf 15504007331) (lf 1441843) (lf 15504007331) (lf 15504007331)) (node (lf 3162371) (lf 8191345235418162102280) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 882782498147827724) (lf 2483101701)) (node (lf 6912598055) (lf 1144040762276560998) (lf 1062939679261245476) (lf 6912598055)) (node (lf 1695949) (lf 9371954894725486215220) (lf 1695949) (lf 1695949)) (node (lf 1639370194860933164) (lf 1112519960850972708) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 927837191354310790) (lf 3162479) (lf 999895883829723150) (lf 927837191354310790)) (node (lf 131403519221927) (lf 6641584554839210524696) (lf 1062971565098647622) (lf 131403519221927)) (node (lf 15101255833) (lf 98415686901772) (lf 15101255833) (lf 15101255833)) (node (lf 2056371) (lf 135804584968272) (lf 2056371) (lf 2056371))) (node (node (lf 981886983952629915) (lf 878307490923020316) (lf 15973351534) (lf 981886983952629915)) (node (lf 1564851) (lf 9150422815860589019164) (lf 1564851) (lf 1564851)) (node (lf 9298167940976811344076) (lf 98415686500364) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70926889558109) (lf 8707556831907562078216) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 53330676293663) (lf 131954483036212) (lf 792723705108398112) (lf 53330676293663)) (node (lf 8523341883) (lf 6641611585233067819048) (lf 8523341883) (lf 8523341883)) (node (lf 125909316706469) (lf 2023504) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260685) (lf 7231763265011608305676) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2617368583) (lf 3260747) (lf 76974404534284) (lf 2617368583)) (node (lf 11342766245) (lf 900806796556959774) (lf 107763951337540) (lf 11342766245)) (node (lf 15906480269) (lf 1080989267377553466) (lf 15906480269) (lf 15906480269)) (node (lf 1957999) (lf 135804585640030) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 3187075) (lf 1071934784022298638) (lf 1204243)) (node (lf 97318524493969) (lf 9150422813661565763608) (lf 999920072146010204) (lf 97318524493969)) (node (lf 1117010369560772760) (lf 98418102960136) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16980582645) (lf 130853897240686) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521223397517) (lf 963877533244899358) (lf 13154385988) (lf 88521223397517)) (node (lf 3825541145) (lf 8486529180390187106332) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862871) (lf 1071933685114978316) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023825007) (lf 8191093033839028895752) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 123705863954577) (lf 1008913531800387648) (lf 990879885126238240) (lf 123705863954577)) (node (lf 35738222010401) (lf 9371954888128416448552) (lf 35738222010401) (lf 35738222010401)) (node (lf 13208400242012120989734) (lf 135801498451994) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3162395) (lf 120955675049996) (lf 3162395) (lf 3162395)))) (node (node (node (lf 110512261177481) (lf 3424599) (lf 107761669537806) (lf 110512261177481)) (node (lf 102266259734690) (lf 1135009370343440442) (lf 107756837699644) (lf 102266259734690)) (node (lf 6107586579) (lf 1117024661869101120) (lf 6107586579) (lf 6107586579)) (node (lf 140203773255855) (lf 130853897093180) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14429642899) (lf 107214464483380) (lf 10335420442) (lf 14429642899)) (node (lf 8855301943827497320616) (lf 6862900449926877265948) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16846135515) (lf 1062947927477813256) (lf 16846135515) (lf 16846135515)) (node (lf 2040055) (lf 78074452492296) (lf 2040055) (lf 2040055))) (node (node (lf 52231030448159) (lf 131954482937896) (lf 129757271130206) (lf 52231030448159)) (node (lf 16845889723) (lf 1080958479172468766) (lf 16845889723) (lf 16845889723)) (node (lf 53332689952801) (lf 1112496869630050318) (lf 53332689952801) (lf 53332689952801)) (node (lf 9408965512754617893054) (lf 8117450172732132589576) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1335331) (lf 1135017070347386952) (lf 1071944679627030560) (lf 1335331)) (node (lf 1728707) (lf 9371954890327439704108) (lf 1728707) (lf 1728707)) (node (lf 16711983305) (lf 882793495881351200) (lf 16711983305) (lf 16711983305)) (node (lf 3375401) (lf 720652910220017676) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 96766419058700) (lf 1204357)) (node (lf 125906229469349) (lf 131956429316192) (lf 999889283538452516) (lf 125906229469349)) (node (lf 1646665) (lf 7084387492795500675124) (lf 1646665) (lf 1646665)) (node (lf 15906726115) (lf 135800692457508) (lf 15906726115) (lf 15906726115))) (node (node (lf 918828892453732493) (lf 3457381) (lf 792723703900438542) (lf 918828892453732493)) (node (lf 1062946280693858444) (lf 1135043455203901560) (lf 8781713136357328388164) (lf 1062946280693858444)) (node (lf 12618104422856248672278) (lf 9150621011627589025888) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 111830139851395718072385586) (lf 122057803939910) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 32437673631771) (lf 900827138058944536) (lf 120957285662756) (lf 32437673631771)) (node (lf 134152768102578) (lf 8264925057125391384604) (lf 134152768102578) (lf 134152768102578)) (node (lf 12839492374438441811996) (lf 1112479277309526028) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980598971) (lf 9127460872) (lf 16980598971) (lf 16980598971))) (node (node (lf 122608365592719) (lf 1008913530592428078) (lf 990876586591354906) (lf 122608365592719)) (node (lf 68723570810925) (lf 8486511167091189219358) (lf 68723570810925) (lf 68723570810925)) (node (lf 59930162520101) (lf 491571) (lf 59930162520101) (lf 59930162520101)) (node (lf 3326211) (lf 8707863076682223829000) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 8781532961585907662860) (lf 4630814725)) (node (lf 15503515811) (lf 139654084452478) (lf 999889283538616356) (lf 15503515811)) (node (lf 1695939) (lf 9298276004821570879540) (lf 1695939) (lf 1695939)) (node (lf 139104396091627) (lf 107764153450564) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 88520417992841) (lf 3359091) (lf 990869989521588238) (lf 88520417992841)) (node (lf 11745419407) (lf 6862972505321892069400) (lf 999920069864292432) (lf 11745419407)) (node (lf 16711950549) (lf 806221308240166920) (lf 16711950549) (lf 16711950549)) (node (lf 9224480056518695862450) (lf 130849870561360) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143888236557) (lf 1008913529384468508) (lf 655420) (lf 18143888236557)) (node (lf 1564823) (lf 8412580074508629049372) (lf 1564823) (lf 1564823)) (node (lf 9298167940976408625308) (lf 135799081926668) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 68727329366077) (lf 7231844327605877866504) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10625612834976808796184) (lf 878307492936286266) (lf 8117306070738196004896) (lf 10625612834976808796184)) (node (lf 12953575611) (lf 8486313014205142695976) (lf 12953575611) (lf 12953575611)) (node (lf 16443547845) (lf 16577691740) (lf 16443547845) (lf 16443547845)) (node (lf 3211535) (lf 8190993956846249820172) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10134560903) (lf 3211601) (lf 990868892426141708) (lf 10134560903)) (node (lf 101716705222821) (lf 1134999474738790440) (lf 1071964475265761348) (lf 101716705222821)) (node (lf 16040714383) (lf 1117024661466447930) (lf 16040714383) (lf 16040714383)) (node (lf 1648386740300103782) (lf 107756703416371) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 14161240211) (lf 3416479) (lf 1071934784022380558) (lf 14161240211)) (node (lf 132503030849681) (lf 7896161310237346398232) (lf 1071978765695696990) (lf 132503030849681)) (node (lf 6376104027) (lf 135798813327368) (lf 6376104027) (lf 6376104027)) (node (lf 16980549861) (lf 5903588682303826657288) (lf 16980549861) (lf 16980549861))) (node (node (lf 87971467575436) (lf 131954482855966) (lf 15838576710) (lf 87971467575436)) (node (lf 12416622761) (lf 1135039057962696732) (lf 12416622761) (lf 12416622761)) (node (lf 140202699579551) (lf 135799082319884) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023595583) (lf 882802293115224072) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 123705863938201) (lf 1116999922857476160) (lf 8191237162221244547104) (lf 123705863938201)) (node (lf 11806492703664705601592) (lf 1144046258022760488) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16175128805) (lf 98416626024474) (lf 16175128805) (lf 16175128805)) (node (lf 3490077) (lf 9396289548) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7379454317793297612932) (lf 3391835) (lf 122055320911886) (lf 7379454317793297612932)) (node (lf 128655344124066) (lf 1135012668878323776) (lf 120952453644348) (lf 128655344124066)) (node (lf 8043744303020015894674) (lf 9372081002112122585152) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372026984762365821102) (lf 107760126050372) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 18143619768329) (lf 109964250185800) (lf 90170691190816) (lf 18143619768329)) (node (lf 8855301943827363070096) (lf 9150296715071022415900) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14967070875) (lf 135798813884424) (lf 14967070875) (lf 14967070875)) (node (lf 2039929) (lf 639585917903945736) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572614550798358) (lf 878300894926897196) (lf 15972958318) (lf 86441664369572614550798358)) (node (lf 35738222026805) (lf 6862999530218191224862) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010313249) (lf 990890333842407438) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023808609) (lf 882780302345797640) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15235063971) (lf 1026937276360065108) (lf 8781641058972081029152) (lf 15235063971)) (node (lf 55531042021381) (lf 8486313017503677579310) (lf 55531042021381) (lf 55531042021381)) (node (lf 16712081577) (lf 87968916832288) (lf 16712081577) (lf 16712081577)) (node (lf 3506473) (lf 8117288045344570212364) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 1062946278478807052) (lf 1335431)) (node (lf 8412490009117514285188) (lf 1035953271707844708) (lf 8117450188125295378468) (lf 8412490009117514285188)) (node (lf 44535120437257) (lf 8486340042399976734772) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846282987) (lf 135800692539428) (lf 16846282987) (lf 16846282987))) (node (node (lf 1215997189164187654) (lf 3457383) (lf 738668409583337486) (lf 1215997189164187654)) (node (lf 1360121175480778766) (lf 7084252369413516525592) (lf 122052099571782) (lf 1360121175480778766)) (node (lf 14967038103) (lf 1144046261780856928) (lf 14967038103) (lf 14967038103)) (node (lf 2007251) (lf 135805658841158) (lf 2007251) (lf 2007251))) (node (node (lf 85232590957989897477251082) (lf 131954482806808) (lf 11006902308) (lf 85232590957989897477251082)) (node (lf 466967) (lf 7379508363183486566428) (lf 466967) (lf 466967)) (node (lf 139103322218709) (lf 135801498337292) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846119099) (lf 130851011411976) (lf 16846119099) (lf 16846119099))) (node (node (lf 8191210140627843104910) (lf 1135014320159031342) (lf 882790197950447642) (lf 8191210140627843104910)) (node (lf 95509714816837451367415836) (lf 9371954882630858309662) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 59930162274341) (lf 16577495108) (lf 59930162274341) (lf 59930162274341)) (node (lf 3383707) (lf 1062924287440945160) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 999876089399001100) (lf 11074117765)) (node (lf 22542605918217) (lf 774704907478728732) (lf 8707854084876131860516) (lf 22542605918217)) (node (lf 1925315) (lf 9298023806540972556346) (lf 1925315) (lf 1925315)) (node (lf 132507057627309) (lf 12013928518) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 97316510998665) (lf 3252619) (lf 8117450176030667472910) (lf 97316510998665)) (node (lf 16040452239) (lf 8412526029114077249560) (lf 1062971565098647632) (lf 16040452239)) (node (lf 16711852185) (lf 1112467182413004808) (lf 16711852185) (lf 16711852185)) (node (lf 8121131093) (lf 8590909520) (lf 8121131093) (lf 8121131093))) (node (node (lf 51129237069837) (lf 1116999920441557020) (lf 15972810812) (lf 51129237069837)) (node (lf 1515577) (lf 9371810766343270563868) (lf 1515577) (lf 1515577)) (node (lf 53332690001951) (lf 999897532962947084) (lf 53332690001951) (lf 53332690001951)) (node (lf 139104664527069) (lf 8781370829800298774536) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88521357631641) (lf 1026927929907249210) (lf 882802294725836832) (lf 88521357631641)) (node (lf 12819325103) (lf 9150422822457658785832) (lf 12819325103) (lf 12819325103)) (node (lf 130307497435301) (lf 15838666860) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326223) (lf 84671790792716) (lf 3326223) (lf 3326223)))) (node (node (node (lf 747680011046158471) (lf 3342673) (lf 8781713105571002810380) (lf 747680011046158471)) (node (lf 12416524453) (lf 1135001673762045996) (lf 130853695766598) (lf 12416524453)) (node (lf 22549241928) (lf 8265042170506912530496) (lf 22549241928) (lf 22549241928)) (node (lf 140203907735783) (lf 4698112051) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2080579607) (lf 3441023) (lf 999877191192526862) (lf 2080579607)) (node (lf 106114751766673) (lf 9150593950447406153752) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376087635) (lf 98415418064904) (lf 6376087635) (lf 6376087635)) (node (lf 16443547829) (lf 7231754255613330292744) (lf 16443547829) (lf 16443547829))) (node (node (lf 1302559) (lf 878296496611885096) (lf 14898937936) (lf 1302559)) (node (lf 12953526425) (lf 9372080982320913285148) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161129118) (lf 16577052686) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 115457138711704186634616894) (lf 999895883427069960) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 106113677861009) (lf 963880284506996808) (lf 87966299504672) (lf 106113677861009)) (node (lf 106115624272032) (lf 9371756731943835041836) (lf 106115624272032) (lf 106115624272032)) (node (lf 16175128777) (lf 1062947928685772826) (lf 16175128777) (lf 16175128777)) (node (lf 3490079) (lf 693631312455745548) (lf 3490079) (lf 3490079)))) (node (node (node (lf 122891) (lf 3277149) (lf 7231817309306648477710) (lf 122891)) (node (lf 59926403915789) (lf 1144024266179592264) (lf 1062957271447289924) (lf 59926403915789)) (node (lf 12544308438262509879364) (lf 9298167929425630068808) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192107185) (lf 999906881429028932) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1261038683667218440) (lf 123158389719136) (lf 10737991712) (lf 1261038683667218440)) (node (lf 417827) (lf 6641584557038233780252) (lf 417827) (lf 417827)) (node (lf 53332555817045) (lf 1112467182681440268) (lf 53332555817045) (lf 53332555817045)) (node (lf 2040053) (lf 8117206978352254140424) (lf 2040053) (lf 2040053))) (node (node (lf 122606352326811) (lf 954870334929666092) (lf 792723704705744922) (lf 122606352326811)) (node (lf 33539064504365) (lf 1080962877219045406) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025212065) (lf 12013748250) (lf 123710025212065) (lf 123710025212065)) (node (lf 70926889590849) (lf 1062924286098456584) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 24741763391523) (lf 1135023667417153620) (lf 1071944680835235872) (lf 24741763391523)) (node (lf 11953940565910645915652) (lf 9150449847353957941294) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117024664420122792) (lf 1062937480237834272) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3440943) (lf 720652914783420428) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 155653) (lf 3473717) (lf 738667310071709708) (lf 155653)) (node (lf 55528357437477) (lf 1117010368419266646) (lf 990888686051360804) (lf 55528357437477)) (node (lf 8412670170696942895236) (lf 9371954891426951331886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925227) (lf 96768030072868) (lf 1925227) (lf 1925227))) (node (node (lf 1206988891270258698) (lf 3318163) (lf 7231844330904412749838) (lf 1206988891270258698)) (node (lf 11611185293) (lf 1135030261064368224) (lf 8191345268403510935620) (lf 11611185293)) (node (lf 14832804037) (lf 1080987070099095636) (lf 14832804037) (lf 14832804037)) (node (lf 1007733) (lf 107764153057348) (lf 1007733) (lf 1007733))) (node (node (lf 10268893321) (lf 136352529252472) (lf 130852622024736) (lf 10268893321)) (node (lf 1466515) (lf 9297915703657241051164) (lf 1466515) (lf 1466515)) (node (lf 53332555767837) (lf 806229005090111500) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615707) (lf 84671522357256) (lf 8389615707) (lf 8389615707))) (node (node (lf 122608365609119) (lf 131954482970668) (lf 96767358582810) (lf 122608365609119)) (node (lf 68723570860061) (lf 9150422816960100646942) (lf 68723570860061) (lf 68723570860061)) (node (lf 7181492323) (lf 12013830180) (lf 7181492323) (lf 7181492323)) (node (lf 14167680482238421270592) (lf 1062924286098538504) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 873787397950718084) (lf 3350935) (lf 990868890009960460) (lf 873787397950718084)) (node (lf 2751782947) (lf 131956831969382) (lf 90165322760228) (lf 2751782947)) (node (lf 1646729) (lf 9371810779537410097204) (lf 1646729) (lf 1646729)) (node (lf 59930565189677) (lf 1112511164757819428) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 927828394321764486) (lf 3244397) (lf 882802293517877262) (lf 927828394321764486)) (node (lf 11879702671) (lf 9150287705672744402968) (lf 1062970465587003462) (lf 11879702671)) (node (lf 14430150809) (lf 1144050660901109880) (lf 14430150809) (lf 14430150809)) (node (lf 2023603) (lf 135804450734160) (lf 2023603) (lf 2023603))) (node (node (lf 120409073901723) (lf 878294296783290396) (lf 14765391964) (lf 120409073901723)) (node (lf 1515687) (lf 1080962877084827676) (lf 1515687) (lf 1515687)) (node (lf 121510330736797) (lf 882782500765073420) (lf 121510330736797) (lf 121510330736797)) (node (lf 68727732019293) (lf 693629114103578632) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 53328528793629) (lf 1008913530995081268) (lf 999883785980477466) (lf 53328528793629)) (node (lf 8523358271) (lf 9298194927933650157598) (lf 8523358271) (lf 8523358271)) (node (lf 15369789637) (lf 655411) (lf 15369789637) (lf 15369789637)) (node (lf 3178765) (lf 6051171644292049518604) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3457353) (lf 999876089399083020) (lf 2617319431)) (node (lf 1333096278779019272) (lf 774706006990356510) (lf 107763951239228) (lf 1333096278779019272)) (node (lf 13758931085) (lf 9150593969139103825978) (lf 13758931085) (lf 13758931085)) (node (lf 9298240007368015970476) (lf 120958292983900) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 792721505079378060) (lf 3473785) (lf 990869989521670158) (lf 792721505079378060)) (node (lf 97318524526737) (lf 8264979098121896673304) (lf 130850474541136) (lf 97318524526737)) (node (lf 1117015867253227720) (lf 738665109102297096) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 7852564565) (lf 1071977669606621276) (lf 7852564565) (lf 7852564565))) (node (node (lf 51131384569869) (lf 878300893987373086) (lf 122058944790596) (lf 51131384569869)) (node (lf 4362543145) (lf 8486511165991677591580) (lf 4362543145) (lf 4362543145)) (node (lf 12913153249393756520478) (lf 1112518859728715788) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 1139548161054703836) (lf 738665110377365512) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 106113677910169) (lf 900827140743299136) (lf 1071953479075741728) (lf 106113677910169)) (node (lf 17114325151) (lf 9371846801737359360040) (lf 17114325151) (lf 17114325151)) (node (lf 61029808136231) (lf 1466496) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473689) (lf 107761535320076) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9740205152082650513412) (lf 3539285) (lf 90169483231246) (lf 9740205152082650513412)) (node (lf 12416524425) (lf 131953476108340) (lf 1071977669405294684) (lf 12416524425)) (node (lf 5704933395) (lf 1080987068756918336) (lf 5704933395) (lf 5704933395)) (node (lf 140203773485287) (lf 120958292295740) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10671562903) (lf 107213659177000) (lf 10335256602) (lf 10671562903)) (node (lf 132503030800529) (lf 1144046256949018648) (lf 132503030800529) (lf 132503030800529)) (node (lf 104576584825608357357961242) (lf 1112510063367127048) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1040503) (lf 8707493781512778776584) (lf 1040503) (lf 1040503))) (node (node (lf 52229017165847) (lf 963877533915988008) (lf 129757136912476) (lf 52229017165847)) (node (lf 11585104751533025091634) (lf 9150341752166807830558) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 70925010329693) (lf 98418103009294) (lf 70925010329693) (lf 70925010329693)) (node (lf 1148555360443678910) (lf 1071931485487333384) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 8265006124671624773784) (lf 131954818703432) (lf 990879885126402080) (lf 8265006124671624773784)) (node (lf 581699) (lf 9298059827641410191404) (lf 581699) (lf 581699)) (node (lf 16712081637) (lf 87968916668448) (lf 16712081637) (lf 16712081637)) (node (lf 3391779) (lf 8191048000041778364428) (lf 3391779) (lf 3391779))))) (node (node (node (node (lf 548883) (lf 3408183) (lf 8781388846397831544844) (lf 548883)) (node (lf 88255274414891845003001860) (lf 1035951072684589152) (lf 882795691481989156) (lf 88255274414891845003001860)) (node (lf 12027664485213765386246) (lf 1117024660661141550) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449960547) (lf 882803944261713956) (lf 7449960547) (lf 7449960547))) (node (node (lf 774704907479523460) (lf 3514795) (lf 8707583856803861233678) (lf 774704907479523460)) (node (lf 130304007577765) (lf 136355549151352) (lf 8707863109667572662340) (lf 130304007577765)) (node (lf 1098999269653364932) (lf 9150621006130030886998) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1007699) (lf 7986610246) (lf 1007699) (lf 1007699))) (node (node (lf 12416393353) (lf 878296495538143256) (lf 107763145932836) (lf 12416393353)) (node (lf 11363716799950966136882) (lf 1080958479038251036) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12839366271999406669852) (lf 738667308125552652) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114833147) (lf 9127297032) (lf 17114833147) (lf 17114833147))) (node (node (lf 122606218076303) (lf 878307492130979886) (lf 1071953478673088538) (lf 122606218076303)) (node (lf 35738221912093) (lf 9371846796239801221150) (lf 35738221912093) (lf 35738221912093)) (node (lf 8634112179769926238370) (lf 1466544) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195139) (lf 8707854069482969071624) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 8117450174931155845132) (lf 4630585349)) (node (lf 11745435815) (lf 136355549569144) (lf 1071946878650204196) (lf 11745435815)) (node (lf 1679555) (lf 1080989266974900276) (lf 1679555) (lf 1679555)) (node (lf 1639378441399517228) (lf 98417297588260) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 79724190736521) (lf 3285391) (lf 1062946278613024782) (lf 79724190736521)) (node (lf 105015240155279) (lf 6862945483724127797272) (lf 122054381387846) (lf 105015240155279)) (node (lf 16711868617) (lf 135800423866400) (lf 16711868617) (lf 16711868617)) (node (lf 1859795) (lf 135805524607056) (lf 1859795) (lf 1859795))) (node (node (lf 981886983818403986) (lf 900827138327379996) (lf 1441920) (lf 981886983818403986)) (node (lf 1466535) (lf 7379562406379015110684) (lf 1466535) (lf 1466535)) (node (lf 8265136760400524181660) (lf 76973800472588) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70926889492573) (lf 6051252706886319079432) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 35736342732825) (lf 1116999922052169780) (lf 7231862355198526914592) (lf 35736342732825)) (node (lf 4228243487) (lf 6862972514117985091624) (lf 4228243487) (lf 4228243487)) (node (lf 16443613413) (lf 14764703795) (lf 16443613413) (lf 16443613413)) (node (lf 3293453) (lf 639588117598289932) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764852231) (lf 3293515) (lf 8191345237617185357836) (lf 4764852231)) (node (lf 97318121824393) (lf 1026907586123563038) (lf 990899681972944964) (lf 97318121824393)) (node (lf 1062970472097415308) (lf 9150611983537613340730) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 61030076833839) (lf 129754184122419) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5570256915) (lf 3195259) (lf 78073916080142) (lf 5570256915)) (node (lf 132503030849705) (lf 9297996766251510611992) (lf 8781713149551467921500) (lf 132503030849705)) (node (lf 1117015867253129368) (lf 135801498304520) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16712114405) (lf 5239505895649074839560) (lf 16712114405) (lf 16712114405))) (node (node (lf 121506840682651) (lf 1008913529518686238) (lf 655430) (lf 121506840682651)) (node (lf 8120639529) (lf 9150611967044938924060) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862815) (lf 76974404296716) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023824959) (lf 8707601867903835865096) (lf 70927023824959) (lf 70927023824959))) (node (node (lf 123708011454623) (lf 1026927930309902400) (lf 1071944679626866720) (lf 123708011454623)) (node (lf 70922862567457) (lf 8486529186987256873000) (lf 70922862567457) (lf 70922862567457)) (node (lf 16040911075) (lf 98416625942554) (lf 16040911075) (lf 16040911075)) (node (lf 3195163) (lf 122055186694156) (lf 3195163) (lf 3195163)))) (node (node (node (lf 6198790635083801870468) (lf 3473751) (lf 9530032142) (lf 6198790635083801870468)) (node (lf 128654538801314) (lf 900825488254632000) (lf 990899676335603772) (lf 128654538801314)) (node (lf 14430150867) (lf 1135039060378615872) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762366017742) (lf 130849870561340) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14429708439) (lf 107214867136570) (lf 120956614574106) (lf 14429708439)) (node (lf 8855234388183685070992) (lf 8264852999531353325596) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14832853147) (lf 1071955126732570632) (lf 14832853147) (lf 14832853147)) (node (lf 2089207) (lf 5682236760618164142088) (lf 2089207) (lf 2089207))) (node (node (lf 52228882915343) (lf 1116999921246863400) (lf 14899216478) (lf 52228882915343)) (node (lf 138001528610971) (lf 9371720695450234617886) (lf 138001528610971) (lf 138001528610971)) (node (lf 70925010329633) (lf 98415820718094) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023841401) (lf 8191237149027105013768) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10699552943005363372067) (lf 1144024269602144328) (lf 87969520812064) (lf 10699552943005363372067)) (node (lf 1859779) (lf 1135039059036438572) (lf 1859779) (lf 1859779)) (node (lf 16711983273) (lf 1112496870838009888) (lf 16711983273) (lf 16711983273)) (node (lf 3408169) (lf 7231844329804901122060) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 96766419140620) (lf 1335429)) (node (lf 125906229502117) (lf 1117015865977405536) (lf 1071946878650122276) (lf 125906229502117)) (node (lf 44535120453701) (lf 7379535397975390371892) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846266603) (lf 90165322604580) (lf 16846266603) (lf 16846266603))) (node (node (lf 918828892453707908) (lf 3539301) (lf 738668408241160206) (lf 918828892453707908)) (node (lf 1433647) (lf 6198808653873847435288) (lf 1062957272789778500) (lf 1433647)) (node (lf 12618104419007622332438) (lf 9298194964217533874272) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023669) (lf 135804584968262) (lf 2023669) (lf 2023669))) (node (node (lf 50029859659795) (lf 954870333587488792) (lf 122056797306916) (lf 50029859659795)) (node (lf 1098979476296319140) (lf 8486285986010308657180) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103322218715) (lf 96766418903052) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114816747) (lf 120955406614536) (lf 17114816747) (lf 17114816747))) (node (node (lf 7010483411371519295630) (lf 1026927929101942830) (lf 882790194058133530) (lf 7010483411371519295630)) (node (lf 68723570810909) (lf 1080987066475216926) (lf 68723570810909) (lf 68723570810909)) (node (lf 55531981545509) (lf 1466428) (lf 55531981545509) (lf 55531981545509)) (node (lf 3416479) (lf 8781650052977196253192) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 882782501369053196) (lf 9463472261)) (node (lf 15503581351) (lf 1135043458626453624) (lf 1071946878650286116) (lf 15503581351)) (node (lf 1794255) (lf 7379562422871689527354) (lf 1794255) (lf 1794255)) (node (lf 139104396091621) (lf 107763951657028) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 97316511015049) (lf 3391859) (lf 1071934784022216718) (lf 97316511015049)) (node (lf 16040452263) (lf 6862999526919656341528) (lf 1062970465587003472) (lf 16040452263)) (node (lf 15101239449) (lf 630578722608611336) (lf 15101239449) (lf 15101239449)) (node (lf 2007157) (lf 135805658841168) (lf 2007157) (lf 2007157))) (node (node (lf 33537319477275) (lf 1026927927893983260) (lf 14764703804) (lf 33537319477275)) (node (lf 2023615) (lf 1080969474154692636) (lf 2023615) (lf 2023615)) (node (lf 1826911) (lf 990890333708189708) (lf 1826911) (lf 1826911)) (node (lf 68726792364093) (lf 720650711867850760) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10625756950164884652056) (lf 900827140340645946) (lf 8707601881097975398432) (lf 10625756950164884652056)) (node (lf 12953575599) (lf 9150395800859894513704) (lf 12953575599) (lf 12953575599)) (node (lf 16443547813) (lf 14899634270) (lf 16443547813) (lf 16443547813)) (node (lf 3244303) (lf 8707502790911056789516) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208302727) (lf 3244369) (lf 8707863078881247084556) (lf 11208302727)) (node (lf 97318121808009) (lf 864785696119324716) (lf 11811815494) (lf 97318121808009)) (node (lf 130856783569038) (lf 1135039059975962682) (lf 130856783569038) (lf 130856783569038)) (node (lf 1648378493627318318) (lf 107764152565820) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 945853788618670227) (lf 3539325) (lf 8707854072781503954958) (lf 945853788618670227)) (node (lf 106114751766697) (lf 8265105198911463276568) (lf 106114751766697) (lf 106114751766697)) (node (lf 6241869907) (lf 882803942382665736) (lf 6241869907) (lf 6241869907)) (node (lf 16980549845) (lf 6051162634893771505672) (lf 16980549845) (lf 16980549845))) (node (node (lf 120957017759898) (lf 1116999920575774750) (lf 15972810822) (lf 120957017759898)) (node (lf 12416622745) (lf 1144046257217454108) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161194702) (lf 9529876494) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 69827243663455) (lf 96766150623240) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 106113677893777) (lf 1135014321366990912) (lf 8707745996286051516448) (lf 106113677893777)) (node (lf 106115691323553) (lf 6862999537914772619308) (lf 106115691323553) (lf 106115691323553)) (node (lf 16711999717) (lf 98416626106394) (lf 16711999717) (lf 16711999717)) (node (lf 3522845) (lf 5903651734897633214476) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7379454317793767399558) (lf 3539291) (lf 129751902421006) (lf 7379454317793767399558)) (node (lf 1417261) (lf 1008916277358231624) (lf 1071977664975962172) (lf 1417261)) (node (lf 1744981) (lf 9371900862525073948744) (lf 1744981) (lf 1744981)) (node (lf 9372026984762097385646) (lf 135802839941188) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 31338296188937) (lf 116561319952468) (lf 11812470816) (lf 31338296188937)) (node (lf 1466419) (lf 9297870667660967264284) (lf 1466419) (lf 1466419)) (node (lf 14698569883) (lf 639588116323221516) (lf 14698569883) (lf 14698569883)) (node (lf 1693423836756623476) (lf 7231763262812585050120) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 86441664369572614550765582) (lf 878304193461829676) (lf 720660606801412122) (lf 86441664369572614550765582)) (node (lf 35738222026797) (lf 8264952079822667284510) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010214945) (lf 999897533097164814) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023808577) (lf 74772159971336) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1368227) (lf 1035944475614822484) (lf 990879887542419488) (lf 1368227)) (node (lf 11953940565910847266882) (lf 8412553062806469427246) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16174882985) (lf 990879885126164512) (lf 16174882985) (lf 16174882985)) (node (lf 3522857) (lf 8191075021639542636556) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1597575) (lf 3473723) (lf 1071953477733564428) (lf 1597575)) (node (lf 8412526037914533249156) (lf 131956697751652) (lf 8191237164420267802660) (lf 8412526037914533249156)) (node (lf 1477224663142154308) (lf 9150422829054728552500) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1958123) (lf 990882084149420068) (lf 1958123) (lf 1958123))) (node (node (lf 1215997190170861578) (lf 3506535) (lf 8117306060842591354894) (lf 1215997190170861578)) (node (lf 1360147564766552102) (lf 7895909108658213191704) (lf 129749620490310) (lf 1360147564766552102)) (node (lf 1108007568553951382) (lf 9150621013826612281444) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007219) (lf 8590508083) (lf 2007219) (lf 2007219))) (node (node (lf 85232590957988797898440714) (lf 1116999920173121560) (lf 1441852) (lf 85232590957988797898440714)) (node (lf 319511) (lf 7896017197248293535772) (lf 319511) (lf 319511)) (node (lf 123709890928797) (lf 76969840893964) (lf 123709890928797) (lf 123709890928797)) (node (lf 9372081034554964132026) (lf 9127854088) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8191210140627843072142) (lf 878304193998700596) (lf 84667764621338) (lf 8191210140627843072142)) (node (lf 1564735) (lf 8486529181489698734110) (lf 1564735) (lf 1564735)) (node (lf 64328208785445) (lf 573491) (lf 64328208785445) (lf 64328208785445)) (node (lf 3178761) (lf 1071931486695702536) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 1062926485121712140) (lf 13221601413)) (node (lf 31338833158153) (lf 864776900026302492) (lf 8707863092075386617892) (lf 31338833158153)) (node (lf 1925339) (lf 9150485882748046737466) (lf 1925339) (lf 1925339)) (node (lf 139104127590573) (lf 11812134982) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 97317584773261) (lf 3375481) (lf 8191237152325639897102) (lf 97317584773261)) (node (lf 131403384938639) (lf 8486313005409049673752) (lf 1071978764487606352) (lf 131403384938639)) (node (lf 16711950537) (lf 9127223304) (lf 16711950537) (lf 16711950537)) (node (lf 8121131061) (lf 999920075568562268) (lf 8121131061) (lf 8121131061))) (node (node (lf 51131384569883) (lf 1135014318951071772) (lf 1048636) (lf 51131384569883)) (node (lf 4362543157) (lf 8265042150715703230492) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701855) (lf 999876091076919308) (lf 69825498701855) (lf 69825498701855)) (node (lf 1139548161054703836) (lf 720650715760164872) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88521357631633) (lf 131954483085370) (lf 96767761236000) (lf 88521357631633)) (node (lf 12819325087) (lf 7379562412976084877352) (lf 12819325087) (lf 12819325087)) (node (lf 134705543946405) (lf 16577822828) (lf 134705543946405) (lf 134705543946405)) (node (lf 3358995) (lf 87970325725196) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1122313) (lf 3375445) (lf 1062926486464200716) (lf 1122313)) (node (lf 11342749833) (lf 900815592649981998) (lf 120958090969168) (lf 11342749833)) (node (lf 22549364817) (lf 1080973874617188416) (lf 22549364817) (lf 22549364817)) (node (lf 132507192058031) (lf 12013060156) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5838675991) (lf 3309953) (lf 1062927585975828494) (lf 5838675991)) (node (lf 132504104607917) (lf 9371954879332323426328) (lf 132504104607917) (lf 132504104607917)) (node (lf 8255168603) (lf 135798813409288) (lf 8255168603) (lf 8255168603)) (node (lf 16443416757) (lf 630578719320277000) (lf 16443416757) (lf 16443416757))) (node (node (lf 18144022454295) (lf 878300894658461736) (lf 15838576720) (lf 18144022454295)) (node (lf 16711688377) (lf 6346436652957855711262) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918370892693662) (lf 1112477078420455438) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 140204578824415) (lf 1062946278210371592) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 123705863905425) (lf 1008916280780783688) (lf 990879885126320160) (lf 123705863905425)) (node (lf 106115624206496) (lf 7084387488397454164012) (lf 106115624206496) (lf 106115624206496)) (node (lf 16175128745) (lf 738678303241830432) (lf 16175128745) (lf 16175128745)) (node (lf 3211553) (lf 7231817308207136849932) (lf 3211553) (lf 3211553)))) (node (node (node (lf 221195) (lf 3293533) (lf 693632413309550606) (lf 221195)) (node (lf 59927477723149) (lf 1008923973939626070) (lf 1071964470836248644) (lf 59927477723149)) (node (lf 1531287651155091538) (lf 9371954905720602493000) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16175194289) (lf 1112511166905303108) (lf 16175194289) (lf 16175194289))) (node (node (lf 10330428900450345598984) (lf 125357412974692) (lf 10738073632) (lf 10330428900450345598984)) (node (lf 417811) (lf 7379454319987958022172) (lf 417811) (lf 417811)) (node (lf 68725987057755) (lf 9395658764) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114361) (lf 8190993954647226564616) (lf 16712114361) (lf 16712114361))) (node (node (lf 88521357582479) (lf 963877534184423468) (lf 7231862351899992031258) (lf 88521357582479)) (node (lf 33539064504349) (lf 9150395795362336374814) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101321377) (lf 10335739930) (lf 15101321377) (lf 15101321377)) (node (lf 70926889394241) (lf 1071931485487415304) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 55528088969251) (lf 1144030866671910996) (lf 96768029589540) (lf 55528088969251)) (node (lf 125908377247941) (lf 9298023799943902789678) (lf 125908377247941) (lf 125908377247941)) (node (lf 1080990369708572840) (lf 1112518861070893088) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3457327) (lf 792723703766220812) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155655) (lf 3506485) (lf 8117306059743079727116) (lf 155655)) (node (lf 55528894308389) (lf 1135024766928781398) (lf 999895885306118180) (lf 55528894308389)) (node (lf 8412670172895966150788) (lf 8486529190285791756334) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449976939) (lf 135801498533924) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887652997285959254020) (lf 3342687) (lf 720654011073822734) (lf 9887652997285959254020)) (node (lf 15906218149) (lf 1144037460319125600) (lf 8707854102468317904964) (lf 15906218149)) (node (lf 16443482325) (lf 1135039061720793172) (lf 16443482325) (lf 16443482325)) (node (lf 958563) (lf 107760730431556) (lf 958563) (lf 958563))) (node (node (lf 101715631349897) (lf 138551552508028) (lf 10738466848) (lf 101715631349897)) (node (lf 1482805) (lf 6641602571436743295004) (lf 1482805) (lf 1482805)) (node (lf 68725987057693) (lf 1112473779751305228) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 87970057289736) (lf 8389615675) (lf 8389615675))) (node (node (lf 87421577519247) (lf 1116999921515298860) (lf 96767358664730) (lf 87421577519247)) (node (lf 35738221977645) (lf 9297996769550045495326) (lf 35738221977645) (lf 35738221977645)) (node (lf 6913024035) (lf 11006828580) (lf 6913024035) (lf 6913024035)) (node (lf 14167680482238152835136) (lf 1071931485487497224) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 1089541) (lf 3375425) (lf 1071933684510588940) (lf 1089541)) (node (lf 3154452519) (lf 1117019164512288870) (lf 990882084149575716) (lf 3154452519)) (node (lf 876635) (lf 9371846808334429126708) (lf 876635) (lf 876635)) (node (lf 68726792429613) (lf 1062947929356861476) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 927837190414786694) (lf 3309933) (lf 96766553276430) (lf 927837190414786694)) (node (lf 16040468655) (lf 9297861658262689251352) (lf 1071977664975962182) (lf 16040468655)) (node (lf 15101255881) (lf 1144052859924365436) (lf 15101255881) (lf 15101255881)) (node (lf 2056419) (lf 122057803939920) (lf 2056419) (lf 2056419))) (node (node (lf 837756402579759250) (lf 878300893853155356) (lf 14899609694) (lf 837756402579759250)) (node (lf 1515671) (lf 9150395794262824747036) (lf 1515671) (lf 1515671)) (node (lf 139103053717661) (lf 1112496869495832588) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727732019261) (lf 693629114774667272) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 35736342749209) (lf 1026927929504596020) (lf 1062934181703188506) (lf 35736342749209)) (node (lf 4228341807) (lf 1144046257351671838) (lf 4228341807) (lf 4228341807)) (node (lf 15369789605) (lf 1466448) (lf 15369789605) (lf 15369789605)) (node (lf 3195149) (lf 792711609138135052) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764803079) (lf 3162443) (lf 1062926485121794060) (lf 4764803079)) (node (lf 1333096278779002888) (lf 810734804009386014) (lf 129754184122428) (lf 1333096278779002888)) (node (lf 15906611405) (lf 9371954898024021098554) (lf 15906611405) (lf 15906611405)) (node (lf 9298226494919463764140) (lf 120958091190364) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 792721505079378056) (lf 3506553) (lf 999877188910628878) (lf 792721505079378056)) (node (lf 132503030849709) (lf 8412553050711841521688) (lf 8707863122861712195676) (lf 132503030849709)) (node (lf 1008923978503880856) (lf 806234502379896840) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 7852564533) (lf 120954869743667) (lf 7852564533) (lf 7852564533))) (node (node (lf 10478164998020239958042) (lf 878307491057238046) (lf 129755526299716) (lf 10478164998020239958042)) (node (lf 4362543129) (lf 9298167905236374257692) (lf 4362543129) (lf 4362543129)) (node (lf 12913288357932669026334) (lf 1071933684510515212) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 139104597410012) (lf 738665111048454152) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 123705863954585) (lf 954870336271843392) (lf 882793492458733600) (lf 123705863954585)) (node (lf 1581121) (lf 1080987067146305576) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219110) (lf 1048695) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490073) (lf 9395814412) (lf 3490073) (lf 3490073)))) (node (node (node (lf 84122371432581) (lf 3359063) (lf 11812323342) (lf 84122371432581)) (node (lf 6789194545579406164104) (lf 1135006071808557108) (lf 1062971569662165086) (lf 6789194545579406164104)) (node (lf 6107619411) (lf 9298167925027583557696) (lf 6107619411) (lf 6107619411)) (node (lf 140203773485231) (lf 135804450734140) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10268893319) (lf 107213927612460) (lf 107762474844186) (lf 10268893319)) (node (lf 132504104607889) (lf 6198817663272125448220) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967087323) (lf 999897532694511624) (lf 14967087323) (lf 14967087323)) (node (lf 974951) (lf 8781280757807751200776) (lf 974951) (lf 974951))) (node (node (lf 34636831121423) (lf 1008913530189774888) (lf 130856648556636) (lf 34636831121423)) (node (lf 94905178124558541550665754) (lf 6641602572536254922782) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690051105) (lf 96766553677838) (lf 53332690051105) (lf 53332690051105)) (node (lf 1148555360443547838) (lf 882780298453483528) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8265006124671624773776) (lf 1117002671837872200) (lf 999887084515360800) (lf 8265006124671624773776)) (node (lf 680003) (lf 9371846803936382615596) (lf 680003) (lf 680003)) (node (lf 16175112393) (lf 135800423940128) (lf 16175112393) (lf 16175112393)) (node (lf 3227941) (lf 8707556834106585333772) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 738667313292935180) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 131956428505099) (lf 90164651589668) (lf 88255274414894044026257412)) (node (lf 12027736542807803314182) (lf 1135039059170656302) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8255299691) (lf 1112496871106445348) (lf 8255299691) (lf 8255299691))) (node (node (lf 918820095555379332) (lf 3375461) (lf 8781370833098833657870) (lf 918820095555379332)) (node (lf 130304007577741) (lf 138554572406908) (lf 8781650085962545086532) (lf 130304007577741)) (node (lf 1761367) (lf 1144046261109768278) (lf 1761367) (lf 1761367)) (node (lf 1007667) (lf 16576544838) (lf 1007667) (lf 1007667))) (node (node (lf 828750302635278472) (lf 878304192119652376) (lf 11006427172) (lf 828750302635278472)) (node (lf 11363716797751741530148) (lf 9371720694350722990108) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12839492374438441861148) (lf 806234502648332300) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980599019) (lf 107761266884616) (lf 16980599019) (lf 16980599019))) (node (node (lf 122608365592731) (lf 900827139535339566) (lf 882790193923850266) (lf 122608365592731)) (node (lf 68723839311901) (lf 8265105202209998159902) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 1441911) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 8781641045777941495816) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 8191237151226128269324) (lf 2483134469)) (node (lf 15503532199) (lf 138554572824700) (lf 90168543985700) (lf 15503532199)) (node (lf 1794253) (lf 9150620987438333214772) (lf 1794253) (lf 1794253)) (node (lf 13429788191944845590572) (lf 12013928508) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 88520417992845) (lf 3309935) (lf 882783596854083598) (lf 88520417992845)) (node (lf 131404458762415) (lf 8486258962213521129496) (lf 129750962896966) (lf 131404458762415)) (node (lf 16711868569) (lf 135804450734131) (lf 16711868569) (lf 16711868569)) (node (lf 1859763) (lf 130849266335795) (lf 1859763) (lf 1859763))) (node (node (lf 981886983952621714) (lf 954870333855924252) (lf 13153894460) (lf 981886983952621714)) (node (lf 1466519) (lf 7822284264148849655836) (lf 1466519) (lf 1466519)) (node (lf 9298167940976811278492) (lf 135799081844748) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889492541) (lf 792721504474497032) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 53328528777241) (lf 1135014320561684532) (lf 738678304516898848) (lf 53328528777241)) (node (lf 8523341871) (lf 9150368779262130241576) (lf 8523341871) (lf 8523341871)) (node (lf 15906676933) (lf 14765416540) (lf 15906676933) (lf 15906676933)) (node (lf 3326221) (lf 639588118269378572) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4765048839) (lf 3342667) (lf 8707854071681992327180) (lf 4765048839)) (node (lf 11879653543) (lf 131951999713310) (lf 999906881227702340) (lf 11879653543)) (node (lf 16040845519) (lf 9150620990736868098106) (lf 16040845519) (lf 16040845519)) (node (lf 69826438324271) (lf 129754184212588) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10109185075051814371347) (lf 3219847) (lf 990869989521752078) (lf 10109185075051814371347)) (node (lf 106114751783057) (lf 8265006119719660945432) (lf 1062970466929311836) (lf 106114751783057)) (node (lf 1117015867118911640) (lf 74770817638408) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16712114389) (lf 76974940848136) (lf 16712114389) (lf 16712114389))) (node (node (lf 121506572230797) (lf 1026927928028200990) (lf 14764703814) (lf 121506572230797)) (node (lf 8120639513) (lf 9150620974244193681436) (lf 8120639513) (lf 8120639513)) (node (lf 140202699612375) (lf 98415686975500) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023726687) (lf 8781388844198808289288) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 88521223381137) (lf 1035935129564659776) (lf 882793493264105504) (lf 88521223381137)) (node (lf 70922862534689) (lf 1117024660258488360) (lf 70922862534689) (lf 70922862534689)) (node (lf 16040911015) (lf 84670381785114) (lf 16040911015) (lf 16040911015)) (node (lf 3277083) (lf 129751768203276) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7379382255801213173892) (lf 3490135) (lf 9530114062) (lf 7379382255801213173892)) (node (lf 128655344124076) (lf 1008911879311720512) (lf 1071964470836232252) (lf 128655344124076)) (node (lf 14295916691) (lf 1144046259633373248) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762366017710) (lf 107756837699635) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7895918115861830975622) (lf 107215269789760) (lf 129752707727386) (lf 7895918115861830975622)) (node (lf 8855301943827497320592) (lf 8412426952121298173980) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14967070931) (lf 1112519958971924488) (lf 14967070931) (lf 14967070931)) (node (lf 2023655) (lf 6051171642093026263048) (lf 2023655) (lf 2023655))) (node (node (lf 52228882882575) (lf 1135014319756378152) (lf 130857722298476) (lf 52228882882575)) (node (lf 16845856923) (lf 8264925058224903012382) (lf 16845856923) (lf 16845856923)) (node (lf 70925010313297) (lf 98415820800014) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023841377) (lf 8707745983091911983112) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 11208532131) (lf 963886881576763476) (lf 8191345248612301635616) (lf 11208532131)) (node (lf 1613893) (lf 1144046258291195948) (lf 1613893) (lf 1613893)) (node (lf 15369576617) (lf 87966299349024) (lf 15369576617) (lf 15369576617)) (node (lf 3424553) (lf 720652910891106316) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 990888684440748044) (lf 1597573)) (node (lf 6641602578041397330052) (lf 1135030264486920288) (lf 882795691616272420) (lf 6641602578041397330052)) (node (lf 40136939708425) (lf 8264979113515059462196) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941739) (lf 98417297195044) (lf 1941739) (lf 1941739))) (node (node (lf 1171471) (lf 3359079) (lf 7231862345302922264590) (lf 1171471)) (node (lf 61026049777679) (lf 6641530511643681980440) (lf 1071964472044535876) (lf 61026049777679)) (node (lf 12618104422856248573974) (lf 1117024664016584800) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056437) (lf 129754385449030) (lf 2056437) (lf 2056437))) (node (node (lf 85231410240267290920763402) (lf 1008913529116033048) (lf 129753378816036) (lf 85231410240267290920763402)) (node (lf 134152566751396) (lf 6862999529118679597084) (lf 134152566751396) (lf 134152566751396)) (node (lf 139103053766813) (lf 98418102992908) (lf 139103053766813) (lf 139103053766813)) (node (lf 17114816731) (lf 122054918258696) (lf 17114816731) (lf 17114816731))) (node (node (lf 8191075032088930599054) (lf 131954482987054) (lf 8117450182627737239578) (lf 8191075032088930599054)) (node (lf 68723570745373) (lf 9150593953745941037086) (lf 68723570745373) (lf 68723570745373)) (node (lf 64328745918533) (lf 974908) (lf 64328745918533) (lf 64328745918533)) (node (lf 3514795) (lf 999873892657643528) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 3293509) (lf 76971183226892) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 1144050657881211000) (lf 90168544067620) (lf 8486285992611741450374)) (node (lf 1925327) (lf 1080969476167958586) (lf 1925327) (lf 1925327)) (node (lf 132507057823917) (lf 135802840809540) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 97317584773263) (lf 3473779) (lf 882783596988366862) (lf 97317584773263)) (node (lf 12819226767) (lf 7896017195049270280216) (lf 1071977664975962192) (lf 12819226767)) (node (lf 16711852233) (lf 1112466082901360648) (lf 16711852233) (lf 16711852233)) (node (lf 8389599349) (lf 8590590003) (lf 8389599349) (lf 8389599349))) (node (node (lf 51129505521691) (lf 1035935127148740636) (lf 14898937916) (lf 51129505521691)) (node (lf 2023575) (lf 9150449837458353291292) (lf 2023575) (lf 2023575)) (node (lf 53332690034719) (lf 1112510063635562508) (lf 53332690034719) (lf 53332690034719)) (node (lf 114852565098911132447113276) (lf 8117288043145546956808) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10625756967207516225564) (lf 954870335869190202) (lf 8781388857392947822624) (lf 10625756967207516225564)) (node (lf 12953575583) (lf 7379535391378320605224) (lf 12953575583) (lf 12953575583)) (node (lf 15369543845) (lf 15838576691) (lf 15369543845) (lf 15369543845)) (node (lf 3260687) (lf 8781289767206029213708) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10134610055) (lf 3260753) (lf 8781650055176219508748) (lf 10134610055)) (node (lf 11879653541) (lf 1008900884195442732) (lf 120958090969158) (lf 11879653541)) (node (lf 184724396580936) (lf 9298276008120105762874) (lf 184724396580936) (lf 184724396580936)) (node (lf 1648386740300103726) (lf 107760126033980) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 1237015) (lf 3359103) (lf 8781641049076476379150) (lf 1237015)) (node (lf 97318390276241) (lf 8412679151501408124952) (lf 97318390276241) (lf 97318390276241)) (node (lf 8255152219) (lf 1112496869227397128) (lf 8255152219) (lf 8255152219)) (node (lf 16980549813) (lf 792710509358055432) (lf 16980549813) (lf 16980549813))) (node (node (lf 120956816408716) (lf 1135014319085289502) (lf 1048646) (lf 120956816408716)) (node (lf 16711622837) (lf 9298275991627431346204) (lf 16711622837) (lf 16711622837)) (node (lf 8265145767599913156766) (lf 12013649934) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 69827243663423) (lf 96766150705160) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 123705863938193) (lf 1144021520621748288) (lf 8781532972581023940640) (lf 123705863938193)) (node (lf 106115288670369) (lf 7084360466799689891884) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023721) (lf 135800021450778) (lf 15504023721) (lf 15504023721)) (node (lf 3408159) (lf 6051225687487578062860) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7379454317793767399556) (lf 3178845) (lf 130851414065166) (lf 7379454317793767399556)) (node (lf 33538124849165) (lf 131954818285640) (lf 990899676335620164) (lf 33538124849165)) (node (lf 51132995625029) (lf 9371909869724328706120) (lf 51132995625029) (lf 51132995625029)) (node (lf 9372022478413690945710) (lf 107764152664132) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1261025489527685128) (lf 117660831580246) (lf 10737909792) (lf 1261025489527685128)) (node (lf 434227) (lf 9371657643955939688476) (lf 434227) (lf 434227)) (node (lf 16846119067) (lf 806222408020246540) (lf 16846119067) (lf 16846119067)) (node (lf 13872528070710259515448) (lf 639585918575034376) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 88521357615255) (lf 878307491996762156) (lf 720660608143589402) (lf 88521357615255)) (node (lf 35738222026781) (lf 8412526032412612132894) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450695200) (lf 98415821193230) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70927023611969) (lf 990866690986786824) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1859747) (lf 131955624009812) (lf 999887086797176864) (lf 1859747)) (node (lf 11953868501719538221060) (lf 9150422825756193669166) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16711753897) (lf 1112510064977739808) (lf 16711753897) (lf 16711753897)) (node (lf 3359023) (lf 8707583855704349605900) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335443) (lf 3506491) (lf 96766419533836) (lf 1335443)) (node (lf 8412526040113556504708) (lf 1117018065000661092) (lf 8707745998485074772004) (lf 8412526040113556504708)) (node (lf 1646789) (lf 9297996781644673400884) (lf 1646789) (lf 1646789)) (node (lf 1925347) (lf 990890335318802468) (lf 1925347) (lf 1925347))) (node (node (lf 87420906365063) (lf 3539303) (lf 8191093037137563779086) (lf 87420906365063)) (node (lf 11142328850567594819598) (lf 8264843990133075312664) (lf 130849266335814) (lf 11142328850567594819598)) (node (lf 15101255893) (lf 1135039062794535012) (lf 15101255893) (lf 15101255893)) (node (lf 2056439) (lf 12013535302) (lf 2056439) (lf 2056439))) (node (node (lf 102815008792731) (lf 1135014318682636312) (lf 13154779204) (lf 102815008792731)) (node (lf 93696104730989123072213014) (lf 8264952078723155656732) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218701) (lf 98415686418444) (lf 139103322218701) (lf 139103322218701)) (node (lf 2072701) (lf 6051225685288554807304) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 878307492533633076) (lf 990876586591436826) (lf 1318945)) (node (lf 4362592315) (lf 9150611968144450551838) (lf 4362592315) (lf 4362592315)) (node (lf 13134604257418382426148) (lf 1466438) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3211529) (lf 78074720927756) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3227975) (lf 1071933684510670860) (lf 13221798021)) (node (lf 1333096278779019300) (lf 1008892088102420508) (lf 999889285820432420) (lf 1333096278779019300)) (node (lf 1053962173398220994) (lf 9371846811632964010042) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9298240007368016167116) (lf 16577331270) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 97317584773257) (lf 3408249) (lf 8707745986390446866446) (lf 97317584773257)) (node (lf 131404458745999) (lf 9150395792063801491480) (lf 122054381387856) (lf 131404458745999)) (node (lf 15101141145) (lf 12013600776) (lf 15101141145) (lf 15101141145)) (node (lf 8389566565) (lf 1062970465587003443) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537319477261) (lf 1144021518205829148) (lf 13153910852) (lf 33537319477261)) (node (lf 3825639465) (lf 9298059818845317169180) (lf 3825639465) (lf 3825639465)) (node (lf 52232909938719) (lf 1112511163147206668) (lf 52232909938719) (lf 52232909938719)) (node (lf 139105000128748) (lf 792723703497785352) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 106113677910173) (lf 1116999922454822970) (lf 96767761317920) (lf 106113677910173)) (node (lf 17114325179) (lf 9150449844055423057960) (lf 17114325179) (lf 17114325179)) (node (lf 9003074083391570215076) (lf 15972810803) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391763) (lf 90169349013516) (lf 3391763) (lf 3391763)))) (node (node (node (lf 40134926082057) (lf 3391829) (lf 1071933685718958092) (lf 40134926082057)) (node (lf 101716705222793) (lf 1135002773273673774) (lf 122057602613328) (lf 101716705222793)) (node (lf 184724396580936) (lf 9150485886046581620800) (lf 184724396580936) (lf 184724396580936)) (node (lf 140203907735759) (lf 7986528316) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2080563219) (lf 107212585435160) (lf 87971265249306) (lf 2080563219)) (node (lf 132503030833297) (lf 8486529178191163850776) (lf 132503030833297) (lf 132503030833297)) (node (lf 6376087579) (lf 98415418146824) (lf 6376087579) (lf 6376087579)) (node (lf 9298276040562678857908) (lf 630578719991365640) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 18144022454287) (lf 878307491728326696) (lf 15972810832) (lf 18144022454287)) (node (lf 12416524441) (lf 6641584558137745408030) (lf 12416524441) (lf 12416524441)) (node (lf 9371950412022486253726) (lf 806234502782550030) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 140204578824383) (lf 1071953477465128968) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 123708011454617) (lf 1026930679290298440) (lf 1062937480237989920) (lf 123708011454617)) (node (lf 869299194036617376) (lf 9371783753541599313964) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16711999689) (lf 738678307805233184) (lf 16711999689) (lf 16711999689)) (node (lf 3277089) (lf 693631313126834188) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1155085) (lf 3342685) (lf 8117261024846317568014) (lf 1155085)) (node (lf 11879686309) (lf 131955757809750) (lf 107760730030148) (lf 11879686309)) (node (lf 14832804051) (lf 9371972920119112007752) (lf 14832804051) (lf 14832804051)) (node (lf 16175177905) (lf 1071964475467087940) (lf 16175177905) (lf 16175177905))) (node (node (lf 1261038684137005064) (lf 126456924602470) (lf 120957017227296) (lf 1261038684137005064)) (node (lf 1482931) (lf 8412471988117571960860) (lf 1482931) (lf 1482931)) (node (lf 68725718605909) (lf 12013633548) (lf 68725718605909) (lf 68725718605909)) (node (lf 2039993) (lf 8707502788712033533960) (lf 2039993) (lf 2039993))) (node (node (lf 122606352326807) (lf 1008900880973791243) (lf 738675005982015514) (lf 122606352326807)) (node (lf 68723570860085) (lf 9297969747952281223198) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101304993) (lf 12013797408) (lf 15101304993) (lf 15101304993)) (node (lf 70926620958785) (lf 74775381196808) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 55528357404707) (lf 1008923977362178134) (lf 882802294994272292) (lf 55528357404707)) (node (lf 8412670172896167502018) (lf 9371846805035894243374) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1117019166727536808) (lf 1071944679626792992) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3522863) (lf 738667308729532428) (lf 3522863) (lf 3522863)))))))
set_option maxRecDepth 524288 in
private def p39933 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4582a3cc13521d5230643c88529147228c46788528907122c241946891172304445486b918621aaa3bc1f1043951d61f6861f087d51ce310861f0d6551c602880ad014d51be15d943ca7c7139c9f1546d80a200d40568070a8d7216c3f0c8250fc151a630d86190d65519e139801b01554dc61f480390842100a42fd37110bd51960bd941ea8c713c430d843ea8c313cc095545f83ee09caa2ec7610ab5516e3898272a8b3248c0e4892a96a70f845a9543f807650faa2bc3ed0d65515630e9453850a4cfaa28c1f104d5513e0f88216a893052ca24808e9043233c410544d8aca143aa25c35907b151262178128a88f10f41395445807650d60f89434a88713cc09747af904a1ebaa20c4850a5950fe14280948fbf22b43ef540d8c3a09cca06826e90f3233c43c543d8c3a19caa1dc61d04e6008c21f5439a63e143aa1bc61d087d50d61428216a867139c2ad5431815202aca17c051019150b615d861d267d50ae2bd844902a2139c2ad852d0a5e1d74a14c6d50e7d509e02880ad014950960a1850ea8470fa4222803d0b6e100aa10c61d04e5507e2798128a83b0544047541b8052020aa0cc6f10dda157aa0bc42f0856505637886ed0aa9504e05b94118562029aa07c02900c91f3e45687cea81b07c4149540b83e209caa04c03900e5501e0f8821aa80b4fec04154038e6a09f40a2862d0fce0212a00c62d10fb229c43e53ff885a4ff6182830300494fee3f3862ca7f30aec05353c380624f0a9fbc01327eb112c04a5319888e4c629f9c17d03020ce296ac22925a94fc62b8845e914f221445353ef888a02522aec03f080915662ae84350ab14fb621b843d0aad4fae32f8659087d4d9e37683bf26cd1d9e3768766a7d31c4c39f53e78072108420253e585fe0d5418947b180c61ec4465879ca7c715ec297484f909e10a29f0c83110a54f7e01893dd81064f6e22c93d98f5e209442d53d787720f623d0c8bb0f414f5646788a2a6d74dac186436785f2044c1b353d385f20d9a46bc8d911ad4f4626f816d02314f3e0ec83dca79b07541ee53cba782020a9e4c7b31063233c41853c7890a10029e2c7cb0f494f0e04083f727831ebc4128838a77f20fc45d87b4a77b1b9c96a481791b2205a9ddc13b21cd4ee69b6830ca76f20a41e853b58666043a401d0f91f8a04cc87347958f2a200c18653b38b461aca9d8c0e308c212529d7c19b06194eb6376854b0ece0ccc24e53aba6e60c329d4c10900dd202617c83a902261b8c1a780db10114e9e23f86b2a6fb1b8c1a1937ca74b0f0c33853818da64e029ccc35907720b8c1ec48678dc61aec97486f92732219a97dc23f063e4bec3f5532b8dae0c52404c173063e4cac3ec47998f322022186c2f706194e8e376870d0ec54e86469885ea73f3fbc7f684151fe14e769c580faa7370bfc1a886d70625202e18f86f910164e6646c88bca70f0d3437193868fe322c43f853978c720f829cac505022643b29c9c82b1183230c4605391870e4dfa9c7c6d30e814e3607e938b8f2e231a18bc2ff062d4e26386873ea70f091437c93858fe222c4462538385fe0d4418953818c6a1cfa9bfc34d0dc60bdc35e820326fb1be4185819ba6d222fa0cbc1970666066a3eec7a7119e1f729bdd0e5027644d29bcc6d70e814dde1dc83dea6eb21b444dc8b111354dce9b680f8a6e3234c3e148b38f8203e23cdc79b11661a4a9b7d3470f814db69b487c2a6d720a49b4c8d310054d9e38c8766a6cb1e6c405831e8fdf230c3f7489791b2225a9b1d1130ade44429b0c0f926bf0c7c97d87c0a6bb1aac19c47c58696091407e87f111621f129adc5cf06714d6636d8314904f209c1e853578dda0f0c3b387690d560aac19c5355884a042403947c7882a336a3cbc7970f8d4d4e18086ed0e321aca18ac2ff06294d461d3934f8e0e0d9617c8364a69b1094038534b840a08fa9a4c89711b21faa9a3c8d910cd4d163868764a6873b7c76d84151db94d0630b933f83e209b23a3c1ef046d1d0e276812886230bfc18843e18e8e1a5c3a143dd87c20c8c1ee52f78852021c97b8846a67b31ac651877119494cee0a89339807a023a99bc3b90ecd4cd6148844b00760242999c8a5106722ec419533186620f6224bc6e9092d4b8601e92e0a65f0a7c996c31f0ff64cae461880ea65300f42228090a64f0a2c04847fd91621ff2992c2a70ce11e4604187a90f2220cc1fc532386a20f6a990c7ab263f22b443d531d87c6166c1fc531b87c6166c01983f8a633185c21f53178c2210fa98ac2890c854c4e41b87e9910a1fa2988c4ef0d654c3e279843e841700bc1058082a61b1cd4317408380f2020a985c07b01354c2615280a6a60f006c00a930584c601c2981c35b07bd4c06249869310d24bfe46988b49077232c41d52fd863e200497dc8d910154be612a8070a5ef232c3d252f5809a026a979c25d00e14bc61e2870d25cd4bbe3d292ed91961ec2080c10106711f2e46587ca8fcf229c44287ac8417082c3d488bb0fcd4bae1cf82f906ea0d92974c46109254b9e376854d0ecd4b961df871906e14b8e22980aaa5c3111420152df8dda19a411ac2350ba10b5e16b808905254b7619e82f704120e1c18552db84c2093c19c52d98dce1ba464652d7873e0e845fb43d3867a0dcc1e952d58b06171a37ac6e30de92afe19e8347157d) (ReplayFast.packedGroup 6 0x54b62108400aa07540c1fc542b889e50aaa95c10900e954a605e9526a673111499c552785024ca29bec1f326f954961538672aa47220444c55218df651a2a8fc0bf04c60bc2a8ec6770ab21704a8dc48f0821546621a9517854a02a2a8ac2952a09544e26c811aaa2318b4a87c4270a1d543600a826c8b7b16ac2de86b2a9cf1f2c26c94e70231236e3f188daaa1311d4286411d8f96136408e94e7801a2032a71c42300e9210632a88af1081534601b825500d951be1ea94e6a8cf00a4040545d8bce0bca9e8d2db05e14f0e0218098a7630ac4054537d8b4e17342c652e9816e0ac422980a8a5ab010c98548dd886e09b211bc5cf046d236612e8072912305b444888d3800e0262468c57b09ce113c2ad48cf849a097c19c48cd8f4a4bb498548cb90c611ea461c45328cd22ee01494d0917301e49e1479180621e42404c1a1101122de35e937c916b09fca8448b187c6538a455c44f28b9224e37493b0912301f49e8488d8dce4b522e4c6e70b91172e37385ca8b8f1b9c2e343f787c60fda1fdc3e307f50fd61f183f487f30f8c1fc44938dd2124a416c6e925d11bde37186f68df31b8c37c44958dd212523adc6e50eb51d66372875888230f94208411780fa045a08ec07d0239046e03e811a88170f94205440f87ca103a08cc07d0231027603d809c86130bdc184430b85ee0c2a187c2f7061d026603d8098881b0f9420643d3873e0f4a040c0790101021603c8084810f01e4043482588a651ba3ffc82d0ffd1fd641687f48fab20b43ea47c9905a1f223f1c8c30fc51e4e41287928fa320943e847bb904a1eea424c8cf109120464678810801f233c007486f911a21ba431c88d10c51f4e44687d2910b22c4449484591622112440c8d31169204e46988128f7b234c3de478d91a61e3243ac8d311212066469881883db23640f640cf91b2033a3fbc8d90fed1c2e442870a90e7221446e4823910a208a3c7c8bb0f1d20fe45d883e901b232c406478b91961e2a426c8cb1155212e46588808e1723443854849919a1c2a349c8b90d25211e45b869289cb21d4272481390e61392214c84b085120464248428901f2134214480d908e10a218fc813063d1f96408831e8fc7203c18f47bf901a0c7a0f6c7e303d91ef63f281ec819f1ef4067478d8f7e033a007c78d001d1e4e3c9800e8f1f1e3c007478b8f16003a97ac07b25e9542e01c8402a7cf0fa49f353458dda4d122aec3e90ab94cde37693368ec71bb43b14abf86922afa3b5c6ed0ed51d96376876488e70fac239440187d210023b4c6ed0ed1035618280d486270bfc18942358dde08d22e8c6ef0ba14b7636392dc8b1b0fb42c643ff87d20ffa203c3e9080d10161f4840488070fa4201449d8de21272245c3e9091552b622994aca6830a1c9a052d98dc64b62970c3e925c1542605b82a502f202a421b933eaa0f11d4296550584fe4cfaa81c8310f3d540613f821aa9ff085ca7ec6db270553ee2c794f984ae086a245c03f0882122c2de8406a9ef15fca2054a989d652a2a20c441288153d621584350a59079e05b81790e86079c00c80d107aa0f5c05194f385520ce2457c885115d53c613f8218a9df16942d986b2a9db09fc15281f104d64cfc21b862106e202a2a75c74f0cad53a622982b10ce150462299410a9ab02f422494d4a9cf0f5ca6954e5817e52de21294b68137013403d83e50f3e1ecc41e806300ca026404d840d01ba0eb411394d0a9c700c413d859b0f2153863898270a9bf01ec3cf87b300c60264078815b03c5534e02994d2a9bb0f5415782f0a9b717042fe54d9890a131aa6bc0bd08920544a6ac2810125531603c94c4a99302e4a6454d380aa0ce2a0ec0bd08925072a68d40f00c60d2c97d533b888202f499d47fb863e203c46187fb0539533e38f84d10a55533622784e70af6155a9a4d349047d532e999862aa99311240a894c7806a023aa5ec415006252f422d54c5805253123d1c8250f455316a5e94baa987110499d54c1891e03c426354bf829a1d0aa5ec8530f4e0202a5dc41908b552e62b4845ca96f042403bc26300eb01d40088076a96b1b4c39f54b387d21104242803f080152c630e82a704d952be39a850ea5ff011ca07425b863e1a4c97f880c8443096c19c42198442005410c54ad80b20af405354ab830e0ce2a54c4e90d6551f61328338a2ef45dc09f947ca2ef3fc409c9176902b0c7c41688148f9b233c3e654a7850a50b2a52d4a5027a050c8bb54a5a3ca04d48d1545f8c3e517a2c4c6030c0216242e853c78d961cfa8bac3e90882108c01c93c69fb745d47f58fdb026e40928bad175026605048c95175a39604ec8ba4e678f3e1e9e46787a69ccb39947338338a9470fac21f527187d200fc201526da4da1cb493854a184e64b9618092e4915b272c4eb877313a521ee43d88ad1069527e38b8766856f0adc19c437186020ef41b84fd59faa04fc09a81431fc545e615d92e29fab45e40a2813d1fa945e67f9813922f1527639a8a72a937022447754998ae6143aa4bc30106e15256397873521b1524e397873523e9524631086b2a91f0a14994548d850a522e0f88270a913187413754879f9252160a29158a9070d6c1ec446d88da1acaa40c29305761874a0548b5916a1a4aa3fc01b0435519e15d861d28cd1f6e44687daa8fb04d47f0547b8e5e)) (q (ReplayFast.packedGroup 6 0x1d9aa26c4d32899596603d816d09be596404c56a9817a024a98ec7a90f4e20cc98e96a907f15af6273844f087d53e601f81f10b6e53e2b5dc02f04f6020ab5cc56308ad53b645a94ecad6f59c4a5d56b585160252b59c56f08ad56ce23995b2ad631c7c29556af8c0a1c7c32245338a5a14cc268871f101a2284316532780764c9ab56c5c70d22124ab55d3ed0aaa0f143b25689ad12086ab54c0470f3e20f40318065081e0d2cafc5643808e134cb2156a78fe22012b4dc23f2d36167ab52c047005a0f8c3cf883d10a6018c206845901e615ac0d7808111721ea4afb88330d8a0fe2b51c0b7030607a2ac3c67d2b0d079e0a681e6ad4310f4321569f829a5a76276852cad3721d43f65699ad2e4f649f8569780525a560a08080ad2759dc22c569182a25712b47c4ed0259040e085810306715a36a9c879c885310a498f850aad171bac2fd568983d6003aad9c6490c861c3cad956878f1e1ea2b42c5af2abd5a0e228818301495a06a9c8850acff1eec42d567d901a2142b3dc85125da4f0ab3cc15f013159de3d1885aaceb003cb39c78d0f7d59c641f8854acdf4f64040566d90b2116ab35c0292cd318ac3f38082accf4f6404152e989b22042129c0b725d20ac49f983d704a60ba2b32d5e70925598e0b4809ca6274c4c1fc5661a5da5912b2fc01900e55976279819cacb7184433956598f76213a9e4c02d082e4f0c9e483f8ac7f1b6cb1f55a98c3a56a2b2bc713292d59562d7841f25c155e62259578ac9f02c4b27565384720bb2b27c2812c9d53cea79965183220292b27c2a50122029c218801b04d9593641883f8ac6313c4b18480f914e203ab25c81511915926278843eac8f00cc2cd83faac8b013404c564389ae13540168417081a018c06e83f707f2103420784790b064c02b20c42500e958fe10a8314aae7108cab95427a84e0f04a385625806a5892540c72d0ae6144a37bc3430ded0efe38c83bf0ec929f653a8a7d08122a02b1ec451031a509ab1dc0bb2c730a3c04856378c42555aaf2c1690ace57929d8c0b1276158d608395e12c671eec43f56318c4210fab17c15f278558b6222943eac5716dc10e562985020252b13c03d088a589605d962385020242b10c03d088a121420f8400ac3f15e4295561d888e190ab0dc6070c55582e028960aa8fb0944a3e5619821a041419c5617884a01440378071021a041412882b70672062c0515613816a584ab0ad30704d9584e1529574ac23139c98c54f3814a53cc053560f87e22732ac7c1f12b1d0ade15982b6ac1b06440c98338a9e70f04a7952f9806e014405a92f8820f159c083560b816a4c22b04c79f0f4e519ab03c7af0105581619c86ff0c05580e2db855cac030c8c0cc55ff82c2137c08c55fd878e0baaa55c2bf28611a4e02b80590671138e0c594aa89c31384271847d10c61a4aafdc4610b0611f42cf888510c157e61149349111957de230849308fa4e8443455f58cfe0312af9c81510e2124c41684d50a191f3e26c815f0f9e0462af8c01b043957be9b287eb048957b6a34930eabd719cc2e98676abd303d4af3c81510e15796af081b50f6f1f7c3db55e38b5e0ffaaf0c1690131577e30b82832bbb19fc32155db893211caaecc04d02be04cc977c09925de0202a80c1f12a01575e308930eabab010c03153c1a7820202ae9c61d261d57462b2850aab8f112cae355cf807a0a249f755cd8b5e4b82ae5c0350172023aae4c44b052200ec04a55c785120252ae2c44b017a0a3c04955c383ee163203bc0bf00ed54f601b953cab8309d4a0355bf8e260dc2aded3650f8203f2addc3b507b14fe622993f8ab7315840f1541388a6504aa68c10929a14f069e083f8ab6f1ecc3d38082ab6b1854ad9c6130d6556c620782950b8219c2ad7c71f0a1556b630a86132aad56aea5486b30c2a10faad4c2bb04e5569e2c783f8ab4b204444155a387d2110c21f55a18d961d02acfc23900c956761418642ab3716b43a045bb888616ea938c01f043516ee2dd9270ab33180c10c873b2b2f0d5c1895595a5da551eaa392f4ab27103cac8d3bf25e9563e143821aab1b506c733940eab17185c141826cab1309d404144f589ea1acaac3c0b725d20ac4a56818102fa4fcc96d83d705e1561615d9340ab07160c11485c70d8a226443a859eab03111c31f94a38e761ce4a5494a30d6555fe22385ad0b4652a4297852d0e724e9aab1c611051a558aabec8310f42553eaa7941aaaf705b404c557985120242abbc453284d55d614182630cfe0bb2aa5c28703e20974aa55573888616bca8555718c2e0a0caa0556f807e16ec203556d877e1c643b553b38b5a4eca423c59f110a211aab5c42b086e190aab4c89b0fc9559e05280570671559630895638cf6190aab0d4970e2619fc322555f8c2219e4321555d821201b2aadc2a5268155661a98312aaaf120424486b2aaab113c9b3410789a61432080c1070201554e3d78080aaa3104c9d4554f8062105c97f954d840a0fe2aa5c0370b62086aaa4c67f0b62190aaa3c295268155161dd9496aa871b543a05541888619fc2d78642aa7f00ec145808caa7b0974036553b87c2296a38dc71b06e154e697680988f9f1f3c3db8098aa6f08e41785535817a0a04a998015011954ce14094b0aa63100c20084810db21694359530f889e4c3aa97c2952615) (q (ReplayFast.packedGroup 6 0x5782c04c6d12b2d601e269850ea8af0faca2b58058522191ac01c0b12821600620f9422aefb5df4a5d5637af7a4bd2a3ac3e9087e51d4b1b5653852a594abffc61d0cfa4c92bfec3e52fd55feeaa183feaff313b40a694f6afef16bcbbc57518a1a4c7cba8569d8c2e09b2ab7c4432add59eeb3d93f08e371124b4e4125824a1c6abfac27504d95fce2b58458afe3105cb7957ef807a1214bb5454582d2159c2698544afdb053c9fb8742afd7134c406467580a202d4a0841c5838a5d32337c675086e19babf4c0bd26695f9e24d85568ccf199c335843eadaf0a9cb6b4fdb8d8e0c327eacfd51fb55f9629d80feafc71b749f257e18fd21eb404157df81ba03e29a7c817269d5f7640b8800afb7017c12257d9844e08fabebc6c306195f5635e830aafa70d4499557d18e0e4f4abe7c3c30ed154e6a9c9466af9b104c9e556098052010cb048064af970edc1ed435786ae1b4418a57c98dba4e0abcfc8a30c594e4e9c983d0adf323ec01253d786ba4f5aa24c17902965124047801908560292443c3c12df11516bcf85448f771eec443435f86be0ce2be3c1410109045e0af8133013a1ecc3d387cd0102001408b57c5829e0252be1c06f0bea01b2be0c27528595efe45f86f8af7b0a54a2a57bb8ae21172bdcc43b0ced5ede3308680af37011c20c979b29755ed61aa8310af67187433b47b98f724c2abd8c0bf2a555ebe1b4826aaf5b10c413857ab8ade1cc4b5997a99182143abb1d2d5044e010c04c802900c6036c1d69762af4f10ec01257a5854a028ab3ed67d08ad5436140950c809301240b18098ad1b5a3403157a382b60f1c0db4253a95a094aa3fc01128fd1ee63dc88af0cad21064209770af4300dca80579f910e1eec04c579d8086116cbcdd67700c95e6620c94bb2cee4bfabcbc449029e531a0bbc0d102ee04a2bcac35306215e4e12481ef042d16e699080848b5316e42d486b2af23158c22e56a1885e5a82bc7c03908095e361a1830eaf171cd430393faaf130be41d48814af0f08a42e4c5830b915e160b393c2a9170a1ca4548478c0e183c423564f8b62112c148955eab630134976883b2b624c2aa86c0b1054a54340488011002a2374053550d854a10ac218950d2c9d5e0e140844b0c2e024400a956184da09c415195608233136409b8118aa5b00d4222952caf03050c2b384d3295d5dfe09f8086aefb228c3155471805a106c1fb5427a8e2509cb7c577b80620fdabbcc41f090a304abbbc5830c16548c9de577590764bb402696f30132123cb83577380865ba4102940e8c67111c21e86330a615dc6023840eaedf1c7c31455078262541abb6c5b10c81554e287955310fd4f169e2808086370d0407c40ff81c620b207bc0ff063603dabafc0292ebd5dae2228400ad3b053cb4e576991221e92bb3c8c90df1512e170944aaecb106c02187a50f524bb43d0930b01320194b9c80db075a089cbb1c34b26c15d8609c8890880f00f4203575f80865a4eb498062aebb011c20b8062aeb71edc0db5759847e4e169c286f8aeaf51dc149575585ce0f72ba9c46108f95d4642b8458ab131e9cac4574f876e066419383da9667160c12d4b2f81c657da596cb2d165e0fc4599574d86b60f6aba5c41b08b157c600895f0a76b0d6c9da83daae931104203574785b60f72ba2c16d27855d0e1428090ae8309dc0434c1388820ffa5eec44902a2024a5ebc54d078a1da2585c6e3069e036c3f14b098b7a00fc2034381871a0e441c08c12960f2c245ea8b0706e62c2a5eacb0906ee0df45eb4b0996122f541c48bdcae7f491c80d573d85ee0df445b573b805a540cb9c47ff8ffe227ab9cc41b005a018ab9bc03101051ec602187b126155cd602180471ad95cce6af8043198d5cc6b618cb8ae5f0ad415c8338ae5b16942e695c2ae57214422d572990a21172448c7cb25da2242b93c7a72e4b214c22d57238b4652a2b90c6f10dd613229e0c03127815c7e18181f729515c7637786ed0ced47f613e827b23f9491e92382772411235e1e083bd2841222646b8888ae3714e43445719a7c2116a37bc6bd0ded23563cc88d4a79700c49e583f6ae2f10f421a97158dde1bb43365713809a010c7aa571180860192b87c13901091e461f18790993f011cb614c4b95ea2ba41bf8aea985b327c625837f18595c36a698072ae17004c00880eeae13181c4065539808654e43d2570782b6155ab82c035017201bab81c4d310215c063fb87eaadff013420756e58f4e4bb4b728080adfb1c4cb6256fb80625a52b7cc06f00e208b4b0c536d806a4db2b7bc74f0a8d5bd6009808ea7f74fec04356f3809a1032b78c4f302f6155ab77c2892ddb185c138487b90f61442b75d3d908b95ba6014804325aa0264a078063075a036c11388baadcf10549f856e580020262b71c04708195b869f083f6ac7700c4040536d889658ea388c30f26da03ea324c5e50435190632084310c911a2606e834101f21f043e1934726d2124c344830c846300949fe823106711c3e3878711087d1d661d78758adbf0afc0c080a8adbb105422c56db87d2110421f56d98892054429656d78c3a5412b6ac70d0e795b4e35e86f8ada30ecca4b56cf83b20f6ab66c6c1068e0e2c18656cb878619849a256c98cb61da2b63c0db01f15b1608f8370ad87116cb3f930aad83184432256bf8e1a) (ReplayFast.packedGroup 6 0x11c016885310a22154418883b0f4251c41fc97712b060192c6bc58f31ad639641693751119638ebc48870b1c310c4a2958dfb1ae5e6a32bc6570ab5631e03e98c6b1bb1cd4c6dc6070c59195e3a482950cad63662c798d4b1af08e4c6ac03b050a501aa88c1432a21634e2c783f4b1a362bc7df58cf9102226444658cd912e632e45e86f8b193218c44e58b59b2262d2bd9c4530dda1bbc15d97b291b300dc21288d8b18f1364b8458c5b12e115ac61c8373183229c31858bf884a0974a3658bd8b36532ac5dc59b315962e60688024b16f0bfc181821caf2b0844bca58b5b1363f040568425316a114c3408a76a84f1094a1358b5806a02b4028942711e64ff212cc05122f1092612c8249067162ce1d393d2b163181cc42581f8d0217f2091c425303d03a60748122b15f5c6498d58ad8c0e532a66ec41b082a3372c55ccdf3153105c74558a3b11a628a286c4d90a19629e2cd88fcb14b105c8a658a3a29a105c78958a18892627e0a7943e8a1b04dc286409f803211240a78743013e023ac4ec4492f89626ec469122a86307d411b474788a21d1ca1882bf057a58623a3c25d00a2064c05087472c3152ae028845305761874971826d030e062c00a81f528fa52ac039589980fa1364bdd9897ae122142110c24b0441625620a989388363c42c48c8592f75623e068812eb11b1054890588b882a3f1a3a3c5cf0e8d52ae086961909c652aac44c8a70c5d1efe40c87beb10f053c276812ab10b01f4c2c588388ba15d47cb4123877a048c0cc542780a202b401a9426b10304fc0db587f8ae661f61e681b6b0f704fc87e5879855a02a41db82ee85e708649cd82f2a4e3004c93858778082567ca3f5875a642021ab28c0572ca161ce26c813b0a1d61c609f986e8c67111c32086330c8d61be87f814521ed61b68e6814523e561ae05b82ad0302028a968d2d10ad24b22c34c5630ade3e5ac33c3d704c20bcac32c6ab0ecd618e0189861acce116aacec6172b39617e2b1856f23ed56ae22395aab0bb050408358438856610ac2dd8392fe5616626f880cb0af19fcbb6585589b2134c8d254f388a2014405a94f28237137c0b0811ab0a7185c152826eb0a3144c1f88458b0930c14180812cb05b15ac2ba92caad17105422d561d8aea44f2106cd8b05060832ab3c6db27c913d627b84f4a7e709c4aa2826c9cc715ac22e420d841a362a704d82307ed36b600f81269aab214cbc8420d841a36b46aa4df5add602026c9c451030602a2662c0170046085a657d3f32acd32b637880ed067132a6377968a964b0d44be5420d8c2e0a94136801b04de19fc10680a3014e0bb417783b70856098432287132da205e41ed420d8cfe556c30b9851016e08346628e151bba382420d813f2d324f0470e858f2c39083630b82a504da006caad867f016e09bc654820d05d62c942c7982d1b252c9617b86430c8210ac22387132fa602acb628b25195a378c0a28df4995b04fc0a08e62995337bcc249132841b08e4c2880311952163cc16820d0836333a654c2a50cfe02dc30b826d003609bcc2882f50c86190421584470e2602ac1de8371030e4b6c6548cad195e106cb4c420d85f60bdc1065849827e6122989c5d705d50836989820cb0a336b4b098d54b09f00c420a9840b09b5ff4428584b87f24f84b5c5849806202043d6882305f20bdc13b982d0736163cc23c71f0c815e2e9ec97baaa6309f4bc5471186821c42a73c41f2a611f3e09b87ce823b01f408e4bd580fa539a1c0c38117a95cee20d973aad8f0d04b63540380f2500ac1ac28d30695f5635c86f8aeff00a4bbf570f84fa5c3aa76c0b729d95b3e1a896ceaa930a34aa440cf85fa033a0f6c2fb03d91ef617d87bc8f1b0bf43c648b785ee22da0e2c3b703895e4e1a197d4af1b00dcbc95449815e5122b96c6bd2f19187e30f972ca9f309fca7c56d386865b4ab6fc4532dbd576e27795daa763114c9d854cba9960fe2a45c61729155dae01e976a880f111420355c38c3e570ac22c6d727c94df630c937cb08710dc3225841b072116ac1ec313043160e69f083f8b06b111c131867f006e16c4ab1821b03de07cc2129820b05b00c413b982d01055f86276814d0a5d5a1e2bf852caa8f0ed41604dad9b3a00c41f1807b05fa0bec026878f0f6a5a1c6d695471b055a1e6db983900620f8c03d82fd05f660f40414dad806236b46db859b04f65f84c1a4dadad0e36b422380310c2e364c13b8d8b05065f8413b803105f60bdc107983f8b1e5772c1ec7a50f1601346ce582d8f5a1fa4c16583b8c2e1912c1cc27d1b2560de12e80748cab181c32a464f8c9e151ab43cda52d0e3672c1ac27b305960ce15382eead0f00c41f1807b05fa0bec02684150f165a1c417885107ee141422c568785fa0bec01896872c754e969d2866cb06315bc22e582f8e3e18c2c16c2fb05ee00bc1075507aef6541cb1d582b852a4cfac14c3e300f60bf417d8043083600b422d879310b54fbe01e93eeb04f011cb9c582588325dc2b0fc4e72c3d608e9f08456aa371704a8d8556b04317442fe581fac3201cac0ed7bb27b25f1a9d4c05101664ea2982c03908464c12c0dc6d727d160660aa9338b02f008c1365815882a4c6ac09c035050202ec0465811825210d405254df8086537ac07c4470a59145628a843eb01b185cb0e580b8086)))) (q (q (ReplayFast.packedGroup 6 0x229c7bf8f450b3618c43978f62a8f751ecb34995aa8f756e4b349955226641bca3d8ebaacd339b420a841b2cd253947be5669b2aa00c4b3495b90b1e5e8413f8e6d32aa104c01880830f5a1e9c457885308ba6584453995d31b56586736995f88363c72caec2570b1e181c3b786530b8217fcc1ec6ff0df660f2cadd4e51e25654ea728f4eb18363043d659318c0e64c491b55b9ab725394caa803101061eb445399530b36586c7ce86310e5e3d92ca9d4e51e9e3d44c6d872f32a565662df85feab73655401880831cda106cadc5929a46a48dcc9498dab2af006c00a806eb2ab09f48998e6d08366552a68c0bf29a1655613e94e51e19654ea728f4088531cb4303807907c6159426997eb085222841f8994ab2a31aa439e594fa9ca3c22ca6d8c711415e8612a97a0b297181c31459498dda19ba285c4d30a1564de13e9094b26b01e4c4bd89708b539b67369935326d651e22d994590a2215497699438f425ba2736d9371cda650cca2827d1162116cc14885110aa4bb43d08d972dd1651613e80bf1e19650ec9b994184fa44ca3eac27d006201e41f192d50f661e9c418808107f20fdc2cb85910c4a20446d28da908c61404270847d028e1f5443257739062214442a83f925da1e84bb9592f8f3e1eccb745927b11a489275bc67d30c23adc899872f1d76649c316568d80865a32736d92f326e539413e91331cda3c32c9fc14522d1490e4589242b26f64dc0189861278964f613f82ecb2771cbc5475937adae53940fc992f006264dcc308eb6b26f5394c97803130c264dc899593984fe09c2c9bc72f0062618475d8f12a63b00c48a68f13263a506ac61c59b31864c6ac97d92f326b09f483459338c0e07e4018807907c6116c429885110aa1e9c418881110761e84a3383f907ee14042cb846304ca41b2c98c72f280964bec31906eb25b5b5c83b592b87f264762c795009cdb00c4c8e827d04f609d40189919052a0bb433e845b3052214c42c885110aa20c445792ed0f420fe4b7486252f8239b2c94c72f2265645ea0d8e672ba93aeea0d87ad0f4a229c97699170c593ade7c48eb71d764b14c4dd89b283554ae05f82552a55626e02187a50f524bb43d080992616626c03159278c0e5b5c7c344f589ea04bac92c4752dc35b8422d59238bfa1704b7f5531828a54c23dcc0430c0e1ee2c90c5b50dae0862c8fd919052a0bacc8ec2392f39646602196c2b22f1814a8a92d4b1f7056c0f24e8980861ea43d087a525da3a24746929f01324b54c4dc0db075a0a5c45d588d80624c72c0fc27f05d5601e2cd862ea74f121c9d357fd828252663969498af831b943738652a92309cca2f9490acd3181cb34570b8b8217faaffc47328d157e62b398069e4f051489944e189b21382430c42525e505f60be9122856f218407a87f1047d078e3038cdf19c22134b8484d10cae3e0cbf598851f023c9c2bf817931fa03440a6801903c60adc051465788a2060c2be86571b254bfe20b92fea78b22c48884a6d87ba29b271fc133278a38faadcc7ad114e56e42cd9110ab73586c8af5583869e1be226ec60f09ba2032abec6fb0d6552ae276812e9c7f04ccaff4e0389365c2a444c7a710a6398a0bed88d02f9211e36985be8eb71d6c44485768fe722c403c83e3008e613c22d88470b2e1fcc312885310a22154bfe977b102220ec3d0846304c91fce417883910761e8cc1292ff304e0d2c10295f88e8f214c42a957d2b0505f6c4d817d225222c4018807907c63c2c22d986310a6214442a87a7106220ec3d080812ef60fe42cb86251022118c280912104cb5e64c129827069608a411f847d10c61fca0f9d1dd0aea4aa20f7c62104d905f689481ef313607cc8fe81090166109403a826504a20fbc3a3818102fa3634c7d947d195a15fc34a86a30dd6645a3a3c03122124c6c41c88330f5e21540438457026256e20f9d53d03df626c8948747224222c4884984f0b1e109401b825d303e56240f781f30ba11d1e028803100fe22c47019201237a38fc71d97c101061e9c21288d910a64bccbf9874724b1380ec8c8031116201fc22d88530f4e020c13a8425285a381c70194ab22f56466458803100f252f4099991923555626018984f08b6163c42995890435117e2ba845ea5e700dc979591b8dfe1332c8cd42d04ea6182b8bd7172831645e24684cab02300dc9d45449b0225122c8ac57b09ce22aac89c52f090e4fa2334c6610cd217eac88c87d0c6160460088013015e05e40a59810908f00b4a5d885310a22154418883b0f4251c442383f8b21f163c2fd590d8de21bb42ac42b782160adac85c42527516426a3e810100e9278e34089e2b20f1cd409e850eb20b223444ec89d0f2e03e2c81c87132031f2407c58ff808e211ac72c8850b3d211e0168846b1935d4cc64888c908f5e6cb71840f304e0374c72460d8c1a211ac7ec179297d63ee128842528fa32b4c7cc6eb099954f60598051021254f2c4dd89b224563de1e38398b1eb0fe4999862eb1e763641fc58f187c620ecb21880cb1df181c408530188f211dc98058df90de124ac5ac3b90ed1626ec5a989b1f8244a4c6f845b10a620c498d9108b1bf3c2c22d802d10a620c41fc858f005a637c8905349911a08a407a9348b1db0a5433758eb90aa52ea59ec143167963a624c86b2b1cf058426f8546ab07) (q (ReplayFast.packedGroup 6 0x116404c80f10ac263ea9ecd7112ca64b529e2c67f2ad54e4e14a823905d5426e26f816d2ded38560b496448f2301143c8803704c6078c0188e15263a44cc13e909aa64b063c45553238b8263b2921d6ff2de6591497a822b277a4dd4bf24e159c2a1e4284dc0870f5220ccc9542ab86720aac1788df3877219ca3c8c1e30062490c6f98791263620e43d7931d010d1e4602292431be61e4433a9322916304fc83447919162011421293250cfa37cc921804504c600c404187910f4a163c912909b1076648a992cdf31162490c991c031246a64c4899531db0f644ca6f9d24330c50aae1558df2a48709ec909c27d2215472637786eb0c013aee17f8303042d3ade228818d01491f5612a92f9016a5e842f387d49d13056cb224e6d8c3a4c9270cc47508e5385601880452f42163cc204df3855e0ce26f7c0312e4e0202670c67d054e0bb2549d3f114f34f64b7d47f38ca21e123eac2a532791ee60a08f148f634b6c1764655a5b65812312c0dd2bed1406153942088c7020c3d388530f4a4bb4c8b8307a78606a422c4265854e50f2112c7b910a5033ea58801b25c501160228f130062189406782250f22163c04187a90f4209940228307054a541421b827f054a61dc055430784ae00c404187ad10464f2c23a87910b1e09fc152950503e209ac10c8431087a18841b1830722665b1409f839b0e3e1cd4298915884cb01149e24225808a6502067c04503c643f2022c0450062618413e8f0c808b618c3128275019e089402287f3285a4552022c0970089089613e8275044a078ca169104844b078c8e4845b10a61e9ca3383e3326a00c441883f70a02118c1fc859710aa1e84428883b11620992067c27d1162189404b87b1008a1fcc9074045916200c41f1993508b65a64429885110aa20c441d87a107f20fdc2cb846304ca00c403c83e3326a116cb4c885310b2214442a87a7106222bc3d0946707f20fdc099859708c6033c0228655274211f2067c06500c603cc23e885d2742033c32a82250f151ec645881e321e5195630388990ff2172432a8653075e0a6a312c6250faa3be40f1803100fe03043d888b11e8e650404187ad114e095c75b993c8fab189401883e320de010c4589941322e506c3c893cb0f4a165c97687d514f203ccaf0931d0f4a20ecc8b80790c96181c74496e3101a57dc27f8eba94f3506c45881e3006237bc6f991db3136623252fc3b914a70d741ed47d58062506c4588e151c32626cc9347b99062569a312c7b100fe078c06080310c4a6184458803104ea3c2412b82ed05d2116c429883107f2163c2cb862704324e6c52f8a7914a617c411393871525189601898610f7222c43d8807f03c6030401882750faa095c176867d08b660a4429885910a221544208831115e4bb43d083f92dd21894be08e008fab22c40f180310faa22ee22d884190a6214442a87a725da1e84a3393c3034257523eacddd1bbe651a3dcc7b100fe078c060986303c609d4670825705d207c413583b30f72163c99182188f73613c83647b19cda3c4c14a803120de22c43d8991728361e9497692f5054e3a223d8d06f052a4f143ea8043116200c4b6b9161229a457c6d48da525aa1ec430387b90f6a03cc3a888410f42171445d4e6d852a39b477596c3009a3c42736c03130c20a54c8c8ce11cda0a9c3f990ca9cdb6464c994ce191624192214c0e5021d078ea72842903c63376caf92a1082e3e2232bc179025d0dc61589421104a1c641b844299cda10a4229867d2b7202dc1588d932dbe078cc32861b0ece19bc377958730c63ae2214ce6d29da078c9218e6d29da10a432b48a586020c0c139465783c600c4c5d9863246d10a613e81e32279079e39798da83c75394736921303c6079c32b84170851195e7c38cdf19c2561a214d29f1d1e3a2cac341e783c6484ca728e6d083610547be8cdd19b6561a0f1d6a30c0e484ca728e6d016e01e41f197590cae229465784292222166c31588a1310a079c20b81e283cf3a3c745919d03ce4a62657cf83082e4a6a452d4e531560ab2426c41719bd0ab605b8d93055a15f40c1990d2d0601642288cae8caf181ca728e6d082a106c32b8429109a2284b0d859b1e89213620d841507c6621466e8f7719b6079c79246578836105430394e51cda02dc018807907c64e4c7bb872d31b64fec45088a5109a5c2441984d10a02195cb238f4aa727106ca728e6d0afe3c5c20d841529ca02dcb4184511b26594402c8cdd19b60ab419c810327255d6690994e504f609f4899841508363d12909d2132d4753b473654eb869a5d620f3c57f03cd32be0818caf27270f5cb5152139cda00c490994eb2726114c33e98650c0a62f49c9921329d639b4c3198a4a727484ca75803111624e4aa75ce6d04f656e491a922d0fe6654a9c9d8612469484e0189213315a166cc319110a4276554303819f006209ec13e92130e9e44cc22b856910a6216441888af10e60fe4a7585970c4e1e143c083a106924e4c37c5955acd239b2999d333329563d62cd98f4b0cb02dc1588d932dbe5c54c328672a827504c00d82b12f66561c1809420b0cb6194ac358a59c36385cac35669816e0a946c944578ad2115aadcc2752826006ca5853b7a6d24edaa3dc72d31b539b6a3d96d72b72656c73698a52b7339b420d841532aa00c4a7280830f5a) (ReplayFast.packedGroup 6 0x4147fa4d9b9142586a082c1051b354deea86903ea5f354347fc40b5816a01449824ff59fea014497c935d87d200e49fe52f9820a36628f4c28330a547860179740a3bf15d422e51af85060bb287bc973040e260a876c6a90e7d3fd6a8694e5016a014498281051f8a02d40289305020a45047fa8105016a01449828dbd04c6109403a810d29e6443487c914504f6599c7314ff5816a014498281052c26451a6decfc515fb00bc88641f39146586a082d50d020a02d40288263269904160f98105006e3efa0f9d50d03e519d66de8db9067107ce08286751fa207cc0828afc83e7584c08280b5084a4c1c0f982751f9e3c9e01998ba9a0b341c682833896370a94ac54b11806e3aea1fdc83307f52bf6c458fc894f315c42b18ff491bb15fc64d43bda6f604e40a290ec862329e4b734105884a04120f9d60b054a2372082d4e5054a0fbc0f98791016a01440538451086e028c1318075020a043498392f90cea017404b9613114a09cc6f7831111a655b41de83390332088c08f8b1b16822c4457e833f075e0a6cb8082449bdf1bac37786950d4265626ddc571305936de2b992b29b6343ec09990e8947f05048ac41f3854a07ca318c69f26b907ce0f980b50826098c03a81052c264c1ca7292f900a219d405380a3085610d421b84511b7607141748273077a06641b7811f147e09d42b080310c624c74596d6eb010528fe21a842b29ea50a429746318062021c3d688a70826158425a85310e3e4e0459696eb226618c48f483cd258518c6c94859b0c6107ceb0980b50826098c03a94e525f200c403f80510cea056415280a7014611446d881c50b020ba413a80870f5a229c0f9915d226664a42cd862b0c62181c39a92b683e700c404387a710a61eb4453841503e636dc8ef41f3af7607cc51f4db7882a36dc2cd91ae9b77098c03a81c505e136de20a91df2c3647826d8d31d30de61c40a0841524e536061e683989527095401b81f129fe5e82469cdbb220511ce23f84729173559c10b484185465eba08cc15f11a60462319c3f907ee163c23a863289f713ec6db8841117236040188a9301061ea441983f90b1e1e9441d82630cfe618c6d84a9384c619fc549915921fa0504b7d93c10f4a163c41d8db1884a17f42e096ff22992a4eaa58d971526444c13b91349b2f43cc13b90f69b0336dc22384fb306a22e433f803130ca111caef858f00620fe441988552782330422c8d5904ee587487b4d59a21604fc87942f3851a0bca660d13304ee4442420c4fb1b6e19fc42094e520de418c8388cc10ae209d49ef4cc1a0de418c838857102825becb4193c0908336dc01896510b1e0fe441c87af108122e6a7284fa908300c4c9780828dc3050489a44fb8dc23c4c42086e1006213ec04187a90f421e949768db7041a01fcc8b97111b524d840cf80c127b1210683786e189f6618a306c49927d90bce33f82570b620bccc2b44fb8c1a36dc106807f09f603043708f131b524c7445c46e1841a330442086e115263604c3788b8998309d433f8031088e62346f748419e0e2a4c78a46e19b6243fc42088b889f7083437084fb1e2636a48ac8f27117300c4b0444fb841a00c41f180791ab233047868f1504ee051478488b901024f04b6b847708f21e943d384fb1e3535661068d5908b250f40cf803128ce4f043d59765263e365c6d898511b8d50f613a943d04ee051409c911321da095ca45985706de64843a0543da26a15bc89e4d598062214cb5187a71b2e36c40a280808dc319fc2238d59088e1b846f7cf0d04ee185caa48f088dc309d4021857f088e067c33f820d0062185c6f7959d0262163c1fc973b105e20e4a1e965325da1e8c1679711114a4d84370957ead4700c4bb988529ab344cc13b96a3222118366db820d1dd641bcc97907120d235641f1807904ee0514832946711724f04b6b87a50f4e11dc23c907709f7214c306845909f62032c99d74b006201e4429885110aa1e9c41887a12a9e1d1c1fc83f731e264c636284770c1964be33f844720d209dc83296a38b6256726dbcdb70f22440c8ae96a308b215d48b856a38f22593601888530f4e02046ddc13f227136dea7287911e3236dcc97879122065a8c8ae4db7ac9a64bc3c8915d033e1e4478c8031010636dc6dd9764ac9b64bc3c8915d0f22593478c543d808620bc41c883325da1e8c42a943cac9b1e446db8dbb08b65934ca2592f8f2241d2c93d4e127e5648e326930109ae2032c34c67f308d4f66141803128361ea43d087a525da19fc9ec53618696010c96a8099044e4d827c5d8691f1615a47c8591985061912c7dc58f2c0963b6018814530ea6292c5ec56f1e0561462b7873130a16296398944ca0fb058483e586581061ea44199864a9b7163ca6d562fac5e5e14b39536181b60eb49b0589b83ea09ca42fc47d10be03e2c46d65330c961ee3988512b0ef095ca8042abae2a0aaac32c3f9308f163cace55b3ad4256cabacc15f02315bde2c7985aa59f15d496756dfb0460fe2b04d3c1010258243d38205325d5a36c239850908300c4420968d2e950896112959cad8b15d47cd56a3806222eab46c1a5035e5a32b41c58f0f561e9c320931f10a61c7cc28564d8062116cbce8853040a5932b29c82f10724bb43d193d88fef1fdc14e56518cfe5816223959cab73158422c543dabaa))) (q (ReplayFast.packedGroup 6 0x553a3a3cd8d111264d43a38db5327a654a6dad95d19fe02d4b4c8db51b5e1104242857909ce14b409893db0aea37123a3d9351112363405a95071b32367c3a38cb30f22651c675474799fe0cb41958321065e1e441888db50cea36bc22384e70e8d541e3e38cd5083239c23e3c41b0f8d1d1e20d84f9056e5a943d388310e8e541ccacc5612db96556c4687c70f21651e1818b1ab26b54346c648899b1a0cac1978535326a0664ca38d7b1112654eca9830306026552444c30306026564099888928cd654e05a8ced056e336aca3d3b11b820adc6cf59359b1a02d4c9a8daf328e5ae442987a732a6543467f595d816a32facadc2b108a6184433d8670b2b334ac15b8d4932ab0ac4a105947aa1a33fc05a832f0642043cc9a853532a61eac98f985d08ea651aca9d697197d651e20986b1065e1274ca2c581098d64d605a99170262053cc9a9941997e64f620c8d9eb26b15ac9edccbf19fe4f6ca33592f829e645a9b5c05126b90f4e19e837326d60f4ac94c0410049645e2769848ab5716b4ad559038266467ac5dd4f9244d62ce13d96bb0fcf1f9cb0d5891864a0cc41ed588d88361e4246dc14311b5365e13e81e6808b0adc05a8f11056e0114c318fc71b4662343038d97229d368ebc596969b2f368c6cf80290882139c24285792c3e510438f813127f6519c13d87ad221e229c6cb4c1388821214609961eb11b454473188530f4e519c09f9130a42709eca7c91129827484c60958718b1e18a2c32d2bf0ace4ae2022c2b7008a02d47884045b0c60adc89f80b5083601147e35863856e4532c29d3210a256146c6d88a710b252eac16c58f2d615ebe01494f2aeff00a4c30577db18e2142bb9c8a303cd139640a84e4aedf0f343c257238b5a5c8aba4c4150f215ac6303977cad57117c82956a189fe636a75dc2571d755666016841701061e9cb525271ae06214cb5c4d0188ea1c6a67ec4752ed514ce3739770856f543415b85331f9111ce06984729853156c24f855e91a706340554533856e02d42998f128e1710dc2bc84992d550fee1fd87a88a671c2c29982b7016a105c022955b22b91c2e29982b70e151d5e40b98b28e4b095c14685b10cfe5664c2b470ba9f2450215bc8d3016a3b3c4698c29082a14cc0fc802d24e21c2c27c845b2f36214c4288855106220ec3d0947107f26094b7198270d8a171415b97528e1700b420a81f92ab633f46808fcf1f96181c22d85712f36214c42c885110aa3824418883b0f4211dc23c83f92c866094c1385910b8a03d4079823f054a07c413f826b0fd60d8c3cd93650e4a1d5c385527191a63ef2872c5690f01234e6148415016a011429988d32ab63c62469c031082a02d402296b106225a943d3883128ce020c1fc8131027e04cc13a858f11a6095c938821905e619fcc2b96a127360bac050812921c95ac620a80b5008a556c881560981a6576a614cc290a6653e47e24d978882122c01f97490b1e16ac3148d59a9525ac2614c5331852356405a94f91e1d356620c80292ab63564586914730c209f48974d5988325a64a7c9142985314cca7c90f8961b16dcbbc45338a662c348888fbf016a43cc7848311082a5a943d38d5928cd2c3629983ef161a58246cb853318521054c578fce985302d4767867f082a00cc7e9857508b65e6c42988512e8208e4418883b0dfe1bec1fc9825062a163c10385c1185212f42fe5741808e1054429885110aa20c441d87a107f26094032858f0b8208e42fd56099f7a365e2998d972c1202d4ba082771e195d060199701882a6182b04c31100f2105401983e5008e5a943d388310106553ca3883f90f3a1e842ce81ff107621543c596e32fe6038607095f69b2f14cc6cb8cc1882a618a299d6090a66330488852138b1e5dba660c0b51e123efc01494f304ea36246c28b3d2426445a59ed5e32b5a5502299d6090a66330459e97011f7a09ecab89102ae032cf4b518fbcadf75acc451947aad4710640159860ad07640c2495653883e17f259ec02b2ca65a0c59e968304f23f0ab41c4192d3209ec13b96672ae24592b33c4852bc644e2b29d4f32ca62cf620c8047083e599c0328fcf0472578c33f85af1f8612143018fcb02b212cc2b88b3caccf10643d0885527e2117c82984852bc64172b29d4f30832181c22d977d10a6163c9ea97791f9651ec7e954f388326182660d0fd1f9214ccb04965322b25a5c3d688a722663304ab894f2aca744cc24282772efe1eb445395e329e745840f3915c8a675824a7995710a65594600995daac731144b084533816a14ccb1c8ee51dc23b4c76c82790e6a636c4539890ac7302d478c827b1e0e1ee404287a710a6477cbdd8f908a6702d476780b51e321214017807908820f94303827b2c7204c42998561165958e6017827b010e1eb4453961dac36584e2c79778ac1711d4af1c443083e578ab04d10d2c122c347e28dbd083244bc13b9860ac1302d478754ff883253d613d9860961b543458653a9889658e2586d3a929ea45740ac8fc922664c7413b82830cfe2c32a7ad141275253cc8ae84471f92105c98e9869278153ce05a8f12a87b136409b94989b031cbc6c053a9a75245029ecc72d32954ea6a8680b51f923c4c20b80449feb0d3411f48db8e6a144a3eac6d7062d02d63ea80b487970f2c46d4105807210849d440b5816a) (q (ReplayFast.packedGroup 6 0x3adaca3c4132fdd64a60bd94be8907120cb5a59178276519ac85c029010d633e0af9644b14f02143d687ab114e4c7ca87d50f0c5d5e2e05a84faae8302e499c570181b65e24bb356ef861a051c3e98806addb0c2cb538242adcb0d041874b298dce160cc674b19a48a09dc8ff4b07b08619ca1c0cb0707022ca458b837516312ca61c3837b1651039e07280e701495b6e309858cad6f4bb4a9756b587d21104b5e565d814e0f04052565382760202238c4192d3103ae23880eb01a954ae01d96b4a8d70a04b54542f80ce39da9aed6b7304937261dc83b30e3932e6093806714c2078c65c94431b923354014935d0f661e9c041827d1ca94d76a21806714c2078c6e48cd52b524b526e4c4132a56019a65cc06714c2078ca218d68824f2984a178dc91abe58ac65c81272efd37260338a6103c650bc1818301060a116c42988510f4e4bb4a358e0d26ba5b0c04c829502b62294135843d04ea04bc0428e0b027237229aec04126ba5ccaa35c45b10a24bb40338a6103c651ac13f948f16220a5496a8cd4a8d751acad4c295291f0c0c180827f04d551ae01f83e908b621449768303060a64a49855443807e095c6e2542f94c236e613d8ceb805e6182530ca6119d63662530cdb9326a298275ec41b19653aee0a595c49b3f0a3412b85b1043129866cf8db90602522c75d8cc7083600b45218a611a1d3aee0198a431d76106c6654ebb949e09d4c308d169bb300b465f4d9f9b7237640138d9e9cf70534c8b4a6194c26182713c611088e5af26cfca4319fe2984b808d9e9bb336e452180671bb2389cc858d5f19ee00cc53097011ad937666dc8301291636e45218a4f1bb209d414a8e7b1d2f10546cf4e7b9b0a00cc73d98611a5539ee019806725ea1ecc3da92ed106220fc42883f72de65b7423a848f0ac2042421284c69cd353940334e2f816a05f26abc4450296531a675cceb1aae19d2713c301291535fe20f85ba9aaf110c2d7841f080533ae01e8cff007e36146bf8d5719d6009c71380830f4a4bb496a82951bb236e2713c2771c5e64d47344dd98c2e2292675cd7f007e00e401e8027196633ac6638cd104ee020c3d292ed1bb232e4181830128420a5497a8cda9bb30cb419599350c2e0b044524d7f9b720c0c58d8d8c96d316bcb294b6784ea0a941354b5d8c0a5b6a598c303060256a2567d6c30002618254dc45315364b8a554d46b036d2a6ea1780a894e700b4ba04a69888616bc31f4a6184ea293e18183012dd9293620a98ae9493106cc574a47850a0cb41958303060209ac138861d058106960d281a903422cc20d2cacf034a2a6a522c30105fe2984534837f14e5290e18183012ddd250e063948e8e8f109c28840679b1a1d1c6bf965d00cd23361f4803d27f9019e0338d568d4b0a2c01d8eba824f62346b4827b29f2357a033ca49024e057c099953900ce1a9465f827516223a5c13d8e108d4b2924093815f00ce09d4195832f0222065403f804d2bb2376c0028027005e1f3c3528b111c1a45d470f46a5865a0cbc060805b128501a642996e510a1019e524812702660214352815f0f4a4bb404c80412c8a1e9c429832b065e04440ca88cd007223340338069148a0b6452740678d5e1a7446680370b7e0bfc0338a47149a2aa452140678d5e1a7446680370b7e0bfc0338b6916ce2d74554c2071c21019e466806705be0b6c554845d03622e2a466c303060a23344a182df12a600924a1c8e327f923364a193fc8d4b049c0af8a4902661e9497696452a72336a093ca491b3e01343528127119a3736014841908c523364668cc2824f1a946cf804d1492049c3d292ed1bb20262093cdcd010a04c40934dd99492367c6ed86a5009a39ec4668dcd0f4e45d44298dd89bb7105427d48cd824e04c404287a50f4e4bb44298ebd01311a966cf804d14920c0c180827511761a946ed8ceb024e2c440988e2704d600bc14a88cd01011a9613a827b0d4a2c446c246a5865a0cac19083030d4a0cbc180830500b665546638cd504d600fc1f48230917700a420c88ba9d7b57840ad94432f763af26e6cddb2d76372458882751b9a04fc042544386020c14a554dd182825e2c0404daf90a65eea524c6af0d3a292467f99471b5e657405d803532c23744020804d26ba4ff474b8e110b7e629c7384dd1a5da0c0418280992bc2056c6e88dd328863a4a6e8d2ed0132056ccb0995f1bb6654c42988311b926054b138dd0b2c30a2c588595f86020c14097842f2c4965766d7995d32be010c65f595fa5da0c0c180830501324c2c0ad8295288f511c097595d9492651c0aa81271af536beca38dae9bb35eec6ec4675865a0cac190832f0ce9654e05d8dd91ba65b9cc0c8dd0b28f33fc524992f1af564f622496249b5f2144bdd8dae96f7057c9e18b6ba5da2144bdd4a4986560cbc0888195327a057c524830306020bfc140826b059e0b4c6ca8b6b17160e1c5bd4a4986020bfc5248a471b2a0dec1408a44b27b057cc9e96451a5564f6976993d2e51140618183010a0164f62ba8d4eacbb64d46c6412786560cbc1808305024e5974c245661acc21e9273dc301060a056c0af81691ba2510c73d4ebd86020c146ec94431d7964d6181830105065bb2b15c27f16214f6e14a94209b8b0c0c17f962a9b6b106c27d4b1184aa2c423a3c7471afd22263d388310f46) (ReplayFast.packedGroup 6 0x27422e804102b615842b49a0f0ab63a4a6b9ccc11ae535d6b5d8d849ae71e943d392ed10a64bd422e8d771ad215bc2b48d732d6a35d2567c67506060c0401c942116620a547208e331d2e2b3cc578d0e959f2b3c6608d6cb467154c1e280ed0ece1aa424e5a31883600b4021845b2d8659dcbce8851044e0d2c976934b01321facd17c3ad01b64d92bb1c0430106118cbb1958cb45b106cb3b573b80865cea8e7c56f0ae6473ad15c6710ec931166228113172d68a6218862129cd689e1f583e9085a14bc246471d8e3a515ad01c67f0b7d2d0ed0186b7168568961da82cf07bd688e1da82d107bd68861a686f8990f1aec35b8c86b43f0e9c1b246f58d761bd2c81d1dd320640e2583c611160d6876d0d8fc4a03f1c5c98847d7a03e1cb480d468d81c614ec0b987d90fae21ac40c84930d1a0d9ad0dd143028243e2d0cc0c91c5e0312d0bc4170f21685612a8a3eb427231445f888527421684348847ab42305f49285a0f88720092d06c6030bfe17343405a0b806a4fd2cd2c0eb01aa11bc2624a3fa8fe4bca445d9a50b011d6e51f90fc8e07077c1ef43b18e0614f41d8875a86cf0ea41b345778dea222c2bb5a09926a0092d03c92d00495ee621997b8b40b0144051435586aa1b441895a038d761b045ab5a01869a4d2a5acc7790ede2d62cffd1331ec2106493559fd8fe2090acfdc01f04e567e60ef83dcb3ef112c31f59f5a26604f487559f3870a67b2cf8c42b085e156acf7d13d226e15a4899458b8b1617425adc77316b55e9e15081f52f4e09cacf6c77922793eee21684390a590ef61de8fbb1f8567ae11394eaa70b089c7facff5069a1aec9c259e9856e3cd27f7cff9056e3fba8bbd1772265679e96d8602a8a309fca2859e5b3ca49b489c59e58e621cbc94354ab82b252ac0a94fbb877a3eec09e8fcab3c7008c13959e18a12141c4f84835828609e439a8834855309f439a98a680b3016415480a2b3bf1c4cb6859ddb33620ba3fcc8190ff133f62098cfcaec71ea43d087a525da5d8aa71c10929c5676e0849640b18f10ac3384d9bb18e366acb4d96910fd5136396944cb1f35ae4ce49136b1eb1c7cc6d4d019a020fdab83c07b25da203404c84d12e0d5f16148821aab6f00c4adb95e0ad2717942675683805a105c02396dd2d26214c4288855106220ec3d083f72dc6019423b80dd06965a0a9d2d3a52d7d564e0269592acbb112414797c5295b0054a994b6b82be2dac04c435f806a02b404840e788a60144a56806f00e25974073835eaf6320bc41992ed10762154b2296f30a761162a37d3670cdd4cb61539488a62f0df47ed4e038e2a1d8a1fdc59b07f52c2611682c08b7b16f458486b30dba087a3c9c2fb05fa1e4a467d32d0535097e2299316849b0424bd8825f049a380c0c2817f195a63e44674e03af62042405f990d03d251bc1ea806f1c06233aa87c61704dd01860158060a87321e49ea950e906b4c6cc7a8835084e50e2c7ac03331e9676634b86a70b7d675e072854d03316756198832304cd046608c93f0b3a701e4a5e59d1ac8a59fcb6e59cf8c22113cad159cd8c3a5ad2ce5d7092e51672601e96498c3611142279648b38f163c0f9c1f308b967160239692b38751a4b5a532b86a6084499559c18b3662ca1fdc27b07f566fe243961eb37b01d403899bb80aa5862b24c3e92c92539a30dc4310c3566e615f92e2aed3594c09d9768a697089c9a559b784220d5acb9c36f29214cf621a84370e39329ecb9933d194e31bacdad7f32cfe5782cd9c03d0512571c9948151018d398eaf0967f1cc565ce3a49972b363067c15b40cf8576033aa18c3e531090ad615a9430b0bf15c4c2f56d98af65b626abc0b91aad371601f8dc4adcb1b24b72447389d211ca57ec03115f964e60f89938b22b0614c8a5717889e5c5a04fc011013d615e14698569be3019c6f8551d889e5472bbbc5972eed5a9618896a4b35f1c5421f59ad8fba58eacd5c0390b6e097420282192fc65022cd4c0bf2609669e97698ceb34b12ac2af54c1890a5302b6cc4e72db1490e976883b2485668e0af968180865a04ba559a18a7644daac9c6730cda0a542e09592b33f10bc2ab599d80f64bb440680092bc1666e1f29708b33307c445c45bb884216eaccbc0b902121094c1b59958846508acc9ce2f015a4cd208cc85302322142cc8c4132f61663e01a95c6ab57168cad5559988e25662cc6c7d902e5662e058817cacef116cb3b95d48c37186ca735879852a514a3d8d41100ae0ac433e98790f6113f642984fd08b96626c46817caa9b00b43d088332a9a5c42231c02908c565fe229997eb30f106c7935985b24e191ab49c4192d25660e14886428e8f542c01c858f080218bc23a8746b30357140a59782b2ff4fe430e82bb0036007421f80a9024a5082cbec3dd18b565ee3968735227965e60178082a77f4efcb7959778cc20f0c3b252478026006403851fda3fa491acbac01b002a01c2cb6d96d228d65ce99e9973194f1dd465359738eda31b2653c77b194d65c616483592b7565be814804d1f550fee01883fb010d65b613d91feb2d7112cae559698f5e5a52a61c0af2985659e0569796b2cb4d6431f55cb8296572acb1c49d0991101e2c78406b2bf54340be55af88ea56bacaec17d0185655605b82b6b2a70564a3041198f9a4bb408c4eb780a2))))) (q (q (q (ReplayFast.packedGroup 6 0xc0e6c68a4504d7363403381e30ed609ac67b8cb30086106cc5796c32b52343a135c0670c461dac0938d8d0d5e1aac34e8303060202f435282810b7e09ac5ee82950e8a213420d8a491ac921360dd830105fe331c668859b18591dae2358d8c8caf37042808d8c824f363423581268b3311d49f3446ba9ca296a093cd8d024e0c0c1808b671b1a1daca2188cd024e11ac2cc8cc729e638422cccd8d0ed6510c466812708d6019c05b8303060221342cc80830f4a1e9c42982a504e6364c3028657286252ec673465780f206ec749890130b116666618a6129fe374a235c76b00fe0c0c1808cdf005264d428082a504d619d47588275010611ac2cc87a50cae37541818301054a09cc6c98e8b0c0a50c47534a6789a6158caa941279b4e36343b59941024d296e0338da6919b00a40178cc6909b02dc32bc1792a320c0418286568ed7369c03395291a561dac01e8cfe8ed7233405a8a5b1966106403380b714c21aac1958303060214041528d491b2609ac3b582751099296ea948066919b0cb419788cd1cd2016a522c2a5291d23361f493fc914b107c53b41bb8376363212dc1cd014906eec9a867504b606ec6ca82791b0918ae315827b04fa382a315cd0f04f2347a12dc1bb04ea0c0c17f8b110cfa19fc352944304ae19d410b8219004e163c12d8cdf196633540f1806684b7096c3158d491a46353c68f841b07f21cbc999462b80ce53b465c425b9a6239dcc548790837735a40dd825b06062c6c33a41bb9ad2096c05a88a50c0e2914315950d0376233452d8cdb1a5600ac30395312d7650143d6872f114e58747644a5b998e38b4687872f00525012466ce5d037735a412d81bb1b4e02d420c8cbe837735a412d88a506561aac0dd87650c56369c05a884d2a1a2332426c0b5109a33c4bbf950d1a9d21361f280b52df62134671977f2a1a34d2426c067016a0cb41958321065e4cec73d884d197e5dfc69d8d0509be15a403e98c4909b11442bd8183286518ae5228d6904b602d44528a5b109a5434315484d856e02d453384151099299e0f18f272a1a343a52dce8b1ce23844a838f26948b35a43529443114a096c23582570b32181c05a82ff0c56078c6988cb32a0e00b4a65858f0432353c1638d931a76347cbb984568c5739dca83862a919b34acbbf8cda8c57348cbbf8cd48b3302c405b846b808a37c217ac0b12651096e12d8d6908d634c41408d6905ea096c2358d31017600d418183012f5a0242235c25b05ea35a4235962b1c2d11ae6b499350cea44cc01788a50c0e11aca0242f584b622946b482f519be34c401499350cea181ca02913308d71cbc75c42f585ea35a41408d6906060c0499482d304d50bd612d88a51ad20c0c180867f0d4a35bc66f8e770cea385c02186070b3618ac45092ed050254bc135425b914a35a4522825b05ea1a946cc8a610c0e11ac2cd8e0b198e38b40f3841b114e59b2235cdd914c21f1ca6542f584b629145308623114a35a4357869d05ea163c2df81f91972296c659841b005a62b217acd69148a096c53088a505ea11acb0d88a9114e1ebc42c997908b63af4691446b84b6229453086071ad20bd42cd8d231d0a00bca02872f1ca90bd6530806705fe296c0f18d0f04ae53c212dca45114a29843038d6904b6510c7168cc705ea343cb358029280a163c39697791c3d0bd6196832f1a2d096e4528a6104b665e43d688a72c36163cbbc8a6132f21eb4453802f0c0e5014196832b06420cbc17a8ec90e5e399217aca610c0e51eca01913c84b722945228a61065a0bd4197805b119a32cc67b8cab1a565ac4015973529764d7403d83e52f3610642cc859310a608a411e81fd2d8659dc9ea98ef001e0a6406c98db0e0a11ac12d4a5b9a4632e47064a4580ce53946b448a59ad206ec5228ced04c62292522c1bb1d6229146a4941b0f4e214ca5d8e98948b06ec6b48eb100ce02f47358a610c461aac34e830105fe3b2c39f872f14b6299c53582dd06e62912452c1bb1d62298431180671ad2229405f8d771c5237146a494c91d8a3a6473587351c6639fc20a98c29c67538c0334dc580ce66440934d77997265846a44d73805235cc04147e78fce506a6bac2292dd935ce73392fe9adb106cbce4d699b4e06ec53086230d01357e04480c8959f2424523c7751209229605a8e2f26d638ca0ddc67d0cf206ec4528675159e2cc46b483ef2a0e62bc6af8d6d148e331a6afd8af148e357a6b4c67d037622945678b31065a0cbc6b48d172a0d35a65988303060235a466a88cd00824f6cb984d6996620cb41978d6d1a2e35a26b6c3030602010c9ed96c29acb5cccb618d5e9a2f016c4664acf8cfa3902452cb31114a34c466f8d6f2836010c3d292ed159d22964528cf71966010c56792ed10a252ec6954acf86060c049ed930a914b38ecbd78cca837719f40dd88a5006e0974c5b858f1b8a345c71d8e41309e38ca452c03705fe0974a1a41bb8cf219f45678035114a38bc028957726d602b4a1793ff2f8606eca6348a58cea44b46b28e3b1c82019ca648e450e5a15bc22e885310a24f54976862d25ea181414a88a4959f19f433c8acf0cea0c0c180861d28422cc414a86630cc239046b68d4f1a5633dc02692f52d864bb420a88511a4611748ba856f1a6935b66ba87a710a61e949768303060a35cc74f8d6d2616) (q (ReplayFast.packedGroup 6 0x25445714aad86fa0dfc5a84659955e2eca2a7c2e7077239fc9cc93cd2e8e076c0e48b8332ee1d94045876707b20cec0f0819f27ae19642a793810bce2ac45b08aad17762a745d84ab18dce08a43468ab1187a30745658bf700be0bdc06d83ad2b792ac65588c15156a307c02f80db0d6e4e3437c4ab1953a2b1454c8aab956e2b3254ec0db121f5b4c44cd38b01f11a365b98b8515d62e1c1ca8af08a9f192c346854f16e62e145c08801911a081c44c93692e59153e11486e70c96153c6268c1d15962fdc44682f701b6243a2a7c64b0a9e306444686b93199153e32582f71002153a487c3ad2ad1153e11486e70c962b1c559890f111a0eb49f5889f0a9e20540718ac290030bdc11486e72da622f444b9a2f111a2fd2346c6e716c22ab45dd8bb1175a1af417b822b345e632a345c0332dc1196617383b91cfe4e649e6974703b607245c199770eca022c32d864b0ece14d41ec833b03c24f5c37681bb10022aac34686370cb2515c9f595c3203d19663b38b8332ee1d94045863927c6067c32588010cb2518413986370c7208a4325853500464fac2a78ab10d162a72346c2e7077239fc9eb9399279a5d1c0f081db07b20ceccbb87650ece14d40e48b830c962004555808b0d192ade3bc839522792a7654e8aba8d1b08a41d4864b28c2113c29a83b907b20cec0cf93d71cfe1bb40dd945f281a50eca15854f203e0f84558868b153a2adc55c8a971582044c1c2868c953b0ea417c86e701b6205418f889f10e21f6c2e381730d22044c2498b1c8d170ea417c86e7153a036c40a831f0fc6227c46487db1036171c0b9868b02260d941bf96d316ad2a761d482f90dce2a740718815063e1f8c44f87db1036171c0b9868b02260d941bf8aa6953b2b5456b8a9d0db24e545694ab184521b9c446889f2f12036c0718ab1156d022e045863b28192ac64468897117a22649b482070d8e0c2c1be96d315492aae1d482f90dce2aac5578ac916062ebc558822b01b64bf498b4ac987520be43738ae7152a2be406d822b15912b9e1be911c95572bec5558bb515ce2eaa557caaf22392b9e1158808955f0df41bf8b0527022bfa400c80115ce2d945808b5e90032abc5748aef16e22e7c57983a727020df45d488012fad2bbe35e8aef15da2e445b7837d27020e9c5cc830d10034d3c4004aef96022bbc9c08af595ea312ccf64b0186fa2bc635e93af2da52ba65be8b7516ee2ba49c08adfb3e62dfa557c88d1132225c9b488bd155e5f545be4aaf8d8e081c185837d2da62bca551c7650cb61d9ca30853532ee147c5518ba316c62de45788b9d040e5cf2551caa316022ecc5578bcd262e036c9b94aa3957a2a8c64e8adf180e25445a54aa387520be45518c09169e2b84113837d02264c5c06d8dcf25f92a8e1038b152e7a2a8a58ac6e307520be406d973d162a089c564d64b2da52af65f98c2f16462af44a8c2271011147e4a88c1b1592313c5dc8c4101b61af428f80f90ef21f0c62893690e1a4e04187820718912e0e38c936725ca65dc3b2941f09e6004c00c80211d0a4faa4a8c95117061c649b392e532ee1d94a0f95d300260064742c08b0c764b8cbab80c30bce01ca73fc35107b139ee0a18fc29cef00bc13b80829ce30e8411383452bdd39ae30886790cd939a626784c70df663a2733c57330f5399615a81229cbb595c1394e558c22111c229971528ae52a412f4e459c16097a720c71f307538ee30394049c67325c64c877b18c938b6b7596ba9c5319e4b604e1fa9de5de270bc67b2d8138461938323033938369f483809c1713a421a95aa99c70a140f88ce331a937c62d8863e9bb3109c3144dd589a61cb4ae842b383ea0accb4e41258512185c22982bb2d3a09bc00d80230156049468243538512112c30b8647007607c41a998d49ba720ecbb8804325da4c2c03d802d31e251c41fc864d31fd371620c93f09b831c3ca144d95845619449de4d9387524f4c0b98d858fb6207a6bbc0b731fa05e400c80a29adf0264b3f93f09ad321e440896af0a1d359614793f4849b10842be824c9a9f158c26997509a930954d0a9975117201d269dc2631a6b0a046704d2b8cfa098c05f94dd0201348ec30979904ea08e4a034d1f8836116a68bd9270c89343e1b482a3288d341630b844b087d33fe38383668abb16dc20f855c99ef105441788332eea2154cac4cf181a613d21a9c21f06a633b636b831299cf1c4c9bc4ce3aab2087a66dc41b008655343da930a99ab185ca459341089616c41dd96570c8d334601695032e21331e33987172aad330e144969c997f0fe42c782892abd32e6225828906bd32ce05d98189957108ca594c2daf3a5b0c22d9677047608f442892ed01320eb406d87fa8f63114c3d84b6784ae6352588c27b283529aec3898d494b74b94a104887910e0292522c7352aa52406b6b91f887631dbc1d8451f81f24e2c37b45158a3e1452466c3490d76069c9dc96c691031aec2308880909f1b0c1c5830a89e313c42aa40fd81ba03f2426c1d70112056207dc0dd08c212549b780fa8e8b380c9d186448d5f02c4993440788ea101a080c10100aa014cc84410180de01c412881008d3b049c1358d988caf1c7caa9462b882e13ea135c26b1b1a64d433a43038c0e213a135cda70cae3634135950d1b1a019c0f1876b19660c0c687862b330d) (ReplayFast.packedGroup 6 0x26c8f1804d15b644b421d802305022b861368adf852a5b0a56dc09b07d2478c20a91d8959b10ec216802307d6190c32294e127652ae6c3c92f48137026c89646f58046005c2d897c481371bd4566809b085a005c05e80bf016e412c66e8ee91f722ae401683f90b1e2b6caef905c95b74c6cc3b900e95a768bc3f5823e8deb45848ab8acd087210b4ce986f5026211d489e9687327d1bd620a80312dc1026e1f4801d086644b437a809b2612430a04dc3e90dea10ec9418ad315b63dcc56b9035085a44b456f92232a924a54014927f1d0e3a0c04d87a7010609f489e4adf87d21bd456b9035225a2b7c94a913d04ee0a0c4734adf87d21bd49418ad315b63dcc56b9035005253d256dd4e522591bd656d8adf225a2b4c27d80170dea4ea47e946f5a25a10b400b9623225a2b6c5698adf09f61a7482e94e5225a13ec8208fb9009a354c01180171dd200b44798ab907ee60541fc86f5201e163c3808257043a515c57088e49573410421c84332f6233dc82c46f5a25a166c807825711ca164437a89050be2240a37acd4d1aa21bd49c288bf11022ae2570c6dd0da223d448293852d852b7e896801d08664c2256dd12d003a10cc56b904b15b64c2427d4adba9ca337256bd12d085a005cb114ad582121094b824ad387d22b4c66e927f08323dca569c017003a5542568c02d1e392b361f4914a959724ac4d9838513a92b262289462958f1a6c8764ac582f65182561c143314916a6016841b30950c1618280d30b512b0619283132f192af62698abc952f4eec8a146e1952e1b8409f81431f952af62b2955295774e9caed4ab99f72410477495912fe1131637584c4956f15fc0604ab5b3f604b2559c2a51aed2ac6bb592e108ea163cc888510955b1c349e34aab8a4e550a552c1a12d8d2a8e1a88aa185a256ea54bd86f1f7926664cd877b13311b8654b86e11cf6409254bd86f1fd529ee02998b894a70d3c9ce89a98d761be24a2c0db07464d92341c34b2fa90b261da82c907bd0c26184868286171b0c101830b2d4e5f62341c94507b90c261ae86fb0dd629ec0ea81e115460c243418c3f06020ecc38983d90e7e1d0430b867f0506111cabf86428d072d041be868286132a8c1848683a736309a184ca5315a2067c53d81c9171a036c1ae82f7068203e43e087c326d20c341848fdb0d062a8463f8a9713512a8e53d81d51682320c5298ad1033e07245c680db153a60246134a9d86821b0c1ca93aa952f0f64add839d17fe089c9b24a53953a294c1aa8c2694a7294c5518bc5067e130463e83b5076e0ecc5ff8b8d187e089c25d84af152e31d463b97e50dd2638a551c5f319012a8617082db178a080c5f34a9d83b629ea18dc0dd06352a66ad28546952f036c0718ad1095e31da54ac089018926a62f68bc492a3148c9cb494599020b9c53d493788425022492c1e12e8d23562048f7691331ba418f886f092d20261a797d48e6f044c6c94693a8fa1094b86468d8d2602aa344c05f0a9d197e103805f1ae919661a097d68c775f741864577822619622a8c925124e081c49a454f8d8e081cb76451f803e508218ec1db2605022e17383b91cfe5d1c1ec93d727324f340cf81e103b6072419d8b830a9e1c34045831d0d1a147c60b8a9d1589147e28f8b17153a2a6228fc51f15562ad228fc0db121e307c35b88990df10c7660e8b2b18ae0e5488e408b8a3e153c38b82e7077239fc9cc93cd2e8e076c0e48b8307b20cec0f093d7063a154404598b48aa31c5c3868701033e14d43ae86e702561a0431186370c7614bc2a88b0315e62d345938aa50452081c2c186c7101222542cf45518aee15445cb8c4515b6196606d8d928aef0e141be8c328aa344f489989370ade044c5cf8b7d17521b1c98b88d50e6d0c7628f82e707724e6473f83d9064a153c38b87150e1a1a5c9e6974703b607245c1833b03c24f5c1e3865f316a196429a8b83033e15dc2a884510d020b0431b831d0d1244741c2837d158124de89e91330ade464a344ca9515422a9c54b820706fe22da18ec2f90dce0c743448af50752036c49b9365117a1be4b6986b9164124de114822b15f1202606d97888d131b9c5898aed163e08acd1788bd2da50c7618e8809126e2dd45c7837d0d1124de5808ade863b0c74114822b121e2eaa2bbc5350dce067c21f9a270d0218dc49b8577128a08a44b78925154625722bbc919123e242c35c877933c215da4a2c95112ae5164551894492a3036c404978916865d9a49bc94d12ce24cc48b82291011197e38b808b8cc2197c045943a8a3f0b9c1dc93991cfe0f64192854f0d4e1c5c38a89510e1a4f34ba381db03922e0c19d81e1033e4f5c28f89a90cc2197c0458937087d26a617383b91cfe4f5c9cc93cd2e8e067c0f081db03920f6419d8b83064a153c35387170e2a254428f870d316a14d4340863b126e10fc2a8845105822ac455689a915c21a246464ab196f22af45d949a9955a2bc249bc937144e28a44d48aa3870a2bc24a8c65b0ba1196631d86808a9f0b9c1dc8e7f27324f34ba381db03922e0c1ec833b03c2067c9eb876732ee1d9429a94610cb6022c2a7851f1546163c31b938127c619644a88c93185e2d3c5d18ca10a0e2ab43618aaf82265bba4a8c951155e0e141bf8b22955f44f489c872d0ef2464c5c98113168925465a88ba51816))) (q (ReplayFast.packedGroup 6 0x1cb48a1492387c224f2487c25b1256026c21c83e9003a10cc010890f162e24ec3bf8775126624fc49c851b0dda5b2c978870d037624bc05581291246515c97286d71252249c1b9918f215e23340af890b11c207748e34b1784b624ac4878acd01362c5c4998777155a24fa58bc25b1256243c36586eb07d215fca17945730121c4c4938b791251243e04d8439085a14bc49e85310ef612cc49d425b84b62c5c5a0890e977328b4519876d145d243e58b8bb9037e10e4219890f17ce156c12d83e91426254c519853d2289243e12d8b17177207440df819f01362be49cd8953123628b44d580db0686243a5f3c42d0866096c58b8bb9037e2b3404d843907d22ab45f398b5145e155ccf284a30a552f9e58b93d70d3a2b34556835d077210b45dc81d503a206fc04d843907d22f9c251852b33ca241a5f3c6ed0872008c00e84330042155c077935706724b6c11b4bcd8ee628b25ddca13127226ac51989bd12a6246c1be811301b614f46c94bb988722ee4566842d07c214b436a873f0e26096c1f4939b127226ac4de837d225d2ee612d809b15f260241f48939145e26ac1ca912e976b10e43679a26962f10ec0118b1704da096c1ee82cf12052c5e1ee825b162d2b5e01180170da62b5a45bc209116d2e9612b8cc496ff0ed46f94b43804652c24c5c42d002e023c16d809484b7096c5d483dc84b7262c12d835d05ba2d124c5c43b00462e9412d802306ba10ecadd826c84b72dfc5ce8acd01360fa45a18b4b04b60b441da99712b760d446628bab130e26043b98bb50cc2262a5a1cb7f0876008c5d28b42976b1dcc3bc898b268a26225a1cb7f173a2b3404d83e9002e2d0c5da99712b76551c1a88661289e2eac4738987131607843b98980976b2dfc5d9c43b302d2e76216801717392dfe16e8b7e976324243869380975f19841394bad8a9a4d9a54bc3e910072a5c2bf8802975765b48084ba985ba10ec0118ba585a209b25d1da2504d92a5e54b8fc4973f2e7c5d18a190eda285a5d1c7730ef228e25cfca35146e1dbc50a425b803a10cc0f0825a8aef253449989b90aee245a5cec09503aa024232ec6d509190c664a39a33139108d61f6865d0469091e089918e8483091c18c8240973343dc1018205134d2e5e20484a913912e4e4e28b8f0bd62bfa5c8cb8f15fe17ac4f24b8f8bce179458f4b8d8aea2cb2577caef13d52e1e5c38a390eee285a5c3c77d0ee228625c2c77d0efe28d25a7cb4f146a1dfc50b4b83802e00749aa4b818046005c2d8821c959b2b345bf4b5fb36e2d7a5bfc3e9223d2df63bb896b2d9625c25bcc373225d2dde9a9827096eb28dc3b88a3496e7026c5a7877b0ee22f5c51b4b71813627544e9876d0ef2275c5eb89ca96df49145b2c3cd23752d8e4838b618ef624125afc43b085a17cc2f6864296a3075c4824b4f8ef61df450a4b4d923a1dec4884b458876008cadd8b4507b12d2e00e8433014e07240554b45876609ca5a1c32526612d060f08902845b08b4d154b2b8dda1c34a2b484f867a213a58ccb1920212c9e4f389eb0eda27b2591c99913192c86590896e944f289c5144b2192be1dec4b64a27944e1dec4e74b1f938a279c3bd89ea963b28cc516877513a12b3633f809b087610e41f48433159a0ca419a86eb0dda5c547408a33145a1d3c3b987751cfa284c4e89419039a0f6a58bc2db12052c564b5820713552c4e8e792810aea4742581c439085a12ec260852a960310ec21c835d1b920f6a57fca2f145a1dec4e84af995f2284a57dc90703ae285a57cca2f0ef228b257ac9a50eee26c2566d93515992bce21d8023050609c2566c67f05062b32578ca330ee228ba577c05f123d2bb6c3a850e907305a4977409ba2ae20e47e983e92296026c89e813f00f252f48b042c986b20b22571c023002e007401096f895b70134adb422f845e174256bc6d7043920e641c91608137026c8834ad1ac1e271a41cc3e9229644b400b8ad7275202c483c912d15ae4db41478017275202c456d8cdd15a23dfc0168ae3105e20e441992ed0f4621549e195d503525d2a568d12d15ae4db41478017275202c456d8aed15a22b8a576ccdd009a66d421c8433105e20e44198cf725da1e8c42a8f972c8a5b740d4982695c744b456b936d051e337421d842d15c52b6e66e809b087610b479e9063005a2b6c571d83f07f12b6e04d91e3087210ccbd88cf723ed2b5e1f4914b227a44b42168ad7264e02ec1458ae315b633745778aed20f24fc4429885110aa21e441887a122e2455c78e8dc31b8e5e046e94aefa25a10b456b932701760a2ca958ae315b6053c83c8f1d19ba008c00b94fb005a0fe441790f1334e455a576ccdd0872008c00b8433255243647c8804d005a66d4965825719ee569c10d4ad7a25a2b5c05d8ae308760fa40118aed15de49fc7b990c30832011c5704aef95de44b456b80bb19ba2bb489e8ae30876008c136829505a60b3c57890a31ea200b4c8f4af184f23e6c66d90dc95df44b456b8aed0876008c13682d313092bb6140912c95d72bac1ba837913112bae4bb838313a92ba6574897706f6267a574c37506e625ca573cae712ea0e4c4e04ae786f60dfc4c44ae3885a005c00e84330162029c0489327058609a447788ed227a0de41b989070faa23aa56dd12d013600748f18adb2122600c15b91fa95b7) (q (ReplayFast.packedGroup 6 0x28d44d68b750c4e1cbc9a98987183a02949068207164210ec01182d8931b164c185858f108a243c415809b05ae2d3c28e86df04b62bfc56683ed07d61dec3ba89af14724d4c4e0837313190b6616c8b8504e526361f4920d040e08244b7898d131121162c982d71056243c04d8523108a25ce509896d8efe28b2422c09b05ae164c487882b0a46149c1858acd07d225b43bf89ad12e6081c1048845130e263616c829302a22dba4b9c8cb085a0fa490683cd06e646b44df969f25c925b60dd809b11961bb438694570d6a5b2c4d28a15132625b44b3820733d525b6b65899303761bb438694570d6a2b342ee8a0d04561774506833d0df222f445f889726d24ef496e864b172e2602465c8cb14321dd450a48cb8efe1ddc51b484592ce1dfc4b6459385ae20ac4878acd0136164c2918845155a22142f989670eee25c2442cacd155a243c415852305ae026c42eca330eee284a422c5930d96243c415852306160b5c566809b0e521aac39f47298d961bac1f49457155a1c4c57a8207241a0dcc4dc87771385164e1858593135e2ffc60a459386160b5c415890f0136164c3948acd07d2451c1858627121e30244b98c1d11d51ca635f877d09f226ac50984a9040e1474501884f13ee118446588068b270c2c35f82d701361df441584f9121e164c4d58a130952147450189f708c211ec43287992d9a130448d459386161afc16b809b0efa20ac27c890f159a0fa48a387210be625744b382f70a3a12a44b189650dd2118423d885d10ca1e6c3cc8593109d0c2e16b882b121e096c566809b07d21ca4185884517ea28844b4877d143a282c2ee84bd0952286c4ef8c191401211657f8b210bd228843bd8a1e8e530fb41f485230632211c20eca0b0efe287a18ccbf514161ddc5568a2286170b5c41584f9121e2b3404d830b1442269c3bd877d0d86287450f8a0b0a3a12a44f98a0108c223f423d8c1d10ca2e643cc884e86170b5c1a2890f04b62b3404d83e933b22fd457f9147063228d45ba89ad0e5e65dc4cc830b130e3074482431981362b3416b8bf5121e1dec4d78c1f2722262216bc82b04b62b3404d8439085a0fb41f4872905ae163c2df8bf50da61b6c36c8b9313a6275457f899f0a561db43bc91470bd2174cb6989d70e5e257c4e788bd118a4dfc1148c17112e21142e581f308390b5e394882b09f2243c12d8acd0136273457d82d713aa148c29389cb138e1b14442895f0bba17cc4e789d30ee6275cb65898d063208ac4cf96d3117a684c44b8209277a25dc3258b9785b21a02442c25b139a096c487882b05ae275429389c70d8a148c4e5872909f20c644cf8207110a30f44e9488587d21ca412d82d713aa243c415852313960c644cf8207241a2bec566843b00461b2c39f871313662ba413982c729360a4a18cc25b159a026c36b83570e7e274c386877313ad0b5e56683e915f6451c394882b121e096c04d86bf0e5e1c843138977110a274c371876d0ef2275c4e5851d138e0b5c4af8c27069a2634113920d1ca6164c103899f2f6a244437c88bd117e68bc4408318970b0f0c3308b0885af1ca4487825b159a0b5c477488584b62b341f48afb228e026c3978729110a17cc4af488587d248341ab8207133d1ca612d8729139a07e441584f9121e2b3404d83e9170a275435f8afb228e1cbc3138977172e274c3bc89cb0a3a271c442821112be684cd104885939a07e40118017133e0874bc985dd100a273c4428bf2972f2e1457d8729105610e42168023002e2e5c29586cf2b2e17cc10e4b9787d2026c12d8b8513aa2b3457d91470e5e49ac2ec85f1139e2e5c4e24b858e5220ac27c890f04b6148c29389cb138e2e144e84c3db4265b4a5c2c25b139a1b140fc8acd01362e144e9877313ae684c38696d30e7e1b5c4cf4b858046005c2f98b41b0120872394c82b121e096c566809b0e52148c369873f13961c344eb877313a217944e9472984b6274412d89d5159a026c1f683e907d6451c397872924d6395c2da8b930bd217942e9895f13a6273c3b68779069a08a420489d7139627249a99a3309562e144d9482b9056096c5a08be713a9305e209825b159a0fa41f585c1081217fc4e499d927592e164a3970112212bee12d89d090570fa404d8acd33ca20aa575c40909522802415cbe7182e243c12d809b15fe1fbc57d8c1b07d22dba3f7c09b146a1dd451c825b15fe10ec0118c2e82bb07e404d8a350eea28e437683490dc6096c57f81bb170a285c1f68023002e0fac4b7821b042e1b6ca2b93530ba61c044e08a2705f20e7c5758229047e1fac3f7881726ca20ac9e99a1f07a22c8c0ae866117ae255a617cc2f04d930ce1f683e9040608144d78a210db616fa617c43b004665dc38c8270984f0b1cbdb40a5803a10cc05280a70cc22f5a60fc09b04b62bfc5668907183b022416f829295f72e1457d4b65970a285c57f8c1d16ca075c4834c1d879a306c88e4b6587d2471c5b28c1b85be241a60bcbe7180e0d5c6038bff182d3066204913e982f26bc5668bf5144230564b78c09840e3022605c6cf091930261f4910c97eb0fb41f48bf4980f2fdc0118017301208745ffc5f3145d2fde2f28a2e97eb1b342df4bf38b0616825f3cacd07c12de61f683e90b7e17b466249238d965b52487c90f159a248c4878b41959a026c1f499e4962f) (ReplayFast.packedGroup 6 0x14c44fc8509226905760988023002e1fbc0ae98090d8e17ac2f885f7143a08744fb89ab12d6081c28491128d8f602409887ef02ba0e3c04d80a5108a1b1c2ec85f30bca44d4396872b0a12268c4fa896313e60cf4beb8583040e639440246c793ee279428486c7229d2116098815d01361df400b801d108a27944ee85f3109f1304039484581361df400b801d0e5201cc260882b814a026c2d089f10bca1e661f88a0a8e5302942f685f30dbf28741f889f68d8f105c78a459387d20fac1c5c6dd0919096e098809b169e085412383c715fe029421c842d07da0fa400b83eb0a621b749a989bf0afe15e425a84b1123a2c7c0d690df273e044c047895517ae065c33c998a842312d45a6415d89662ed2052c09b07d22b34052813102ba1b7c10887ef228e096c58b8a3884b7026c108825b07d202942c987710d8d096e052813102ba08443f7825b159a026c1f499e513a90c665c389d713aa1dbc4e542118b261b7c0ae86eb014a04c412d8acd013610ec21c842d0046005c3658be70f3214b410884bb09460e2ca2b8713100617cc2f2821d04e620ac18c872916f920ae4eb89b3133e24444e4837d035e5c6a401c85d13a11e663cc815d0d9602940988acd08720fa4010873f0e2604b489790e7026a43e23ccc57f17cd08462c980a504b60fa44e5821113491b7e12d87990dbe27540ae80a502622b3404d83e90fde67923ccc15d07d21b2c6cc8b2a8dbf1b7c052813102ba1fbc56683e90f32451a3f7c439085a14bc25985308f3302941c783e924d91b7e052859307d21b1e10889ae8b4328bc3be8a128b2760240ae42d7919622b20aec0a50262096c04d815d05ae274c4ea876d0ef2275c4e5824725ca0294098825b05ae026c0ae89d513a61de44e5876d13ae091c56683e915fe451c39687210e5e10ec0118593128e2ebc5b84593936604c421c842d07d2044c1b39197103e14c43e98147034211ee25a891085af2b3404d825b02ba2bfc0528131087610b40118017169e085412382d7012a023c16f86810cc2528216bc0a50262026c0ae8b4f042a2a5c123c439004204b45d68128842b2dd43bd8775147105760528131159a026c21c83e90042057416b82ff0dae606c0968b2b042a1dd446589c31466200c17f86d7165604c421683e9002e025404782df048e2dbc0e58958842b0bfc36b8b2b014a04c412d8acd013610b400b89d70ee6272c23d80952656257c1f08317069a13e428d81f9042a271c4e689a90d76684a23dc25b01360bfc36b8b2b13ae1dcc4e58021014a04c421c8acd303604b454b441d83ba23ba185c6ed0e1a06eca2b42d784b62b3416b899f07c2026c566825b014a0e2c098842d07d2005c18589d70ee627444e5912f07220df44bb89b304d21c4c9c089cd0afe43e409f8fc52c5250fc340910d2f72081c2ee895e87170fa46cc430b8e1a1bb40988439085a0fa401094570daa14b4978912f02520df497289b285af026c1f683e907d61dfc3ba82d70daa123428d88cb14261bb438681bb274d0b5e5f380a50262026c21c842d07d214b489783cd07120ddc87c89b1133a15ec9b3424786ee091a109c953022626f20aec0a504b60fa44e9815d135a08461c4912e82bb029412d89d3159a0fa4c0d89bf06ee44ba052c25b159a026c21d842d07d2008c487882b05ae0294185815d0426148c29388cb0dda1c341c58a1512da06ecb65945715ae095c108438b81362b3412d890f10560b5c052830b02ba084c29188cb0e1a149c0fc84f906921dfc50989f10d764e0420e9a130df1084e0fc83e90046005c57f8b4f228e14741098b21043a33141a28b8f0ba6289c114838b0ef63fd44fd438b95fe26b44fc8a350d821cbcb76805d00be2d3448281d305be357a109caff0bd217745138213112a21d43cc88bf071626b44278a3487171decb6989ae8427084c3bd89fb1442160c35d85a08427287c51a86bf17e508465b7969f29410576108809b05ae0c2c566890f1056164c5a7825b15fe02941f48023002e057436d821b08f6241c1f4809b121e0b5c185825b159a20ac2c98aff169e0294108815d002e008c36d821b08f62d82108cacd07d2026c185890f10560b5c2c99147014a084c10887ef0ef6287c313898682bb2b341f4809b0616096c487882b05ae164c57f9147014a07e41f683eb16420d141c582150ba60574513877b0e4208a45ba898726a626fc11f87eb102e4baa1c5caff0046005c1c5821a88f7075c16f8b6e87172d3c1f4857f16de0b7c5b1430b814a008c00b830b071617945a0438b85ae20ac4878acd01360e2c2918aad10b90e2e18580a503f20b5c415825b0136008c00b9809043a301c2ea8b03144a26ac48d896b172208a419e838b0d86017cb76430b85ae026c21d83ed00460fac2f9888515e20c2ccdb86d116ed0c2e04d85f305ae22142f680a503f220ac27c890f180e1df44d58a13143a1b1c427851d0952201c4fb8a0310c6118423d40a5814a0d5c05282d71056243c12d8acd013610ec011830b0ef61dd42c98aff16ca30bc51c45938b26026a185c0a505ae20ac4878acd01360c2c2c9c5230dae4e24465430b81362b341f4825b15fe0b5c5a7890f0876008c48281d7183a2dbc16cc2d304d9029616b882b121e096c566809b07da0fa41f5830b0b1e164c4228aff169e451c28e86df131a)))) (q (q (ReplayFast.packedGroup 6 0xd143fa823e868b227c6ca8aa1131d0c663a48149014a026c18c84b313a2271c166c5e5097a273410ac3f113890526052809b078e05243a487710632085457884bd096617940e9c9eb036327ec1f88a208293052451c809b03620f1c51a834903a6288435c82cd319a0912166c1491472026c0d88b4f078e28d41a481d314420b3458f84a7140e1ae43718bd7077e255c4e083a305f2038c405809b15fe0a7c2fa8b20859b28d4052809b07e227ecbea88bd1192225c9a3824517ae255c1df89c1059a127c50342cd8dc6038cbc4829b81360fb411185d1144e08ac2048b23092e14d4be7424595fe192c330865b1646289c11593bc83a7091404d83c70362052451c8aff0ba6289c5a78a350692074c14d8b21053e2c7c1e1866132ee1da45eb87190a6a152c4ab89c1140e0e8c17c840901c62262122c09b078e06c40a48a3915fe174c5138a350692074c14d8b21053e2c7c0528b23068a26242a782450b42192c16645a18fea23243f588970b8e1a1c37c454f8836105c48382df24a90d161a48345048a5f6420d841703f230cc33f9254868b0d243f587f5102e232437c83ed07d61a1435a92eb26a62702166c63718361a0214fcaff0452089c513823516450a6e04d85e915fd074e0d8809b078e179c57f41b182922fdc0a480a5013628840d881d30b4106c60a48a21014a06c450b81d3897a27ac1f884b313f506c60a48a390bb228a451080a507da0fac2f985f112de27ac1f889fb09761b3c48f93530362270411486e7073e0be425d891f068e017c2518a0701ba4d7c07e419d8d9e565a0a4c09b07da1df40a4819d03a60a6c5c385a125be65dc2f28a0d0d2e1c6450585f31372259c1bc8345045217c44ee882b0976245c02f854f2b2e269214dc1d30292067405284b3053e0a6c25e8235067a12a41e1866132ee2f5c3b487010e3214d426085f3059a096c1d186c712c627d448a89ef0c4e26da363c3f112d2286c48c8a011376189e1a2822906cb037420482f911310b364b089d913be244c4ed89b513c20d1411486c101ba1ba423082f9073e2cca14dc29f014a1b7c14d429f81360f1c1f683eb0bda1b342ea84c10bca2bc44fb896b123628942549353068a1b9c1148a03137a118406e82f9073e0c7c437849508122e420e9c149033a026c05281d3059a12cc1b2829f15e212f42f2833c853f029421d843309522eb45eb815d0e02130425e829f0baa1794338429f8c960a7c4f2896113b2277c4ed89b50cb61b0423082f907a32ca44f0429f8dbe196c1c783f1132a25a450d891914020a7c4dd438f9322258c4fa891513de26dc14fc6e700be037414f4365897a17cc39489e4867b27b451183f113f90b3604d877d170e16844c99a3313fe17cc04d85a112ce0d1411385d90bca17c45068a0b13ba20ac20484bb0b92245c44f87f52fb5074e0a4819d01361df40e985a1132625342f98967013616845c383ed07d617642f88a0d13ba1b9c41584bb0d9e245c9a980db00be26e414fc2f91ce1074e0a4819d053e17cc0a4819d09660a7c0e985e5097a02942ec82cd13e626544a789df12d2286c2548345044e2804071846108121254260886d12321fc4bed42cd8d7e189c16683f106790b364b0898f059a278219ec99112c627d4166c345044e08142c1969a853f067404d83ed07d62bc44cb8953096612a41d089f714061ba414f8a1d0bda1b344b584c126a60d14113891b137a069c17c8379128a209a14fc0a507e20a6e25e89e483a705240ce80a50046005c00e8021097a074c49685e534120fc4259892e83a705240ce84bd003a10cc05581d3053617cc14f429b92f20a6c479429f8966029414f88f507e2179447e429f897a029414f82df058f1794259898307e225ea14fc017003a213c063425b929e0fc44a441d383ae23a40eb88e30292067425e81d303ae067c47988df01b617cc472805f044e1f120e0c9e10bba25820cec09b0ef60f1c00e843312762bfc5a78215033a07044df871932ee02ac12d898716a2241414dc2df1529096e21d80232fe907060ce809b078e1dec21d802306c61c1c1bc81c1068a0cf459089ad2f2a09c20e0c09b169e0d8c1e3821503822bfc12d829b130e0b1c88e429b8876008c13a827084b7096c17c895507460f1c1f68b23343e206c40e88190ffa20a41e8829b044608ac2e88a2685371f8c0b1829a84b725541d18215078e2bfc325865b0cc2289c591822b343e08463fc829c82eb05d432d8661144e08ac59141758446026c57f83ed0ba2289c115822916462c841e197cf059a14d4160809702ea36141b241c181362bfc1f686e70dd2289c502865b0ba2152c1988768833b026c10a8b4f078e2bfc3bd83c503822dcc5d6854d34665b243258661137e281451392d916464b5c17c870706f208ac108809b078e2bfc5a782150a9a0f14b648a270456071c0728111033a4f4c04b881d0ffa0a7a108c91d068e03743f1881b26a1071e1e281c733ad05761e292e682930574363813101362d3c10a82470ef60f1c052872b029226b412d857f096a12c46d8891d163e06b420a90fc8293026c5a783c704220e3c19e97d7100e1f4c04d877b169e1cac27c8131042a091c0d681490afe15e424f8a9d1b6244042488a048e57164c24f89ad096a281448e81ad01ba2a72363c13101360e3c3bd8439085a) (q (ReplayFast.packedGroup 6 0x3ec4eb86ed014a0fb41f583f1139a1b6c2f4945726a62c844d99a21118a1fc407b93e5122103de04d8aff0bd22c8414f814913a60d3437183e900be5c04121894703f22dc433c99d8811f05244e880a50bca17c40ce81d9139901b607d8149087210b418c806d13ae023c4e589d10bb2273c0e8891101ee24ac0f2852f0a0e68cc4e485f30be22e0c4af89c500be235207bc14900da0c644e885e5139a029407b819d02e9076610a89c681ef052418c806d133e03dc0e641d18bca273405284bb138e0fc426189c4839b27442f289cd014a07440bac9c707e217c44e240f7829201b418c808f13a217944e686bf01f6275c2ec89cf087210b4295814d097612dc97289110be627144d9834112be0dfc32f408f829201b40ba806d02920c6425989c70d8212a44e4819f014a10e4216892b0a62142420e89c708c224448a7847d10ca12f43e489c5082e03da036c319087210b403684b303b214c40ec8021002e10b40f0808f087207340948561077a0e52036c31901f610e41f5843300da0ccc19583b9076e0ecc24f8a19138625642ad86d1093a26c4504837f334101b6036831906ba0f620e8c3e907d6302a036c06d01f62ea451983d506320d7400b801d004207443b2876905aa5e9c31842d5887210cc161c17f2fcd074621d8b430586678c036c09b01f62ea45198319014a10e40118017003a10cc01092e526ce0efc153992902f639b4a58958b02520b6c16a81d100da15dc2ef89e48aef15dc398872f1f1a105c9524577a27244cc396841508f7106c7bb4319813615dc23d85dd06321de407d85a115c5177617381e115f111ee2bb809b02922bfc23d867d16e111ee0a4831901361de44e5847b01f6052431389d68aef026c18c877901f605242bb89d713961774313c57d26cd177604d83190ef205242bb89cb0bba072c47745dd829215dc04d83190ef2272c23dc19f028e05d60eb88ee828f05244a389b30e0e026c3bc89cb12562b2c1b381131036207c3e981470a12271c23d83a905f203ec0a489d701362bfc06d8175161515de04d83190ef2067c07d84390046005c00e8021072a04c42d08b9f15f25be41dc808b03920c744c0894d0252245c1cb92e513720be438383a919fe15dc40d8535161662d4b648661141a08ac4c945a181361de41ca8131033e10e401081cd03c2077c09488e31212237c2d092e511d9168606d83b912060be4383838507520d9c39b881b0a6a2c2cc5a96c90cc223fc11588e8872b0e540ec81e111c10e560118017003a008449981d52df10d161d98e7e863303ec0a489d3146e0ee418c835107b205244e9809b068a168457c43198292274c4d686c30632177449d898b072a0d1449d89ad01f628dc0a489d3033e026c57c81cd03be091c4aa891d25ca0ef41a089bf09f22aba2eec1d512090c660a489d301f628dc1dc8319290624722a7d97704d90c6607d8a370632036c06e89553466281218cc14913a626b40cf890503aa2a7449d40fb8292026c3a480fb173e2ee418c876d13a6153c2d0c1e11209153e04d876d068a0f721efc63b06cd0d1617389048633026c07d8749173e052421c842d002e00844ea8345063207840e681d9011e04a429883bd12790c6604d80fb0e922ee45cf814913aa0c641ef93ce8633026c07d87490292275418c8351173e153c1a28439085a10cc2988581094e5f2c2af454f868a27ec0a489d50632026c07d8749014a2c9c1f894fd14410d1607d814913aa026c3a48bb9068a0f7e1738906868b1d2404d80fb177206ec0a489d506321b7424f8b9f06a20d141ef449f887610e419a83b30e390d160f08906863303ec51a814913aa026c3a48bb9135e0d0c18c85dd145217a451097d5117a225c6ca997113350c664b7831913f603ec4d7814913aa026c3a48bb9173e0d14258896f144228d41a18b9f0bfe5f5411a88c513361fc4d008989124a241a1a2c31913f603ec51a89af0d7a0d0c17b809b0e922ee45cf85d30bce28a459382290dca12d424f86f9123e281c45e80dd0812225c9b287510b950c6607d8a35135e1af41a1814913aa026c3a48bb9173e02941a28a290df222f444b854f12de08a42d085e7164e0c6420b8aef120e172c1ad81df344a19444cd45a192de28d41a186bd0df222fc9b48a210bfe081c25f96e5123d153e04d80fb0e922ee405285e90bea28841f88b26868b03ec04d8749177202942e98344878707841ef434594420fc42ed89ea863303ec51a86bd04524e1a07dd80901360c641a284b313ee02944d584a9097a130450189e512361b7c1a085ed0baa25ac512805f081203ea1a2ca2f0ede284a18cc5f10bca0c645108749014a10e400b801d086627ac1f889fb068a17642f984bb0946285c514896f00e62bbc50385550a7210247bc43198bca026c3b78319141613042f284bd13be005c00e89190bb217cc50d807312d2017c5758f10863317c404d876f0e921b9421c8017003a10cc18c833f068a27c425d84a3122e17cc4ff85550bb2259c03980dd141a017c1a5840904525e1c66c8f79113e1d4c40a4345b012130425989a3068a081c1e14345896612a44f785e5068a0f0e2f98962868b24540118017003a08e402f821d00e63d1420485d913e90cfe4ee84b313b10c6618c835d014a0fc42ec85f313c22584c0489a1040e0cfc11480a507e2) (ReplayFast.packedGroup 6 0x23aa246c19b11dd0c2e0cd88ef01ae1ddc481830b12110ed63bf890485c7272429c89d685bb1a244b8419b81ae066c47a86d505ba005c011801d00420b8c28d96f9076a0c8c5a243b581ae066c47a86d505ba026c1ec832106ba2cac482877312110b8e1f483eb09190b7606b80a504d60ed436a8b2b12121a14219890305c60b74052826b01ae0ed436a8b2b0b96026c00b83ed00460fac3b989050dd6179425186490d6613c4be9819d0cbe4452342c5cb11f519765e68a128ba71b2c59545cb833623d406b850987d20fac28d865c883b10ec21683ed08660cd4a518158876b066c47a42438daa090a168c6d51655090e1f483eb0a4e12320efd3471059066e35e80d703360e54481864b01ae1c3437683ed07d606ec32d86b311fe1b4c36586d711fa241440088ea8337242448184750d0e23ec05286bd01ae0fb41f486bf120a0d340cd86d30c6a16fc2f385d303f223cc47f841d045222f446288970fe2090c20b805f0b96237c328835b03be688c474419b88ea1a1c47d80a511fa06640cd88e905a236542ed88fe85a3066c47484750d7e241435e88fd113e225c3fa88bd3402127c47388df05ba67e20cdc4750d7e241435e86bb04720b441da8aa30a1223ac34288df2dca066cac146bf814a179425e81988d0f029404d8773120a240c2f285f10331197e343865e8d7b11d447289030bd202942fa81988d131a2429e89408d1314d429c80ed12c91a1e29a853901da23da342c8e511d6081c47e465f8a7a238a32cc3ed045d03b61f580ed093918ee44380a68c6f0fa49019201082a47fa0a4c14900da275207dc06d01f628e2318c1692791189e29d8a0889d307e461942cd89d20b322eec4172d4916863668b788b1700b4bae45898d765d4a2bbc1411cf50c36364830c8a3b0a1466a434186820c32284c35b0e05141e376901e8a07112cc02434f869e5f7a255c03107f1127e1a789a8892f06fc592447d86ba4dda20ec6bb344108ce119858a876f110cb42439587724d121c9c76b199501b638f806c87170054abc434385fa58ba18cc41532650c2620a958885ef00b4bb242d58c0e5dda166c6a90e150a7e8e485888537188ccc44245884666aa022c19f0089085613f8a92838f0f94c774113828661fa06bc90700db071c036408f8342044c86f406d81f628cc047806d07720f6c06b808f00da0d6c1a8891b13565b4c45f93690cb20e4c4c29747120507660be80c683a310ec01181cc81af035c51641cd85b609b20e3c1c7011e01b41ee41c79752023a06bc0d70966023c1ae86eb00da03ec0528b0107b60cac1dc94570d9a12f419e419d973225a44ae820912b5066647e88f307e223d207bc79913e1035e047835d00da03ec06b80f71465035e047806d01f6026c21c842d0866035c0cc8a19061212dc256852b13fa155428190ff0ada458a0ccc35d26ee0b9c2f888f281af104c047835d00da179407d80a501ae12ec19e80f787720f6a06bc08f00da06ec37580fb01ae104c2f281bb0dd602941f686970d9e0cf4734933681af2c04a2b408f81f6052405283ed07d6275c047899f01ae27442f285d903a227344e78911068203dc1f889c70d9e4d4c2f989b312be0dfc114868881ef052406b80f7087210b44e284b70a56073207bc0d70292274425989c7059a029206bc09b029201b407d89d7011e267c36189d306861de44e580d726ce26cc1bf80f7163e051c052417582da437a0a3d131082a44ca07bc4a70b02272427c84b1138e0c34ba98863100d035e0a4809b13a61de44e5808f133e0d0c36182f701f6275c29a854b0a9a27244a380e301ee26cc1bf80d71222051c58f8199105a05d20ccc14913a60d0c3ca886882eb12c44e341478292274c17b834301ee26cc0a3886f118e5b4a0a3c14913a6038c371809b15fe03ec4eb84970812273cb80865b053503de071814913a61b8c04d8aff01f6275c1f683eb0e324d4c1df99770c96196c5918a27075a08ac3f2831f113621bc9de882d139a1b644e340d7829203ec4eb809b13a61de44e5854b139215344a380e30a6a023c4cf8343096a219c4e3408f81f605244eb86ed01360fb41f582ff011e274c35b8779139603dc495817528ae4d4c38089b3159606744e480d70a6a15344a3814706ce038c0d0881b122221ac25a882d138d035e0a483eb07da03ec4eb817526a626cc17c806d011e274c35b809b0ef2272c07b82470dc62bfc0ec894716e20f140e381970c96198432d81991222025c5918a2701ae0d3c1d3822b265d07661f583ed01f605244eb817526a601b404789d30d6e026c3bc89cb01ee24ac21c842d02b6051c0d08911096a14c42c0419d87d60fb407d814913ae05d49a9808f13a61adc04d8779139603dc4959a330956251c0a381a1122105d60a4806d011e274c35b809b0ef2272c07b892b01f6275c0528439085a1a5c36e86db02ba271c29889cd128e14241f88b1f094e16044e48535165d03de0a4809b01f6275c0ba89c701ee2c7c25389c9033a1a5c36d815d139a251c071814913a6026c57f80fb13ae17d4590834d0df2219c45e8535112e09143b1419d93a62c7c25389c90dc62bfc17f86ed07da0faca2b93530e0226cc17c8b930bea176c4e68b21144e160c1a688812f7d03de0a4817501ee271a0bac3e907d614741c540f78292274c04d8aff05fe))) (q (ReplayFast.packedGroup 6 0x9ac35986c305921c4c2f986350c7208741c0819d2266105490742c983321af436586eb038210ec21c842d07da0fac21980210d66528c389812d12720b2420a90e9229e04f489846c38dd61b2c1f683eb0d661c4c57983dc8d7b066407d8a5f0291197e06b843b085a0d5c5af86f52a92032232cc77706790f6632385e50c890c36c04819885935294899420986de05520ccc20901ae026c1648b1d0a1207840cc82e107b9066610482c90332026c28480d7163a078421d843307ba0b3caf59891053d0b260cc820901f618d41f082c90afe066410480fb0da618d421d830b061a4e0438980d7291a6862186c20901f60b242918021033218d4369830b0bd24e04389968f0136070406b842d05ce0b7c33e952b174a0c6c1ec865b061a15fc8bb841508363df40228f3487b3005c00e93e500e50c6e49f893b0eea24aa186cab701ad0b26104809b01ae0b5c173820901360b5c06b83d907ba076c266419984120b240cc83c28593082406b843b086619640f0831b0c060c3416486728cb3082406b865903b6197606b809b2eaa142232cc4cd04120f6604d83d90a13197451943d981ae10e41f5843305ce0f740e4855b093a0c9c19983d887870b5c04d4199833214241e14627963a026a29cc5391432189c4ac45398cb2253429c894a8cb314f42a089fe8a9f288c5008541129d0fc61f889ee8787082407d41998382174c104833d0332035c1e18ad105ce026c3b9819b01ed0f0e3ba809a861b180c32c85f884131af418682090a9e180c06b81490cbe0ee417083c28d7f1f1cc5546bd8412153c1d1465f82920d64301465b8cb6105c20a8f848cb73dec20d929c8ba71b7c0e045898c92026a17fc3ed07d60bfa2a7c30d0412070413582d10dbd0c36186826b0b95123696f826c87a30b2c13643a395f2026a186c06d145e082606b81bb061a0ee4173806d0412172c51a83a31cfe26ba1d1c0d70376172c045843b00460e7c38c854e873f035c045806d13122b9c9cc937f12dd0826186806d01ae0b9c1dc831d01160e7c4c4891f146a288440488bf26d20e8c4d782092e590e8e06b808b05ce10ec011834504e10e7e06b830d01160e1e21d80232d9609b2186c1bb0382035c1cf81492d962cac16885cb25e21ad436b825b03322b441a483a3070e0c344d189f313220f4449781a3091a25ec16f86390d02192c32d89f5045663349de448da76e4b721e8c951116e25ea186c1c1070e0d2435a83f10b121be445f936906190e1e36b848d07e2268c1c3838907a225ea246c589070e0e244c183d192a224bc1f88934873f06ec1cf85cb02910e7e1cf81c1037627341f883d1138d0e7e0dd81c1073e123404d8b4f0b971b4c595448d8376282c1f889f107a30b440a4439f8376026c5a7877f16561b543698198814302841364235837612320e0c9e5037608d40e0839f07a212362e9814887a3070411a89c513ba197c4f3439f938a27744f68777013508d60e080d7046a07441cf83b9063a27940dd8b2b0daa1b2c267439f83a208d40e089dd07da0fac4f689e50376026c3b989e70dd617cc1ae85e50d9617643598713273626d44ef89610046005c4d0821d040e27844f680d70046005c00e8021279a56ecd03898f2f720df4328921486eb0254d0c41d183a2035a0e6c2cf0399074616781d101ad07060e089e4867f1c1c1cf93d2846b01b44f541c18382258419f89e7069a035c04d806d13d612344ef86b90df223143f88375046a18e434085ff0cb627b43ba8925138908d64f3896113be25e4d00898f046a17fa1bac0d705a60b7c4c7934b12f10cfe4b080d7037615841f683eb0dd613042f284a9067e01b448989df13b61b144f5834b01ba1ba423086cb16561acc4f687010e2626d417c83ab063627141ba82d305be263c4bc82270f7e4baa1bac06d13d61bac0dd83ed07d61b2c3598713136a0f4431c897906ea44721e8c06d13d61bac0dd83ed07d61b2c3598713136a0be438085e513be1a0432585d907a10c6e18d80d6838307042f989e68383035c172806d13d612344ef81c1033627120e0c6b900da27ac04d82390382035c17281bb06921dd437c89ed117a22fcb658b2b112e4da44c786d7045626849de92dd0c9625e431c8680891b035c0dd86d301362cac4f68775138a0c6e173819b83c20f720ccc31b13f1035e481819b0b96066447a89030376035c36a8b2b091a2b3c04d45cb89661afa18dc9e707e2287a0ccc475014a0c6c0cd85cb09821af40cc45cb8636066c2e584a90d861af423a848d014a026c47e833d07e21dd44f346c38336035c1f5870d27591af6246809b148e240c5d880d68b970c6c23a890303361afc265431b891a066c25e84a7097e0c6c1a3834912390c6e06b831b0b961b4c47e45cb891a240c04d85cb0eea179c50f45cb920606ec06b8b2b0bce288a2c4c6d30dae269a18dc9030376035c18d89050b12172c5954589813612343ba890886372414362848d1206026c0cd80d70df222fc463936927421e5c96e8fdb079a0e2418d893112a225f218dc90301ae162418d84f9272e2432344c4091ee90bfe17f86d70d651a1e1c389748d0b1c34ad0465f8efe026a0cdc19b01350e961d2839f13850ed6b7e827086170fb41f486350b7d066e0cd830b11de0ed447d464992e62742185c0d70d960c2c47d45cb8dae) (q (ReplayFast.packedGroup 6 0xb4cd0c40898dd61b2ca2b406b81ae10ec01181e12e8e09b416783dc803b005c00e86ed0e1a0bfc01180ed011217bc10f80d700d6023c216823502fa4474cae80c733aa02540a58b9d2cae08b211ac0d70876008c1e8422d95d226cc343899c83831094cae4089803a1bb438682ff011e33140e0808908760fb40118aad091a17ea0e0c3ed07d2211a044c387003b023c376870d05fe03b406b843b087210b4011801d037617d42f396cb05be0b4404483e1038214b2044c0d7002e0224bab42238386249c1bb899c83870e241b98928803b023c556808f01da035c00e81c300d61bb438682ff01ae10ec1f68023002e1cfc1f086d50da617ecbab92df011209cc7dd824725c9070e047801d02fa1c3406b81d90186070c0e48395266e50ac1f041c381ae023c0ec809b0c9215fc1f0401d811e03b421283e10136035c16d864908660b1400e92f1015615fc14080c08383091ca50408f885a023c33f826b0b965672047c0ed01ae10ec21681c10bc601ac2f785f50bee190c11a808f097e088a047c6ed01361c34a2b86b507da10ec219842d29460bfc0e1822d06460cec1ac87652d7e1924338854d048e15f41348939048624744df808f12a9090e37c88c70f2e246c4d58aa512a508b6143843b0866099ccea822c846b09d411c862306420cb45308e8b19be099c1488d731a61088e06b809b0c920ee418e41c188760fb401183eb038216b431e8b7683830704376870d05fe067431c8b151439070e31c80d7011221340ac81d50d0a16220e0c6ed0e1a0bfc5c09108837b21cc3c241479e12444c6c3910f1b063efc9b1831881fb1094076c2230332051c0e080d7048603b42be84c10966072c254838101fa179412d833d0a9e15041f840fd8382066425981470afa0e0466e843b0866174c2ea85ed0cda28cc48d896b0e9e017c78d40ed83321b2c375826b28ae1c4c0e08243037a33743808147033e035c11a80ed1006076c0e4939b177503de2b2915881db07041c08cdd037a051c0cc80d70be617942ec80ed039214e4251825b067a14f407b40ed81da0794257853881db067c06b81c301da094448b89ff137228344b38a1900be0d2c37480dd01fa0be41d5822926bd09462b482dd05c61ddc4908a091456017c34442358332070406b8439086613c42ad84a30392200c2f282348487066400b801d048601cc2f985ed04a20ad40cc42518332005c00e824300e617cc21d84330bc219b406b8147017e02cc36586eb04d6515c389802307d6094404d88032a8e5242121c109028d088e0cc81b10d9609ac59541bd833206c436581470382035c00b801d03aa073c0eb809b037a17b42f2807310061afc59541bd8136051c06b81d7037a073c0ea819903621b2c0e08439002e0074219822300e61afc595855b070214e4251823581ee196456842238136066436581c1087210cc2f9880316560cacb5f855709461b7a0d8c149087200840a380d703aa072409481e100da03ec4ab8a17127a10e4216852f03320fb41f58bb5036227ec9a993951381051e0cc80d700da051c07d814908fa0b9c5174147828e066406b843b00460d54111835d1745088e0a3835503321b2c21d842d0446090c38682350c8618d4293873c8487066404d8223057217cc2ec824285730ae40cc42438446008c0a38355002e086c0e081990d960c3437580d707da0fac2fe81bb0d661c4c1218ad105920e9416384a90a46160429a86c713e6258c1c7820505a618da121c243028d088e0a38355061a026c0cc81c1002e00742f685e50baa01cc1b288030966088a1b2c6cb1656293c55642238dfe026c40184a9087210cc04d88030a4616042af96fd0a6a1b2c375874107c21aac32f81550312063c19c822306ca24444e489c7133e257c4bb80dd0d92080c02f871086cb0e944b589bd1406289448d834b06c90d5604d819901ae5d1c1ec83550c7a17941f08aad0a46200a1ecc09b09662aac293870d272e200a1aac1990d9609ac59582c912a2174a186c199038212ec186835507b218f431c86de87b3035c07d814905b611f20d8c19903821b2c36681b086ab0c340cc843b085a0d5436586cd0c8d0d561aa830d03320d840a381c1087610b426084af07b209ac21c843316560f6cbe583dd0aaa107429c936d070332bc20a841b1ef10d5618681990976026c0a486cb0982293c59582c90bca200a186c199028e0c341c08199097601b437581c107da0fac13583550d66168436581b08c6b066437581c1029208d417f85a10dbd0e0637580d707da0fac0449a1905b609ac0a486cb0d650c360cc84bb00da070406b86ab0d2e0c345958149036211f41aa82db0b410c360cc84c10976026c06b80fb308a0b242f285a12e8e200a164c09b0382035c19e80f70eee1b7cbaa8ad0828f09ac0a342b990060ad625985d2828f066435e86cb16560b2418680d708760fb4219814706ba0f74d1282e705c25d1c1ed86730b420cc4c104147804210e435e81990dd61b2c1f683eb0d661c4c0968b2b0592026c0e08017003a051c4018939098212cc2e98bf5056a17b403942b581ae10b40ec952b312a45da0a3c6bd0592066437586cb07da0fac3598713061a070406b843b0046005c00e85f3028e383416f81d90d0201cc15a827305725862164c1990d7a1b2c18686eb03820fb4011801707d6) (ReplayFast.packedGroup 6 0x4d74c2096e12f36216442888550452165c2c8887310761e84a7596e30b1646e4230834b01ba08fc3f58897268e1e6c446882d0e961c84872431b8fb221ac2494213883200b4109423380760a3c12b8d9f2c9e16c410d980904650b5e31190fb05ae43e4187c41930825b84b45935d2f36160c362885504521e84b4d834b0b150ad6225828f2a92095cc2b85b10c2a0ad2186c48b007a0c2e2db8ce28603131c2f884c885ff005c71382fba3a615a48ec42e7808e10641f294bb2f36610442982390b1e5a22172c72d0f010b8ea53894285bb166cc20422384465e6a16cd90530810b5e01690f885a300a40168fec859308f444e42c788b20b162b7912c853b00b414e42b9a1f6188c14e42b5a6f2086214ec4192d165e6cc2096e126ba214442a86c50b0620ec3d0859f2dc6162c44a80dd06966402119c2330bf5077e20c968b30825b849ae885110aa1b142c1883b0f42167cb71858b111e03740ef4269828a52ba133c0170c22114c2238e452b01090e00b803d0c36111415884530485096e021802b18590946c239840848f0a241db4243887e08d6222803d083e539c97087172bd5072626781c9099908b605887b0844708e4109d8d9308107962d8835283b71814c3c41d5856e43ea0e9c0b533d23cea0e8c44f04c9073617d82fd0f1506960b6813b25dd068e0d281ab034e068c54f41c98db211b20e1c26f03830dbca7341bb88ea5e3a002c04d0f9e0014aec41b1acde477a0cec4ed301d066e3ff829c8333005ca4f99af0ecd05261a389451165051e2768ab4825b36b413940fd84f2447207dc13f04fa0212076c4192685035ebba972a814b050441c409b8de2131200bc017014900760268e62802f005c00e8148812b158cce8408fadba59c4207408b94e61162036c02d345901ae13c8f2680472144b454021809a151200ec06d003a005c0108a35096e005c0d84021802e00743798199004217d425c896f123e008c2f38a210d0622fc9b48593002e25bc51086b9069a26bc103830e8047007424386f3002e008cbe489af00420fb41f5809b173e4d4c1cf40218de60084011c01d096612c40cc401d81ae07440cd801c8043005c1d1401d803a005c01083a2803b007406b843b004607349eb4021803a005c06b808b05ce01b401085e50be2074a010c06d002e10ec2168199146a17d42f386470d0219844b789fb133626242749384803b03ec00bc0ed003a01ac00b808f0135005e00b80d703aa07441ee401781fa0084035801d01da035c21c842d002e026c28488032e8e12dc04a852d0dc224e207ec0ed0be203f4010806b003a035c216801701360b5cba382e706e903f607e802100d6007404d865d05ad03f607685f1004201ac00e80fd013609ac361880281fb01ac00e850901350086010842d002e025414483e101da035c01080b9085a005c04a80bd015e01ac00e8413087610e42198fbb096e12842aa809b025a142429c85db0c721a0433b829524be3d6c92c8c9f21550086010806b1f7603f4035801d01da035c21d8439085a0fb40118017086612dc2508555028e07249cd8539013614240dd85f50bce0b9c10e995d0c72528c0ce8e24828f01ac00e83c2804301ac00e80ed01ae026c01081db09860b5a010c09b00d6007407684390046005c2198021025a156c09481e5028e14242fb85eb095a14e49cd821d222a0ef42a8414781da03f4035801d025a079404d80d70046005c2fa85e705ce657406186230c722d2c10d8aa3033a051c888412d8136035c0e4808f900617c416b40899fde4124cd8903680d701ac676809b00d603b425e80890dae007406b842d06a22c744a882df0c720c5ca1f81c0811301ac076801727360074011809b097a2c743ea85e70bea086a035c0ed003a035c21c843300d6075c29184a7011216042af843b00460ed2044c523109901ae07684bf003a01ac044808f0e2612c449789271256242c36481c306824da445f84bd12760c6c37b408f811e026a050d0e3223a04f4892408f81da12c404487130e021a5c047806b0ac2007406b822d014212f411a82230426072c096912121ea438cce8813720ce449439c817c825b035c16f82e5198a0c2c096422d81ae448c11682df014108b611691328447088c4e9899f1366244435d837d06ce5f741a0422384462afc1218775136223344904243935a26fc36483de842725544a3877512b1028625e8b1c8113023c06b80a1011206ec1218da71af6019c0e58212848706ec49c4089814201ac00e80ed01ae022404d8b1d01fa17d42f3812d0c720b7c0ec857f272d08d64fe89f90eea271a096c023002e0874116819d2215028604d8301011201ac00e80d70876008c58e80a105be0b62050c01d060202240358b1d011e03b405095451765028613486390485023e035801d01da035c21c8021309204b40948713039602240478269014208d4144809b163a090e34085db2f7108d600e80d7343218e431340a18112035c16f8626811f10b400b809508726124010812d0e26022406b81290396056c0358561003a10ec011809b163a023c11a80a1018908d634a86ef003a035c21d843305a60b9433b8cc5061606747158e131c36674415b8d60811f01ac00e809b08726124010812d0e26022458e831b01ae04a40e59457085a005c04a80d70876008c370826d0e76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cb400a989d25ca19bc2e09825107a20c4c0a90f8841343d418d822d042643ec18e820886a300ac02383e5070108261a8803d088a19f4325802b008e10641f2837300f60dd413c8281265a58a4104873506fa0e1c1c0c851039a0e021c3c0672d7237e420f94e70e262f921c0c85106aa20ec373982486fb005c0e895d325c908260338df70412539a1bac64b0832019c6f291cb1bce378c1aa98f886e70d4401e84450cfa00ac02384192112420c39a827906e6214c42a88210f42019414082a7265a58a411c8363026263dc17543739aba019cb5c99c921150d46015841906a20b7484243518c9610641a8802b08320b721b3c6ef32910d96c01801108a602c433e87b1012210c4b8a431b845a084c01590fb008e10641f2836509f20c741b3831b1e4e116cc2896b12f364d74429885110aa07f411d823d0dce4bb441d87a12dc6018c06e837300f65b0cb2281c7039a1e2c14c8467022a14fc38284e486e758848424367883209e4c579621238d0d96116821321f6106418e83670636116cc28935d0dce524c1b24367883209e418d845b26ba1b9c1b2d1cb1bc60d1c841431b883237fc700825b211d08b6116910285ff20ec3d082fbadc6018c20f94c085b360942e097fe857320f44448842845b0ae410990f521f6106403382d905f608b427d9571005610648e3827705fe4f72116c22d1f790bee308867f08a6656cb8a85cd04cd0b661168213005643d487d841905b20becc30841905f613ec02e80c10cfe09d413b83190b5e471a17dc05d01820a0c33f802b08325c6418c858f0b5e0fe47f642d9a1ea19fc15c822d042643ec023841903aa3fbc16c941b2b1a1e9411c883b304a5b8c2e082fb16d2475a17dc02b28361ea43d0806301ba20cc9ee84f927960fe48fd859d0ad257da16cc27723990ae688182b921ea19fc116821321f6106416c864b0c220c6c13a836705f60d941b983750ac629e427d91d286eb3fcc27d91d086e700ac20c93dd08b2342c68483551fe50d9620c844f2b621e94428836486cf1064cad85c1304a20f441f87a710aa0d96a0d84591fe615bc7fd431b8c9600ac20c805d0636030417d971906ca163c1fc83519bd637a48e8835506a211621b2c6110cfe00ac02384190c824f14ad895930f3a019411c82ed0d0a19a218dd95b0b82609441e87a706350d4658991d886371b84a338fbc85b308b410990f521f6017416c80c1050619fc01584192e320c642c783f91fda5c943d39a1b28cd0c66015979b14b2081454442fb9f4613ec84242d9845a43d487d81d51fde47cc6ff8e010632475a116c22d2c420b62116c2d92206005c87a867f051e1124109802b21f6106403383651c5255943088e270da61ce42c785a31caa08b422c832b05f610641fc8cd1105e08e418d95b10cd60d42195d08b0ad24242116c28f2aca163c3088e290cfe10640338853065620c41fc822c86cb43d4147867f042643ec20c831d06ca116c03d802b008e10641f2885310a2215441892ed107607343d092f52c8a6094b71806504560eb407186e7047a0c7c40a886f113e0d9c326880d08ce14fc2494367a3ae22341fc43658832421422d8047005607e420c885310aa29cc41887a106ae0fe40328205040e2f621aec53b2dc50d1e03d802b08320f94429885125da20ec97a9645304a5b8cbcd82970c9a0a64071823d10225fac1a3435580f600ac023841907ca214c428885525da20ec3d092f52c8a6094b71806504560eb4071823d0fc620543ec889f0b8e1614408970309b205ca195c017008e106442888552b620c6c3d08435089e199c386806504720d42116cded045a421216cd0fb21ea084c01580470832019c9ae94bb2f3617044288855047208ec11e87a100c60cac33e82d906a637f48f899c9083e5dac30084b330be31e21a9c28f076d0b6633e864b083220ecb7180dd25da08e42e082d923aa0a3c225995b1c52184484292f5063656c414a870d089e0d4699b82ea86571064a5d885110765b8c02388550f42018c06e92ed10a64d7437383e506565434ab8908d1bf647c48fc807b25ea591432682992e0620441a3c7e309b26632195c4192976214441d96e3008e21543d0806301ba4bb4429935d0dce5e6c1f2950d068e0cac1a8844b0cfe56742c798411bd2421403d92f50c9a0a644089703063e1354c6f43519bf6423407c92f52c8a68bc3e04347a3a247c4c208341889661a2195c2d923ad0c76a8690f48427084c87a94f921e50c6e02392ed10764c2c991982485af4d7411584192f3659dc1a58ad285a30c6c0b942b9aae243d2109c2b904263fb48d68de91bd643d487d841908b6214442a92ed0f425ba4b6b908503aa475a15cc21305a243d487d804708320ae418e82b709f63e8c7fb8d0b1a1201ec22d935d30825b84bcd96c3345a0b5c42985c50b86165c14c834b08ca03640e384e12ce50c76109831d057243d487d832b12010cf6b06868c86575d24b6b8ff88573084c16882b886330c64190c56f23f50c7610982d121ea43ec023841900ce37847f4988d09f646d40ea867f236e656c2e085cd304a023c133883d23661e9c41894670a0a0fda109c21321f10b5e023841907ca52ec9ae979b2cee214c114834b001e08fc2c387bd0fd9084e87a82d704ae084c87d42d785ae43ec8da91ad005a377c6ee84192976) (q (ReplayFast.packedGroup 6 0x5aac207c85310a220c441d83f929b6103a2f9c0010be63f2a2d0c44f09e216821b2c28f06c917ce2f99655228517ce33f968b082a188c42988310be63d242fbc02d061d17d6016841510a6214442a883110761e84a3883f92dc6609c2ce86248be700cc2f8c3f90bdf163c2f245edab62113c81745eb8286399a2f2c44b0c2e4c522f1c5cd2db5176e15d826c8bb355cc88f45d388ea03c4ca245cb8f6e044a2d0c44f2e2a4c4421f459f8aea4a2a2cbd02d1dc2107c20c8a768a1f12d42528a7c800300047e081adacaa447a000c0910a1e06b40008fc08aa33e9402699b52b62113c804400180025a2c01985508047114cb8a80e68003109433c806700465b9c42884250cf2184420a80670b2e00046c480e720ca66d4ad8844f2229165e2a896e68047184420a8e2301ce427402699b52472113cad8802281cf00d405680e68b0f3b542afc02d06f91546225841510a620c465f450f8a1e00cc884450f835a0244884912522563f0420a96e710a620c41fc859507ee214441d92ed07ca363c6c58cb920ce01ec02699b500924bd4b7f99232de513962ba912c873f477c89641ad835a00b40198f08835b44942728f0b082a0244b73885310620fdc23a83f90b1e21543d088511076216443988790ae25e6c9ae99c52dc608f437380f101e6123c1cf844b1b16590c30b82890c86191c190871f225a14d42878867035a1e221cfd35d0dce0244b738851107621543d0885310623454b21911d02860e7a272c37d1e110e9603e92e886fb188c18743218b020c02070c0e10f150916a3f82448413113c2724091812243ea0e9d6d7211d024687a82092dae43d410481d306fa55cc1d2809122ea157c2c381590dc20c842509106864319f48e591f50e5e2d4a10ec2772271084e2118263007216dcbc797e30439082687a81d329f215440e98209042643cc01796bb04f61eb44538597096e0c845964597a2ea47ccc6d9493239515460e98551041112862b78df48427024487a81d3042653e47f442138122074c10495731fee3fe48ba8ff3094255cc1098ff685a3181c026807b07ca116c1f896c324e2214c4288299038e4bb441d84d52c8a103407182d0841343d410481d301223b4c79d80790b2e3ce430394f91e5a00bc25b96bb04f63cdc3d28b2d280a1104242999b0ac2533a2cbd0f52ae2074a2c9c44f0a1116460ad82952a39162e4538589b05e14aa2c3c02f21e51616a5485088abf074c1048f070aa355cc8814017802e29ea2a7c0171591151600b8dc08a2b005c28a4541802e341212fc01704bd14f600b95d68a73005cb1c452f802e5842284c017286d141600b95d289fb005c9fe44f1802e1c3a274c0172d7908c600b823089cb005cb1844e1802e57b2262c017261d12e600b9318887f005c21f4025802e009225bc60700f200bc13d96bb280a1e943d384fd333512c621185b704ba12b4c1b978f2fc657c2256c42325e512a6428979089433fec23ed47b114660c20e9c1d3074a11f487a448d8c025484338447dae9243e2236c27d223910e610a82e88867095401b886107da006c45c947e885b617c8fa43eb90a65a2a1d2c0911f79074e10483a503a63cccaa591d483a70e9410483eb085a5b5c20a820903a613ea216d1032a963cba1f5c3a501223fdc10480912a963b4a1d2d0f907d602441048fbd21e61054bc583a487db098cb2043eba1f202447de91ab15fa10541efd861076b09dc88e4267802e19e4308844704be099c70586990b9a5c7c2c643a59e6209dc660438f802e389a1bac26308710a1630b956081230dd4048820908925894783409186ea02448ba838e812343ec1ba844907be0df401a8091076a0a141d2437587be0dd4a9390f4876b0fac881437586ea0f7c1be8d3b07690dd61ef837d076a0dd41f690fa831f063c68743ed806a4ea41f6804d00ce10b46f691c723aa475c39a82630502604cb128155086610ee2098439a60e01c403a8841337510ce218845b2d86214c14a93d528a6636c13c91ac885b00d49d49103082a0134b128431149a43cc20ecadf2a090fc6bbe845a87db01348e891f1082a62bcb6191b3052a0f0ec709624876b46f41da83eb06ea46ec1e191c2876b47041f5837d223a470c39a83b487d70df401a83df2af10fa62c78b6687bf43d405d837c87b35a2caca885087a300ccc2043a5874a43e4c5790f287871054026968b2d86214c14a8831263651548d543b5a37a46ec20a91c508b6181cc57885323564f5412e8a6a875721449769636874b105487c437586ea418a04ac16d01290e8e26c839fa25a60c4398856f2f510e1eb3f968a86eb54341ba4381857608d21bac38f070e45d41c08375070e0e3c01e9819073e3adc9949339026209d401e806708460e8c39a8ab109a637e4b0b43a39bce585a1cfcdf7072b019cb0b438f84123cba1c3c3810c4605f487c438186ea0e0401e957922050e061be8cb91c5e47521bec2091e0d0dd610480ad1e0d0dc615884530152504400d88d70c3a09cc02b867d25b609941b882f10e32063499b431d8c2e345a18dc0170c22112c12f867908a6389c1338e0b0b9a67dc9d28e6a85b3107ca6c422d90a220ec16c421384f609e47f54209841208b410990fb083236e47de4209a1ea0c6c10490fb042608b4b10831c86e71cbcbcf94ba863b19f41409533054e) (ReplayFast.packedGroup 6 0x6c0fa81228c4310549678458846b081c0488621046a11149b884232ed641c4150c035015a01441504235846a293485d80b52499188601a909d015a0144717921b088a108c9b8976b054351b403785d70bd212945458a77081229fa11ac03500ce3b0c86a80ad00a238bc943844508464dc4bb5863b28da01bc22885e9096a4b1c2b58a828463056c46142078122019c103865d0ae208d4026866d0d023c643108445007a1af4150864b08ba398c42993d50d561ae46699137050208c4a9342a1812e013404880670d7e050c15084450a0a00f420f976b08ea58d467486911eb50a8601e844519de0a847af46bf888a01347b285051cc644da35ec03d088a01345b58f2102aa58a2310c0910ae2188422e885327aa1ae47b046219ea63dc433e82811ec209e439a86208d6b3854b1997808c430f845f642a18502549c20f94e704625dac27b845528e908c6279841f29ce18841b7826f04e20a8415182d30596007c00d829f025e1bfc0c482308d0315c47a18f4d22161cd435a8f4f0c0e1174429887927aa1a0235ac04d16d63c7c79f803d088a3324348c61d05020a9c0e1466d8ae23714429887927aa0e0488b910d0cda181c88587350d03236c20386288cdb0e040268419336a019c88c8d89339244521c0cdc510a24bb497a883b304a08ac37384192dc621543d0885310f259ec0b18167009a66d403d857107ca00acb8895d5039a08f40d095f2846b024432e8571040e0e043368681046a117442993d50d221ad477986b984f2637235ad3d5056e1aae07e98dd22391a4677782b71e7d1a0e1588366846b019c3418eeb0c3a111422982348d0f1cd4a1246839ebe5434780423585765ecc11a440b8dce1ba42054235846a1422340cef52a1a3d4a336c091040e197478c83818ae2019c6e2885310a221e441d98250b8219b4340868307021a4415b841f2ed61a1c8344691aa1a41dc6ad99c9083e41ccbb5907908ea37521c0c03d088a0e0420f84030b1e03f4b584381807a11148958d9120ce186c22983810a111a0e88f8683056e41aa344d50d20d51a0e341867d05020a9cbff932d2aaa19ba341d50d21811a0688486810d060adc832468788ea236a341c06720ca44646c482428d03543484b466d808e10646e288550f42216c3f08571222e00ac03282392252451c83a82b7016245bc99c867d05624ec409897a305e11976048865d22263c548b2866ba976199e20c804d336a00ac03d83e510a22154976883b039a1e8497a80492f0a6094b7197110dce08ac11e8815113e21c4249869108ce666c2e3465da24a543483842dd8f4263aa103c091082a0b742b896e710a6214441892ed1076081c03d804d336a35bc97a80492dfe5bcc0b3822b0dce18d478498151e31081e04882dd040e19741ab46619dfe197e15b8f988cbb5b9c4298831302a1966a8690748c930adc83a4639882a011c01699c5304a01949a483f886af543483242dd8122081c20a82dd009a66d41ab86388c7b4f240d4973a8c7310547a48e1d1c4200b42f9c04d08b62144b6192ed05ae591216ec4150be600cca8682dd21a918de96682b721a917cea86909c840f105410385712dce214c428883125da20ec2f9862700f60134cda8d6f25ea0124b7f96f302ce08ac3738f090c6b0f9401699c528e20734af480fe8c4f05f483245f3adce214441d92ed10a620c40be841507ca17f401998150b2a0fdc856807b009a66d497a80492dfe5bcc0e6882d0dce08ac980886d09ae226c40885ed8c1e171a103d205082a081c02699b506af5a2c42985f5106260547c6420782fa293486a4001800217cc103809106ae55cc9b68fc48b0f004cb2f437d884a0df21abd6e7082a19fc13180b526da10941ab803306fb103c0268f9e86af4db47df4207800217cc1be8091040e0d5c76786110cfe10640238dc510a2215441d87a1304a3efc2e0802b32b6019411c8b691f5666d42f643579d9e19fc20c80471b8a214442a92ed10761e84c128fbf0b8200ac032823916d240cc15b80c11f564bd414a91ae840f02442f996e700020df42b885870bfa18d4767803310aa1e8420a867f008e022c3138065097a177c103995b06ad18d604896e710a620c420a803307ee17f42ca885110764bb41f28635196232d477382b71d9a01ec02699b525ea0124b7f96f32602193426b88108c6b0244b7388531062105401983f708ee17f42ce88550f42214441d885910e619fc2b880470116189cc12982700ca1bcc25e80f501e608ec1038635056e0d5e060835714c518d637393bd1a8e417c44f8b29102a1c8c3a683c90f05189e42a87a1008e00b4acf840e8bfb1054b73803330710df614780910cfe5954a86837d0bfa3c3a312d8311ee517f6225857107ca10640238dc510a6214442a92ed10761e84c1296e30dce443401599c500ca03d4079823b20d601ec6b799b52f0a07340d088151ad221c426a849286fb112c1f284152dce214c428883125da20ec1be8f0900660fe41fb858f0b2a190c3028eeb00f60134cda80492dfe5bcc0e688110dce135c980437dadce21543d088511076214c41884150ae20f940338047005a0df404594712dc601941fc86eb0df611d42478239040a07f42c795b3081e032c25e897f001d17ce00080910be64db4803867f2ae640b40198415016a3ec40268263084a))) (q (ReplayFast.packedGroup 6 0x34021a0c415009a0e020d6c4150d165a2c17a924310a10656000806f035a0d041af806726da0a3c04b84492c4219fc66b86170bca19142d1873929464e9c0ca845486bf0244b108289072a00d4d05989d02620b3489691830aea633c0af975a86830244286835f06820bd21afc41501220134cda850d0892019c30b82890d160bd423a858f032a191c1af8f5a8aef105402699b500666744b6e808f02c6214c428883125da20ec1fb83f925ea5bcc2ca822b105a4dd42e3450dac4214347a1936d23fd1436286936d1e11143620a804d336a481c79f912d0af210942ba83dd059a316a0d6c06f012214342bb81ad0d22595430b828f083211248a5857508be19fc42c88510c8a21cc976883b225e1c7c97a96ff079a1fca348d6552291197e2bc957e8aef106402684f9070366d41c0450dac4217dc88643d1856e05f2037c06f07a214342bb82b70bfb58849284577ac424a4a19ace2f06691436b1090be87a3657c83a43358cbe05f217ac41507a10b3689683cd223901be048806f059a0bd40d642cd8066024416683350a1a15d42b590db19723e5a286c033082a0a2430b84492dba214c42c883110e60fe42c785e50c8e1c7c1af8f1b0cfe44b47ad911d0e9e5dba1afc28908920d7cd0584550a2e150219ac41500ce64940cac579089203fc29c82890c2e587c38d8739324e007c0fb95db0d660cdc19a819532190b3627c8577059a54342868033082a5b742fa834130b5174e33f85e48aef13e429a85390bea5b742ba907880df5884886828909f215dc03780211e121666224835f20c915de20a84f90a7215e48518575212a00841e68eef26da1094cbe42f5851e0bd415b854bacaa41aa17ac2f52c42430217ac2f5229114362ba856b21b50e56b108f52859b13e416680750ad60e062fa968a80eb00ac20c99c52dba214c42c88510bea20c4439883b30b651c4b71859d2ea6447489693a1079a1d3c45f8074859b081c15ec5750ad64b4a103c02b008e106404796dd10a6214442a85f5106220ec3d0985b28e25b8c032859d319103fe39d99be81a30b34ada406f8aea15ac91f4021808e106401696dd011e214c4288831107651c41fc840d0d8a57ea000c091040e03fc000806f01a214342a583810bfa019c2cc85d3057a02442fe8691009a107c3558021091e15dc1ca46ab812217b489b4691a0421ad481742bd8c3a1314226844f0c3a19f4b8a82bd0bda3b622e9c04d16d63f747688d07057a398c7f24599800201bc7e0454b80ce01345b58fd71a263ff47ff86b52012113c28297ff089a170415e935d1da9147e39682053295143e13c8735028650e2286c2070122034407f800100de14342878091070215c42a5845d10a621e49ea86b91db21b8428f913c8a9702442f690268a3f4f64540858f0b31143e2fe85712066117442993d50d724082286c00100de3efa265d77323bd0af6153861f0072186c33e842303a21d74aab82bd27cd0e56b1a85d32bc90af622786712bd6173c2ea87612c32132c2a584ce8543591497a815b052a08b628f812e840f000403782071f3d0646028917902b65ecc2118191032651f4a0480f11faa06d2103c207000201bc05a8fc0815b114c02880b500ce13cc0c68a9b283266e415e80ac840f00040378f9f012203fc068800100de081c7e0822d01223f041508ed11b5e21e41ca8ee32f023b621cac18d019e3b6413a843a854302446d784d9026e21e4a4c8ee8845b114c1168dc4840f3f0415b8fd081ff00040378fca81a300040378fce815b048cb0c947d093603440774075893e1e1a037c091040e01d415080ad00de03fc222857126e2163c1ca962501fa44740f986b52256141489343958a1a32cc87140ff8ae2108cbb584752216236c98f885708b901be0568075040e02442b8806f088a589483340ad8542024403a8207015a03fc28783950bdb09e421dc7350ae25eec429887927aa54421cac0ad0ae2447405d8e59006a5894140843108ba2144976863b25ea104c14a961481ff03fc8ff804d16d645f413180bb1c1e00d40339625050210c421d863a81ff01342b8805d082a5b9cce899b510a6214443c883b2de6442405d82632216236c07f886d084a1fc41208a50815b1a442fe86ab0bda02b48579781263e215cbdd40ad8bfa02d471b80ad006a0e522f6c6910d5617f435e90a5017617b413c8735050254ea35ec0b52c7a493a355c5fd0d5617f41f290a520f602ec13198991a6a4302355c3e5015a02d4028918331324fe492945fd8b3617f2348c65d1c5e419232ed097016a47fa2f6d1372c7a42ba150c20705421114b1291288a1b15c408c8cfd319e58cc28642a1812201d41509117228e143ebdd885125da012497a883b009a398c03d857107ca10542fe8033011e3824b798595039a1b9c115882d260221b426b889b0bda59f2150c20705421972037c4232ed611149b88035015a0144a36806f0bae143a150c4232ed611149b882a120e9197632e82068d0342fc05a92508cbb451c7179074846b4284717921e80eb081c11a8075088a58948924075a2ca197401a8067149a39e492680bb04c6589414084310c76104c983807100ea09b402a82a32c3118ee131804d00ce18ea336c88b0ab51976026803500ce388c90d9205082a02ec1319625050210c431dd6c3052a09bc13682e90766) (q (ReplayFast.packedGroup 6 0xb7e16f81a88aa31cd46ec868685bf60043578623223e05f4cc59326835306a416f42f59ed639e4a1342dfb00207948a341d9812e18dc0be41a98a6a07e40ef81e50669008e229850880030244000802300ea0b7c0d48fbf05ea0244000802300ea06a40ec855122ea15dc771801d1d9915de2e3841908b2199c7cf4551a05e132ecb78e631f5507660488001004601d40d4806709ce113c2bc941509960244cb785f30af2076421897291f56113c273862325da20ecb2292f502b60a542ab848f08221704338867d018a2eac1498a5689971104242841f2ef210042d9801306fb576cce14235888208d217ac45300ce3f142209175083e5de42d285b305ea32dc2c242f588821214200801308a60bd42b0809b0b090bd620c845308b22144681883b29525b8c21f848f2bfd0b7e0d485991f9d099e2298266835306a416f8575149a403a16fc623082a192cb6e885310a220c441d981505be3e9402699b533a25bcc804815b091e139c22785790aad0b7eb6e88550f42214441d8853106238bc31c8ed483530b7c2ba856b05ea4162079c56b082a57540d480f32c8a57dc9df42f5871e417216fc06705be00cc20a864b09f25b742bb820705ea132c7da8679084a3ee47d483cd0a96098c1be454b818a29b2265c4531c5e099e30886792e2a099a17acee51d9a32dc13342df882a402c68986110cf2403c2ba96dd10a2099c2a8407580460004048807505be3f447df82f50cd6019c0268e630c0e132c8ba841f1dc6304c2bc88a70a9621648ef44cba04209e4265903485eb0bd47e8454b8882181c2429175083e5de404d858f0b4a16cca54852b0e3e18a4453885929763ba217acfc1056e3e7a16fc41531a101d60118fcf0002008c16f80750122019c18a97f70a960bd42f9c5752069152ebfb8d270cfe111c04b84552b3a0d06b9184b885eb5fdc693867f088e15e4037903520422a0c1e68c650506567416786450b4609b439c801f15764eca16fc07500460004048804d082a66d427c854b201641541a082f50af23b9480d842504c641742ba8a75178631e410282df17c5152e0268415336a111c2a5900905ea61a480c454b8a960bd42c784f90682111c20a80970be6577c0628579084a44b42ba8a748be7111caef8ed68a97105404b85791ffa403c33f8575150631e421280c080eb01d401185f320b6152c7da45f38002008c2ccd7f71f890c56bfb901081a35fdc81940758122000401180d1082a01d47db84551f665fcc428884b0ad63ed47dc874f09721344276854702c23e8203ac0910002008c7df841501a201d405a9019203a10942b597f310b221cc896874f223a0f741668c610f0a55b43b18769186a1a5c191837f062a308203ac023000213e40488599056e406476b856b00e9171e2ba856b20b1166677390570ad6081a068cfbf01a216647da97f71f55166622880670a1a416c2a5c2b72035034620a857901a2152c7da84251f7215d453a95f518f1152e29c8e2e81a3019c06884510a1a14561e8905a8a1b15e42738381a82a111c037843e81a314d427c8ecd0bea477c7dc406f888e03fc06840238002008c037435f8cba3d0a0d6c6811edd008e1af8091004606b418d962101220134731914486bf024401181ad2c420d7a04fc09f30050d7e344911e846b139c28441ad949a10540d6804d336a0c6c88a41ad949a1054325831b046a15acbf9885310a22154418883b0f420d7c31c8f09016a06b42cc435f8c46189a11ac62332be427a0d6c2812125008e0488023035a0e0411a9621223e4db4787423588320134cda9621071e45120d6c64b046a0d7c0d6857686bf013420a99b5247a139c22785792eea2144b6e8575248108d60268415336a192c11a85770aea143211ac38f009a1054cda91148047008c033823507020d942a5423580460e040339621072a4292011c091046a019c20a85c7004600cc224835f32be589477f435f88920e3c147836526da557cb7b8efc804708d4019802306bd0c6e22481d98c3a13a2011c0670c2219e41c781d90aea15ac18d84250046436a18dc38f19d20c6c77e41d98cf2184420a84492dba214c41883f90b1e18fc1ee82cd03b2109462e41d983b229bc28a84531dd5171e32584f9040e15d42b585c722e20e3c1b290da8b8f13e432582070ad615d41af850d871e45b21afc17d20e908d60339621046a0d7c84b8e0f063508d6b1080670a1a171c11a84250c2219e401190648b8f3d347778cc90635143627c80210ad6445c1c7911483bf00b40ef41d980ce076406383958c2219e418d84532e290656303841508b6216445797c1315e00b4c1485f280df01bc00081952c4202441ca850d0cd611247879625223d0e561ca8595056e58848354595ac42447a286d62122190e56b109148832b01bc000844909f2024420a819500f60134cda83950c0e116cc57885310b221449ea81c7115e4bb441d97c1319e0124b798467092621a4409868f0e0a18b43149a31221258947844395949a44620cac4150c460654c5783d120c90656311995f20ed01be000819500de0e06b10914686bf588490f406f80de024422491170702589427c83410066105402699b51f2615e4b62841533a25b740af885306be3caa1c0c09100de445c0198415009a66d4933857909ca1054ce896dd02be214c8c5835f9062) (ReplayFast.packedGroup 6 0xc4c19383250646016c2e8802501d60354354846f292e514414a82d325ea1804976841310a256e4264408b88921abc83584490d5e06a401d828b313a4c9c12b83e503e25404a2285b52ace60241898327064a0c8c02d802501d60354354846f27e6525c302945105a613242b085792dba022c77e8851310a3bb20f2c67f0465071e04b81c683b300ec22481e50c4e071e06397428353105420c8ef4803b114428640038002000cb6b8001000600747e040f382fa4042073c021005a51c431e86c501e500760738091003a15c41d5845c803b5b5c00e999505c5007600e8415038d007600e81a9038f529c85241a9b326419a00ec0e7012200749f888550f42214441d8853106221e4a538d670351039e07398010076019c0ec8415083239e47b5825d249a02ec0e382af04471094cde41d9809a5ef4b6140e7b002019c0ec8413082a106485d8e7901ce3daa0ecc01d03b2088ccc9907083b35b5c0ec8223a94e42ea0ecc62302fa3bec0b1c02d04450076048801d02c60bd4a11841303b10bd6b278091003a058c0ec8415228d07661d593f0838f0974145867d01760bb20b1d64f22c90076a53964f20e9000e000809100ce000c00e8163038e53e47e041c79f3e07647e8840704ba00dc1e1857108ba214497680490c0e216445797c100f6214c0e384d7107620c49ea887910b60f940268e6305ea105404796f30b8610cc46d855126020fcc3c944339a3a4c04c6997a0878715c422e885125da01243038859115e5f0403d8853038e135c41d8879009a398c8088d15082a023c88e83c32de5101e76783f5832a3f121e1c5c32602236a17ad021323a15420ecc04d00f634dc828902d082a0654b4596c3202e3b844298851052a20c40e392ed107609fc0f897a109a2633cb7981ef0b1e16d42d38fe3091e0fd417a86b282cf154420388da82c70244c0081d9086615c40b1845d10a621e49ea81670ae2447c12b98d50b1e4f642a8913c82cf15c422e885125da4bd414a80490c0e216445797c100f6214c0e384d7107620c40268e63082a065404796f30b8610e412e83c31b16059a21cc4151e1632f421c4167a602059a21cd30104ae059ec6998d482c70764219816302ce0bcc929416782c60974b73885125da4bd414a912b051602ec21c4163a29215c4026807b082a5b9c04799d1336a214c42886e702c6059c41892ed10764bd4b79822b0c6a3c6a219c1d90076019c8b384330a0639e4926828b01764c9c218863b0826352228ad1df2515140e219804d082a5b0c14a83c3224910ce8a1804d00f610540ca968b2d863d64672885310a20a5414582571062071c976883b31aa4cfc26898cf2de6163c2da94731e52123c1fa82f581a638620ecd07120ee076483382f381760a46145843283b3181c2b8845d10b222bcbe088550f42214441d8853106221e40d4906b04ae15c422e8853106200ec20a8eeb005a64aa0d4c57120d21a1c8528ef11ac6590a00ec003000200742cc8001000600747e780010006007404881a92a9601340fc80c11cc60bcc76b81df202106a60fc8fab0abe552c766401db002076404881a905224a3400e90be8523105483a804d336a45aa0ecc1d9052202440d48f19228e5b9c42892ed225202ec9938431157241d2148c1d9012206a486a92871f1a498c05d8621264e214421892ed157106a6aa581a883b314d40fc805d03be451c0d4d335056a031a001c001012206a400181d90ae20a4431b82f51fa20adc22e885310f24064bc0803f0b6e17d217ac63707ca017420c8fd1056e181c0648fcd24e2107c4784291852200040d480030b310a4600081a900060cd417a80010352000c14883358a2a40c2148c0010352000c7e2800103f2157a0ecc00103523f2c001c09103b2000cc0086230ae20a4419a82b708ba0f444298879249e5e04c5f8f60866b5434311817d24a50a463118dc510a621e414882b707a2493cbc0912e8523371442a87a110a220ec42988310ae207e42f94003b002076404885770006079419a98bf1edd000e0018290864300b4c2d429187a2451a001c41901223714428883b2dc6123c42988790ae207e41f282912b9216c4098862d1a9e57e423a871f2eda140c30292710006671407883208c5b077c8a245778aee079419a92928aef15c40fc8dc510a6214442a883110761e842bb80b10c724cd494945778aee07e42af91488aef05f494941d9b0020764048862d056e15da316c1f925924a242b599932dba3e3c16fc85310a218b442a41d9b00207940ec92868353024416f8001035219747e845f58bea3b6232ec0451f8118de311863707a23f1231bc57103f240ccb738e2f10a6214442a8ee70c5b20c441d87a10c7117d6211805104ba5e3c03997e328ed0b7e16f8001035216666bf8fce85bf00040d482df0b3240c4aa58eda8b3300040d4833505eb552c76742df8a6a07e40ef8fc4835302440d482df088a166417a950d0ae2188c29a817d2f76214c43c85f50d0e3d4c35e84d9230517d6311817d07ca17d4c4c8f612c7a463a2fac45100ce3dc4740942685eb166416f844503520bd415b80b51f1d0bd6311845100ce05f417a459985be11140d4862303f202442cc85711b8a214c4288855106220ec3d085f50c4f05f488f45f5856e17ce31c91488b3311142bb82b722cd15de311817d2285)))) (q (q (ReplayFast.packedGroup 6 0xbf453080e70296067c0f282e7088a00f4ae792631c9e3944726920924d20d1cb5c94e724ce0dbc56242e783ca44a4173912485fb192c073814b033e079417e8445007a1414ae3926724c6393c726920906aa5ae217ed12903ca039c225853d05ce498492686792f62140a173c05d0141079607381e51aae00f40a595c71e310796173842f03ca039c0a5845b10a24bb4b22815b0252006456a41e5812e0792173c0e7012e572c0f2cf1507563c62073c0950892039c0f2841d05ce1abc83041e583ca00ec04a844905ce4c9ca0e838683cb0bf40f280e7012a11248bd83a329920544790835723125b649f1871f0906463407e98508907372c6c68a4d0906460a1abc0e703ca0254bd898152c42460a17ec095089201fc17e800083cb0d5c04880e705ce0794877441d87460d5e17394d701290bf60a8946a85cf039c87141c7a992054479095c51e55039e04a82e701ce071c237805d033e0d5a0e3c0e700ba0b9c0cf8095089211bc0e382fd20cd071e01d805d033e071a073c0e705ce067c04a8449083a11be0cf83a281cf11bc0738623012a3c2c833817d0a1b45d488f446f85ce067c04a844900fe633c97688510002117c896841da64e0e1e05d8357adae03aa0fdc00f03f607f4b5842e781220b9c04a815101ce188c224946b061b419ca61862685cf02540488151089251ac026809501220544a6480e708920f9478582e722560654303845b223e596442993ef224e4f5413a98f527c50b9e04880950b2a0254a648f0b02a2039c3118449070e449cb6c844f0a8a4f8a073c0e705ce067c03f8001061a0252073c09505ce067c03f800108920d5c35780e703ca41d2073c449033e01fc00093270176633c3d987b510621e840f2819f00fe00040fc84f9228e039c78c41e5833e01fc0f2800086af0b9c0cf807f00020d5c28e831886af0b9c0af911f09ca6742173c091012a0b9c99d83ef0bfa530c99d94c933650c66d0890ac85cf024404a8319012a054422482e728d644a218cd1472d22447a17ed4a701d50ba616683dd17790b9e04a968b27c2571c00a80270512185cc938632812b01fc00180952a52076c89242d5883e4994c1692e0858b02bc99a4285a75200541478284812b02548a181db80fe000c162952903b50b1604a90e7012a1364897813d2f56452a129c3632a1d08ce2b8809083b7076c04a9801223d076e03f800303b602541f2911f21c6419c22280af2caa44a41f8997f2255076e03f8003012a076c22d823310a621e49ea911f22121114ba0842301fa04c488e87350e8d08ce2ec912883b7067c04a83e503b63c2c11983f121c508ce0cf807b223e36348848d9122560d44b5c99c9224d076e04a81db225208cc22d935d0dce44246c583468467116c03d8351221a091c88c41db9e1e595478c409580fe000c18c809503b608cc162846f0d4a0f94129860708b62144c429071055a458a129c0bd0d4a0a2c6d9907104a6459a162c1db0466013405e932708620a2c2cc4233812a44920edc319012a293488940cd949a481204ac31906ae07e404a90e3019a3c142868d7d1af2065411940cd86ae438c05e93270862664c830804d0839025618c83570076067c1f2807d03b600b404a828b2d164d74bcd82e73082214c373822905fa033416a83a4812b188c0be9067012a0b120edc31907ca0fc41ab803b03b602f4145855f05d2664cc9642e984aa0134aae801b28fe085c36d938315be0ba22ccd82b2d85157eb6b8f1a83b70c641ab862302fa076cccb8eea83b70c641ab804d07ca5a2cb6181db10a50d5e2af8357315e43821abc02d008e067c1f283f1091616641ab879f107a214cb9c80652dc66094b5c834b0452037407c87c1112e4d1cb564357906260541ab4599833e025452696830ade446a2afc48b0abe53947824577816a41922afca4d2216136409e97ab2235122e526910886330c64245855f2fd245922afd12509170c640fc819f053a122a2a8c1f90539135e0f8831c89170c6424599971e31076e0ed83a48917572499a813101723c1426c84d688df543483f431988de45942a8846f091602f414783192225154623791248a0700b42f8446f8916140c05e846f21de438414783188a1b54348304319805a5c641fc867f0b1e0c62237c50d0cb2067c04a846f2d051436225828f005a5c641fc858f07ca0fac1d286052bb9140e245912900ba0fbc050448b8916140c8b2936d1e29140e24585031e0a4db4877450389b2539478c95c50262135e78697ab1e39122e7858035017255e4894446f8ade45c21c3c3872e890e8e03f8000814301fc00183ab00fe000ca24911d21c602841d14439906217c21c5c2890c2e0e2ccc244338512185c1c58d1687570eac8334407829651921d5c19f07563c3c20391ff033e38d4718834708b5101e886807b06a2116a1d5cf0b07564424b45982926ba0fce37383468757188c1d5968a87870a9c99692e50cdd0eae03d835105390c4e778817d1ea50b1616296828617105420c8f6a85eb6134b5c42e3833e0b4216bd0a5315e424a15ec56129bd08ce01680470832116cb6198412dc20b5c428924333a10766c70943e8353065492640d189f2034415e802081d700ec045848b0615035622888d2811700ec22481d90516095c3579327313a022c0f89501288a16d42d395673012) (q (ReplayFast.packedGroup 6 0x6c14985da812b187415d84530a6a19dc3a493670462151a046c0950a1a0232185c0751f89034e06994be812b023404a830b1ea610648ff8e351c62192c12d430bafee5de420f858f0b6616948948441090a100401380131b1a4424b5d827b0f5a1e9445392ed10760c2c1c380912bb237346668f211eb6576c2704387890a11042bf809b29521622185d645009a3854abd80912ff23c8420c96e30a764f7204ac0750c963b5c7fe8d151a32106412d408d87ee0254046924d2ae6498c902827b005e5aec3d28d8d070e49848968b2d0ac215d4185810901210e1e896830d8ad22cb2185d2ed2c8a056cc86844f009a4c2c14a80390c360c341c387610eba1204185955729de5f9c1c9438788465e3cb49838687ef0254046841d23fe0ffc1fb441daae644a488483ffad761e9c429983122590fde2ec925087e70514c5243ab8ade2cb21d1d573222d0e4e2e6858d28fa006c49b435589ee0d521c3c42300725e3c20084cf0baa631a04ac08d00ea00048089017012a406422780752ae6108c01c8d1b1b1a042430d857d0fae44b42b7845d10b2214443992ed061a59143a487610eba056c3c0830b02561bccbf385a528fa683204ac0752ae6108c01c8d1b1b1a013430d87d72f2209cc428813125da4c2cb22957b0c3e0a540ad80951fb10daeb8584108633155c26686fb0a0d0c3602692ed10764c2c2c896448377163c0dd412d80ea3f4a04ac12d06de555c01c84012f1e10bc04a94ee861710bc27794ef26e102360468f0a85fb1c4ca4842d78c220b1c26899cf1e2d0b1e22185af14d256bc1ff41dbaaae578a046c1db011a04a609894c4811b076c0148419011a01d404b80c30c960b1c931924d076e09d409442c788320b1c23880290832013403d83e510a221541a892ed039a1e8470296e8857b11c40148419009a01ec1f294bb26ba214442a83510dce4bb40e6994283b7023403a80970186076c82786790b2d076e000819f083201ec325807529760d4480590010cf222920ecc1030257555c7344129a836118c9ee87a7057a0242046c08d1e1503ae79f80e7805e128489640a180ea3b3a046c419011600a46c58d8f221209ecbb1408b9f8201d6046844900ea0284073803b264e507405d96d70115039e03f80eb01cd0406a56962881d7023403f81510001039e000807529aa0232050c075011a00f4050828b313a651c07340a1811a01d499d83a280eb01d420a911f00ea104cbf7808c80eb0234073810100ea659c833407582520234073814f00fe0284ae48075011a039c050812903b5028608080a1063202340ec810101ce11bc048944905ad028604680a129860244094808d01d611ba094c101011a039c27684490252097c833412981ce04a4048812b08dd04a6080830d011901d6a24807482030234073814f0252663c04680e7012e04a40ed808d01ce053c094998f011a039c0a781292b9201fc0008101011a039c27684490252184421f804d325e053c14495c717ba4fdc01380150e865a740ad81cb0cc6026429685e50f6611d441883f71c6e55fa0edc14f08920a240ed814f09da0a242a093f7325211520edc0c70125028604680e7029e13b405041d98892627c0734129811a1124073814f287e04a2095d8a1011904a604680e7029e13b4026845b10a24bb404c815b025601fc00084490afe644c2964101811a039c0a784ed012e028699c94f7018d02560698128811b0254050808d00fe000cccb841328460c2a04ac08d00fe0254080800302c702f40a5953e82034494050c07f00060284ccb808c814301fc001810101420bf2080c0a1011a076ca2481011dd6058c8354101809a052cb61829503b10286046942308260282046c10106d6023420a914286d7023420c810106d60e1cab99164870f59547c6436b811a104c03f800302024b841b580b90c4644d4ced85e907c264ec8b4436b811a040420c8f14820301fc0468003020254a4a7282fc86af1d8433941018202023420a911e85fb105420c8f0e85ab105420c88530c4909ce26985632f525e42080c08d0202104c97085af22510406046807f00060b5405c932904ea11146ab841325c2163c01e841907ca0e4c8718d91020204246cd94e734520ccc191836b32ae44acb97827285cf16bc7ae42d5811a06a620c8f0a81430234073807f0006052cb16408d811a039c03f8003289241c416a80a10352023403f800301ce052cae2944920ea2934073944920d502860d4808d01ce01fc001944905aa0284cb5907501ce01fc0019449149a41aa050c2d501ce01fc00194490352023417380a120e90b9e52690a485ab039c03f80032892023483241e5829602f499c41a9811a01fc00180e702964ce405e944920cd023603f808d00050336a728f18811b0334073804d029602f414096a9011a10c400a8ae0819b07940cf82e705aa033417e81a924c90bf617e83aa819b0334325819f00f60e1c88442d585ce0794073814b27de09d41ab82d5033e013403d83e5075600ac20e845b10a24d740e683f2883b067c03d838687570b44905435785ce192c1ab8e471c86096c90243578c961a740cf807b06ae0e1e1a882c686af00f422280e71c0e6724a73920709ee5ae442892ed06ab0dbc15042e781ce0b9c6ab8f0a85fb293488f42e785ce0792066c0cd24990b9e245911e83cb) (ReplayFast.packedGroup 6 0x5a542b8871f30a5080e0138191035a06bc10183ff805e3742101d0d52d761e9c42991df21b106be048957129ca049c0d782ad0406049ca7283ff1e361076bd9958687ff12dc1ff8e7722710ffe3d38853046360c47cd42039f1a5aec3d388531f1611720d7d4e51df63bfcb5d87a710a65394c5e845c835b064401780270462067c0d682030832011c23890bb056e4a24cad85c12ee220f4421883f0f4e1e8c42a808100c606bc22c4203835a1a74017820307fe02d47b58f7102825a542b887a50f561f2c3ef995b0b9e0ac405a8cd70cfe0a0c8f480cf06c6056ca8981b71e460f1c271826105d50ffe10181ad0d3a35ac77a90c105f7098c33f8283054e562c99682eb003600541d98e648407067c01782b7217605040d890c2835b00bc0d6841908e24a1c13d859f27b906b60d696bb0f4e214c10142318322009c048823105f609d433f906b068302dc8f48b1b054a006c05380a3308605e4adf42fb81225ebca72869d005e3dac77a82ad1eda0bec13b8f6085f70e1c0414231883a5394b51869d1ed63bd47b78cd7096e0ffa0f6c2a71cda19bc21a8aad0a5506460f68027046209dc13d827500ce024401782fb11765764b3381911ec239648c78263054e52c4a44801b002a0da47324191805e22ec04b827704f609d489c867f088e3d84131842523920d042bc806f0c8644f40c8957e8683115417ec34130190bee13a806705f60bf42208485083e100400a94b085fb451c13390ae85f70becbfb864922dd0bee85782b724dd08c60f6809105f65fdc11842fb805e020c3d388530f4a4bb40f680670122009c03a82fd088245d4242841f0802004c17d88bb1c2a59140ad988309ce15e4b0f95db321a510470f871329550bee20f8441090a100400997790b4a16cc2c79175005e020c3d388530f5a229c033809109164f74bf98561013652a4295871f05f6118c1be8efd1f26114c5ae862e85f71ea43d087a51076011c17d448b8832110401780832ef2163c2d285b322ea1e9c42980670122118c8ef8f0319e60aea231c02f01061e9c42987ad114e024433091df2c363e7217ec1ed012208c60178b8d2295080e8ef8f73016a430a0f6c02703da55c41018ceb04ee44ba101c1ed004e55c4101802683db07b417e841f04610bf601381ed05fa118a241c45b2f3659dc428846fa5da4d821fbc02f29ea3dba17ec4130462080a173c67d0d3a098c01c91c91a5508c6220869d005e15fcbbc84850b66169404d840129520054a7b852b026202043d292ed25ea0a5404d869d158e0bf439f42038832539478741ed804e08c40f682e707ee02dc33f802f30c25e6c13a82050406619c544935914c90b9ebfb802f30c209dc857423183da08c41734469805e618413d821c8463009c34e802f04620bfc231c02f30c2107613d914687ff561c7b842e783da0b9a17fc0470afe5de4242841f0b66169404d94a929ee04c4a3387a505fe1ea2173c02f30c209ec83a41ed804e10640f682e707ef02dc05a867f0d3a5fdc2bf82ad1ee63db41efc56915050b9ea7297f71de907b620c802703da08c605b80b50d3a15fc15682310cfa561c5418ce90ad233ca118c0b51e3a3c6c34e82ad016a03347878f1704f65de42b499c683db1a74a72857f1dea3bfc65d84412ef2121413d96bb0b1e16cc2d287ad2952162a013c08b2212009c1da8cc0835301d47e741838ad215fc541408d80ea3e7a013c08b011a44ac8848027035200bc1ef4027804e4422094d7eb0951009e88f80272ae644a425b9124804f447c28680270306481c79f84e70af204a4a204191826206c20c1c50d223e5de4bfb858f225209ecb588f0a804f442401380910ad6447c017850d00ea5de4bfb818304f65cfa0c1c58f27ba07cc20c82e6804f447cbfb8027225104168ef916881d75fdc88b40e7828237d2064c0dd00f203e43e087c303da003c234878d0276444a056d1751e1102563d3885308ba15d48a5408da23e025404680ad2fee44a420f8441090a1004008917500ea009c06493f920cd009e6c6841f0882121420080272ef216942d9858f2fee15fc04d94a9288214ac098871f010247f4c6040ad812a02340568a6101ce03acab9912881d703ac04884711e15039e20f8e492152039c93140eb94c2107c07581050c2219e4af184430b5e29a42448403002a178c2d090ab1c96114c2789556820b03ac03a9267030642b2075c41f0ac6134c884802f2252184433c83b7058e09d4b03887e81cf184433c95e3088616bc5348453046102b603a80eb07ee041404880e7240a42a493096bb0f561f7c2728039015a36340c840e781d60414048814101ce4422082c10521520ffc84943f781d60fdc0828091224a15ac0a09109005e37d21fbd0a921265aec1c3c7a71aa903ae1c38091083a11c40a080ea870f0e1c1fb841da40a3d6401794fe87ef0ffc31180752126060c9034387870e48147ac802f04f610641c9d3dd0ad244b21c3c5631c5a442204ac0752022000404a857f011a1214bbc841f013616cc2d2844100ea36347d382bb88a6161204ac08d00ea40440008075083e36347d390171a36114c04a901b0c2219e4af184430b5e29a4118c4f1080608c4aab409580ea041476b8623012a060c80c40958832134c2b196b910a220ec42597710b820252118c0150bc5060e0c1861d22f2))) (q (ReplayFast.packedGroup 6 0x1e842e0931b07f25b8c0328fb50b1e124411c823d047619fc2fd80f9081e12f47dc87c1112e4d949de839d0ea6192c3b48c9a820f03ac083801d00ea060c7e680270cfe007400080b70afe0f7c0964183815a1064c57801d0351041e00e808c81d702b400e8001004e01d4075810703060646ab8902e8307106403a81830321073e34e8d372b0e41420c8c191016e19fc45241918d3a073a0c1c02b016e19fcab8864b00ea40d43a78a912f365f3cc5a9536820f01d4ab88faa81d702b420c8027003a000434e807501d640c47da8d4520aa02dcac3905b020e413cb5c88511076107cbb882a511e2297432682f4820f007403a8001004e02dc82a80ad083201d482e85690afe107c53a40eb815a00ac20c8027003a000434e807501d6041c0c18191016e29dc20f81cf9a4e561c81941af8d3a07b20c8c183008e106403a8fab1f663ec47db96b90ac621644288855083e21cc41d87a12ee2019415385c1047219bc30087491f721bcc172418380ea19f47e8410781d602b40158027003a000434e8075020e06440d781cf030607b669f958720ad073e34e905f1aa6561a0d7c027003a0004056802b01d6041c20c8075114a3eaa0c8c027003a0004056802b01d6041c34e8075016e3eac67d8fb7088215fc20f9779090a16cc2d294a929ee073c26785d503d9041e20c80750cfa52ec82f903320ae21442b4883b338a5b8c078857f090a123c18040eb815a0074000802701d6106422d885110765b8c42993d500565e6c03a8107016e064482681af20b10646303845b10a20f94c42885327aa01d40c881af205a3f8c20f817911e2292c29f9896835f147ca3d419180ea40d4829841f11e20bd2083cfb91f62147c23e40eb803a000405680470056106422d88550f42018c078885110765b8c247860700ea15fc16c9035204209e41b940e18cfe0336141834081930a9caba40ad804e0074000807529ca3b3a00ec027015a5d24018801d061e007401380ad082a5e2c784401d804e02b420a84fb006201e41f280c9062266c400e80472b320ae42ee8207081a1e9c418856b2ef612acaa7859d03fe03843ce401d804e02b420a84fb019266c4ba4978b04d60074b1d8e770f723c641338f64803b009c056841509f60c44ba4978b0f4e214cb6e97f30aea3e44cd8826b1f36099c00e8f94819302b404880c9019a39dc01380ad082a13ecb9b8275020e5d2489c40cd8f4e214c68f40c9804e02b40648e77082a5e2c78640c9804e02b420a84fb2f1609ac3d388532dba0ab478b85691e3902b606680c9221a02b4238819101d6444a0c8c0c9015a1064066972701f6442a056c0cd019244340d680ad22263c240a0911b23be1cb4429887927aa5ff4540842708ea18a42c793e68247427c05a8f4a819303340918191019106b61d18f088323009c34e8091329e06b40c880272f5e09d416b9116832310640c882d10579064601484191c3a388424140c98246009c34e8091019a032410194e503221064114867f035e506c13a82d79b122cf2114d0a1055a48f2101d4e503225ebc13e9937055a44da0c8cf4b055a3bba064c0910d3a06441f2820305ae09d4064841900f208a417a86052a82445a114ce23167a48ea064c0910d3a0b5c13e83e50322080c0148047083201e490885632d720bd4ce2885310a2182441d935d2f365314b7182290696032216bc3e503225ebc101d4e500f233247a48eef2b0e158c2698f4f339655c47a641ad883206b20c8c191015a06b601482fe832310640564123819a4432083c67f068104160a0873511b606ecc5340cd804e048c0838191005e033420c88bb19d609ec10195711176106475f8ec1090503360918027032200bc082827b019a02446e8827704f606b4ab99138819b55c40664231820639a2082c1910462607401780830f4e214c0824231820e048c013819105ae55c40138091005e020c3d292ed2c8a056c97a8295046207640178083070e0f6a0ecc61d0c3e19f420f81272e2e07621edd4e5226e05142508f968463539401780830f4e214c11894e5096e3c6a16bc09129ca3c520ecc57d089e0744338875d0ec2173c0ec42d5aa3619c2091c1070322048c20c88bb2286080e22d8419009a00bc03c83e510a20d4441d81cd0a660d1a091c027020e0644017820305aa0b5c13a869d1e1e19fc13194e5084a472404896950f4a4bb497a82952b16543c175801b002a07d4091435986b20f6a16bc2d7303a0242091c3b302450b5e01780830f4e214ca72862485ab0b54101802f1ede53946e8809085ab080c01780750c465aec25b844d0f4a1e9c976885305aa0244aec8e1523be4a5c948850523350b56b5d87a70c4653941fb94e505a9080e01780751ed653941019a1d0101080ea7280910f4e214c28a41adaae23e32083c027035a041cab8841908d106be02387a50f5220ec3d09771281e170411c8b68820f06b420f8027024e064401781af033e080c05a82b708c619fcaf184750f7202043d5931f091615c4083851305ae1c7c67795ad14d1122e20f85af0886100c00a95e30cfe02d40938ce51f1e56b422982b104be178c6634463804e06bc1ff8462849f114412782610679118e01380b51f1a5aec3d3885323be3e42101c027032206b40d78127005e080c33f95730b5e578c2218efb197611d4ad6863f0f72) (q (ReplayFast.packedGroup 6 0x5e84a8285b50c1a51ca039c0a100420134731807b01d2000c27c800103f20f9422d98972d862144976883b319e0124b7996ff08ce1944249886d10d21fc440982410e122f141df8bb680a30004010804d0006028403a8051306a40c420a81cf0af2000c273841500420004b4580d710a210dc976951525e9014600080752a96406a010c021009f06a40014021811a03ac010830b0c4603a4050819f000207e403a841507a205f482b80f90ad60b7cbf9402181d202840cf8075066a008481982b700ea0c54001402181d201d4050819f066a03ac001800103f2008415b80d101f1008607480750142067c19a800309f200040fc85c700423b5c050819f000216c420a81f9006e0974212805100e60b341ee82e918b6130425a85ff18be31642e0834d0d761be404788c5009e67f2075c08d01d60c2c31180a1033e0f440c8c07501d23f42075c0e9000613e4050819f00ce00040fc807501d63ee467d8fb51f5615d4223806f082a0084aa48ecd059a10942a540eb8af2139c19a8451070103a600181a9032202840008075035e03ac20a80ed205e132c0cf80e881d706bc00080eb2dae01d4050804d336a40620d7c0030142067c033800100ea139c07581af0826105407685792dae097401b8d27012e0314111997511ae22aa0d7c0eb089e06ba075c0012dae01d47cf819101d5073ecda9054835f000c273857901ad06460008003088e01d42d895630142067c1ee82cd2b0a031433c8a70800702840cf800281f30adc05640e9816a014401b81f104b250b401280e9290103ceb6b80008143022c00096d7014103c6143955e81d701d407940e38ac6142a06ec4d9320d028603a8fd101c602440008075014206440d780dd08261064a5994e5268503760e7860708b6216445797c110aa1e84428883b25da214c418800100ea2c342bf94e501d6011cb71848f01ba5b0cb22819501f20a540ad902f27da541206ec83b2dc6123c9ae85c50b8600040fc807507ca33d47d5802d28e2609cc20979b08ea1b1423080f106960374180823f0fd64d1c3cd9365105a1c043aa839d09ba1d9451840eb88b6214441d92ed000201d41f280eb1d9a103403d96c32c8a123cc4b829502b614fca8293ed1dc5073e03a800129f240c40fc94e50bee3b920d7c09101c602840c881af039d01decd484230036084c03b41af812201d4a7281af01da07b40fd8fb1032a40b20fdc07505a23e7a0f6c0751dc20b4476641cf80ea06bc8188001012207e4a72829d1dc906bea7c8000832353b400040a181c60244000807507ca064405081af03523e9c808807b009a1054b4598972d86214414a92ed10765914b79815b0a7e123c80c857b27da15641df940a814301d40e784152022073c20c81af00ea00042db80a104ba405c08488d928fe09d423e912c839f01d40c881af202e0b8c7d341af80ea406a0c8c17d00ea40440c881a9961a00020c8c00100ea0644209841930223b3a0c8c07502fa40440008183000216dc01f81a908b6214441d860700ea0f9476b96e3091e405c1f88fd902f2107c2018191085604b480c419193c604a20c1c423302104b620f857d333e100a083d54b0001038e0718106822b19fc00082571b3e10642d89341052a602497a85fb0f6a170441f9770820f0004aa580a081d7010402694d11d99038e31180e30aa20002071c0011afe0c2a056cee7016a3eda032c4430989009e7b280b521690076153932d0b4251ba000c075000200747df400f8b5e110c20f8403002a578c24486110bc616845344001801e04b4000400f8002003c056807b0a6a00ac023841907ca0b740318065047a08eca5d935d10a6214437392ed1076073497a96452dc60a6432680db1022119cb324001801e009c00e800100ea1a741568f9e801f0074000819f015a03ac071800f00ea3f32007c07b0056011c20c83e52f620fe400792ed1076073408a92f52c8a5dc4b7196dd02e205bc373822b0a7e214c42a88110f42193403293bd047a55a2007c41900565ec41fc94710d8a01ec02383e50f3a2144c1380652d7208f40fe83eb001e0364232885e81c703ac03d80ad08320074000819f00ea038c083904d03060d4422c856f20b1060e03a8d3d1a720d1cc189058820f02b407c810682e719fc34e857f088e0534abf959c81c7038c075812d820e02b208ad2ed10760d74b22410780f600ac023841907ca4d74a5d86e710a2073412d40e381d60074000802700ea038c0c880970c96115403a84470cfe192cbfb857f206a15a43a78c9b0ec6380c275843e81c703ac03d80ad0056011c20c801d0002067c03a83e5020e415469c8d3d312e116cb61979d10a6214414c8297047a4bb441d96452dc6038c18f87db02e604540fd410781d602b407cc07b08320f949ae94bb10a24bb441d92f52c8a5b8c326853b0a7e59f2075c0ad0056011c20c801d0002067c013807501d6041c09680f9035e073cb5c856310a6214442a808f338a20c441d87a107f25b8c032888d09220b2207cc0e1083262bc0158047033e01d482a904f1a82350cb5c856309a6214c4288855011e6714418883b10961e842e185c528e25b8c032847908ee124411e80f920ba1f043a793650f36151c307872307522122096c02b008e10640cf807519ea33e47d98fb12d72158c429885110aa023cce288311076) (ReplayFast.packedGroup 6 0x740178223082608a411890a7230a5c4c0d2423189a6158c308867b21d2645c09d87a50f56224498f82c7216d08a679297691ded088e2b196b927ba214c13a87a72ca60edc8ca4065803a019489084fb0836081e00e8f1080cb0074308820704464924032925884470074ab8913e842715f41184207803a00bc308821324ae49242b184d30cf2081a109c01d042655c493b4213803a44fc26985630cf600bc3088207840e4f7404184130f564c7c163420784ea0eda101c16d0ac65a020ffc41b07c600ac021807b0ac65ae4b40885310aa05bc0b888310f4251c41fc971108ee08f411d81fd2ce90326064801d03f702d489041f5803a3f1a064c0c901d907b670897ca819303249b68177803a4482064c01d20da007406480910c4629840f6900302ee55cc90b803103222e3491741ed803a188c53081ed02ee03143118a6102ee00bc04883b503ea0e3c1ee82cd03be05040ac8a3c83eb00bc3118a6102ee0ed404187ab0fbe0b340e78b8d227a4ab40b4988083db00743118a611a5e0bec00e901283bf2e3495441cf8aea15ac95641af8b1e5a3208cd257023246120d6c1451be9066e99692e504c906461da920081db00748a640c9803a448405f80c881af0abc1ea82ee8143112c14480a10296024a050c44b0865007600e80ed0d3a0d94001906f003a03b41a9800301ae450400e844b01da0a3c70b867b2aca1b4c34e86110b4616842c7936d0006028206bc01d01da57140a58184803b03b4b6b80d701da55c4001801d035a03b40c881cd035e066a0e6c18d0506033a0d7c67b0c22113cb8a869d05f50646001801d01da06440cd867b05064cb49b38824833742e43158ef883231a740bbc67b04c610948e482fa803b00740d6817701da025c34e867b054e0a0c1b3932d05f60da40608ce106b20bba0bbc003226652140bb819b0f4a0654040417781da0a0c996836f0cf605dc215936704c905de141867b2b3a566c70b401d800600747e4414d8ada61f200ec1ad003a5fdc22384ed04be000c6b880ed0d3a42e427d841705f63be200ec14d00064c740769571009a0534308844709d2000c899801d04ee48cc90c91b1006220e200ec1ad000644cc076869d02ee1eb43d2882325da4bd414a84ed088e19ec3088283301a0a8470b85ad0b460d8c38f801d0732175cafe414d835a03b434e814c82ef188c0c8414d89da05340bb84470cf618441538283301a562c55a8e170b5a168c0fa8369003a1bbc2eb833907ae0baa0d6c18501d906a622997152b0d066e41d92ed01da19ec308844f2e2a1a7402695b12c8a4bd4209815b052a19c4b2d85c10b9e17343b08411091e15f40818318830b19ec153828307864cb49728265160e06149e24195805e44420c8d737010e642c6de802f03590616cef93128307113c21f84ef0cf2184422797150896290c144817d84124eccaaf4175888e0c5c36e873b0a6104b60b48174822b04e487541099b56369c3594107830a22aa082c159283d03ee38f960b0a2103e600a95c681e7159482540ed8006448a075c44b2b8a02f40a5828481af000c7e440a1a2b63c4c31890fc80ef4d9ca454021859a46fa001c001004216dc00180770052106401f8d22811b3c340a28f1480ef01dc00094f90043008420c80d70142023206bc0eb0041023606b8001011a447ca76906a81af000c010808d01ae519a075c4192e4d028622d80030052011c20c8079000207e41f2885110aa4bb441d81cd0f42102cb7440958b626032046c021011a02540ca80a0812b023401080032e920a6c833408d8042000c014800103f20c3a027d4ed01210086027808d012a000c66080971bb600842368f5c8143000c20a968b309e2144976883b25ea5914b7f83ad0456066c9de4095811a0f64000408d800610540108001011a0c4c3c88ddb01e653b4330408d882a000c00080772ab613ea03bc0211e1501d60a29138809f3c3c010c001009e0954010800300ea023465580a100ee1b8413a8091010a1e9c42991df04aa028413a8cab22d210ec89e408d809e02340018021009e5d24897809501f503a621185b7147d034607d87a710a61eac98f827d0ae24fc42098104811f1104282404f8002013c655808f000644940a2911c811f023c068804d009e00042db93710856108cbc7825d1956008401b8003224a042446c947f04ea02143d287ab25da20ec98f964501d2056c096912d289a449a068c04f0002023c0c19066811f02440018001006e097402785b701a2023a074c48f09460daa027c04f223d035e048813f225d03463d38853073d02862db8244811b5394048402180020234a7c8020811f5704042408d820e451c027c00104ba013a045c455097101ce13a858f301901be09f913a80a3050409f9274809f000401b800303e20c22010c1072251000e02781910042013400180a1000201d402880ed011601bc22d99b52d86214414a92ed10765914b79815b091e0fd477195050af24fb2037c08b00ea0144076802100de40c408a8eda80df008402680e9000602840cf8067000207e403a99b503be32dc7728ee3088e01bcaa4405183220284000807500ba01440458255084a01cc20a808d25da21448ef9034811b000c0508021009a01440c88e6300ea0174045800104aa10940398415205e15e4693819f00ce4bd4b22829502b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec016841b02525b84c989840850b00c46da8f411f1606b47a4426b8066000c007841b3082163c32093a32076106c22d885500061d3c5f7954d1f5905c67db8ee71a9641440c8905682df40346da8f4e81c7000c04a800f04ce09ac22e885310b2214443c887325da212c1018285204240b476d8fab1a4a40bc690873109a6010c3a793c301c61e043c2930b0a8605c40b7889306920a5caf3428588ba214c3d38e77225d09ae947926f25123dc481992210e6205140158a6684333d1c9199005246200b40a287311579080e906921d24360fcc80040f981f2080c3bf87771949080e07c8c6f0ee631aa04ac26b001e080ca45828726820eec58482c1064a0254a458713050e4e3c676821884d709ac146809484d7095c101828d3242522c389874084cf15bc2b4928482fb63b495e40ed8c2e37c200ec453057e0d5a007c17d001e03b400e85b129160a1c9a0834532e2086212fc41b0641097614384d684b7111c18e424baf660dc209dc6b1027503c635480f080a30144c3640e984ba03a211fc42305cd03fe22380fe800307e400041cd8de21a4a0d7c03f0b7904ee3518aba820b00dc6a440f18d3e65ca052c03b19c501de03d8302803b003c6bf800f2a9601dc1c786790c2201dc2279715001e593c07680c3003a16c4311823f01e2092c89681cd0ec2096c11081af03e20a1c09d99270026029408241cd8cf239ac2f081cc81e3003c2d880f104b619a49a040f1801e593c07680c30cf2096c0e6912c80ef003c2d88077088e03c203bc01d001e593c076825b018619e403b425b801e0a1c00785b10cf25db4aaf956b088e1a1473585e1307904160c48104814b15f4081817f03d101de0528077039902969508ea11d3a4aa482090cd24fe3dfc05292ac84b34a6423d9276848f0514aa942458d321a9c3a0413ba916339c09d42418896660a11fca611d1508c604891da845331b459a8385186d081e81d8569206d019603292a284070a1cbb640c98192080c1038db723cd088e096907d210d087e10f90bd23a6057c8cc421f825a42140b0907a81930324c3291ec840f15b42b291e4840715d4c2f856923dd07fe0ff85650ade497a0ffd2610ad249720e6c1cd14e107d6a439132839b2a343ba8a90835f2a3c546877b14e106a661b8c2306fe31b20ccd24d028a40420c2c0312aa5060e1e2819882fb5614007417396b22d6c5ab413b83e20a1c10f4125878a0f0433940f3a08603cc82240f99936325c3ba8c6481db5b5c00740c99b7610b2007c0ed01920074788801d01f2003c890862314c20e541c796912cba0d4c04881cf22a241b40969681227d03eec2091fe81f304ec3118a61001e032400e8611244e3d149078125213203e4914828902e503e6021817d10a24bb407d930b301645fc14a8091051209b40a580f882fb158cb5c974b0826573490b417388961844227843f09de19e4b8a817c827704ec0078173089618440c1417382e600740c29257001e091c33c801d001e06a492c8e3d1c72064492441a9a16e431c2f785a8830b0074015800f08960a3cab2858f030a0d4c93b81a5883661020c2c185001e112c1478e170e3e00740b981a506a606a475d80908353050c2b891512bf221dc98f92ed10ae602cba590b6834b49cc85891371cbe396c0c8965524d5064610181fe82e704940074119878a5afa007c0ed019200743118a61001e04648018f4504ce05ccbfb921682e700a420d8db50322618208cc119027700740648f10827305a409f814c8233003c3118a61003a0464133813b0272404a09dc41b2fee40a209cc01d1f5a0e3c81d8043336a02440c28d2f02e50466007862314c20324133811902765fdc00e8139249105de186927e827755c400e813b027239d485b99ff1cee1e949769745301646540b98090827704e4015817702764f720bbc5692fee49fa09cc02b083636d41da8392823300740078119027104ee13a8277076e49aa09cc38f2fee49e208cc62314c2099c6da838f24b102960218029014a158c20d974b2ebe2144237979c801f003c00e910e81f704f4448400f803a003c8a740658ad24aa2007c1f50192003c0bb802f0c462984308867b040e019407d841b035202442b8969502821eac3d393c1263e214c14181ae81f71844229867b0c46298400e81a9012215c4b4a81410f564c7c07d927924fe49ac0e6873130e6465207dd5a314d2134432b40e7828a44c2032c02f0ac6184433d862314c206a40738090801f032400e8fc7001e3ddc92b95711b6a49da007c0c9003a3f1c032800f041a03ec7aa90a71c7a628c8c2811905ee645a07dd89309f5003e064801d1f8e019409c862314c20694114801d0c462984308867b044608c4c8b813b09b21eac98f80fb047e003c85b423f889e645c3d5931f0f4a4bb426c813b0cf6104c017862314c20074308804325de057c96a8091052a0d9c33886730ec21d7411f927f0b9e17342b79509042508fe308867b089e19cc3ae844314d216bcbfd40fba4f203ec5344231a32a003c8d042238c4629847bc800f1ecd06963118a61034a088c114d24924b219e4007422384465c9cc8b4223aae246520d2cf672ae23d5209cc01d027206947bb8db524ad069601785630452106cba584fb27ba2154aa690a68273007401781a51eee43148cf804302da4bbc09c9272834b) (q (ReplayFast.packedGroup 6 0xc89040278062025c2b4800f016a009c15b8091036204fc0598f62804f00c40398df5027e009c059d8fb04bd01ce0188f3b083602e40399840814301bc07685690056003c05a9149056e024422e88530f4e49ac7b3813f28cd01be02884470ad200ac007806f0142083401880910362117442987a72e6e09d43a288b1015f15a422e885110964bb4001874f1cc605a4024804b174e02742a385491c225f2c14c84db0dd212546378871079e2052050c5690056024422e885b0fc241ac09c912e80df003c8a480310ad2003c882806f1be9025609c813f335901462b4802b001e160402880698e9e326c0de87692ada1d8c9d197cf06660cc41ce83c518861aa43538c9918022e5417c8379012212742e883cf02ca05846448c912fa21ba411587be80a315a4015800f00d20254018856900a102568eb9253251202d40a08f71005237d2034c02b0ad2003c034803100a301446fa4069a3ae4304944979102d20504034402b805602bc8934061800649e2015c02b00c20334891402b8056018400780af012a02cc0018f54812b02bc01580950e9e01840698f0a8057028404a85690e9e003c01580af01f6106c22b8853106251c41fc858f0302380c9d199f70c8209d400180b9202506060cf8c9b190212fc25e84a715ca3294647849f27160d3a07dc0af01db000c92440b381660602069c0b315210286069806101da02bc0508ffc81db034c03082c5015e3f02069c0950ad21d3c030800f035a034c07680cd1e7e02cc0c088dc81db003c03080950e9e03ec0e3874f0ad206b46668287088e522cc06825d01da1c4c18298fc81a7066403080d3001e018404a874f0ad206b407d911d00c254f47ac83f3263e215cc5196b281f702543a78061001e0a3407d4199801e018404a874f0ad206b404b819906be03347a981c781660a1c0e341818ed25f3c0c09a04838f111c3a28a90835b00a422e8df510a621643d38873010609d407d911d072e0e343c24199812a15a43a78061012e003c0cc835f001e018404a874f0ad20664066953d1ea5066603f802908ba37d442987a7010609d407d8199223903ee05b8a91316a5f3c17740d3819a442205cc41b27bd02be0668060814302bc050409580c2003c066912a80c302540309122812b018404a800324b1025604a80d30172532403080fb214a424c77880330836115c21c885281f7018404a80d3017207ac00781cb299205443a785690896188c22e88511096426c07d81ff035a071a07dcf3f005a106c2f780fa8397018406980b9299205440f5874f0ad2112c0078f5302de460c0d6c289014206b49fb81cb297d02e6030906700c2025406981eb221207740ff80a101723c2a0eec56908964934bc8885125da212c84d91832b963d4c02181dd261507fe019841b0bde61020f5c06102e1077614a844b0512185c2f286452a1e1c4c9c740d380c2034c89341bd993662d463240e380063eb2069c00f00c2034c895844701c63e9c3a7856908ba2144425909b1fb215fc0d6cc9b27465f82071c0e300c215a401781bc81c7003c030809501c6034a079c0032005038e895874f0ad2111c8ff8ffd006203cc59640d3812a018406981ad01c600cc0ff81bd2031038e80492390062038c89b41ad835a034c01980610ad23f040dec3b5165906b604a817d8006443a0b8c00f2255034e0308267012a117442987a701a62c64cbc901081a721e4101406180c202f4050406181a63f240698061088e05c47e2817d035a539477141ad8066106c128417da9ca00cc223817d044a115a0bec41b1d9d05c60698061088e025480090090ad2539476a802d0836611cb6f40d380c20254069911122b605243a7913304ee111c00782830e8a2fba0a4c00f22bd037e14182fc81a701840698db501be539478b40df801e15a406f874f029215fc1418be88293111c079c2750e8a237206fcdb529ca003c78d40d3a28a003c030869d012a034c06f914881a715a48a4874f01e6034c85796eb1ced034e017874f0ad2111c596827504ee1d1430b980d1ec2396464d8a910c8a168c2d6816f03961ce435980d3231d03ce9068f43005203cc22e40df8e9e037a079cdf5165a21641cb838d03790186a72806081bf02fc06f8a9081df1cc412340e38ade06b206fd8b52f9e547a046ce7726420fca030c095001e02340718061316a44cc10c80df01e64124822874f1936078454840dfa266003cc5a83c71cee09dc3d687a502e2208c97680df1f06434495992d50e62051414a83990506094a06fd13304ee1d3c1418bee80c3038c046869d012a003c899821900c23b7c07990431f5e41248228d3302de134c021874f1fc20a0c30b80df25da212c9e1930b0a86056c14a848f05de543c13682eb077e0da400f801b19364b6c0ee80ee81bf44cc821904510ee07d4c5240619cee09dc3d687a50f521eac41187a1263e01847c098ed1f050186007827702e24bb427d820d00f200cc1f1819f082e05f475490d12566010c96a8731028a026414a82970506185ca87826d05d60d8c0f5823907321e2c03080df029105f61f9825882e305f495b416fae8a1eec84d40e3a282023604a800f01c605bc0b8808d1d9e0a0c135408d806636d47c5808d1be905c66df81711b6a3d947ca8f8f050b09dcc76416f87c605bc1428fa51daa40248038d111a1a) (ReplayFast.packedGroup 6 0xc14124958e836f01cc89141b1800641b20d6c00324ed06a6001914e834f000c8aa41a5882a608cc0a41a1800640e20ccc0032189065e26784c70dfe126c0e6972f29a60ce4a3e8015046d0646001903e81cf039c6fa409dacc20212025c56709a65e0402588770c0e6672025c16909a65e040a1887710fe4bb4425999d0fc25784024809d0a8e182c0db804b0eb20ebc1e5418589a6158c0784181a32a62c493e4175aec21e94b874171805a35b202dc32f065a016c27e416b8006454a0b2c00324fd053601680950836635cbce41498006489a09cc003205104a6001913e824b000c952411f800644c207dc0031f8d03de8b0800322ad03c60a285b904d102ce338812526b502b601397f7016603dc0078027015a03c43a78c9a81e302cc0a440ed8c2618540ed40b98dde1bac2fc40b3804e03c407d80b9001e4e8c00180ed0e9e2a440eb81e116aa31bc059873b0a3655bc18b8c31071244c2076c003001e03b492d40fb801e03c49d180ed001e15a464d874f0006496a078c0270c2e29a2076d571004d02e6bfb85808167009c2d7800f048a578c20f84b30bf208bc30140af848a1742056ce03274629a2028c13f00a1009e013915b004e02860019150812b00b40d240898aea057c55491de80a300c40d8402b8122479a013c02b004e448a015c0af014215b4013802b001e44cc1e6805122be1d3cc318447001e0a3c3a29133011213b40a7952b27ee05d43a18e112f962cec5f0839118490226899800f28f2088c0cb80f10171014614180af0056009c05080ad012a02cc007915f0112111c0078745056e1d3c89983cd0ada083409f80ed00a203ec0c5812917c22c3cb678523023e2f6c5f8837f17bd03ee0948b6c80a31d140288c6916922e6c08f8497188e0dec61540eda26604fc223800f0e8a0adc3a783cd0ada05ac0b280fb01da2d52094d13304ee556c91240fb801e1d1405a809718d24ed456e8a8705c20b3c5e58c05044e0d2c74688ce81670a0c8bb800f2266457c15b874f079a111c2b6874501f602cc7f084df02c2151c07888832e9e1f3459d8be10236148c1c18c7281670adc3a79133079a0f8c2b6800f00f24674223874502c202cc07886052e9e19142918b3a81f7003c3a28c692e9e2e6c0b0919c812b009c05080ad1f9244cc04a906e81e3111c3a28af701db148cc1d40b98446065c05c98b5171102e61118197173502ce26f8161153102be050856d0056160405980a1004e44cc1e6802b0b0215b400780b908960a3c3a280af256e1d3c634950d219e05a40f68b9a815f003c89983cd0ada02bc0a1936d001e3e1c069950d21a502e605c80a1004e44cc01580ed01e203ec15b929881f7410c09f90cf2c761f7409c40f181da1d3c2b6800f09a6050cc52887710fe212c3d7854702d203c404480b50286629443f87af050a5a5caad8f4681e3050cb1d8fae81db15b400792b72092134c0a18731030902e6050802722664a04925814301724db47b480d32a1a42e2069c16930161edc0a640b9a502050c81598a510fe1ebc3f091e102724864aad90b8815f1d3c0de40ad804e4502050c02b004e43f2028c74517d5009e015800f00a2111c013809102e21d3c88e83dd059a31bc3b4956d1c064e8c3a283230c7e58fc06940698006404a013c0ad2a1a02b40348051088e009c015800f012202843a782b720460f34057828d01721da4ab68e03316a4e8c191996501a502e66379747152102be015802700a201a4056809101420adc811800f0e9e111c3a28bef0e9e0f3463780b50ad21174548885310b20b84167883110e63b745e98c1128e21e143c3825f044e1b0410294ea815b01a402884470056003c05c936d051e1d14076874f012202bc1e680ad18de05840b493b515ca06845aa814f20c102be834856902d202bcb408cce81db4db42b4910508ba2144976907730163c6a05cc051004e00ac0078fd101220a0c05c40d3879a06a205cc4470e9e15a4007874508ba216443980b91f520f34720878481731d3c0b480af015a0f3468e406980a2009c2b4802b001e45243a780b9202246ec069806907ba0b34637956d17ae2e2cc4381612305034e8dd800f214a05a41ee82cd01662e2c5eb80ac8173003c0158027229202e415b950d205102e6007802b004e01448a4874f088e02e4147874521f244bc1e680ad02b65fb410f40b98e9e15a47d58fed02d240841e681bd015a62d45eb8b8a815b2e9c0f68c6e8143025c223800f015a611c12f4051804e15a4015800f0b02014403480a1012202ce1ee82cd18c902862b48091014202ca034c56900d246ec929874f059a06f2034c56900d202e4050c74f193606f43b4956d316a1d8c9d183cd07920f1462187011c6602845ca40b980de40ca034d1d71fda1d3c225828f0e8a326a028c569017201a402840a182c2069c9e9800315b2206c25784bb10d632244498c8480a344ac2b48a11141e034c2b480a126da014478d40a18ad2117442988790141034e6df8ff923e63804847936d1e7600b420d8191025261048db86050b1e090205cc56900ce45243a78c9b0dda1da4ab687632f9e0f1434b86a7172a087c27a801f01e102ce04b80b32a1a02b2059c56925f25d2c429887900de02868288ac3204d01be0588a8280a35d2c42892ed301641da013c02b00a201bc050802700e7))) (q (ReplayFast.packedGroup 6 0x174c760834323e1053605580bd33024592055ca49000643140a69226809f004c20d869d009e03ec27d80ab083a5a6404840ab8006003cc4692a480eb166c0f0404f83ba013c009869d01f602ac03a841b2d32038404840758156106cb4c91030006106c15692ab2d72214c3d380752c7502ae09280e10cfe000c1f780ab004e4aa2055c4510cfe000c748841b054a2c6c14182b3003607dc05585d1031a064cb069903049e1bfcc8793c083bb004c20d84fb01f50736021879f0f665c449c9930a809f004c0e681dd311a000c81f8045009d0776c4681a1005a106c1f18003207e34a46968fad08b601ecc2096e110a6625cd1893d52d41073600980ddb11a106cc68401380e604f400980dd025258840d440658cfe009a009c1290d3a0374032801303521104158867d2ef20d9c0ee4165a44e079cb5d401381f6000c03280dd0d3a004c0b28091039a07663d3885323be49fa0b2c00324ee000c85b81cd0f4a4bb43d388531cea07b420981d924f252e40b241edae4e0736007800324f65aec0e641d9b22a139c227867d0afe4b549e1829502b6533446897e709321d7496d848d322a17342e793a70425004e07d806501ba1a740ec81a9012206c4001800f22a6121422080030cfa5de420f81ed0b661004a0d80130f4a1e9c976885325aa602c8ef829506ce4ab4242837c83cf1e9c42991df255107660ec82a70afe1214220800f0cfa5de420f83670b4a16cc20094a9002a14ac563873f28d2516a0ecc003001e431495281e7000600a4a0d87a525da4b549e192a9052a056c18681d9254507b613d96d7221d079e13d96d7244d07762d285b30575070622080df89da008a04cc67f01bd019609480dd0d3a026403281c12fee02440019155008a454a0e0d7f9090a15fc220841f08020a9405b8011002a61ac9848435086e397429540e3800640f2032d571024a038c0e080033176000cb5d87a710a6019422e41c181c640e420c9051056e41340ee860732aa34dc42894311fc60a940e041dd88ae414a071c003254e0114b3491dc8133037434e80990352077407180032ae24322071c1dd01c6000c8658003040a07fa071c0e303bb079c0ee80290086139c2bc94410262519c97787a502b64bb4c8692d5052a1214220961f03d75de420f81ec83bb000c0ee41e78006079c0f5820329f248b2101c0031d36110458887a525da4b5414a9779083e1214b0f81ed8b66100400980152bb652443898e1e83d7181c2738579083e5104609813111521ebca3341e7800640fc30380031a5e010c2209779083e12142c785b32c3e100400980152bb6079c70f409981ba02640f5820303d9081613d96130fcd080e0019155161a000cbbc858f02fe1f9a0f6c09900065fdc8a941eb8132038c02180032076398c04897f91fbe5d14976885108ba081c8204099800655c495280030131079e38f87130c525244b5b88a0813307ac01480992166435ca4a827d1c7502660f58029013203249098b2c8133010c0148079033e484ca0d8b2d0f5a1e94cf788a7115e4bb496a809925a2181c14b81e731b6586cbe092cb1d8e1ccc39383b10a6e194cb8485830b920f9ca9141eba04a414482690530ad2117442993d503ce09e4a7c900681bb01cc06e813c8387050c0f6804a827b000c788410b8c2e646206ec12901ba042a073c159148103760e1950d01ba10640e19955056e0f9434e813d01ce181c20f82ad03d649c489b8d3f054a53e40e090091fca653435c41eb8c4613e41f0997b13d1037634e81c3027a039ca86869d008a024405b8d2f055a40ec2b182a529f207041028fdf20461ae443e80dc827b039c0f5950d2ae20adc156841932aa44e46a29055054a07047f3813d20ba5acc46098a4838305e405180a9003200442158435038204ba0f5c0e72a1a0776ab8903c81cf01fc0ee8045012200a4a988003055a44dc2b180e683871a740ee81eb04060244bdd885327aa21e4001823303863eb40b390b08387080c04897bb10a24bb442993d510f2000c119804316f64c2c14a8219088a00f40b391911cc20a04d1481c2843353e4801820d8d72408a101c003040653e4102d5292005080ea948003204609e423e904083d707ac0ee41ffa9f242620f5d4f90006443c001827b08fa455a0eed57102d5042e0f5810b000607749bd41eb8252042c0ee869d000607aa0f6c72d04e507ae158867d06ce090c7e341dd821607746d1809083bb504c0d34185854a2c6c00d80a2821704a40ee81b102163f44a7c818522e615bc7169118830b55c48b7410b83d607b4b6b810b001e000c91592af030a4aac0469138830b010c001800f030a506c3d292ed0132056c96a829503b1061610e922a82175b5c0f681eb0052000c085817f07564ab40c2913c82ff09f413d920e8217107c33e869d089e15f4153861d2e3a0764132817f0166154c085991a83db077407d40f184fa03c20f5c1dd0006024407d8029028212848ab41e1adae400a0eed52903ba06c45bd809083bb07740019155001e454a0eec1dd000643a20eec4450006024483691311b3a36840ee91550a0a45420eec14301a6012a090c281265a0404090850883b7000c85b41d789a666720e6d6d70006485a0e5c14b2a69071e1d5913c837b1cd42cd9647037a20dc2139888837b21ecb23401783e2522c01b836f002e) (q (ReplayFast.packedGroup 6 0x18600180608123004c02a936d017d01560b58073019a015400180e903c6024406d97370f5a1e9c453885323be004cb6b97a10b1e586c95840db84fa047a066c1b7019a015400180db03c6024406e96bb0f4e214c8ef915681bb01540188003245205fc186922e81b7000c029921724f200bc13d8176819b004c3b5805501b6024406e803100063744066814904f6077a066c0db01220374018800302fa670413d8b2d0aea4ac4066801281bb000c029921703b25aea030c053242d01560db80fb01c6018402a8013016a037408280db012241b42b581a50aee004a082c013016a014c0ed40dd802602d4029805d217a048c8639815082a20cc42a80db0122117c86d406181f6038c02a80fb002602ec01a826300c2036c0488e6300824d32030c06100261dac05d803504c6036c00192291d2a62bc2099307337a58941409813089221040aa406180c2000c00980bb04c6014c69a927c80c3004c05d80530c96018406d80911cc615ac004804d08ba03744289797030103a6029812880c3014c03040dd802602d40298091216e39bc7399277038649aa038c281306501ae05d828b02090156039801301f602ec14880dd002603ec05d80350ed602d402a805304c653942128091260e01c46f79247337a01ac119817d01d21054086818f20da01045b59190821b166c2878dae81d3004ca728091263620cc42a93f080d705240358415229d01ae035800324e501ae0098263017601ac69a916681bb004c07d80bb05220372071c2f300250376009805301ba000c90b94e5012217b406840dd80aa014c0d640dba9ca004a044c6950d4216fc654405589ce0154227808901f50336212867d089e139c2bc94152ffe07442e785cd0eba1d849d39619032d01560398013019a0154033c0bb08924c9a02ac0cd00aa036c00180131a5e019c2bc842504aa00dcbd0827f03e2513c03485b50b4e60240e48ac103de0b4c14f40db80260954bd0827f00d20854a2e9836819b004cc9e80cc81a3014c001926a819b000405f80f304f20644c458f26817f014c09c4055802606dc05f805480d3095401b97a104fe666202ac013296e06da029c1b700d2003c001915300a6000c03496d702fe0154066920f005e071a066c05300d2004c068823f0121015602980db0122000c03496d7002645d40b24053819a5b5c0344039884200e4131867d260a0fb42d291c900aa014c08696190d66186c155875f06da0f8499e40cd81b603340098069001e589c04881a10002038c00185ed200500067ff80012045036e034823f002503368ba801280d3004c8ba8069002602ae05a81b680d306a4009957300d2029e0098091014353940db40698142000c92d800322a60284034857108ba214c9ea887902ce11140018013332a4dc42c781f301fa483a034c0030142429c0cf80a1018a15c422e88510c0e01a40eb80030ae2004c07480a704ea607481d40698ae2117442987a7000601a4b5d9200814f108c2db9603306e12b4a8584a5008210ac25a88f92e0d02860d380a12c4e004a050d4f90006443c2b8845d10a64f541ff8003041a40f204ac55d26fa555a044c4490a1101f6225838a80eb19f49e84013802604f2027c135009d01b60dc8a530f110196ac582d30639013e1e680888027000c890806d2a1a01b4027801307de01d429c807d0006073cba588530142019404a40a180060fbc0329040812b1e9cb1d813f227901f604883ef019a02dc152955b0506185c559826d23d2061400d81f7014e10d42bf95bf088e191c2958487340501d60368013083601f404a800300ea4aac050903c80eb000cc468045207640fc03a825e81435934bf9409582d60244a7680dc80fb01b4009807d014205ac001988d008a0252050c003002603748a9407d80da1a74156809080db013c00981dd00da028403e80ab0892036cc34825e81b70fbc33f802721b502aeb4883ef0cfe009c848407d8026013c0ee806d014201f4055907307d2097a055c07d20ea41cc055906480fb0a0420d83e301b2423484580db0076627486f807d09be625c0e940db81b2423420d9081263620cc42a832b2e950286036801301b6010c20d99b50141036e0ee8281009e077404880d988920544b54406d8362004c02781dd00da535c2bc8091051e1124016841b01b2053cc4e819d0126005423a8cc328e20b3c16988310399036600190e922ae15d4cd1406d8026013c0ee806d09ce11242c981a680db01b40b54095adae40fa036c6070836116c42c88af2f82214497698af008605c403698292d864f0c06d834b05320a5c97d404f809e543404a40ab8b36097a04ac1b1012a003c0b58013012a0364b6b8003012202ac88740d98026013c05e8043083603640018a49221d0366145867d04ae2b7c17640ab8836166c98d973b105e20cc9768855060d02560d88013009e02ac092809508365c64016841b07f2163c2e9816a812b292406c809508360534419885527e25acc8fd414d84ae00b420d98f281b3025406c4125824a02f4cc0816a824b000c04a915481b3000c916409580f600b420d83e30c0e116cc4b96e1012a60a4429885909fe4f5445798db2f8268c2055c013009e053405580d9056a049206cc1990006489c021807b005a106c1f196e108b602540b8806d10a2163c11e823b03fa4bb43c5846501b2) (ReplayFast.packedGroup 6 0x78405f814109f2003c09083e103621cc40734121820201fc04b81130182078405f814109f2003c39a83e101cd044e01c81e1020202fc0a084f900fe003c09081c304fa5f1c3d687ab10461f7c0668d81043a044a090c071084200e40f08101017e050403f800f013a06c439881fa813b050427c807f04fa1cd4be3809d0f5a1eac0ad8823263e654c1b18399035606ea05fc1010072003c0f08121011e069405f827d28361eb43d2882325da03f40ad964501b903f60f0800f034a09f403f80fc811f023c0384121820201c401c81e1027e01fc007917501ba069413e8085013a1eb40ad882301fb654c0d0836301f9040603881f509f204840808170824300e40b88071088a113c09041fb89f205640f083e11482072c1e6815b1672654ca0f83b328965d342c341f580e2049c01c81f50072113c11a807083eb069c0f399c881e31c5ca73403982ce06040b4803901e205dc09bc1fb2a7103c60b381370072060400781ad0ace134c07881e0826f01c48ba817c807307d401c8167001e06b40c0823f02f9012e0a180d3035a063c0b2804a807305dc0fa803902e1022609b8134807300e400781ad0b02032400781e107c2022201cc0712a5a1224240842125c2003c2358cb3017600e20fac0712c4205c20e5c5cb2c8903f609f8d8081af0f740108a5480db03f4036408980420f7411d8c6680e3003c038408389ce4bb4744808880e306440d680d7010601c40b881c583c606da038c1b70cfa02f40e581d1050201c43ae96d12659020e0e281710106025c074841709f606da0e2c1b70106035c18d817d03ea059c0748417063605f433e81c5026a13cc2279775105e4c6c11941f581d2105c0b385612dae014c41a81e0838b03a422784d9047221dca1e80f683130624bf340d78106010c0fa8181038a05f40b880d7036d06fe20b80e881af020c11f81670cfa02f40e5813502da5b5c15382812a6a01c4029948901ae595c0df859b292e65eccec8ba0847f602c3d98879047b5e040f041c58106071402181f5830206dc0fa81e32b6e059a0e2c0e9010605c40c081b7038a535c0b341c582d24f242cd82328113113c2bc808911565f9c96d408382ee020c0c84089889e139c2bc9775082619f40e24083811201fc041844d036e03a40d6803103c607d40b38adb044a14140c0408381d206dc34e81ad0062025c27d81e30826059c33e826303ea2b6c0418181038a1e920fac1ad04f608ca0e2d2ed2c8a056c8e4844f09ce15e42ad81c50aae1d7430c866509321acc37d8600838b0134976883b2c8a4bd40ad829505a902260db81f52dae05c40d680bb006a1a7433e8263084a53941f68089337a0abc17883b907c207140f0823b047a113c5bf843d0cd908f62c080c9150907d6c9e8170825b07d4096423b8e5e1cd40d0423987ca01ec40686052b6108de34d995084675b5c029422f84fa0782080c44502aa0402115c0292bb1089607495d9026906ee15481bb11b507d60af81f4844704fc13e872f27f5087e14193c5013108760ad836332a508661d287b32cf102ce1b380b280cb0a0c03241bd84f206f204cd935013102b629a80ac84272cc4125413b8d5204ea095c41f02550836228833c825b04b4015420784fa021a0fac169023d000600081f4822b000408a419580020652010c00100410816000985482130004084420380021d6a0ffc00122ed07f600099f483f7000498e41f780023aca0f9c001258107be0008dd683db000475641e780023a920f0c0012265077e000904883bb000482341db800247aa0ecc0011d5d074e0008ff0839f000482541cd80023ad20e4c0011d55071e0008f848387000494e41b980024aea0d8c001258506b6000915c8353000492e41a78002410a0d2c0012569068600092b8833b00049594199800241120cbc001257d064e0009282832300048a0418f800236a20c0c00122b505fe000915e82fb00048ac417780023c4a0b8c0011f9105ae0008daa82cf000487e4165800236920a9c0012579054600092b6829b00049624149800246fa09ec00123d904e600091e4826b000487541298002469a092c0012351048e0009180823f00048d2410d8002468a082c001233903fe000918681f7000494f40f380024a6a074c0012299038e0008f7481bb000494c40db80024952068c0011d1d033600092a0817f00047c040a780023e22048c0011ead01ce000921880db00049014061800248da02ac0012461014e000911080a30004802404f800248d2019c0011c3500be0009014802700046994003a0de0006001801303f606c402a80132a9601cc01780a70006013c029803300023744954805124e50006027801300aa4db40d080a72f762144976804910b61f8442c887310a621e4009805526da15c4001805d208200040a183cd0bd61cc40364053809e00bc053800300a600c46e8922680a7004c02a936d01e5013e0278053005e00c4053800300c22cb413b913080c30154223828300264db40cf862314c215842ba81cf1d4603fc297867f278a042c2d1957f0e721acc24c847302a5014e017804f014e000c9178051241d013e02a84470506004c9b680a70006188c53080531a5e410433f980d0216009c2d685a300021ce4359804f093211cc7ef402f814e0244030802f000602fc596827701a102fe029857524fd)))) (q (q (ReplayFast.packedGroup 6 0x6b43038bd510ee08f2006c1b7001a1a740b58034801b07840b3800d036e0a0401b818102ce010c0f0800d036e0a04047816b0322012401680e9010a00ec0f882570436085c2c785e70b6a4e0c0328041303d00de0a181b700f6134c2b3980b009606443d9844b0cfe0f8c6b4400d82ce07840db96272ae2003401b81c7009606e2006c1e102ce023c303804d030206dc0b3808f083e0122004c3e3101e00f2003c00700120034003c4d90c0e086403b80070fa25d62034c03703010136bc081d710ed003600687ce809303a400b8281006e078434e87350c0e01340b58049088a4b84bb580710b1e1224a39806b00a609e431794ef11420dbc034406b8b56022a024c18f02ca0f9401b8607002e14d403d8091032201ac0bb802d04ae63542c7806500fa20bc02484d5101902460f0816b010b005c01b85350d3a050c39a860702ca063c0c88053037a00f423b93d5009200d601a817680fb4f549ec80f6806b109401a828101760dd201bc037035901a6976952f04dd00de01b81b680c7168c9e24037806e059c00b844b00c6185c33f810b0bca0a2427981e109f203a49c7836f04e2007c097815b039603da031c037002e13e404b806280cb105c1fc406382aa0a2422593f53416024c00a8065018d012620b802d00861e7c3d9883d00c6012497a97852fe203d414b966480835adc4174037802e00c60db8037000a15f40188134807b09e4c03403789b2023c01b803d29ca05da01ec0050afa00c405e81bf01d200b403d803d2f060fe4cee81ac807b163c03e81ad0b362d9c0294031817a05ec0a58ac500620efccf840378322005ca9481b6802f005c0b8403182965bd42034017836e005c0bb869d02d600c404b828301d218ac59e8190806300c400b8097036e05dc01b81910c5603a201bc01702ee00a401e85790d3a05ac2738441090a5104b0f813101021e949768085052a07aa018c01702ee06b4014807f006200040404031811e1eb445381e11b2e03da00bc00502fe005c01881b700fe01ec0be819500a602841018167008202040c087ad0f4a1ea4453882325da03a4112964525ea0f94026815b052a07840ac995304ee507c1b1801f0196562c3c781ad0e6a00dc100839a802f06dca72803102fa059c0a081b72f42163c018876b00ba01fc074806903c2056410a80910f66591400b81a3035a158415440918f4e4f54b1d803701220642018d175032206dc0b5809500a600c410f99c1035900c604b81b7000a45d40c8803129ca059c112809500a605ac3b5858f316606b433f84470132042c22a8739004a4eca04ad4e502ce10948ba819100621c940d6860701ee088c0f040918b7606b2045c27f03e264e41b781ae807b060401e8177026a05b4a9c811503c100f60c0803d011605dc0b38169026d022e27697f903220244047864b012e022a048c1c5035900f60be81e102ee0514014803d0101023e002817e80835a543d2884b25da023a01bc60704fa4c32012c47f2c11005e9a0948b03e20a54151836326164bd408b804101c603440828037002e0092047c56709a605a40eb864f2cc5021696a92f501c5020e20f84370862539c2008715185101c6240960880db107c220857f2ef212142c785a50b66026c6ac862e80b707cc15b81c280ab074c0ee804503bd00fe0ea81da804300ac0a999b101e5001600781ad004201540388005010602740f0827d010a1eac98f808f00fe055c1de857d001e025c20f803f0122030439a84d90a2211d404d806d0a02016a036c0c300d9016e30f857d089e19f4bff81d10b9e1d843ae80be807f107c0f0809d0afa113c007803f0aba16dc201842f282e016c1618107012a08843ae855507c208ec25284a3167e2a9c5a38b0502e6017c05340c1811e05f205fc103025502760db846b049902460108134811f01c4ce68082810b506c0bb408380aa00840f0813502ea060202ac05502e201c42228209083e5dac970848109121694084406d852628ea02ac05502e201c4010841f2c4260040f0806d047605f410281fd1561015603880052a5205c2010c1b700e20014010844f0afa05ec27996f103120214a0c855b093200e63ae802f824e107c0174021801e06b403880052ff20084b6b807f007207840008181032a081c01ec7ab263e0fcc07b403980e20014bfc817c805f19f430f94ef2afa679a010c1b7000a01c40f28170800b059c01c8021000a020c01780ff04560242010c0210073020c890402181060524002802f00fe020c04b80c5001e01c401c802103da19d40e396970f4a4bb41aa809523fa0152010c02f007213e403f8083012e031400781e100420f741f0949c8073020c01c808f0351001604180db02ce00f40389175010600bc0d4800501fd00f604180db010600f40a440558526035a01ec00f035a00f4017803900e2108404e81e0807b00e40389175005e01fc0418097018a003c09c81a501ba12c402a96bb0f5a1e9441192ed2c8a056c07e402f80e200bc01e80be805f020c01740bf82d61a7403896490071021627993248107059c0748101007202fc0f0807f03fe039c038800f018201c413e80850f4a4bb40898083020a057ca9c80e2810701c49768127319e07bc041810c822745d406e98cf0219039e0028134818304a40d29175038e08ac0e140bf820201fc04b81130182) (q (ReplayFast.packedGroup 6 0x4400b81e100421a740bc80b700b20f5c1ea833900ae5e92010c1e7039202340194017800622d4002401180062acc002c00502fe000c15b80e8800b000c33e82b1000a13b40088017104a4d9c08c822c802f000c008869d056219f41b3845300f200142768021002e0094218867329d24d9c2e785d50bbe08b40c5804a804b000c06f80048043000c002809f001e01740e08190802f000c00284ed0046000c0088017056219f41b38453000a13b4218867326ce4cdc116806734660d6c01081470a4a1322010c00308620ac427685211569005e001869d056219f41b3845300f2192c00284ed0222001c6539367045a062c0ae818325b61c0403385210a320cec00b802117fa318c6388bc118761aec0124021867600846438c5517a2303c012c6f9074e089c3fb88bc8043315c5ab837703c1005e00b877b25ae30345e78c53044e0de4108833e802f005c35b86f9186e08a45fc87571179005e5fd8b3718722efc1d38385044e08449e9401180060ac433e8367000a027c007845309da1a740c6803d0af250cc012801101aa22ac3ae807d0322006434686fd00ba1d0c28280cf0a520b6c003ce33000e1df43bc8c6a800f31b43bf8ca2800b000c002818d09e6001c00793b100860046001818d05624b8c008869d09e61144a0c80790cfa01c40418673003a00e2003c003000a018c003950d0006013401f80b502ee00dc02a8045010a5a5c0a681910f561cb42b9841f263e144c23a855d009e09ecc53858f054a101400880d4800f019400140058006160400380050cfe008405680170279001600180070076032405a8177000a00ac02a84d303c200a40a28a4501de06c2003c003000e19f4016882480bb03340d8807b039d00b69b3800905b64cb2004c2130005001e001950d0006002433e803f001219f433f8006805701740d24007800600140038063056e022a004c0030192160405a8177001206740158197005a0664014969702821eac98f8021001e06e43969499084e08bca02402d80de000a004c00300b6032434e8009034204f406684d3056e053422982b100d1002602d802d0192160434e80ad001203e471993a3046e5afc386807d06661b54cb1400980061604056805b0d3a1bec004936700d61d8c3b3807d03161ab4678406b8006248c9b386ff00b603242c086a909ee1c540359357093a019c031804d00ea1cb40588a8480eb000c026803f00ea0114047406780061c5434e845329d21d7c2e7806680eb000c20f85df032253a401f808500a900262c080c900ea31e420f800880eb000c2c080c9005a2b6405680b502ee017c5e38a830bc202c4165866f00aa00fc026807700b900b600182a5005a19f433f802100ea0544045c00303e6076c01d809280eb01d401640218042000a03ac003056e19fc33e803f2a1a001a016c0030b0202d402d8075012212ec04584c3005a00fc0108063015a0134049c07700a9024606485811c6603e4b5f83330646043a03ac00301921a740d0813d22da134c048814d08a601a603c8069039e02c49d8818b00e901a6001800f036202d40bb8029028201a2048c003056e0332016d76b0059023e064858102a2076c0f981d903ee054c0a6872d1806319c6458c7b01f60f3c1d0840909221fec64a82270bc22f22045c003016a0d8402d869d08a601e408740078006001c0264089b35a06d2002c003000a06e2042c003009a011403d80fa80fb000c35994690b9a53a203dc003016a685c0bb407980060c9c19981870d1901de0018141016a05dc01484d30ace01a2035c003030e623a034ca4503c1019e00184e30d19019600b803e80c7000c0a882b701b901760018139008a054202dc00301a20adc34181cc809b016c001404b81721952024c14500522bb2021c44d004501060018167035a01140bf403d80060634228951680775434001403789f21b8401ac0032cd206da018c14d019a073c30383e500f24bda016c0032892002200fc47532d26172004c009003e05da004c19100ba0024001401f8156000a00bc0b5033e00240c89571036d00260db8009001b06b4074800f056e05fa004d50d02ee05c40df8790800f011407d4005805601140a94003800606dc0748017000e00140fc803b0516019cc4e962104ae06440048177026a057cc8e93c8800b014c0f0801f01d2023c002802d002e0034003402d84f23c9c20b8176803f001cc9e8016801b58840c84009836e014c0b3828b01b1001600b80050359001e003817c800b001c0be81b72d22059c147936d0896001404b817701ee0034098814f03c2034c0c084e70a8219fc031810b04b6007c004400d9aca005414793ef0896024c34e80f702d6562c16996050cbe009a004c69d2d224db439d87390a2e148c293854100121acc19b8329021e5c82004c13b08a9001e00b8009036e03ac0034009835a07840038031001a00b4047860700f61cd40c0805309a60022006c1e1005a00340478607036e001c05e807b2a4e01cc13c803103025fac450947b032500b60478607036e001c05e816303c21cd4993843103fa0a2cc9c81f106c64fcc34b80a50b1e18a4450811d026900360db80072a520f8c0c84007805a14d4006808f02ce04d40038068805b00340478167030204d42b3802d02ee05bc07b402d801a059c0448135030204b40db808f26da) (ReplayFast.packedGroup 4 0x1c30e801d29d2173c106400780b61a7419383230dfe098400b8007083e1804cf385cd0025001e001801708ea0984158800905d609d400881912f9a001a00bc05b0d3a003c00880170322001c20987910359001e001826105620024175827500220644b9b87ab263e1ea441986ff06460c9c34e805b001e02d40bb80290002679c2c783f90cb6337420b8105046250f406e857901f2001c3ae94b4802f000c37f8323064e114420f99e70b66005ca92861b2ca251a200bc003083e1bfc1918327056200043ae802f2bb60064cd2854d25c5004e001955707fa153a004c00308a2002416d80010335004601d8170800b0c9cb00400181ee000c0008025002200140f080170d3a05e405b8059006a0084081986b0032006c68740018006004400294490002078400b869d083a00d40d381cf03be01440cc873100260774c52860704f25002009c003000a00d4a2481990026073c34e841d002205e405b80590cfe009c05685af2bc603b420f8a69096602bc2fc40258006004400294490002078400b869d083a00d40bc80b7016a05dc0148025034245b403084d304ee00c40c281b0804b000c002801102f202dc01281e90ac205f40018005006a07840bc80b7016a05dc39882a50152028c21b801b04da060413a84d3009100960018005006a))) (q (ReplayFast.packedGroup 3 0x5aec3d2883b0562114c0f7869d00521874bff82650b82296c208801b002a123c9718005016603940068441021a007cca2400d800603c4011400b8016003c004817e801706b40018011026602d40bb802901021e943e5800d002e006408d83631c7e002c0b087ab263e212c00382b108a61a7400080530026064433e80e928621814a9288c331361d241e2800503c2639c2148cad2f02158416c817c8033001c0c04017adae0032009c00300221e4405a8177005202043d587df0f5a1fa413d859b07f6083c10586c900be02240d9856d07a50036008807f00810026001801100fe011400640078cfa000c02d869d0562) (q (ReplayFast.packedGroup 2 0x1ca004d4f900a50006074800902fe004413d800503c606443038001026a000c00880050d3a02d40bb802900fe0004a1888a10f4a01b41de80868013001401a8180800f000c070800582ce0004004800b024a5b5c001800b00020024092800f02520044082807b0322107c003811f016a05dc023867d0246) (ReplayFast.packedGroup 0 0xdb8003000a504c0008007035900060008003000a00440f1800929da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39933 : (runProg 6 (evenMask 217) (s39933,get4 s39933 0) p39933).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 47] [4] 0 0 (by decide))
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
  have Z4581 := (m.poolC true [35, 61] [4] 0 0 (by decide))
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
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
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
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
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
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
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
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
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
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h24 h38 h39 h56 h74 h85 h94 h99 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s39933 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,Z6949,(R u1 Z3 1)⟩,⟨Z892,Z4628,(R (R Z7503 u24 24) u99 99),Z892⟩,⟨Z1760,(R Z5568 u56 56),Z1760,Z1760⟩,⟨(R u116 Z2698 116),Z6343,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3750,Z7068,(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1124 85),(R Z4884 u8 8),(R Z7742 u104 104),(R u85 Z1124 85)⟩,⟨(R u108 Z2145 108),(R Z5785 u56 56),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R (R Z2909 u104 104) u128 128),Z6564,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z596,(R (R Z4035 u8 8) u56 56),(R (R Z7197 u10 10) u74 74),Z596⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5083,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2336,(R (R Z6035 u10 10) u74 74),Z2336,Z2336⟩,⟨Z3105,Z6746,Z3105,Z3105⟩⟩,⟨⟨Z758,Z4344,(R Z7312 u104 104),Z758⟩,⟨Z1508,Z5252,Z1508,Z1508⟩,⟨(R (R Z2485 u104 104) u128 128),(R (R Z6175 u10 10) u74 74),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨(R Z3285 u56 56),(R Z6857 u104 104),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3599,(R Z6982 u94 94),(R u65 Z32 65)⟩,⟨Z935,Z4688,Z7529,Z935⟩,⟨(R u108 Z1859 108),Z5598,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6379,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z334,Z3810,Z7092,Z334⟩,⟨(R u85 Z1175 85),Z4915,(R (R (R Z7775 u99 99) u104 104) u128 128),(R u85 Z1175 85)⟩,⟨(R u108 Z2251 108),Z5866,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2936 121),(R (R Z6599 u99 99) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z654,Z4120,(R (R (R (R Z7229 u10 10) u24 24) u74 74) u99 99),Z654⟩,⟨(R u91 Z1378 91),Z5121,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2370,Z6061,Z2370,Z2370⟩,⟨Z3160,(R Z6767 u24 24),Z3160,Z3160⟩⟩,⟨⟨Z778,Z4432,(R Z7365 u99 99),Z778⟩,⟨(R u27 Z1558 27),Z5301,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2565 u52 52),(R (R (R Z6199 u10 10) u74 74) u99 99),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3353,Z6885,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3649,(R (R Z7008 u99 99) u128 128),Z88⟩,⟨(R (R Z1012 u24 24) u52 52),(R Z4766 u8 8),(R Z7565 u128 128),(R (R Z1012 u24 24) u52 52)⟩,⟨(R u101 Z1936 101),Z5688,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2801,(R (R Z6462 u24 24) u104 104),Z2801,Z2801⟩⟩,⟨⟨(R Z401 u104 104),Z3860,Z7135,(R Z401 u104 104)⟩,⟨Z1199,Z4989,(R Z7815 u104 104),Z1199⟩,⟨(R u108 Z2268 108),(R (R Z5963 u10 10) u74 74),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z2952 57),Z6663,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z686,Z4192,(R (R (R Z7249 u10 10) u74 74) u104 104),Z686⟩,⟨(R u27 Z1397 27),Z5156,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2401,Z6089,Z2401,Z2401⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z6795 u94 94),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z807,Z4508,(R Z7428 u24 24),Z807⟩,⟨(R u91 Z1596 91),Z5371,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2594,(R (R Z6226 u10 10) u74 74),Z2594,Z2594⟩,⟨Z3432,(R (R (R Z6905 u10 10) u24 24) u74 74),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3712,(R (R Z7037 u10 10) u74 74),(R Z162 u8 8)⟩,⟨(R u116 Z1033 116),(R Z4827 u8 8),(R Z7673 u24 24),(R u116 Z1033 116)⟩,⟨(R u57 Z2067 57),Z5716,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2841,(R (R Z6500 u94 94) u99 99),Z2841,Z2841⟩⟩,⟨⟨(R u27 Z528 27),(R Z3980 u8 8),(R (R Z7174 u10 10) u74 74),(R u27 Z528 27)⟩,⟨Z1244,Z5048,Z1244,Z1244⟩,⟨(R u37 Z2294 37),(R Z6000 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z2999,Z6725,Z2999,Z2999⟩⟩,⟨⟨Z728,Z4276,(R (R (R (R Z7271 u10 10) u74 74) u104 104) u128 128),Z728⟩,⟨(R u91 Z1430 91),Z5196,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2435,Z6116,Z2435,Z2435⟩,⟨Z3257,(R Z6829 u94 94),Z3257,Z3257⟩⟩,⟨⟨Z823,Z4572,(R Z7459 u99 99),Z823⟩,⟨(R (R Z1658 u94 94) u128 128),Z5463,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 Z2682 116),Z6296,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3475,(R Z6924 u104 104),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3570,Z6954,(R u1 Z11 1)⟩,⟨Z901,Z4648,(R Z7509 u24 24),Z901⟩,⟨Z1773,Z5578,Z1773,Z1773⟩,⟨(R u37 Z2706 37),(R Z6357 u94 94),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z287,Z3758,Z7076,Z287⟩,⟨(R u85 Z1131 85),(R (R Z4890 u8 8) u56 56),Z7757,(R u85 Z1131 85)⟩,⟨(R u108 Z2157 108),(R Z5819 u56 56),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2917 57),(R (R Z6569 u99 99) u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4048 u8 8),(R (R (R Z7203 u10 10) u24 24) u74 74),(R u108 Z609 108)⟩,⟨(R Z1328 u10 10),Z5090,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2348,Z6041,Z2348,Z2348⟩,⟨(R u57 Z3124 57),(R (R Z6750 u10 10) u74 74),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z763,Z4364,(R Z7338 u24 24),Z763⟩,⟨Z1512,Z5261,Z1512,Z1512⟩,⟨(R u121 Z2516 121),(R (R Z6180 u10 10) u74 74),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3290 u56 56),(R (R Z6862 u104 104) u128 128),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R Z6992 u99 99),(R u1 Z36 1)⟩,⟨(R u27 Z945 27),Z4704,(R Z7534 u99 99),(R u27 Z945 27)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),(R Z5634 u56 56),(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6394,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R Z350 u69 69),Z3817,(R Z7112 u24 24),(R Z350 u69 69)⟩,⟨Z1180,(R Z4933 u56 56),(R (R Z7786 u99 99) u128 128),Z1180⟩,⟨(R u108 Z2255 108),Z5874,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2940 121),(R Z6611 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4144,(R (R (R Z7235 u10 10) u24 24) u74 74),(R Z666 u69 69)⟩,⟨(R u91 Z1382 91),Z5127,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2375,(R Z6065 u99 99),Z2375,Z2375⟩,⟨Z3169,Z6773,Z3169,Z3169⟩⟩,⟨⟨Z784,Z4452,(R Z7375 u104 104),Z784⟩,⟨(R u27 Z1565 27),Z5310,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2574,(R (R (R Z6203 u10 10) u74 74) u104 104),Z2574,Z2574⟩,⟨Z3375,(R Z6890 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3663,(R Z7014 u104 104),(R u1 Z99 1)⟩,⟨Z1018,(R Z4772 u8 8),(R (R Z7643 u24 24) u99 99),Z1018⟩,⟨(R u101 Z1940 101),Z5693,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2805,(R Z6472 u24 24),Z2805,Z2805⟩⟩,⟨⟨(R Z405 u104 104),Z3864,(R Z7142 u99 99),(R Z405 u104 104)⟩,⟨Z1232,Z4997,Z7835,Z1232⟩,⟨(R u108 Z2272 108),Z5976,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z2956 57),(R Z6670 u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z697 u10 10),Z4220,(R (R Z7255 u10 10) u74 74),(R Z697 u10 10)⟩,⟨(R u27 Z1401 27),Z5177,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2407 u39 39),Z6094,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3211,Z6800,Z3211,Z3211⟩⟩,⟨⟨Z811,Z4524,(R (R Z7435 u94 94) u99 99),Z811⟩,⟨Z1616,Z5401,Z1616,Z1616⟩,⟨(R Z2618 u52 52),Z6238,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3439,(R (R (R Z6909 u10 10) u74 74) u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z179,Z3718,(R (R (R Z7042 u10 10) u74 74) u94 94),Z179⟩,⟨(R u85 Z1070 85),(R Z4838 u8 8),(R Z7685 u24 24),(R u85 Z1070 85)⟩,⟨(R u57 Z2080 57),Z5737,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2850,(R Z6522 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z550 91),(R Z3996 u8 8),(R (R (R Z7179 u10 10) u74 74) u99 99),(R u91 Z550 91)⟩,⟨Z1248,Z5060,Z1248,Z1248⟩,⟨(R u101 Z2307 101),Z6012,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6730 u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z733,Z4292,(R (R (R Z7282 u10 10) u74 74) u128 128),Z733⟩,⟨(R u85 Z1487 85),Z5216,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2443,Z6130,Z2443,Z2443⟩,⟨(R Z3262 u128 128),(R Z6840 u104 104),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z828,Z4581,(R Z7465 u104 104),Z828⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5490 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2686 116),Z6309,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3495,Z6932,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R Z6972 u24 24),(R u65 Z19 65)⟩,⟨Z920,(R Z4659 u56 56),(R Z7516 u94 94),Z920⟩,⟨(R Z1791 u39 39),(R Z5583 u56 56),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u101 Z2729 101),(R Z6366 u99 99),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z296 u69 69),Z3776,(R Z7081 u128 128),(R Z296 u69 69)⟩,⟨Z1140,(R (R Z4900 u8 8) u56 56),(R Z7762 u128 128),Z1140⟩,⟨Z2188,(R Z5843 u56 56),Z2188,Z2188⟩,⟨(R u57 Z2926 57),(R Z6580 u99 99),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z618,Z4080,(R (R (R Z7207 u10 10) u74 74) u104 104),Z618⟩,⟨(R (R Z1354 u74 74) u94 94),Z5105,(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,⟨(R Z2354 u38 38),Z6047,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3137 121),(R (R (R Z6755 u10 10) u74 74) u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z768,Z4388,(R (R Z7344 u94 94) u99 99),Z768⟩,⟨Z1517,Z5292,Z1517,Z1517⟩,⟨Z2547,(R (R (R Z6188 u10 10) u24 24) u74 74),Z2547,Z2547⟩,⟨Z3322,(R Z6873 u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,Z6998,(R u1 Z42 1)⟩,⟨(R u91 Z973 91),(R Z4717 u56 56),(R Z7540 u104 104),(R u91 Z973 91)⟩,⟨(R u101 Z1892 101),(R Z5649 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6453 u24 24),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z382,Z3830,(R (R Z7119 u94 94) u99 99),Z382⟩,⟨Z1184,Z4949,(R (R Z7796 u99 99) u128 128),Z1184⟩,⟨(R u108 Z2260 108),Z5953,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2944 121),(R Z6622 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z671,Z4160,(R (R (R (R Z7239 u10 10) u74 74) u94 94) u99 99),Z671⟩,⟨(R u91 Z1387 91),Z5141,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2380,(R Z6070 u104 104),Z2380,Z2380⟩,⟨Z3174,(R Z6782 u94 94),Z3174,Z3174⟩⟩,⟨⟨Z796,Z4468,(R Z7403 u104 104),Z796⟩,⟨(R u27 Z1572 27),Z5340,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2580 116),(R (R Z6211 u10 10) u74 74),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3382,Z6895,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3689,Z7025,(R u65 Z115 65)⟩,⟨(R u116 Z1025 116),(R Z4789 u8 8),(R Z7649 u24 24),(R u116 Z1025 116)⟩,⟨(R u101 Z1999 101),Z5700,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2824,(R Z6484 u24 24),Z2824,Z2824⟩⟩,⟨⟨(R u65 Z443 65),Z3871,(R Z7147 u104 104),(R u65 Z443 65)⟩,⟨Z1236,Z5020,(R Z7842 u128 128),Z1236⟩,⟨Z2276,(R Z5986 u94 94),Z2276,Z2276⟩,⟨(R u121 Z2976 121),Z6715,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z712,Z4236,(R (R (R Z7260 u10 10) u74 74) u99 99),Z712⟩,⟨(R u91 Z1421 91),Z5185,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2425,(R Z6099 u128 128),Z2425,Z2425⟩,⟨Z3220,(R Z6805 u128 128),Z3220,Z3220⟩⟩,⟨⟨Z815,(R Z4540 u56 56),Z7447,Z815⟩,⟨(R Z1627 u24 24),(R Z5413 u56 56),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2646 u99 99),Z6254,(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3449,(R (R Z6915 u10 10) u74 74),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z190,Z3724,(R (R Z7047 u10 10) u74 74),Z190⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4855 u8 8) u56 56),(R (R Z7696 u94 94) u128 128),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u121 Z2106 121),Z5750,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2855,(R Z6534 u99 99),Z2855,Z2855⟩⟩,⟨⟨Z565,(R Z4009 u8 8),(R (R (R Z7187 u10 10) u74 74) u128 128),Z565⟩,⟨Z1252,Z5068,Z1252,Z1252⟩,⟨(R u101 Z2316 101),(R Z6026 u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6736 u24 24),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z744,Z4312,(R (R (R Z7291 u10 10) u74 74) u128 128),Z744⟩,⟨(R Z1496 u94 94),Z5232,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2450,(R Z6140 u104 104),Z2450,Z2450⟩,⟨Z3268,Z6846,Z3268,Z3268⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4596,Z7476,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1726,Z5508,Z1726,Z1726⟩,⟨(R u116 Z2690 116),(R Z6318 u104 104),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3512,(R Z6938 u104 104),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R Z6977 u24 24),(R u65 Z25 65)⟩,⟨Z931,Z4672,(R Z7523 u104 104),Z931⟩,⟨Z1825,Z5592,Z1825,Z1825⟩,⟨(R u101 Z2738 101),(R Z6371 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3786,(R Z7086 u99 99),(R (R Z322 u8 8) u39 39)⟩,⟨Z1168,Z4909,(R (R Z7770 u99 99) u104 104),Z1168⟩,⟨(R u108 Z2197 108),(R Z5848 u56 56),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2932 121),(R Z6594 u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z640,Z4100,(R (R Z7213 u10 10) u74 74),Z640⟩,⟨(R u27 Z1364 27),Z5116,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2366,(R Z6055 u24 24),Z2366,Z2366⟩,⟨(R u121 Z3144 121),(R (R Z6761 u10 10) u74 74),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z773,Z4412,Z7357,Z773⟩,⟨Z1524,Z5296,Z1524,Z1524⟩,⟨Z2559,(R (R Z6194 u10 10) u74 74),Z2559,Z2559⟩,⟨Z3339,Z6881,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R Z7003 u99 99),(R u65 Z65 65)⟩,⟨Z989,Z4732,Z7552,Z989⟩,⟨(R u101 Z1898 101),Z5660,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2794,(R (R Z6457 u24 24) u99 99),Z2794,Z2794⟩⟩,⟨⟨Z390,Z3840,(R Z7129 u104 104),Z390⟩,⟨(R u85 Z1189 85),Z4984,(R (R Z7807 u104 104) u128 128),(R u85 Z1189 85)⟩,⟨(R u108 Z2264 108),Z5958,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z2948 57),(R (R Z6626 u104 104) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z679,(R Z4176 u56 56),(R (R (R Z7245 u10 10) u74 74) u94 94),Z679⟩,⟨(R u91 Z1393 91),Z5146,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2388,Z6081,Z2388,Z2388⟩,⟨Z3192,Z6790,Z3192,Z3192⟩⟩,⟨⟨(R Z803 u8 8),Z4488,(R Z7410 u128 128),(R Z803 u8 8)⟩,⟨(R u91 Z1586 91),Z5358,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2585,(R (R Z6222 u10 10) u74 74),Z2585,Z2585⟩,⟨Z3388,(R Z6900 u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3694,(R Z7030 u128 128),(R u65 Z126 65)⟩,⟨Z1029,(R (R Z4809 u8 8) u56 56),(R (R Z7655 u24 24) u99 99),Z1029⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z5708,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,⟨Z2834,(R Z6496 u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u27 Z515 27),Z3881,(R Z7162 u128 128),(R u27 Z515 27)⟩,⟨Z1240,(R Z5038 u56 56),Z1240,Z1240⟩,⟨(R u37 Z2285 37),(R Z5993 u99 99),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2980 121),(R Z6720 u94 94),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4252,(R (R (R Z7266 u10 10) u74 74) u104 104),(R (R Z723 u74 74) u94 94)⟩,⟨(R u91 Z1425 91),Z5191,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2431,(R (R Z6103 u10 10) u74 74),Z2431,Z2431⟩,⟨Z3233,(R Z6823 u24 24),Z3233,Z3233⟩⟩,⟨⟨Z819,Z4556,(R Z7452 u128 128),Z819⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5439 u56 56),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2678 116),Z6270,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3463,(R Z6920 u24 24),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3743,(R (R (R Z7052 u10 10) u74 74) u128 128),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1113,(R Z4866 u8 8),(R Z7736 u99 99),Z1113⟩,⟨Z2134,(R Z5770 u56 56),Z2134,Z2134⟩,⟨(R u116 Z2886 116),Z6548,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z4023 u8 8),(R (R Z7192 u10 10) u74 74),(R (R Z588 u10 10) u44 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5074,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2329,Z6031,Z2329,Z2329⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z6740 u104 104),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z752,Z4332,Z7301,Z752⟩,⟨Z1504,Z5242,Z1504,Z1504⟩,⟨(R u108 Z2462 108),(R (R Z6169 u10 10) u74 74),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3276,(R Z6851 u99 99),Z3276,Z3276⟩⟩,⟨⟨Z883,Z4612,Z7486,Z883⟩,⟨(R Z1735 u38 38),(R Z5538 u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2694 116),Z6332,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3538,Z6944,Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3564,(R Z6950 u99 99),(R u1 Z4 1)⟩,⟨Z894,(R Z4636 u56 56),(R (R Z7504 u24 24) u104 104),Z894⟩,⟨Z1761,Z5570,Z1761,Z1761⟩,⟨(R u116 Z2699 116),(R Z6354 u24 24),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3752,(R Z7071 u94 94),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1125 85),(R (R Z4885 u8 8) u56 56),(R (R Z7747 u104 104) u128 128),(R u85 Z1125 85)⟩,⟨Z2148,Z5788,Z2148,Z2148⟩,⟨(R u57 Z2914 57),(R Z6565 u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u108 Z598 108),(R (R Z4036 u8 8) u56 56),(R (R Z7199 u10 10) u74 74),(R u108 Z598 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5085,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2341,(R (R Z6036 u10 10) u74 74),Z2341,Z2341⟩,⟨(R u57 Z3106 57),(R Z6747 u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z759,Z4348,(R Z7333 u24 24),Z759⟩,⟨Z1509,Z5253,Z1509,Z1509⟩,⟨(R u57 Z2490 57),(R (R Z6177 u10 10) u74 74),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3287,(R Z6858 u104 104),Z3287,Z3287⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3603,(R (R Z6983 u94 94) u99 99),(R u65 Z33 65)⟩,⟨Z936,Z4692,(R Z7530 u128 128),Z936⟩,⟨(R u116 Z1860 116),(R Z5604 u56 56),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2753,Z6380,Z2753,Z2753⟩⟩,⟨⟨(R Z347 u69 69),Z3811,(R Z7094 u128 128),(R Z347 u69 69)⟩,⟨(R u85 Z1176 85),Z4916,(R Z7782 u99 99),(R u85 Z1176 85)⟩,⟨(R u108 Z2252 108),(R Z5869 u56 56),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2937 121),(R (R Z6600 u99 99) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z656,Z4124,(R (R (R (R Z7230 u10 10) u24 24) u74 74) u104 104),Z656⟩,⟨(R u91 Z1379 91),Z5122,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2371,Z6062,Z2371,Z2371⟩,⟨Z3161,Z6769,Z3161,Z3161⟩⟩,⟨⟨Z780,Z4436,(R Z7371 u104 104),Z780⟩,⟨(R u27 Z1559 27),Z5304,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2568 116),(R (R (R Z6200 u10 10) u74 74) u99 99),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3359,Z6886,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,(R Z7010 u104 104),(R u1 Z89 1)⟩,⟨(R Z1013 u52 52),(R Z4768 u8 8),(R Z7566 u128 128),(R Z1013 u52 52)⟩,⟨(R u101 Z1937 101),(R Z5689 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2802,(R Z6469 u24 24),Z2802,Z2802⟩⟩,⟨⟨(R Z402 u104 104),Z3861,(R Z7136 u128 128),(R Z402 u104 104)⟩,⟨Z1229,Z4994,(R (R Z7816 u104 104) u128 128),Z1229⟩,⟨(R u108 Z2269 108),Z5966,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z2953 57),Z6664,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z687,Z4196,(R (R Z7251 u10 10) u74 74),Z687⟩,⟨(R u27 Z1398 27),Z5163,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2403 u39 39),Z6091,(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨(R (R Z3208 u94 94) u128 128),Z6796,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z808,Z4512,(R Z7431 u24 24),Z808⟩,⟨(R u91 Z1597 91),Z5375,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2606,(R (R (R Z6229 u10 10) u74 74) u128 128),Z2606,Z2606⟩,⟨Z3433,(R (R (R Z6906 u10 10) u74 74) u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3713,(R (R Z7038 u10 10) u74 74),(R Z163 u8 8)⟩,⟨(R u116 Z1034 116),(R Z4831 u8 8),(R Z7675 u24 24),(R u116 Z1034 116)⟩,⟨(R u57 Z2070 57),Z5723,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2842,(R Z6509 u94 94),Z2842,Z2842⟩⟩,⟨⟨(R u27 Z531 27),(R Z3984 u8 8),(R (R (R Z7176 u10 10) u24 24) u74 74),(R u27 Z531 27)⟩,⟨Z1245,Z5049,Z1245,Z1245⟩,⟨(R u37 Z2296 37),Z6006,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6726,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z729,Z4280,(R (R Z7278 u10 10) u74 74),Z729⟩,⟨Z1447,Z5203,Z1447,Z1447⟩,⟨Z2437,(R Z6121 u24 24),Z2437,Z2437⟩,⟨(R Z3258 u128 128),(R (R Z6830 u94 94) u99 99),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z825,(R Z4573 u56 56),(R (R Z7460 u99 99) u128 128),Z825⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5466,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2683 116),(R Z6305 u94 94),(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3477,Z6926,Z3477,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3572,Z6956,(R u1 Z15 1)⟩,⟨Z906,Z4652,(R Z7510 u24 24),Z906⟩,⟨(R Z1786 u39 39),Z5579,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u37 Z2708 37),(R Z6358 u94 94),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z289,Z3760,Z7077,Z289⟩,⟨Z1133,(R (R Z4894 u8 8) u56 56),(R Z7758 u128 128),Z1133⟩,⟨Z2160,Z5821,Z2160,Z2160⟩,⟨(R u57 Z2923 57),(R (R Z6570 u99 99) u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u108 Z610 108),Z4052,(R (R (R Z7204 u10 10) u74 74) u94 94),(R u108 Z610 108)⟩,⟨Z1329,Z5091,Z1329,Z1329⟩,⟨(R Z2350 u38 38),Z6043,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3129,(R (R (R Z6752 u10 10) u24 24) u74 74),Z3129,Z3129⟩⟩,⟨⟨Z764,Z4368,(R Z7340 u24 24),Z764⟩,⟨Z1513,(R Z5264 u56 56),Z1513,Z1513⟩,⟨(R u121 Z2529 121),(R (R (R Z6185 u10 10) u24 24) u74 74),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3317,Z6869,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R Z6993 u104 104),(R u1 Z38 1)⟩,⟨(R u27 Z954 27),Z4708,(R Z7536 u99 99),(R u27 Z954 27)⟩,⟨(R u101 Z1889 101),Z5637,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6396,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R Z352 u69 69),Z3818,(R Z7113 u24 24),(R Z352 u69 69)⟩,⟨Z1181,Z4939,(R Z7788 u99 99),Z1181⟩,⟨(R u108 Z2256 108),Z5879,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2941 121),(R Z6612 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4148,(R (R (R Z7236 u10 10) u24 24) u74 74),(R Z668 u69 69)⟩,⟨(R u91 Z1383 91),Z5135,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2376,(R Z6066 u99 99),Z2376,Z2376⟩,⟨Z3170,Z6776,Z3170,Z3170⟩⟩,⟨⟨Z787,(R Z4456 u56 56),(R Z7399 u24 24),Z787⟩,⟨(R u27 Z1566 27),Z5327,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2577,(R (R (R Z6204 u10 10) u74 74) u104 104),Z2577,Z2577⟩,⟨Z3376,Z6891,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3666,(R (R Z7015 u104 104) u128 128),(R u1 Z100 1)⟩,⟨(R u116 Z1019 116),(R Z4774 u8 8),(R (R Z7644 u24 24) u104 104),(R u116 Z1019 116)⟩,⟨(R u101 Z1941 101),(R Z5694 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2806,(R Z6476 u24 24),Z2806,Z2806⟩⟩,⟨⟨Z406,Z3866,(R Z7143 u99 99),Z406⟩,⟨Z1233,Z4999,(R Z7836 u128 128),Z1233⟩,⟨(R u108 Z2273 108),(R Z5982 u24 24),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2973 121),(R Z6710 u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z699,Z4224,(R (R (R Z7256 u10 10) u74 74) u128 128),Z699⟩,⟨(R u27 Z1402 27),Z5178,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2414,Z6095,Z2414,Z2414⟩,⟨Z3213,Z6801,Z3213,Z3213⟩⟩,⟨⟨Z812,Z4528,(R Z7438 u94 94),Z812⟩,⟨Z1618,Z5402,Z1618,Z1618⟩,⟨(R Z2619 u52 52),(R Z6248 u24 24),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3441,(R (R Z6911 u10 10) u74 74),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z186,Z3719,(R (R Z7043 u10 10) u74 74),Z186⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4847 u8 8),(R (R Z7688 u94 94) u99 99),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u57 Z2083 57),(R Z5747 u56 56),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2852,(R Z6526 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u91 Z554 91),(R Z4000 u8 8),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u91 Z554 91)⟩,⟨Z1249,Z5061,Z1249,Z1249⟩,⟨(R u101 Z2310 101),Z6018,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6731 u10 10) u74 74),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z734,(R Z4300 u56 56),(R (R Z7284 u10 10) u74 74),Z734⟩,⟨(R u85 Z1488 85),(R Z5218 u56 56),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2444,Z6132,Z2444,Z2444⟩,⟨Z3263,Z6842,Z3263,Z3263⟩⟩,⟨⟨Z830,Z4584,(R Z7466 u104 104),Z830⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5493,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2687 116),Z6311,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3508,(R Z6935 u94 94),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R (R Z6973 u24 24) u99 99),(R u65 Z21 65)⟩,⟨Z924,(R Z4660 u56 56),(R Z7517 u94 94),Z924⟩,⟨Z1818,Z5587,Z1818,Z1818⟩,⟨(R u101 Z2732 101),(R Z6368 u99 99),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z297 u69 69),Z3780,(R Z7083 u24 24),(R Z297 u69 69)⟩,⟨(R Z1147 u94 94),(R Z4901 u8 8),Z7766,(R Z1147 u94 94)⟩,⟨(R Z2193 u44 44),Z5844,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2929 57),(R Z6582 u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z621,Z4084,(R (R Z7209 u10 10) u74 74),Z621⟩,⟨(R (R Z1356 u74 74) u94 94),Z5108,(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨(R Z2355 u38 38),Z6048,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3138 121),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z770,Z4396,(R Z7347 u94 94),Z770⟩,⟨Z1518,Z5293,Z1518,Z1518⟩,⟨Z2548,(R (R (R Z6189 u10 10) u74 74) u94 94),Z2548,Z2548⟩,⟨Z3327,Z6875,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,Z6999,(R u1 Z45 1)⟩,⟨(R u91 Z977 91),(R Z4720 u56 56),(R Z7541 u104 104),(R u91 Z977 91)⟩,⟨(R u101 Z1894 101),Z5650,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2781,(R Z6454 u24 24),Z2781,Z2781⟩⟩,⟨⟨Z384,Z3833,(R Z7122 u94 94),Z384⟩,⟨(R u85 Z1186 85),Z4967,(R Z7803 u104 104),(R u85 Z1186 85)⟩,⟨(R u108 Z2261 108),Z5954,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2945 121),(R Z6623 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z673,Z4164,(R (R (R (R Z7240 u10 10) u74 74) u94 94) u104 104),Z673⟩,⟨(R u91 Z1388 91),Z5142,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2381,(R Z6072 u104 104),Z2381,Z2381⟩,⟨Z3176,Z6783,Z3176,Z3176⟩⟩,⟨⟨(R Z798 u8 8),Z4472,Z7405,(R Z798 u8 8)⟩,⟨(R u91 Z1580 91),Z5347,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2581 116),(R (R Z6212 u10 10) u74 74),(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3384,Z6896,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3690,(R Z7026 u128 128),(R u65 Z116 65)⟩,⟨Z1026,(R Z4797 u8 8),(R Z7650 u24 24),Z1026⟩,⟨(R u101 Z2000 101),(R Z5702 u56 56),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R (R Z2827 u39 39) u56 56),(R Z6493 u94 94),(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3875,(R Z7150 u104 104),(R u65 Z450 65)⟩,⟨Z1237,Z5021,(R Z7848 u128 128),Z1237⟩,⟨(R u37 Z2278 37),(R Z5988 u94 94),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2977 121),Z6716,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z4240 u56 56),(R (R (R Z7262 u10 10) u74 74) u99 99),(R (R Z718 u74 74) u94 94)⟩,⟨(R u91 Z1422 91),(R Z5188 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2427,(R Z6100 u128 128),Z2427,Z2427⟩,⟨Z3221,(R Z6819 u24 24),Z3221,Z3221⟩⟩,⟨⟨Z816,Z4544,Z7448,Z816⟩,⟨(R Z1628 u24 24),(R Z5414 u56 56),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u116 Z2674 116),(R Z6258 u99 99),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3456,(R (R (R Z6916 u10 10) u74 74) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z191,Z3735,(R (R Z7048 u10 10) u74 74),Z191⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4857 u8 8),(R (R Z7699 u94 94) u99 99),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z2112,Z5752,Z2112,Z2112⟩,⟨Z2856,(R Z6535 u99 99),Z2856,Z2856⟩⟩,⟨⟨Z570,(R Z4012 u8 8),(R (R Z7188 u10 10) u74 74),Z570⟩,⟨Z1253,Z5070,Z1253,Z1253⟩,⟨(R u101 Z2317 101),(R Z6028 u128 128),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3052,(R Z6737 u94 94),Z3052,Z3052⟩⟩,⟨⟨Z747,Z4320,(R (R (R Z7292 u10 10) u74 74) u128 128),Z747⟩,⟨Z1501,Z5235,Z1501,Z1501⟩,⟨Z2451,Z6146,Z2451,Z2451⟩,⟨Z3270,(R Z6847 u128 128),Z3270,Z3270⟩⟩,⟨⟨(R u65 Z866 65),Z4600,Z7477,(R u65 Z866 65)⟩,⟨Z1732,Z5516,Z1732,Z1732⟩,⟨(R u116 Z2691 116),(R Z6319 u104 104),(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3514,Z6940,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R Z6979 u24 24),(R u65 Z26 65)⟩,⟨Z932,Z4676,Z7525,Z932⟩,⟨Z1831,Z5593,Z1831,Z1831⟩,⟨(R u101 Z2740 101),(R Z6372 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3789,(R Z7087 u104 104),(R (R Z323 u8 8) u39 39)⟩,⟨(R (R Z1169 u21 21) u24 24),Z4910,(R (R Z7771 u99 99) u104 104),(R (R Z1169 u21 21) u24 24)⟩,⟨(R u108 Z2203 108),(R Z5849 u56 56),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2933 121),(R Z6596 u99 99),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z642,(R Z4108 u56 56),(R (R (R Z7214 u10 10) u74 74) u128 128),Z642⟩,⟨(R u27 Z1365 27),Z5117,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2367,(R Z6056 u24 24),Z2367,Z2367⟩,⟨(R u121 Z3150 121),(R (R Z6762 u10 10) u74 74),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z774,Z4416,(R Z7361 u128 128),Z774⟩,⟨Z1525,Z5297,Z1525,Z1525⟩,⟨Z2560,(R (R Z6196 u10 10) u74 74),Z2560,Z2560⟩,⟨Z3341,(R Z6882 u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R Z7004 u99 99),(R u65 Z67 65)⟩,⟨Z992,(R Z4753 u8 8),Z7554,Z992⟩,⟨(R u101 Z1899 101),Z5661,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2795,(R (R Z6458 u24 24) u99 99),Z2795,Z2795⟩⟩,⟨⟨Z391,Z3854,Z7131,Z391⟩,⟨(R u85 Z1190 85),Z4985,(R Z7809 u104 104),(R u85 Z1190 85)⟩,⟨(R u108 Z2265 108),Z5960,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z2949 57),(R (R Z6627 u104 104) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z680,Z4180,(R (R (R Z7246 u10 10) u74 74) u94 94),Z680⟩,⟨Z1394,Z5147,Z1394,Z1394⟩,⟨Z2389,Z6082,Z2389,Z2389⟩,⟨Z3201,Z6791,Z3201,Z3201⟩⟩,⟨⟨Z804,Z4492,(R Z7424 u24 24),Z804⟩,⟨(R u91 Z1590 91),Z5360,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2586,(R (R Z6223 u10 10) u74 74),Z2586,Z2586⟩,⟨Z3390,(R (R Z6901 u10 10) u74 74),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3696,Z7034,(R Z139 u99 99)⟩,⟨(R u116 Z1030 116),(R Z4811 u8 8),(R (R Z7658 u24 24) u99 99),(R u116 Z1030 116)⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),Z5710,(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56)⟩,⟨Z2837,(R (R Z6497 u94 94) u99 99),Z2837,Z2837⟩⟩,⟨⟨(R u27 Z518 27),Z3883,(R Z7166 u128 128),(R u27 Z518 27)⟩,⟨Z1241,Z5039,Z1241,Z1241⟩,⟨(R u37 Z2287 37),(R Z5994 u99 99),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2981 121),Z6721,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z724,Z4256,(R (R (R Z7267 u10 10) u74 74) u104 104),Z724⟩,⟨(R u91 Z1426 91),Z5192,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2432,(R (R Z6104 u10 10) u74 74),Z2432,Z2432⟩,⟨Z3234,(R Z6824 u24 24),Z3234,Z3234⟩⟩,⟨⟨Z820,Z4560,(R (R Z7453 u99 99) u104 104),Z820⟩,⟨(R (R Z1655 u94 94) u128 128),Z5442,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u116 Z2679 116),Z6282,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3465,(R Z6921 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3746,Z7058,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1114,(R Z4867 u8 8),(R Z7738 u99 99),Z1114⟩,⟨(R Z2138 u44 44),Z5772,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2889,Z6550,Z2889,Z2889⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4024 u8 8),(R (R (R Z7193 u10 10) u74 74) u99 99),(R (R Z589 u10 10) u44 44)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5075,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2330,Z6032,Z2330,Z2330⟩,⟨(R u116 (R u108 Z3092 108) 116),Z6742,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z754,Z4336,(R Z7308 u24 24),Z754⟩,⟨Z1505,(R Z5243 u56 56),Z1505,Z1505⟩,⟨Z2465,(R (R Z6170 u10 10) u74 74),Z2465,Z2465⟩,⟨Z3277,(R Z6853 u99 99),Z3277,Z3277⟩⟩,⟨⟨Z884,Z4616,(R Z7488 u128 128),Z884⟩,⟨(R Z1737 u38 38),Z5539,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2695 116),Z6337,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3539,(R Z6945 u128 128),Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,(R Z6951 u104 104),(R u1 Z5 1)⟩,⟨Z896,Z4640,(R Z7506 u24 24),Z896⟩,⟨Z1762,Z5571,Z1762,Z1762⟩,⟨Z2700,(R Z6355 u24 24),Z2700,Z2700⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3756,Z7072,(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1127 85),(R Z4887 u8 8),Z7754,(R u85 Z1127 85)⟩,⟨(R u108 Z2154 108),(R Z5798 u56 56),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2915 57),(R Z6566 u128 128),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4040 u8 8),(R (R Z7200 u10 10) u74 74),(R u108 Z600 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5086,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2342,Z6038,Z2342,Z2342⟩,⟨(R u57 Z3111 57),(R (R Z6748 u10 10) u74 74),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z760,(R Z4356 u56 56),(R (R Z7334 u24 24) u99 99),Z760⟩,⟨Z1510,Z5255,Z1510,Z1510⟩,⟨(R u57 Z2499 57),(R (R Z6178 u10 10) u74 74),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R Z3288 u56 56),(R Z6860 u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3613,(R Z6986 u94 94),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z938 27),(R Z4696 u56 56),(R (R Z7531 u99 99) u104 104),(R u27 Z938 27)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5607,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2760,Z6384,Z2760,Z2760⟩⟩,⟨⟨(R Z348 u69 69),Z3813,(R Z7108 u24 24),(R Z348 u69 69)⟩,⟨(R u85 Z1177 85),Z4918,(R Z7784 u99 99),(R u85 Z1177 85)⟩,⟨(R u108 Z2253 108),(R Z5870 u56 56),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2938 121),(R Z6608 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z660,Z4128,(R (R (R Z7232 u10 10) u24 24) u74 74),Z660⟩,⟨(R u91 Z1380 91),(R Z5123 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2373,Z6063,Z2373,Z2373⟩,⟨Z3166,(R Z6770 u99 99),Z3166,Z3166⟩⟩,⟨⟨Z781,Z4444,(R Z7372 u104 104),Z781⟩,⟨(R u27 Z1560 27),Z5305,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2570 116),(R (R (R Z6201 u10 10) u74 74) u104 104),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3372,Z6887,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,(R Z7011 u104 104),(R u1 Z91 1)⟩,⟨(R (R Z1014 u24 24) u52 52),(R Z4769 u8 8),(R (R Z7633 u24 24) u94 94),(R (R Z1014 u24 24) u52 52)⟩,⟨(R u101 Z1938 101),Z5690,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2803,(R Z6470 u24 24),Z2803,Z2803⟩⟩,⟨⟨(R Z403 u104 104),Z3862,(R Z7139 u99 99),(R Z403 u104 104)⟩,⟨Z1230,Z4995,(R (R Z7817 u104 104) u128 128),Z1230⟩,⟨(R u108 Z2270 108),Z5973,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z2954 57),Z6666,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z691,Z4204,(R (R Z7252 u10 10) u74 74),Z691⟩,⟨(R u27 Z1399 27),Z5173,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2404 u39 39),Z6092,(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨(R Z3209 u94 94),(R Z6797 u99 99),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z809,Z4516,(R Z7432 u24 24),Z809⟩,⟨(R u91 Z1598 91),Z5381,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2613,(R (R (R Z6230 u10 10) u74 74) u128 128),Z2613,Z2613⟩,⟨Z3436,(R (R Z6907 u10 10) u74 74),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3715,(R (R Z7039 u10 10) u74 74),(R Z164 u8 8)⟩,⟨(R u116 Z1035 116),(R (R Z4834 u8 8) u56 56),(R Z7676 u24 24),(R u116 Z1035 116)⟩,⟨(R u57 Z2074 57),(R Z5734 u56 56),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2843,(R Z6510 u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u91 Z544 91),(R Z3988 u8 8),(R (R (R Z7177 u10 10) u74 74) u94 94),(R u91 Z544 91)⟩,⟨Z1246,(R Z5053 u56 56),Z1246,Z1246⟩,⟨Z2299,Z6008,Z2299,Z2299⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6728,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z731,Z4284,(R (R Z7280 u10 10) u74 74),Z731⟩,⟨(R Z1469 u21 21),Z5205,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2438,(R Z6122 u24 24),Z2438,Z2438⟩,⟨(R Z3259 u128 128),(R Z6837 u94 94),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z826,(R Z4576 u56 56),(R Z7462 u104 104),Z826⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5471,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2684 116),(R Z6307 u94 94),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3479,Z6927,Z3479,Z3479⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3574,Z6957,(R u1 Z16 1)⟩,⟨Z907,Z4656,(R Z7512 u94 94),Z907⟩,⟨(R Z1787 u39 39),(R Z5581 u56 56),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u37 Z2712 37),Z6362,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z294 u69 69),Z3763,Z7079,(R Z294 u69 69)⟩,⟨Z1134,(R (R Z4898 u8 8) u56 56),Z7760,Z1134⟩,⟨(R Z2168 u74 74),Z5829,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u57 Z2924 57),(R (R Z6571 u99 99) u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4064,(R (R Z7205 u10 10) u74 74),(R u108 Z611 108)⟩,⟨(R Z1330 u10 10),(R Z5098 u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2351 u38 38),Z6045,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3132 121),(R (R (R Z6753 u10 10) u74 74) u94 94),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z765,Z4380,(R Z7341 u24 24),Z765⟩,⟨Z1514,Z5276,Z1514,Z1514⟩,⟨Z2537,(R (R (R Z6186 u10 10) u24 24) u74 74),Z2537,Z2537⟩,⟨Z3319,Z6871,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,Z6995,(R u1 Z39 1)⟩,⟨(R u91 Z967 91),(R Z4712 u56 56),(R Z7537 u99 99),(R u91 Z967 91)⟩,⟨(R u101 Z1890 101),(R Z5639 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6398 u128 128),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z380,Z3823,(R Z7115 u24 24),Z380⟩,⟨Z1182,Z4940,(R (R Z7790 u99 99) u128 128),Z1182⟩,⟨(R u108 Z2257 108),Z5894,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2942 121),(R Z6620 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4152,(R (R (R (R Z7237 u10 10) u24 24) u74 74) u128 128),(R Z669 u69 69)⟩,⟨(R u91 Z1384 91),Z5138,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2377,(R Z6067 u99 99),Z2377,Z2377⟩,⟨Z3172,Z6779,Z3172,Z3172⟩⟩,⟨⟨Z789,Z4460,Z7401,Z789⟩,⟨(R u27 Z1570 27),Z5328,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2578 116),(R (R Z6209 u10 10) u74 74),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3378,(R Z6892 u99 99),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3668,Z7022,(R u1 Z101 1)⟩,⟨Z1021,(R Z4778 u8 8),(R Z7646 u24 24),Z1021⟩,⟨(R Z1957 u104 104),Z5695,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2819,(R Z6481 u24 24),Z2819,Z2819⟩⟩,⟨⟨(R u1 Z424 1),Z3867,(R (R Z7144 u99 99) u128 128),(R u1 Z424 1)⟩,⟨Z1234,Z5000,Z7840,Z1234⟩,⟨(R u108 Z2274 108),(R Z5984 u24 24),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2974 121),Z6713,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z701,Z4228,(R (R (R (R Z7257 u10 10) u74 74) u99 99) u104 104),Z701⟩,⟨(R u27 Z1403 27),Z5180,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2418,(R Z6097 u128 128),Z2418,Z2418⟩,⟨Z3215,Z6803,Z3215,Z3215⟩⟩,⟨⟨Z813,Z4532,(R Z7442 u94 94),Z813⟩,⟨Z1622,Z5403,Z1622,Z1622⟩,⟨(R u116 Z2621 116),(R Z6250 u94 94),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3443,(R (R Z6912 u10 10) u74 74),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z188,Z3721,(R (R (R Z7044 u10 10) u74 74) u99 99),Z188⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4849 u8 8),(R Z7691 u94 94),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u121 Z2093 121),(R Z5748 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2853,(R Z6527 u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u91 Z557 91),(R Z4004 u8 8),(R (R Z7182 u10 10) u74 74),(R u91 Z557 91)⟩,⟨Z1250,Z5066,Z1250,Z1250⟩,⟨(R u101 Z2311 101),Z6022,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6732,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z739,Z4304,(R (R (R Z7286 u10 10) u74 74) u128 128),Z739⟩,⟨Z1489,Z5221,Z1489,Z1489⟩,⟨Z2445,(R Z6134 u99 99),Z2445,Z2445⟩,⟨Z3265,Z6843,Z3265,Z3265⟩⟩,⟨⟨(R Z852 u21 21),Z4588,(R (R Z7467 u104 104) u128 128),(R Z852 u21 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5504 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2688 116),Z6312,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3509,Z6936,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R (R Z6974 u24 24) u104 104),(R u65 Z22 65)⟩,⟨Z927,Z4664,(R Z7520 u94 94),Z927⟩,⟨Z1819,Z5588,Z1819,Z1819⟩,⟨(R u101 Z2734 101),(R Z6369 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z298 u69 69),Z3783,(R Z7084 u94 94),(R Z298 u69 69)⟩,⟨Z1148,Z4905,(R Z7767 u128 128),Z1148⟩,⟨(R Z2194 u44 44),Z5845,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2930 121),(R Z6584 u99 99),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z631,Z4088,(R (R Z7210 u10 10) u74 74),Z631⟩,⟨(R Z1357 u74 74),Z5110,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2358,(R Z6053 u24 24),Z2358,Z2358⟩,⟨(R u121 Z3142 121),(R (R Z6758 u10 10) u74 74),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z771,Z4400,(R Z7353 u99 99),Z771⟩,⟨Z1519,(R Z5294 u56 56),Z1519,Z1519⟩,⟨Z2551,(R (R (R Z6190 u10 10) u74 74) u94 94),Z2551,Z2551⟩,⟨Z3331,Z6876,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,(R Z7000 u128 128),(R u65 Z62 65)⟩,⟨(R u91 Z980 91),Z4724,(R Z7544 u104 104),(R u91 Z980 91)⟩,⟨(R u101 Z1895 101),Z5653,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2790,(R Z6455 u24 24),Z2790,Z2790⟩⟩,⟨⟨Z385,Z3835,(R Z7126 u94 94),Z385⟩,⟨(R u85 Z1187 85),Z4979,(R Z7805 u104 104),(R u85 Z1187 85)⟩,⟨(R u108 Z2262 108),Z5955,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z2946,(R Z6624 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z674,Z4168,(R (R (R Z7242 u10 10) u74 74) u94 94),Z674⟩,⟨(R u91 Z1389 91),(R Z5144 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2382,Z6078,Z2382,Z2382⟩,⟨Z3178,(R Z6784 u99 99),Z3178,Z3178⟩⟩,⟨⟨(R Z799 u8 8),Z4476,Z7408,(R Z799 u8 8)⟩,⟨(R u91 Z1584 91),Z5349,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2582 116),(R (R Z6214 u10 10) u74 74),(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3385,Z6898,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3691,Z7028,(R u65 Z117 65)⟩,⟨Z1027,(R Z4802 u8 8),(R (R (R Z7652 u24 24) u99 99) u104 104),Z1027⟩,⟨(R (R Z2009 u99 99) u104 104),(R Z5703 u56 56),(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨(R (R Z2829 u39 39) u56 56),(R Z6494 u94 94),(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩⟩,⟨⟨(R Z455 u74 74),Z3879,Z7160,(R Z455 u74 74)⟩,⟨Z1238,Z5029,Z1238,Z1238⟩,⟨(R u37 Z2281 37),Z5990,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2978 121),Z6717,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4244,(R (R (R Z7263 u10 10) u74 74) u99 99),(R (R Z720 u74 74) u94 94)⟩,⟨(R u91 Z1423 91),(R Z5189 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2429,(R (R Z6101 u10 10) u74 74),Z2429,Z2429⟩,⟨Z3225,(R (R Z6820 u24 24) u99 99),Z3225,Z3225⟩⟩,⟨⟨Z817,Z4548,Z7450,Z817⟩,⟨Z1640,Z5431,Z1640,Z1640⟩,⟨(R u116 Z2675 116),(R Z6262 u104 104),(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3458,Z6917,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z192,Z3741,(R (R Z7050 u10 10) u74 74),Z192⟩,⟨Z1095,(R Z4861 u8 8),(R Z7721 u94 94),Z1095⟩,⟨Z2117,Z5760,Z2117,Z2117⟩,⟨Z2857,(R Z6536 u99 99),Z2857,Z2857⟩⟩,⟨⟨Z582,(R Z4016 u8 8),(R (R (R Z7190 u10 10) u24 24) u74 74),Z582⟩,⟨Z1254,Z5071,Z1254,Z1254⟩,⟨(R u101 Z2320 101),Z6029,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R (R Z3073 u44 44) u52 52),Z6738,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z749,Z4324,(R Z7296 u94 94),Z749⟩,⟨Z1502,Z5240,Z1502,Z1502⟩,⟨Z2455,Z6150,Z2455,Z2455⟩,⟨Z3271,(R (R Z6848 u99 99) u104 104),Z3271,Z3271⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4604,(R Z7478 u128 128),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1733 u38 38),Z5526,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u116 Z2692 116),Z6325,(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3515,Z6941,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3594,(R Z6980 u24 24),(R u65 Z27 65)⟩,⟨Z933,(R Z4680 u56 56),Z7526,Z933⟩,⟨(R (R Z1839 u44 44) u52 52),Z5595,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6377,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3791,Z7089,(R (R Z324 u8 8) u39 39)⟩,⟨(R (R Z1170 u21 21) u24 24),Z4913,(R (R Z7773 u99 99) u104 104),(R (R Z1170 u21 21) u24 24)⟩,⟨(R Z2222 u99 99),Z5854,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2934 121),(R (R Z6597 u99 99) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z643,Z4112,(R (R (R (R Z7227 u10 10) u24 24) u74 74) u94 94),Z643⟩,⟨(R u27 Z1374 27),Z5119,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2368,(R Z6057 u94 94),Z2368,Z2368⟩,⟨Z3155,(R (R (R Z6763 u10 10) u74 74) u128 128),Z3155,Z3155⟩⟩,⟨⟨Z775,Z4424,(R (R Z7362 u99 99) u104 104),Z775⟩,⟨Z1553,Z5298,Z1553,Z1553⟩,⟨Z2561,(R (R (R Z6197 u10 10) u74 74) u99 99),Z2561,Z2561⟩,⟨Z3351,(R Z6883 u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R Z7006 u99 99),(R u65 Z68 65)⟩,⟨Z1003,(R Z4757 u8 8),Z7558,Z1003⟩,⟨(R u101 Z1901 101),Z5669,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2797,(R (R Z6459 u24 24) u99 99),Z2797,Z2797⟩⟩,⟨⟨Z393,Z3858,Z7132,Z393⟩,⟨Z1193,Z4986,(R Z7810 u104 104),Z1193⟩,⟨(R u108 Z2266 108),(R (R Z5961 u10 10) u74 74),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z2950 57),Z6654,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z681,Z4184,(R (R (R (R Z7247 u10 10) u74 74) u94 94) u128 128),Z681⟩,⟨(R u27 Z1395 27),Z5150,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2392,Z6083,Z2392,Z2392⟩,⟨(R Z3205 u128 128),(R Z6792 u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z805,(R Z4500 u56 56),(R (R Z7425 u24 24) u99 99),Z805⟩,⟨(R u91 Z1591 91),Z5363,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2587,(R (R Z6224 u10 10) u74 74),Z2587,Z2587⟩,⟨Z3401,(R (R Z6902 u10 10) u74 74),Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z141,Z3707,(R Z7035 u128 128),Z141⟩,⟨(R u116 Z1031 116),(R Z4816 u8 8),(R (R Z7661 u24 24) u104 104),(R u116 Z1031 116)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R Z5713 u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,⟨Z2839,(R (R Z6498 u94 94) u99 99),Z2839,Z2839⟩⟩,⟨⟨(R u27 Z522 27),Z3891,(R Z7171 u128 128),(R u27 Z522 27)⟩,⟨Z1242,Z5041,Z1242,Z1242⟩,⟨(R u37 Z2290 37),(R Z5996 u99 99),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2982 121),(R Z6722 u99 99),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z725,Z4264,(R (R (R Z7269 u10 10) u74 74) u104 104),Z725⟩,⟨(R u91 Z1427 91),Z5193,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2433,Z6112,Z2433,Z2433⟩,⟨Z3251,(R Z6826 u24 24),Z3251,Z3251⟩⟩,⟨⟨Z821,Z4564,(R Z7455 u99 99),Z821⟩,⟨(R (R Z1656 u94 94) u128 128),Z5443,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u116 Z2680 116),Z6293,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3470,Z6922,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3747,(R Z7060 u104 104),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1115,(R Z4876 u8 8),(R Z7739 u99 99),Z1115⟩,⟨(R (R Z2140 u10 10) u44 44),Z5773,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u116 Z2892 116),Z6552,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4028 u8 8),(R (R (R Z7194 u10 10) u74 74) u104 104),(R Z590 u44 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5078,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2332,(R (R Z6033 u10 10) u74 74),Z2332,Z2332⟩,⟨(R u108 Z3094 108),Z6743,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z755,Z4340,Z7310,Z755⟩,⟨Z1506,Z5244,Z1506,Z1506⟩,⟨(R u108 Z2468 108),(R (R Z6171 u10 10) u74 74),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3280,(R Z6854 u99 99),Z3280,Z3280⟩⟩,⟨⟨Z887,Z4620,(R (R Z7501 u24 24) u94 94),Z887⟩,⟨Z1755,Z5540,Z1755,Z1755⟩,⟨(R u116 Z2696 116),Z6340,(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3540,(R Z6947 u24 24),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3569,Z6953,(R u1 Z9 1)⟩,⟨Z898,Z4644,(R Z7507 u24 24),Z898⟩,⟨Z1763,Z5572,Z1763,Z1763⟩,⟨(R u37 Z2703 37),(R Z6356 u24 24),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z272 u38 38),Z3757,(R Z7074 u104 104),(R Z272 u38 38)⟩,⟨(R u85 Z1128 85),(R Z4888 u8 8),Z7756,(R u85 Z1128 85)⟩,⟨(R u108 Z2155 108),(R Z5812 u56 56),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2916 57),(R Z6567 u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z608,(R Z4044 u8 8),(R (R (R Z7201 u10 10) u74 74) u128 128),Z608⟩,⟨Z1307,Z5089,Z1307,Z1307⟩,⟨Z2345,Z6040,Z2345,Z2345⟩,⟨(R u57 Z3112 57),(R (R Z6749 u10 10) u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z761,Z4360,(R (R Z7335 u24 24) u104 104),Z761⟩,⟨Z1511,Z5256,Z1511,Z1511⟩,⟨(R u57 Z2503 57),(R (R Z6179 u10 10) u74 74),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨(R Z3289 u56 56),(R Z6861 u104 104),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨Z35,Z3614,(R Z6990 u94 94),Z35⟩,⟨(R u27 Z941 27),Z4700,(R Z7533 u99 99),(R u27 Z941 27)⟩,⟨(R u37 Z1885 37),Z5616,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2771,Z6390,Z2771,Z2771⟩⟩,⟨⟨(R Z349 u69 69),Z3816,(R (R Z7109 u24 24) u99 99),(R Z349 u69 69)⟩,⟨(R u85 Z1178 85),Z4919,(R Z7785 u99 99),(R u85 Z1178 85)⟩,⟨(R u108 Z2254 108),(R Z5871 u56 56),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2939 121),(R Z6610 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4140,(R (R (R Z7233 u10 10) u24 24) u74 74),(R Z665 u69 69)⟩,⟨(R u91 Z1381 91),Z5124,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2374,Z6064,Z2374,Z2374⟩,⟨Z3167,(R Z6771 u104 104),Z3167,Z3167⟩⟩,⟨⟨Z783,Z4448,(R Z7374 u104 104),Z783⟩,⟨(R u27 Z1564 27),(R Z5309 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2571 116),(R (R (R Z6202 u10 10) u74 74) u104 104),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3373,(R Z6889 u24 24),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,(R Z7013 u104 104),(R u1 Z92 1)⟩,⟨(R (R Z1015 u24 24) u52 52),(R Z4771 u8 8),(R (R Z7640 u24 24) u94 94),(R (R Z1015 u24 24) u52 52)⟩,⟨(R u101 Z1939 101),Z5692,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2804,(R Z6471 u24 24),Z2804,Z2804⟩⟩,⟨⟨(R Z404 u104 104),Z3863,(R Z7140 u99 99),(R Z404 u104 104)⟩,⟨Z1231,Z4996,Z7834,Z1231⟩,⟨(R u108 Z2271 108),Z5974,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z2955 57),(R Z6669 u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z694 u10 10),Z4212,(R (R Z7254 u10 10) u74 74),(R Z694 u10 10)⟩,⟨(R u27 Z1400 27),Z5176,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2406 u39 39),Z6093,(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨(R (R Z3210 u94 94) u128 128),(R Z6798 u104 104),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨Z810,Z4520,(R Z7434 u94 94),Z810⟩,⟨Z1606,(R Z5399 u56 56),Z1606,Z1606⟩,⟨(R Z2616 u52 52),(R (R (R Z6231 u10 10) u74 74) u128 128),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3437,(R (R (R Z6908 u10 10) u74 74) u99 99),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z178,Z3716,(R (R (R Z7041 u10 10) u24 24) u74 74),Z178⟩,⟨Z1036,(R Z4836 u8 8),(R Z7679 u24 24),Z1036⟩,⟨(R u57 Z2076 57),Z5736,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2847,(R Z6512 u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u91 Z546 91),(R Z3992 u8 8),(R (R Z7178 u10 10) u74 74),(R u91 Z546 91)⟩,⟨Z1247,Z5057,Z1247,Z1247⟩,⟨(R u101 Z2304 101),Z6010,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6729,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z732,Z4288,(R (R Z7281 u10 10) u74 74),Z732⟩,⟨Z1470,Z5209,Z1470,Z1470⟩,⟨Z2439,(R Z6123 u24 24),Z2439,Z2439⟩,⟨(R Z3260 u128 128),(R Z6839 u99 99),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z827,Z4580,(R Z7463 u104 104),Z827⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5472,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2685 116),(R Z6308 u94 94),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3491,Z6929,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R Z6958 u128 128),(R u1 Z18 1)⟩,⟨Z908,(R Z4657 u56 56),(R (R Z7513 u94 94) u99 99),Z908⟩,⟨(R Z1788 u39 39),(R Z5582 u56 56),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u37 Z2714 37),Z6364,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z295 u69 69),Z3775,Z7080,(R Z295 u69 69)⟩,⟨Z1137,(R (R Z4899 u8 8) u56 56),Z7761,Z1137⟩,⟨Z2170,(R Z5834 u56 56),Z2170,Z2170⟩,⟨(R u57 Z2925 57),(R (R Z6572 u99 99) u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4076,(R (R (R Z7206 u10 10) u74 74) u99 99),(R Z612 u74 74)⟩,⟨(R Z1331 u10 10),Z5101,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R Z2353 u38 38),Z6046,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3136 121),(R (R Z6754 u10 10) u74 74),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z766,Z4384,(R Z7343 u94 94),Z766⟩,⟨Z1516,Z5285,Z1516,Z1516⟩,⟨Z2541,(R (R (R Z6187 u10 10) u24 24) u74 74),Z2541,Z2541⟩,⟨Z3321,Z6872,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,Z6996,(R u1 Z41 1)⟩,⟨(R u91 Z971 91),(R Z4716 u56 56),(R (R Z7538 u99 99) u128 128),(R u91 Z971 91)⟩,⟨(R u101 Z1891 101),Z5644,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2778 u38 38),(R (R Z6450 u24 24) u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z381,Z3824,(R Z7118 u94 94),Z381⟩,⟨Z1183,Z4947,(R (R Z7795 u99 99) u128 128),Z1183⟩,⟨(R u108 Z2259 108),Z5930,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2943 121),(R Z6621 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4156,(R (R (R Z7238 u10 10) u74 74) u94 94),(R Z670 u69 69)⟩,⟨(R u91 Z1385 91),Z5139,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2379,(R Z6068 u99 99),Z2379,Z2379⟩,⟨Z3173,(R Z6781 u24 24),Z3173,Z3173⟩⟩,⟨⟨Z790,Z4464,(R Z7402 u99 99),Z790⟩,⟨(R u27 Z1571 27),Z5337,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2579 116),(R (R Z6210 u10 10) u74 74),(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3380,(R Z6893 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3670,Z7024,(R u1 Z104 1)⟩,⟨(R u116 Z1022 116),(R (R Z4780 u8 8) u56 56),(R Z7647 u24 24),(R u116 Z1022 116)⟩,⟨(R u101 Z1998 101),Z5699,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2821,(R Z6483 u24 24),Z2821,Z2821⟩⟩,⟨⟨(R Z429 u10 10),Z3868,(R Z7146 u104 104),(R Z429 u10 10)⟩,⟨Z1235,Z5005,(R Z7841 u128 128),Z1235⟩,⟨(R u108 Z2275 108),(R Z5985 u94 94),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2975 121),(R (R Z6714 u10 10) u74 74),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z706,Z4232,(R (R (R Z7259 u10 10) u74 74) u99 99),Z706⟩,⟨(R u27 Z1404 27),Z5184,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2420,(R Z6098 u128 128),Z2420,Z2420⟩,⟨Z3219,Z6804,Z3219,Z3219⟩⟩,⟨⟨Z814,Z4536,(R Z7445 u104 104),Z814⟩,⟨Z1625,(R Z5412 u56 56),Z1625,Z1625⟩,⟨(R u116 Z2627 116),(R Z6251 u94 94),(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3446,(R (R Z6914 u10 10) u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z189,Z3722,(R (R (R Z7045 u10 10) u74 74) u104 104),Z189⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4852 u8 8),(R Z7695 u94 94),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u121 Z2100 121),(R Z5749 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2854,(R Z6533 u99 99),Z2854,Z2854⟩⟩,⟨⟨Z560,(R Z4008 u8 8),(R (R Z7185 u10 10) u74 74),Z560⟩,⟨Z1251,Z5067,Z1251,Z1251⟩,⟨(R u101 Z2313 101),Z6024,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6734,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z742,Z4308,(R (R Z7290 u10 10) u74 74),Z742⟩,⟨(R u85 Z1493 85),Z5228,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2449,(R Z6138 u104 104),Z2449,Z2449⟩,⟨Z3267,Z6845,Z3267,Z3267⟩⟩,⟨⟨(R u65 Z859 65),Z4592,Z7474,(R u65 Z859 65)⟩,⟨Z1712,(R Z5505 u56 56),Z1712,Z1712⟩,⟨(R u116 Z2689 116),(R Z6317 u104 104),(R u116 Z2689 116),(R u116 Z2689 116)⟩,⟨Z3510,(R Z6937 u99 99),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R Z6976 u24 24),(R u65 Z23 65)⟩,⟨Z930,Z4668,(R Z7522 u99 99),Z930⟩,⟨Z1822,Z5591,Z1822,Z1822⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6370 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z300,Z3784,Z7085,Z300⟩,⟨Z1167,Z4908,(R Z7768 u128 128),Z1167⟩,⟨(R Z2195 u44 44),(R Z5847 u56 56),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2931 121),(R Z6590 u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z639,Z4096,(R (R Z7212 u10 10) u74 74),Z639⟩,⟨(R (R Z1358 u74 74) u94 94),Z5115,(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨Z2365,(R Z6054 u24 24),Z2365,Z2365⟩,⟨(R u121 Z3143 121),(R (R Z6759 u10 10) u74 74),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z772,(R Z4408 u56 56),Z7356,Z772⟩,⟨Z1520,Z5295,Z1520,Z1520⟩,⟨Z2558,(R (R (R Z6191 u10 10) u74 74) u94 94),Z2558,Z2558⟩,⟨Z3337,(R Z6877 u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,(R (R Z7001 u99 99) u104 104),(R u65 Z64 65)⟩,⟨Z985,Z4728,(R (R Z7545 u104 104) u128 128),Z985⟩,⟨(R u101 Z1896 101),(R Z5659 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2792,(R Z6456 u24 24),Z2792,Z2792⟩⟩,⟨⟨Z387,Z3839,(R Z7128 u99 99),Z387⟩,⟨(R u85 Z1188 85),Z4983,(R Z7806 u104 104),(R u85 Z1188 85)⟩,⟨(R u108 Z2263 108),Z5956,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2947 57),(R (R Z6625 u104 104) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z675,Z4172,(R (R (R Z7243 u10 10) u74 74) u94 94),Z675⟩,⟨(R u91 Z1392 91),Z5145,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2386,Z6080,Z2386,Z2386⟩,⟨Z3183,Z6787,Z3183,Z3183⟩⟩,⟨⟨(R Z801 u8 8),Z4480,Z7409,(R Z801 u8 8)⟩,⟨(R u91 Z1585 91),Z5353,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2583 116),(R (R Z6221 u10 10) u74 74),(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3386,Z6899,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3692,Z7029,(R u65 Z125 65)⟩,⟨(R u116 Z1028 116),(R Z4806 u8 8),(R (R Z7654 u24 24) u99 99),(R u116 Z1028 116)⟩,⟨(R (R (R Z2032 u38 38) u39 39) u56 56),Z5705,(R (R (R Z2032 u38 38) u39 39) u56 56),(R (R (R Z2032 u38 38) u39 39) u56 56)⟩,⟨(R (R Z2830 u39 39) u56 56),(R Z6495 u94 94),(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩⟩,⟨⟨Z512,Z3880,Z7161,Z512⟩,⟨Z1239,Z5030,Z1239,Z1239⟩,⟨(R u37 Z2284 37),Z5992,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2979 121),(R Z6719 u24 24),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4248,(R (R (R (R Z7264 u10 10) u74 74) u99 99) u128 128),(R (R Z722 u74 74) u94 94)⟩,⟨(R u91 Z1424 91),Z5190,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2430,(R (R Z6102 u10 10) u74 74),Z2430,Z2430⟩,⟨Z3226,(R (R Z6821 u24 24) u104 104),Z3226,Z3226⟩⟩,⟨⟨Z818,Z4552,Z7451,Z818⟩,⟨Z1649,Z5432,Z1649,Z1649⟩,⟨(R u116 Z2677 116),(R Z6264 u104 104),(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3462,Z6918,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z193,Z3742,(R (R Z7051 u10 10) u74 74),Z193⟩,⟨Z1112,(R (R Z4864 u8 8) u56 56),(R Z7735 u99 99),Z1112⟩,⟨Z2122,Z5767,Z2122,Z2122⟩,⟨Z2858,(R Z6538 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z4020 u8 8),(R (R (R Z7191 u10 10) u74 74) u94 94),(R (R Z587 u10 10) u44 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5072,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2322 101),Z6030,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3074 u52 52),(R Z6739 u99 99),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z751,Z4328,(R Z7299 u104 104),Z751⟩,⟨Z1503,Z5241,Z1503,Z1503⟩,⟨(R Z2458 u44 44),(R Z6166 u128 128),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3274,(R Z6850 u99 99),Z3274,Z3274⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4608 u56 56),(R Z7482 u128 128),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1734 u38 38),Z5529,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2693 116),Z6328,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3536,Z6943,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3595,(R (R Z6981 u24 24) u128 128),(R u65 Z31 65)⟩,⟨Z934,Z4684,Z7528,Z934⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5596,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6378,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z331,Z3792,Z7090,Z331⟩,⟨(R Z1173 u24 24),Z4914,(R (R Z7774 u99 99) u104 104),(R Z1173 u24 24)⟩,⟨(R u108 Z2250 108),(R Z5858 u56 56),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2935 121),(R (R Z6598 u99 99) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z647,Z4116,(R (R (R Z7228 u10 10) u24 24) u74 74),Z647⟩,⟨(R u27 Z1377 27),Z5120,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2369,(R Z6058 u94 94),Z2369,Z2369⟩,⟨Z3158,Z6765,Z3158,Z3158⟩⟩,⟨⟨Z777,Z4428,(R Z7364 u99 99),Z777⟩,⟨(R u27 Z1554 27),Z5300,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2563 u52 52),(R (R (R Z6198 u10 10) u74 74) u99 99),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3352,(R (R Z6884 u10 10) u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,(R Z7007 u99 99),(R u65 Z71 65)⟩,⟨(R (R Z1011 u24 24) u52 52),(R Z4761 u8 8),(R Z7560 u128 128),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5671,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2800,(R (R Z6460 u24 24) u99 99),Z2800,Z2800⟩⟩,⟨⟨Z396,Z3859,Z7134,Z396⟩,⟨Z1194,Z4988,(R (R Z7811 u104 104) u128 128),Z1194⟩,⟨(R u108 Z2267 108),(R (R Z5962 u10 10) u74 74),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z2951 57),Z6661,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z685,Z4188,(R (R (R Z7248 u10 10) u74 74) u99 99),Z685⟩,⟨(R u27 Z1396 27),Z5155,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2395,Z6084,Z2395,Z2395⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z6794 u24 24),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z806,Z4504,(R (R Z7426 u24 24) u104 104),Z806⟩,⟨(R u91 Z1592 91),Z5370,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2592,(R (R Z6225 u10 10) u74 74),Z2592,Z2592⟩,⟨Z3403,(R (R Z6903 u10 10) u74 74),Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z161,Z3708,(R Z7036 u128 128),Z161⟩,⟨Z1032,(R Z4824 u8 8),(R (R Z7662 u24 24) u104 104),Z1032⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5714,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2840,(R (R Z6499 u94 94) u99 99),Z2840,Z2840⟩⟩,⟨⟨(R u27 Z524 27),(R Z3976 u8 8),(R (R Z7173 u10 10) u74 74),(R u27 Z524 27)⟩,⟨Z1243,Z5042,Z1243,Z1243⟩,⟨(R u37 Z2291 37),(R Z5998 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2998,(R Z6723 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z726,Z4272,(R (R (R Z7270 u10 10) u74 74) u104 104),Z726⟩,⟨(R u91 Z1428 91),Z5195,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2434,Z6114,Z2434,Z2434⟩,⟨Z3252,(R Z6827 u24 24),Z3252,Z3252⟩⟩,⟨⟨Z822,Z4568,(R Z7458 u99 99),Z822⟩,⟨(R Z1657 u128 128),Z5453,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2681 116),Z6295,(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3472,(R Z6923 u99 99),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z247,Z3749,Z7062,Z247⟩,⟨(R u85 Z1122 85),(R (R Z4879 u8 8) u56 56),(R (R Z7740 u99 99) u128 128),(R u85 Z1122 85)⟩,⟨(R u108 Z2144 108),Z5778,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u116 Z2898 116),Z6562,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z4032 u8 8),(R (R Z7196 u10 10) u74 74),(R (R Z591 u10 10) u44 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5082,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2335,(R (R Z6034 u10 10) u74 74),Z2335,Z2335⟩,⟨(R u116 (R u108 Z3098 108) 116),Z6745,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z757,Z4341,(R Z7311 u99 99),Z757⟩,⟨Z1507,Z5245,Z1507,Z1507⟩,⟨(R u108 Z2474 108),(R (R Z6174 u10 10) u74 74),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3283,(R (R Z6855 u99 99) u128 128),Z3283,Z3283⟩⟩,⟨⟨Z890,Z4624,(R Z7502 u24 24),Z890⟩,⟨Z1759,Z5550,Z1759,Z1759⟩,⟨(R u116 Z2697 116),Z6341,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3543,(R Z6948 u94 94),Z3543,Z3543⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39933 ok39933)
