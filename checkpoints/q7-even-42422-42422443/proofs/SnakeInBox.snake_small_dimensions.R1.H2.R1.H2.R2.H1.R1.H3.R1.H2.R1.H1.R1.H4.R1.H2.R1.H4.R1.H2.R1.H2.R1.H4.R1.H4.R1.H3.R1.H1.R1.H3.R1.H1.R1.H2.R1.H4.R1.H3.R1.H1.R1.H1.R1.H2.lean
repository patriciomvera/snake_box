import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s27922 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424615) (lf 57349) (lf 57349)) (node (lf 10920940896786848227366) (lf 1135043458626453624) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 5302181903) (lf 16577822828) (lf 5302181903) (lf 5302181903)) (lf 17114718439)) (node (node (lf 927828394254614662) (lf 837755301926486044) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4362477613) (lf 7896044218846057807900) (lf 4362477613) (lf 4362477613)) (node (lf 6107586587) (lf 120957017227296) (lf 6107586587) (lf 6107586587)) (lf 2023655)) (node (node (lf 12416393365) (lf 878307491996762156) (lf 12416393365) (lf 12416393365)) (node (lf 16711622825) (lf 8264925065921484406828) (lf 16711622825) (lf 16711622825)) (node (lf 70925010313297) (lf 720654007852548110) (lf 70925010313297) (lf 70925010313297)) (lf 70926889394241)) (node (node (lf 106113677893785) (lf 1008911878976176192) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115288670369) (lf 9298167921729048674362) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076843046387410583718) (lf 8707655926492527198244) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359023))) (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (node (lf 1342130966160048162) (lf 9150611964845915668504) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14698569875) (lf 135805256138820) (lf 14698569875) (lf 14698569875)) (lf 1153052362330144944)) (node (node (lf 46731190542357) (lf 1116978478823964700) (lf 46731190542357) (lf 46731190542357)) (node (lf 1532083) (lf 8265096193911231774748) (lf 1532083) (lf 1532083)) (node (lf 121510733455517) (lf 11811717168) (lf 121510733455517) (lf 121510733455517)) (lf 16980599019)) (node (node (lf 51129237069845) (lf 878304193596047406) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389091381) (lf 9371810775139363586092) (lf 8389091381) (lf 8389091381)) (node (lf 140752589652128) (lf 8191147080333092323342) (lf 140752589652128) (lf 140752589652128)) (lf 141304224555201)) (node (node (lf 29140078370853) (lf 125357748478052) (lf 29140078370853) (lf 29140078370853)) (node (lf 1859779) (lf 1035945575461994582) (lf 1859779) (lf 1859779)) (node (lf 128108608430249) (lf 129749620490308) (lf 128108608430249) (lf 128108608430249)) (lf 3473729))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 11812577444) (lf 8264898035527627112476) (lf 11812577444) (lf 11812577444)) (node (lf 1761367) (lf 130851414065166) (lf 1761367) (lf 1761367)) (lf 2056403)) (node (node (lf 99516071190661) (lf 963857191004717086) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515699) (lf 9298185919634883772444) (lf 1515699) (lf 1515699)) (node (lf 53332690001951) (lf 17180917828) (lf 53332690001951) (lf 53332690001951)) (lf 141304224768221)) (node (node (lf 52228882915351) (lf 837768496066019380) (lf 52228882915351) (lf 52228882915351)) (node (lf 11658900736126495326236) (lf 9372080991117006307372) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 107598678076773038304280612) (lf 738671707312914452) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457297)) (node (node (lf 125906229469349) (lf 1135023667417153620) (lf 125906229469349) (lf 125906229469349)) (node (lf 15570903238) (lf 16577052686) (lf 15570903238) (lf 15570903238)) (lf 15906726115) (lf 3260747))) (node (node (node (lf 11342651525) (lf 1008889888743620632) (lf 11342651525) (lf 11342651525)) (node (lf 131403519221903) (lf 6641611578635998052380) (lf 131403519221903) (lf 131403519221903)) (node (lf 6510272537) (lf 11006148634) (lf 6510272537) (lf 6510272537)) (lf 16712114389)) (node (node (lf 14429659287) (lf 963877533915988008) (lf 14429659287) (lf 14429659287)) (node (lf 3825639449) (lf 900814494748737576) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918371161194654) (lf 129757136912476) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358887647)) (node (node (lf 2214846489) (lf 109963646165050) (lf 2214846489) (lf 2214846489)) (node (lf 17114341567) (lf 8265006135112823734324) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 6493992592248802672672) (lf 1892455) (lf 1892455)) (lf 3178789)) (node (node (lf 11342766215) (lf 1135030260728823904) (lf 11342766215) (lf 11342766215)) (node (lf 1695883) (lf 2023492) (lf 1695883) (lf 1695883)) (lf 15906676909) (lf 3342685)))) (node (node (node (node (lf 286727) (lf 3309929) (lf 286727) (lf 286727)) (node (lf 15637749927) (lf 1144052856904466556) (lf 15637749927) (lf 15637749927)) (node (lf 14966972615) (lf 17181335680) (lf 14966972615) (lf 14966972615)) (lf 9372022478413690945710)) (node (node (lf 3288604687) (lf 109961632899100) (lf 3288604687) (lf 3288604687)) (node (lf 11879702701) (lf 9297996768450533867548) (lf 11879702701) (lf 11879702701)) (node (lf 16846135515) (lf 130852622024736) (lf 16846135515) (lf 16846135515)) (lf 113643749955258445950943288)) (node (node (lf 50031738724379) (lf 1008913530458210348) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341787) (lf 6862999537914772619308) (lf 4228341787) (lf 4228341787)) (node (lf 6510223393) (lf 1044913185855062030) (lf 6510223393) (lf 6510223393)) (lf 17249067261)) (node (node (lf 864779649745649816) (lf 1035935129564659776) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 869299194036617376) (lf 9371972912422530613306) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66527500755045) (lf 1044925280483409956) (lf 66527500755045) (lf 66527500755045)) (lf 3522869))) (node (node (node (lf 1335435) (lf 3424627) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 7822131141761518780444) (lf 1417261) (lf 1417261)) (node (lf 6241820693) (lf 81373390077966) (lf 6241820693) (lf 6241820693)) (lf 140753327947952)) (node (node (lf 83418980732527781374738436) (lf 1144000076588236828) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3557072917) (lf 9298113862040845713436) (lf 3557072917) (lf 3557072917)) (node (lf 139103322218701) (lf 122057602613296) (lf 139103322218701) (lf 139103322218701)) (lf 17114816699)) (node (node (lf 6241394717) (lf 954858787842981934) (lf 6241394717) (lf 6241394717)) (node (lf 4362510381) (lf 1117002670294368300) (lf 4362510381) (lf 4362510381)) (node (lf 15772459235) (lf 1062927584633323534) (lf 15772459235) (lf 15772459235)) (lf 17248821441)) (node (node (lf 88253503491431971867082756) (lf 136352864755832) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940565910645915652) (lf 9150548947436481200212) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835899593) (lf 1071984262045827140) (lf 136904835899593) (lf 136904835899593)) (lf 3227973))) (node (node (node (lf 4765048839) (lf 3441023) (lf 4765048839) (lf 4765048839)) (node (lf 15839109284) (lf 9297915703657241051164) (lf 15839109284) (lf 15839109284)) (node (lf 122609976631495) (lf 90169885884436) (lf 122609976631495) (lf 122609976631495)) (lf 1728691)) (node (node (lf 7822122132367603810436) (lf 1035935127282958366) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2023609) (lf 9372080982320913285148) (lf 2023609) (lf 2023609)) (node (lf 105785658228184424664186958) (lf 127556637229126) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224653533)) (node (node (lf 122606352326807) (lf 109964250480692) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362592303) (lf 7896071250339426730030) (lf 4362592303) (lf 4362592303)) (node (lf 130307766132963) (lf 990873288056635412) (lf 130307766132963) (lf 130307766132963)) (lf 3293461)) (node (node (lf 6641602578041397330052) (lf 1026938372113596502) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 745539) (lf 2023450) (lf 745539) (lf 745539)) (lf 1941613) (lf 3211601))) (node (node (node (lf 92369178378372) (lf 1135014318682636312) (lf 92369178378372) (lf 92369178378372)) (node (lf 1071961176731410598) (lf 8264925057125391384604) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8120868889) (lf 655386) (lf 8120868889) (lf 8120868889)) (lf 16980549813)) (node (node (lf 14429708439) (lf 1026927928699289640) (lf 14429708439) (lf 14429708439)) (node (lf 8120705081) (lf 900822191330246696) (lf 8120705081) (lf 8120705081)) (node (lf 1843297) (lf 129757271130206) (lf 1843297) (lf 1843297)) (lf 9445881521099734106302)) (node (node (lf 4362346525) (lf 1008913531397734458) (lf 4362346525) (lf 4362346525)) (node (lf 12819226783) (lf 1026930678283665460) (lf 12819226783) (lf 12819226783)) (node (lf 61029808365639) (lf 8191147090228696973344) (lf 61029808365639) (lf 61029808365639)) (lf 3375401)) (node (node (lf 11745419399) (lf 1035953267949748324) (lf 11745419399) (lf 11745419399)) (node (lf 1794187) (lf 1466448) (lf 1794187) (lf 1794187)) (lf 139104127590605) (lf 3277151)))) (node (node (node (node (lf 548899) (lf 3260781) (lf 548899) (lf 548899)) (node (lf 15637749925) (lf 1008916277895102488) (lf 15637749925) (lf 15637749925)) (node (lf 14966972559) (lf 135804584968218) (lf 14966972559) (lf 14966972559)) (lf 17248936169)) (node (node (lf 149536802865166) (lf 963856091493089308) (lf 149536802865166) (lf 149536802865166)) (node (lf 106114751766697) (lf 9298023790048298139676) (lf 106114751766697) (lf 106114751766697)) (node (lf 68725987057749) (lf 108862657576996) (lf 68725987057749) (lf 68725987057749)) (lf 1121531563521933496)) (node (node (lf 10404369013426501156891) (lf 1116987274916986924) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 137451705688242) (lf 9297969755648862617644) (lf 137451705688242) (lf 137451705688242)) (node (lf 141302345490653) (lf 8117288046444081840142) (lf 141302345490653) (lf 141302345490653)) (lf 141304358969537)) (node (node (lf 1008911880453062808) (lf 1135014321366990912) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9445602264933327044768) (lf 9298113881832055013440) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1621361843598311524) (lf 1071953475719954480) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3473719))) (node (node (node (lf 1597603) (lf 3375481) (lf 1597603) (lf 1597603)) (node (lf 368677) (lf 9150296715071022415900) (lf 368677) (lf 368677)) (node (lf 51132995510293) (lf 96766553096206) (lf 51132995510293) (lf 51132995510293)) (lf 2056437)) (node (node (lf 83418980840616371656237060) (lf 878296495940796446) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702322458773) (lf 9371909845535072895004) (lf 134702322458773) (lf 134702322458773)) (node (lf 9298167940976811344076) (lf 140749300564016) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 2072701)) (node (node (lf 14765260957) (lf 1026916381881040942) (lf 14765260957) (lf 14765260957)) (node (lf 8389140525) (lf 9298167914032467279916) (lf 8389140525) (lf 8389140525)) (node (lf 59930430972003) (lf 8191345238716696985614) (lf 59930430972003) (lf 59930430972003)) (lf 3318163)) (node (node (lf 95119098552483) (lf 963886881576763476) (lf 95119098552483) (lf 95119098552483)) (node (lf 12027736546106338197510) (lf 9372081013107238862932) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638012073) (lf 999920069864292432) (lf 15638012073) (lf 15638012073)) (lf 3211591))) (node (node (node (lf 1630343) (lf 878294296514854936) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 7084324429206577840156) (lf 7449485359) (lf 7449485359)) (node (lf 1108007568553951382) (lf 9932767252) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8121131109)) (node (node (lf 7822230220957885309060) (lf 878296496611885096) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564839) (lf 9371720695450234617886) (lf 1564839) (lf 1564839)) (node (lf 140202833862871) (lf 14764703824) (lf 140202833862871) (lf 140202833862871)) (lf 1153060609606975708)) (node (node (lf 122606218043535) (lf 1026919680415924276) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341791) (lf 9298167915131978907694) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132901) (lf 90164517175322) (lf 130307766132901) (lf 130307766132901)) (lf 3244315)) (node (node (lf 8412526040113556504708) (lf 1135024766928781398) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695949) (lf 16577232932) (lf 1695949) (lf 1695949)) (lf 1639378441399517228) (lf 3342673))) (node (node (node (lf 109962438312070) (lf 756690508633669660) (lf 109962438312070) (lf 109962438312070)) (node (lf 1450033) (lf 6862999529118679597084) (lf 1450033) (lf 1450033)) (node (lf 1549304248956272664) (lf 15838576666) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 9298276040562678857908)) (node (node (lf 2214797333) (lf 1135014319756378152) (lf 2214797333) (lf 2214797333)) (node (lf 12953526453) (lf 8412679160297501147176) (lf 12953526453) (lf 12953526453)) (node (lf 6510338129) (lf 130857453863016) (lf 6510338129) (lf 6510338129)) (lf 70927023841401)) (node (node (lf 6510092321) (lf 1116994971498381370) (lf 6510092321) (lf 6510092321)) (node (lf 4362477601) (lf 8265006138411358617658) (lf 4362477601) (lf 4362477601)) (node (lf 131407277777123) (lf 1044923081460056096) (lf 131407277777123) (lf 131407277777123)) (lf 3506473)) (node (node (lf 1384489) (lf 1135032459752079460) (lf 1384489) (lf 1384489)) (node (lf 15839494349) (lf 16577691740) (lf 15839494349) (lf 15839494349)) (lf 69826438324327) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3211631) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123428) (lf 9150539907251877609496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5839167571) (lf 98418102403120) (lf 5839167571) (lf 5839167571)) (lf 15906709681)) (node (node (lf 14161191059) (lf 1026906486276390940) (lf 14161191059) (lf 14161191059)) (node (lf 864788446912544936) (lf 1026930676673052700) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12839492374438441861148) (lf 127554355527716) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8389615707)) (node (node (lf 18143888236565) (lf 1144008872681259052) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362559517) (lf 9150422824656682041388) (lf 4362559517) (lf 4362559517)) (node (lf 140752589668572) (lf 8560027918612425900046) (lf 140752589668572) (lf 140752589668572)) (lf 141304224751841)) (node (node (lf 11208532131) (lf 116561655914580) (lf 11208532131) (lf 11208532131)) (node (lf 581699) (lf 9298185939426093072448) (lf 581699) (lf 581699)) (node (lf 16712016103) (lf 8707908134668730171440) (lf 16712016103) (lf 16712016103)) (lf 3244349))) (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416805) (lf 6862945485923151052828) (lf 59926672416805) (lf 59926672416805)) (node (lf 120960574963860) (lf 120955809267726) (lf 120960574963860) (lf 120960574963860)) (lf 2056439)) (node (node (lf 117108525670547) (lf 864777999202385950) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002839869819446395028) (lf 9298167905236374257692) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9298154428528259072156) (lf 14898937924) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 8658067549)) (node (node (lf 18144022454295) (lf 1116999921649516590) (lf 18144022454295) (lf 18144022454295)) (node (lf 8389042205) (lf 9298185928430976794668) (lf 8389042205) (lf 8389042205)) (node (lf 59930430971941) (lf 81368424071188) (lf 59930430971941) (lf 59930430971941)) (lf 3211535)) (node (node (lf 125906229436579) (lf 1026937276360065108) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486430125394151096454) (lf 2023475) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893035) (lf 1153043558988234832) (lf 893035) (lf 893035)) (lf 3342663))) (node (node (node (lf 13355901063) (lf 878307490654584856) (lf 13355901063) (lf 13355901063)) (node (lf 97318524477583) (lf 8412490002516081475612) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510272597) (lf 129752305074196) (lf 6510272597) (lf 6510272597)) (lf 8389566549)) (node (node (lf 5838725143) (lf 878307491728326696) (lf 5838725143) (lf 5838725143)) (node (lf 2023591) (lf 9298167906335885885470) (lf 2023591) (lf 2023591)) (node (lf 122610245099679) (lf 15972810832) (lf 122610245099679) (lf 122610245099679)) (lf 2089087)) (node (node (lf 8191210140627843072142) (lf 1135014320561684532) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341855) (lf 7084387492795500675124) (lf 8523341855) (lf 8523341855)) (node (lf 1062977070778040484) (lf 1044931877552914458) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3178785)) (node (node (lf 6912548903) (lf 1026943873429831776) (lf 6912548903) (lf 6912548903)) (node (lf 1679499) (lf 16577331248) (lf 1679499) (lf 1679499)) (lf 16980484331) (lf 3178845))) (node (node (node (lf 3154370575) (lf 783712106397941788) (lf 3154370575) (lf 3154370575)) (node (lf 35737416622121) (lf 9297969746852769595420) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241869851) (lf 96767761055776) (lf 6241869851) (lf 6241869851)) (lf 974951)) (node (node (lf 10268893333) (lf 878300894926897196) (lf 10268893333) (lf 10268893333)) (node (lf 12953526441) (lf 9298194933431208296488) (lf 12953526441) (lf 12953526441)) (node (lf 53332689952801) (lf 140753461313646) (lf 53332689952801) (lf 53332689952801)) (lf 70927023808577)) (node (node (lf 123705863954589) (lf 1144021520219095098) (lf 123705863954589) (lf 123705863954589)) (node (lf 96718788228421268019740704) (lf 1117002671233892410) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407143526599) (lf 1062937480238071840) (lf 131407143526599) (lf 131407143526599)) (lf 3244331)) (node (node (lf 10920724719606218145828) (lf 1117019164512288870) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 7449747535) (lf 15570722920) (lf 7449747535) (lf 7449747535)) (lf 13503584176538449985582) (lf 3457381))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 155653) (lf 155653)) (node (lf 10920940896786848227364) (lf 1144050654123114616) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 7449862223) (lf 15973376110) (lf 7449862223) (lf 7449862223)) (lf 16040911023)) (node (node (lf 927837190347636870) (lf 878304192388087836) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 4362477609) (lf 8264979100320919928860) (lf 4362477609) (lf 4362477609)) (node (lf 8255135771) (lf 122056528871456) (lf 8255135771) (lf 8255135771)) (lf 2023639)) (node (node (lf 12416458905) (lf 109964250415148) (lf 12416458905) (lf 12416458905)) (node (lf 16711622809) (lf 8412499018511429255212) (lf 16711622809) (lf 16711622809)) (node (lf 53332555735073) (lf 792711602964217870) (lf 53332555735073) (lf 53332555735073)) (lf 70926620958785)) (node (node (lf 123705863938201) (lf 1008913531800387648) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197695665) (lf 8486529196882861523002) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266164902) (lf 90165322743844) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440943))) (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 1342130966965370924) (lf 6198817663272125448220) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 8043744303020015894674) (lf 135805524607044) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 130857723297968)) (node (node (lf 46732801155093) (lf 1116999920441557020) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466531) (lf 8412670146501176623132) (lf 1466531) (lf 1466531)) (node (lf 139103053766813) (lf 108863462883376) (lf 139103053766813) (lf 139103053766813)) (lf 16980599003)) (node (node (lf 6241361947) (lf 864786795295408174) (lf 6241361947) (lf 6241361947)) (node (lf 3959791645) (lf 963880282963492908) (lf 3959791645) (lf 3959791645)) (node (lf 6913040483) (lf 8560081961807954444302) (lf 6913040483) (lf 6913040483)) (lf 17249018081)) (node (node (lf 55528357437477) (lf 125357748158531) (lf 55528357437477) (lf 55528357437477)) (node (lf 1459221260487139394) (lf 1117010368754810966) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16712016101) (lf 1044956066809086020) (lf 16712016101) (lf 16712016101)) (lf 3547567))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 129754184655012) (lf 8412471988117571960860) (lf 129754184655012) (lf 129754184655012)) (node (lf 5839151175) (lf 140747018862606) (lf 5839151175) (lf 5839151175)) (lf 2056371)) (node (node (lf 117110136316053) (lf 1008893187278503966) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564857) (lf 9150620974244193681436) (lf 1564857) (lf 1564857)) (node (lf 69825498701855) (lf 13288210502) (lf 69825498701855) (lf 69825498701855)) (lf 139105067180253)) (node (node (lf 34636696870927) (lf 878304193998700596) (lf 34636696870927) (lf 34636696870927)) (node (lf 11658900736126092673052) (lf 8264952088618760306734) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 107598382910851810972958756) (lf 792714902841458708) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3490065)) (node (node (lf 99517413499013) (lf 1144030866671910996) (lf 99517413499013) (lf 99517413499013)) (node (lf 647235) (lf 12013699092) (lf 647235) (lf 647235)) (lf 16846266603) (lf 3293515))) (node (node (node (lf 13490135173) (lf 1008913529116033048) (lf 13490135173) (lf 13490135173)) (node (lf 131403384938639) (lf 6862972507520915324956) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120885273) (lf 11811553306) (lf 8120885273) (lf 8120885273)) (lf 16712114357)) (node (node (lf 10671546515) (lf 1008898684836642856) (lf 10671546515) (lf 10671546515)) (node (lf 8120639541) (lf 8412490009113151242280) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918371161129118) (lf 130856648556636) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358756543)) (node (node (lf 53328528793625) (lf 109964250529850) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325103) (lf 8412580087702768582708) (lf 12819325103) (lf 12819325103)) (node (lf 61029942616163) (lf 792721499911225376) (lf 61029942616163) (lf 61029942616163)) (lf 3195173)) (node (node (lf 15503532199) (lf 1135030264486920288) (lf 15503532199) (lf 15503532199)) (node (lf 1794243) (lf 13289021510) (lf 1794243) (lf 1794243)) (lf 16980484301) (lf 3162463)))) (node (node (node (node (lf 548871) (lf 3178861) (lf 548871) (lf 548871)) (node (lf 11879653541) (lf 6346382606463792283672) (lf 11879653541) (lf 11879653541)) (node (lf 16040714439) (lf 17180917879) (lf 16040714439) (lf 16040714439)) (lf 16040960233)) (node (node (lf 5436088335) (lf 109964250284060) (lf 5436088335) (lf 5436088335)) (node (lf 106114751783081) (lf 9371783744745506291740) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967070931) (lf 140748226822176) (lf 14967070931) (lf 14967070931)) (lf 1153058410315284712)) (node (node (lf 50031738740763) (lf 1026915282369413164) (lf 50031738740763) (lf 50031738740763)) (node (lf 8254873627) (lf 7084360466799689891884) (lf 8254873627) (lf 8254873627)) (node (lf 8657838113) (lf 1152999578522566670) (lf 8657838113) (lf 8657838113)) (lf 141304359002337)) (node (node (lf 1008894837821505688) (lf 1116998270033264704) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1153027620231119024) (lf 9298194943326812946490) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 57731273498665) (lf 990888681219326000) (lf 57731273498665) (lf 57731273498665)) (lf 3359031))) (node (node (node (lf 1597579) (lf 3473779) (lf 1597579) (lf 1597579)) (node (lf 3288703013) (lf 7895918118056491204636) (lf 3288703013) (lf 3288703013)) (node (lf 7852433477) (lf 9529671694) (lf 7852433477) (lf 7852433477)) (lf 958563)) (node (node (lf 83418980840616371656237074) (lf 1144021518205829148) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 64324987297813) (lf 9371900838335818137628) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709890863261) (lf 127555160834096) (lf 123709890863261) (lf 123709890863261)) (lf 16846250171)) (node (node (lf 6241361941) (lf 954870335063883822) (lf 6241361941) (lf 6241361941)) (node (lf 4362510365) (lf 8265105209906579554348) (lf 4362510365) (lf 4362510365)) (node (lf 15504007331) (lf 1071934784022282254) (lf 15504007331) (lf 15504007331)) (lf 9482770506747171569856)) (node (node (lf 88255274378863047984037892) (lf 136352865214584) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 9150593983432754987092) (lf 1630279) (lf 1630279)) (node (lf 136904835899561) (lf 999907975236288582) (lf 136904835899561) (lf 136904835899561)) (lf 3260741))) (node (node (node (lf 1171591) (lf 3506559) (lf 1171591) (lf 1171591)) (node (lf 129754184655012) (lf 6420241642551826022428) (lf 129754184655012) (lf 129754184655012)) (node (lf 118211661586583) (lf 96766955749396) (lf 118211661586583) (lf 118211661586583)) (lf 9224480056518695862450)) (node (node (lf 7822230220957885309074) (lf 1134993976845107230) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564851) (lf 7895981169550786134046) (lf 1564851) (lf 1564851)) (node (lf 105784551419033653416149022) (lf 129755660517446) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 139104664527069)) (node (node (lf 105014166282383) (lf 954870335466537012) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592287) (lf 1026930677881012270) (lf 4362592287) (lf 4362592287)) (node (lf 128108474425509) (lf 792721498568917018) (lf 128108474425509) (lf 128108474425509)) (lf 3424537)) (node (node (lf 8412526040113757855906) (lf 1035945575126450262) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 876611) (lf 12013797408) (lf 876611) (lf 876611)) (lf 68726792429613) (lf 3244369))) (node (node (node (lf 109961364422788) (lf 1144021517937393688) (lf 109961364422788) (lf 109961364422788)) (node (lf 1071953480082833550) (lf 8412499009715336232988) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8120967193) (lf 14764703770) (lf 8120967193) (lf 8120967193)) (lf 16443547861)) (node (node (lf 7895918115861830975622) (lf 1035935127954047016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825541145) (lf 8412553059507934543912) (lf 3825541145) (lf 3825541145)) (node (lf 6510338141) (lf 130856782774366) (lf 6510338141) (lf 6510338141)) (lf 9445881521099733975230)) (node (node (lf 6509830173) (lf 1026922978950807610) (lf 6509830173) (lf 6509830173)) (node (lf 17114325167) (lf 9298167918430513791028) (lf 17114325167) (lf 17114325167)) (node (lf 61029808136231) (lf 8560081971703559094304) (lf 61029808136231) (lf 61029808136231)) (lf 3408169)) (node (node (lf 15503581351) (lf 1035953271707844708) (lf 15503581351) (lf 15503581351)) (node (lf 1925259) (lf 974928) (lf 1925259) (lf 1925259)) (lf 139104127590573) (lf 3318163)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309933) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12416589993) (lf 1117002668952191000) (lf 12416589993) (lf 12416589993)) (node (lf 16040714383) (lf 98417028759584) (lf 16040714383) (lf 16040714383)) (lf 16040927409)) (node (node (lf 149538950479904) (lf 963877533110681628) (lf 149538950479904) (lf 149538950479904)) (node (lf 11879686313) (lf 9371810766343270563868) (lf 11879686313) (lf 11879686313)) (node (lf 53332555767837) (lf 11006509092) (lf 53332555767837) (lf 53332555767837)) (lf 1153058410315186360)) (node (node (lf 10404369013426366930962) (lf 1116999921515298860) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 16778748082) (lf 7084387488397454164012) (lf 16778748082) (lf 16778748082)) (node (lf 123710025212065) (lf 8560009904213916385294) (lf 123710025212065) (lf 123710025212065)) (lf 17249067233)) (node (node (lf 1335331) (lf 1144019867797536832) (lf 1335331) (lf 1335331)) (node (lf 1153027619828400288) (lf 9371909865326282195008) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1621353597059760168) (lf 1044931877553176624) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3522871))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315234853) (lf 9371657643955939688476) (lf 7315234853) (lf 7315234853)) (node (lf 121510330785941) (lf 9530015758) (lf 121510330785941) (lf 121510330785941)) (lf 2007267)) (node (node (lf 86321931657363) (lf 783713205909569566) (lf 86321931657363) (lf 86321931657363)) (node (lf 828761849185206420) (lf 8412724189696705167388) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8265136760400524181660) (lf 13288128580) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 8389615725)) (node (node (lf 14765236372) (lf 1026927929101942830) (lf 14765236372) (lf 14765236372)) (node (lf 8389140509) (lf 9371954890327439704108) (lf 8389140509) (lf 8389140509)) (node (lf 59930162520133) (lf 9445723835731228196878) (lf 59930162520133) (lf 59930162520133)) (lf 3547567)) (node (node (lf 99517145063587) (lf 1008922874092453972) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023060679) (lf 9150593984532266614870) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835670185) (lf 1044956066809086032) (lf 136904835670185) (lf 136904835670185)) (lf 3227975))) (node (node (node (lf 10134610055) (lf 878296495538143256) (lf 10134610055) (lf 10134610055)) (node (lf 7449600047) (lf 900814493943431196) (lf 7449600047) (lf 7449600047)) (node (lf 1108003719927611542) (lf 120956211920916) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8121131093)) (node (node (lf 1237015) (lf 878297596123529256) (lf 1237015) (lf 1237015)) (node (lf 1564823) (lf 8264952079822667284510) (lf 1564823) (lf 1564823)) (node (lf 123710025162911) (lf 14898937936) (lf 123710025162911) (lf 123710025162911)) (lf 1153060609606910172)) (node (node (lf 122608365592719) (lf 1026927929504596020) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341883) (lf 9150611976940543574062) (lf 8523341883) (lf 8523341883)) (node (lf 134705812644005) (lf 1062939679260966938) (lf 134705812644005) (lf 134705812644005)) (lf 3277083)) (node (node (lf 8412526040113757855876) (lf 1144031962425442390) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1679555) (lf 11811577904) (lf 1679555) (lf 1679555)) (lf 13429788191944845590572) (lf 3211609))) (node (node (node (lf 109962438312068) (lf 878294296783290396) (lf 109962438312068) (lf 109962438312068)) (node (lf 26941189365801) (lf 7084360458003596869660) (lf 26941189365801) (lf 26941189365801)) (node (lf 1549304248956256280) (lf 15972810778) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 2023543)) (node (node (lf 3825475609) (lf 1144021519011135528) (lf 3825475609) (lf 3825475609)) (node (lf 12416622761) (lf 9150593959243499175976) (lf 12416622761) (lf 12416622761)) (node (lf 8657838175) (lf 140753058660456) (lf 8657838175) (lf 8657838175)) (lf 70927023841377)) (node (node (lf 87046201075363972919820312) (lf 1116999922454822970) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 8657575985) (lf 9150449853951027707962) (lf 8657575985) (lf 8657575985)) (node (lf 131407277777095) (lf 1062937480237973536) (lf 131407277777095) (lf 131407277777095)) (lf 3522857)) (node (node (lf 57727112241189) (lf 1135032463510175844) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 14899634270) (lf 1695823) (lf 1695823)) (lf 69826438291503) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 1335429) (lf 1335429)) (node (lf 3959808045) (lf 8265105198911463276568) (lf 3959808045) (lf 3959808045)) (node (lf 14430150867) (lf 135801497747504) (lf 14430150867) (lf 14430150867)) (lf 17248919729)) (node (node (lf 945853788350218387) (lf 1026927927893983260) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 434227) (lf 1035937875927810076) (lf 434227) (lf 434227)) (node (lf 12839492372788973043740) (lf 129753378816036) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8389615675)) (node (node (lf 2214830107) (lf 1144021519279570988) (lf 2214830107) (lf 2214830107)) (node (lf 8389140539) (lf 9297996777246626889772) (lf 8389140539) (lf 8389140539)) (node (lf 1153045214564941984) (lf 8707601871202370748430) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304224751809)) (node (node (lf 15235063971) (lf 117661167542358) (lf 15235063971) (lf 15235063971)) (node (lf 811075) (lf 9298194946625347829824) (lf 811075) (lf 811075)) (node (lf 15638257865) (lf 108857020432452) (lf 15638257865) (lf 15638257865)) (lf 3326269))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 7315267629) (lf 7084306414808068325404) (lf 7315267629) (lf 7315267629)) (node (lf 134154714497172) (lf 122055320911886) (lf 134154714497172) (lf 134154714497172)) (lf 2023635)) (node (node (lf 86321931657349) (lf 878307491057238046) (lf 86321931657349) (lf 86321931657349)) (node (lf 1098977826827436180) (lf 9371954881531346681884) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9298167940976408625308) (lf 15570108484) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 8389501021)) (node (node (lf 18144022454287) (lf 1135002772938129454) (lf 18144022454287) (lf 18144022454287)) (node (lf 8388976669) (lf 9371972904725949218860) (lf 8388976669) (lf 8388976669)) (node (lf 57731139018789) (lf 81369229377556) (lf 57731139018789) (lf 57731139018789)) (lf 3293455)) (node (node (lf 99517413531813) (lf 1035944475614822484) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 9529876494) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255299691) (lf 9445732885811436437596) (lf 8255299691) (lf 8255299691)) (lf 3162443))) (node (node (node (lf 13356032135) (lf 109964250251288) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221927) (lf 8486276978811053899804) (lf 131403519221927) (lf 131403519221927)) (node (lf 8120885333) (lf 130851816718356) (lf 8120885333) (lf 8120885333)) (lf 7852433461)) (node (node (lf 10268893331) (lf 109964250382376) (lf 10268893331) (lf 10268893331)) (node (lf 2023575) (lf 9371954882630858309662) (lf 2023575) (lf 2023575)) (node (lf 140202699579551) (lf 17180917840) (lf 140202699579551) (lf 140202699579551)) (lf 70927023726687)) (node (node (lf 999903581552427150) (lf 1144021519816441908) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575611) (lf 7822257255745224917044) (lf 12953575611) (lf 12953575611)) (node (lf 1099005867797004452) (lf 120952453627930) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3211553)) (node (node (lf 6912598055) (lf 1035951072684589152) (lf 6912598055) (lf 6912598055)) (node (lf 1695939) (lf 557107) (lf 1695939) (lf 1695939)) (lf 139104127639781) (lf 3195229))) (node (node (node (lf 9961593105864873598982) (lf 878297595318222876) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3288719401) (lf 7084387479601361141788) (lf 3288719401) (lf 3288719401)) (node (lf 6376087635) (lf 10737975328) (lf 6376087635) (lf 6376087635)) (lf 974935)) (node (node (lf 10805780631) (lf 837764098019508268) (lf 10805780631) (lf 10805780631)) (node (lf 12953526425) (lf 9298275998224501112872) (lf 12953526425) (lf 12953526425)) (node (lf 6510321745) (lf 666610811921399822) (lf 6510321745) (lf 6510321745)) (lf 70927023611969)) (node (node (lf 106113677910169) (lf 109964250579008) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691323553) (lf 8412670162993851039802) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143297191) (lf 8560280130087163756576) (lf 131407143297191) (lf 131407143297191)) (lf 3260715)) (node (node (lf 89464347826477860678582308) (lf 1135033563021803622) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5436465167) (lf 15570231400) (lf 5436465167) (lf 5436465167)) (lf 16040943847) (lf 3539301))))) (node (node (node (node (node (lf 286725) (lf 3539303) (lf 286725) (lf 286725)) (node (lf 11342766245) (lf 1144050657881211000) (lf 11342766245) (lf 11342766245)) (node (lf 6375989263) (lf 16577839214) (lf 6375989263) (lf 6375989263)) (lf 17114718415)) (node (node (lf 927837191354310794) (lf 864776899690758172) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11215908654132681343016) (lf 8412553052910864777244) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967087323) (lf 127554087092256) (lf 14967087323) (lf 14967087323)) (lf 2039929)) (node (node (lf 828750302635278484) (lf 954870334929666092) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1531963) (lf 9150368781461153497132) (lf 1531963) (lf 1531963)) (node (lf 70925010313249) (lf 78070694494222) (lf 70925010313249) (lf 70925010313249)) (lf 14167680481138641207360)) (node (node (lf 123708011454621) (lf 1026926277485690944) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197695649) (lf 9150611983537613340730) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870067985174806694) (lf 990882084149559332) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178801))) (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (node (lf 1342130966965354530) (lf 6346391615862070296604) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1744981) (lf 108863664291910) (lf 1744981) (lf 1744981)) (lf 140753462198448)) (node (node (lf 46732801187861) (lf 1134992877333479452) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466515) (lf 8486457122796149047324) (lf 1466515) (lf 1466515)) (node (lf 139103322218709) (lf 11811815472) (lf 139103322218709) (lf 139103322218709)) (lf 16980598971)) (node (node (lf 2214830101) (lf 878307492130979886) (lf 2214830101) (lf 2214830101)) (node (lf 8389091373) (lf 1026930677746794540) (lf 8389091373) (lf 8389091373)) (node (lf 106993846205060452603936802) (lf 8781442890692871716878) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 17249018049)) (node (node (lf 55528894308389) (lf 125357748936804) (lf 55528894308389) (lf 55528894308389)) (node (lf 1459212463387459588) (lf 1117015866312949856) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15638241481) (lf 1062970465587003460) (lf 15638241481) (lf 15638241481)) (lf 3178821))) (node (node (node (lf 4764852231) (lf 3383707) (lf 4764852231) (lf 4764852231)) (node (lf 129754184655012) (lf 8486258964412544385052) (lf 129754184655012) (lf 129754184655012)) (node (lf 6376054855) (lf 9932324884) (lf 6376054855) (lf 6376054855)) (lf 1859795)) (node (node (lf 117110136348821) (lf 1008913529518686238) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515687) (lf 9298275991627431346204) (lf 1515687) (lf 1515687)) (node (lf 69825364451415) (lf 120959567364166) (lf 69825364451415) (lf 69825364451415)) (lf 141304224719085)) (node (node (lf 52228882915343) (lf 864790093830291508) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564735) (lf 8264979110216524578862) (lf 1564735) (lf 1564735)) (node (lf 107598678058756990325784612) (lf 8117360107336654782484) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3227925)) (node (node (lf 125906229502117) (lf 1008923973604081750) (lf 125906229502117) (lf 125906229502117)) (node (lf 745551) (lf 16577101844) (lf 745551) (lf 745551)) (lf 16040943843) (lf 3342667))) (node (node (node (lf 13490266245) (lf 1026904287253135384) (lf 13490266245) (lf 13490266245)) (node (lf 131404458745999) (lf 7084333436405832597532) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120967253) (lf 557082) (lf 8120967253) (lf 8120967253)) (lf 16980549861)) (node (node (lf 14429642899) (lf 1008913530189774888) (lf 14429642899) (lf 14429642899)) (node (lf 4362543145) (lf 8486276985408123666472) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918370892693662) (lf 140752253354076) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 140204578824415)) (node (node (lf 4362346527) (lf 954870335869190202) (lf 4362346527) (lf 4362346527)) (node (lf 12819325087) (lf 9150449850652492824628) (lf 12819325087) (lf 12819325087)) (node (lf 61029942616135) (lf 792721500716531744) (lf 61029942616135) (lf 61029942616135)) (lf 3227941)) (node (node (lf 11745419427) (lf 1144037459983581280) (lf 11745419427) (lf 11745419427)) (node (lf 1925315) (lf 16577511494) (lf 1925315) (lf 1925315)) (lf 16980484269) (lf 3211615)))) (node (node (node (node (lf 286739) (lf 3195245) (lf 286739) (lf 286739)) (node (lf 128104984289445) (lf 6641602569237720039448) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893165199) (lf 17181892736) (lf 13893165199) (lf 13893165199)) (lf 17248936173)) (node (node (lf 5436219407) (lf 954848892238331932) (lf 5436219407) (lf 5436219407)) (node (lf 11879702697) (lf 8265006121918684200988) (lf 11879702697) (lf 11879702697)) (node (lf 16846151899) (lf 96768029491236) (lf 16846151899) (lf 16846151899)) (lf 9445854497302812360888)) (node (node (lf 10404224882845128286226) (lf 1026927928967725100) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12752216242) (lf 900818893063749676) (lf 12752216242) (lf 12752216242)) (node (lf 70925010214945) (lf 6051252710184853962766) (lf 70925010214945) (lf 70925010214945)) (lf 141304359002305)) (node (node (lf 1008911880453079196) (lf 1116999922857476160) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1153027620231119008) (lf 1026930679088971840) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66527500754985) (lf 1044931877553078320) (lf 66527500754985) (lf 66527500754985)) (lf 3408183))) (node (node (node (lf 1335443) (lf 3539315) (lf 1335443) (lf 1335443)) (node (lf 401453) (lf 8264852999531353325596) (lf 401453) (lf 401453)) (node (lf 5704818709) (lf 87970459942926) (lf 5704818709) (lf 5704818709)) (lf 111830139851395718072385586)) (node (node (lf 83418980840614172431630340) (lf 878294296917508126) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568007182266614972436) (lf 8265105201110486532124) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 139103322218653) (lf 129754184122416) (lf 139103322218653) (lf 139103322218653)) (lf 16846119099)) (node (node (lf 121506840682645) (lf 963865987097739310) (lf 121506840682645) (lf 121506840682645)) (node (lf 8389140533) (lf 9371909854331165917228) (lf 8389140533) (lf 8389140533)) (node (lf 8634112179769926238370) (lf 1044913185855504398) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3227907)) (node (node (lf 88255274414894044026257412) (lf 138551888470140) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736550504854511682) (lf 9371954912317672259668) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712016073) (lf 1071965570347958342) (lf 16712016073) (lf 16712016073)) (lf 3293509))) (node (node (node (lf 1237127) (lf 3211649) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 6641602571436743295004) (lf 1433647) (lf 1433647)) (node (lf 122609976533143) (lf 9932668948) (lf 122609976533143) (lf 122609976533143)) (lf 2007157)) (node (node (lf 7822230218758660702340) (lf 1135014319085289502) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466535) (lf 8264916051025648255006) (lf 1466535) (lf 1466535)) (node (lf 105785658228184424664121374) (lf 130855172161606) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445872513900345131228)) (node (node (lf 122606352326799) (lf 963877534721294388) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523358271) (lf 9298113871936450363438) (lf 8523358271) (lf 8523358271)) (node (lf 130307497681061) (lf 87965493887002) (lf 130307497681061) (lf 130307497681061)) (lf 3162395)) (node (node (lf 8412490009117514285188) (lf 1117010364661170262) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 876635) (lf 16577200160) (lf 876635) (lf 876635)) (lf 1639378441399517284) (lf 3260753))) (node (node (node (lf 109962438164612) (lf 711654512359882780) (lf 109962438164612) (lf 109962438164612)) (node (lf 1071961176731410574) (lf 9150368772665060474908) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1549304248956272724) (lf 14898937882) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 16443547829)) (node (node (lf 1253401) (lf 1116985075893731368) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 9297996775047603634216) (lf 8120639529) (lf 8120639529)) (node (lf 53332690051153) (lf 140752387571806) (lf 53332690051153) (lf 53332690051153)) (lf 9445881518900173848766)) (node (node (lf 4362346521) (lf 1026927929907249210) (lf 4362346521) (lf 4362346521)) (node (lf 17114325151) (lf 9298185932829023305780) (lf 17114325151) (lf 17114325151)) (node (lf 108203214782563847118798886) (lf 8707655924293503942688) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424553)) (node (node (lf 15503515783) (lf 1117018061242564708) (lf 15503515783) (lf 15503515783)) (node (lf 8634058124478226382986) (lf 2023504) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 9298226494919463764140) (lf 3342687)))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 1106053) (lf 1106053)) (node (lf 15637815465) (lf 7896161310237346398232) (lf 15637815465) (lf 15637815465)) (node (lf 184724396580942) (lf 792723697793630244) (lf 184724396580942) (lf 184724396580942)) (lf 17248936113)) (node (node (lf 1812111379) (lf 1008892087766876188) (lf 1812111379) (lf 1812111379)) (node (lf 12953460909) (lf 954873082634993692) (lf 12953460909) (lf 12953460909)) (node (lf 68725718556701) (lf 120957285662756) (lf 68725718556701) (lf 68725718556701)) (lf 2056315)) (node (node (lf 10404369013426501148690) (lf 1135001673426501676) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4362559541) (lf 900822191598682156) (lf 4362559541) (lf 4362559541)) (node (lf 141302345490593) (lf 8707583856803861233678) (lf 141302345490593) (lf 141302345490593)) (lf 17249067201)) (node (node (lf 303139) (lf 1144021520621748288) (lf 303139) (lf 303139)) (node (lf 1597507) (lf 9298167925027583557696) (lf 1597507) (lf 1597507)) (node (lf 1621361843598295080) (lf 8191345257408394657840) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3178813))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 892973) (lf 6346436651858344083484) (lf 892973) (lf 892973)) (node (lf 134705007206549) (lf 108861181181966) (lf 134705007206549) (lf 134705007206549)) (lf 2007251)) (node (node (lf 99516071190675) (lf 878300893987373086) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098979476296319140) (lf 8486511165991677591580) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9298167940976811344028) (lf 655428) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70926889558125)) (node (node (lf 120957017759892) (lf 1035935128356700206) (lf 120957017759892) (lf 120957017759892)) (node (lf 3557138461) (lf 8486529189186280128556) (lf 3557138461) (lf 3557138461)) (node (lf 64328745951333) (lf 8707908115977032499214) (lf 64328745951333) (lf 64328745951333)) (lf 3383707)) (node (node (lf 125905424130211) (lf 1008922877850550356) (lf 125905424130211) (lf 125905424130211)) (node (lf 127007083520135) (lf 9150611998930776129622) (lf 127007083520135) (lf 127007083520135)) (node (lf 9150634525732254580904) (lf 1153042459476590672) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3260743))) (node (node (node (lf 11208351879) (lf 783709907374686232) (lf 11208351879) (lf 11208351879)) (node (lf 7449468943) (lf 7822194192156302082076) (lf 7449468943) (lf 7449468943)) (node (lf 1108007568553853078) (lf 122055723565076) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8121131061)) (node (node (lf 2080579607) (lf 878300894658461736) (lf 2080579607) (lf 2080579607)) (node (lf 2023615) (lf 9298113863140357341214) (lf 2023615) (lf 2023615)) (node (lf 140202833862815) (lf 15570108496) (lf 140202833862815) (lf 140202833862815)) (lf 1139548161054703836)) (node (node (lf 855771900802154638) (lf 1035935128759353396) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4228243487) (lf 9371972905825460846638) (lf 4228243487) (lf 4228243487)) (node (lf 134706081079461) (lf 96761587040282) (lf 134706081079461) (lf 134706081079461)) (lf 3293467)) (node (node (lf 1368103) (lf 1144031966183538774) (lf 1368103) (lf 1368103)) (node (lf 1794253) (lf 12013928496) (lf 1794253) (lf 1794253)) (lf 1639378441399468076) (lf 3227993))) (node (node (node (lf 1171595) (lf 774704907143184412) (lf 1171595) (lf 1171595)) (node (lf 35737416622125) (lf 900818891990007836) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794139) (lf 17180917786) (lf 1794139) (lf 1794139)) (lf 991351)) (node (node (lf 10330428900450345598996) (lf 878297596391964716) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12416622745) (lf 9298167911833444024360) (lf 12416622745) (lf 12416622745)) (node (lf 6510338081) (lf 130857722298476) (lf 6510338081) (lf 6510338081)) (lf 70927023841345)) (node (node (lf 88521357631641) (lf 1135009370007896122) (lf 88521357631641) (lf 88521357631641)) (node (lf 8657575969) (lf 9298023806540972556346) (lf 8657575969) (lf 8657575969)) (node (lf 131407277777063) (lf 990879885126402080) (lf 131407277777063) (lf 131407277777063)) (lf 3162411)) (node (node (lf 57727649128485) (lf 1144039659006836836) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465223) (lf 16577708126) (lf 5436465223) (lf 5436465223)) (lf 13503584176538450182222) (lf 3309923)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 7181131821) (lf 9150548914451132366872) (lf 7181131821) (lf 7181131821)) (node (lf 14698602707) (lf 5369266227) (lf 14698602707) (lf 14698602707)) (lf 17248886961)) (node (node (lf 1220629) (lf 1035913685531148316) (lf 1220629) (lf 1220629)) (node (lf 483379) (lf 1117002669220626460) (lf 483379) (lf 483379)) (node (lf 12839492374438441811996) (lf 130852890460196) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8523833403)) (node (node (lf 51129505521691) (lf 878300895061114926) (lf 51129505521691) (lf 51129505521691)) (node (lf 3959857197) (lf 9150449846254446313516) (lf 3959857197) (lf 3959857197)) (node (lf 1153045214564941984) (lf 792711604306575374) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 17249050849)) (node (node (lf 1017911383462019235) (lf 123158725222496) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1630403) (lf 1035944475950366804) (lf 1630403) (lf 1630403)) (node (lf 15638257833) (lf 1044943972181000260) (lf 15638257833) (lf 15638257833)) (lf 3350935))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (node (lf 7315234853) (lf 900812294920142876) (lf 7315234853) (lf 7315234853)) (node (lf 1098999269653364884) (lf 127552879132686) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2023603)) (node (node (lf 99516339658901) (lf 109964250300446) (lf 99516339658901) (lf 99516339658901)) (node (lf 466983) (lf 8486529180390187106332) (lf 466983) (lf 466983)) (node (lf 1826911) (lf 15838576708) (lf 1826911) (lf 1826911)) (lf 114852675792889672658419804)) (node (node (lf 52229017165851) (lf 1135014320159031342) (lf 52229017165851) (lf 52229017165851)) (node (lf 11658630516849915559964) (lf 9298276000423524368428) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 64328745918533) (lf 720657308803399700) (lf 64328745918533) (lf 64328745918533)) (lf 3326223)) (node (node (lf 95119098552453) (lf 1117009265149542484) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486466157489704943750) (lf 12013649934) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909419) (lf 8781713156148537688168) (lf 909419) (lf 909419)) (lf 3195211))) (node (node (node (lf 11342651527) (lf 954870333587488792) (lf 11342651527) (lf 11342651527)) (node (lf 105015240155279) (lf 9150359765465805717532) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167513) (lf 140747421515796) (lf 5839167513) (lf 5839167513)) (lf 16980582645)) (node (node (lf 10671562903) (lf 954855489308098600) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361316282518) (lf 6420241649148895789096) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371954918371161194702) (lf 122060555403356) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 115457138711704186634747966)) (node (node (lf 1318945) (lf 864793392365174842) (lf 1318945) (lf 1318945)) (node (lf 12953575599) (lf 8264979113515059462196) (lf 12953575599) (lf 12953575599)) (node (lf 1099008066820260004) (lf 120952453726234) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244321)) (node (node (lf 11342766243) (lf 1117015862219309152) (lf 11342766243) (lf 11342766243)) (node (lf 1794255) (lf 1466436) (lf 1794255) (lf 1794255)) (lf 16980484325) (lf 3244381))) (node (node (node (lf 113811198828687) (lf 810733704162213916) (lf 113811198828687) (lf 113811198828687)) (node (lf 4362477615) (lf 900822190524940316) (lf 4362477615) (lf 4362477615)) (node (lf 8255168603) (lf 108862389141536) (lf 8255168603) (lf 8255168603)) (lf 2040055)) (node (node (lf 10805780629) (lf 878304193461829676) (lf 10805780629) (lf 10805780629)) (node (lf 16711688377) (lf 9372080988917983051816) (lf 16711688377) (lf 16711688377)) (node (lf 8657838173) (lf 666610814739972110) (lf 8657838173) (lf 8657838173)) (lf 70926889590881)) (node (node (lf 123705863954585) (lf 954870336271843392) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197744817) (lf 8412724206189379584058) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870068535266394310) (lf 792723698934480932) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309867)) (node (node (lf 10920940892388331929636) (lf 1144040762276560998) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6375989319) (lf 16577790056) (lf 6375989319) (lf 6375989319)) (lf 17114718443) (lf 3359079))))) (node (node (node (node (node (lf 155655) (lf 3228009) (lf 155655) (lf 155655)) (node (lf 11879653543) (lf 1144052853146370172) (lf 11879653543) (lf 11879653543)) (node (lf 7449731087) (lf 17180917811) (lf 7449731087) (lf 7449731087)) (lf 17114718383)) (node (node (lf 7600842271574514024582) (lf 878307490923020316) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 106114751783085) (lf 9150422815860589019164) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832853203) (lf 129753110380576) (lf 14832853203) (lf 14832853203)) (lf 8658034793)) (node (node (lf 32437673631771) (lf 963864887586111532) (lf 32437673631771) (lf 32437673631771)) (node (lf 483355) (lf 9371729710346070769708) (lf 483355) (lf 483355)) (node (lf 8657838161) (lf 990869989521309710) (lf 8657838161) (lf 8657838161)) (lf 141304359002361)) (node (node (lf 123708011454617) (lf 1026927930309902400) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197630113) (lf 9298185936127558189114) (lf 141300197630113) (lf 141300197630113)) (node (lf 1908841) (lf 1071946878650187812) (lf 1908841) (lf 1908841)) (lf 3375413))) (node (node (node (lf 1204363) (lf 3391859) (lf 1204363) (lf 1204363)) (node (lf 1342130966965370914) (lf 6862900449926877265948) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6241820741) (lf 129754385449040) (lf 6241820741) (lf 6241820741)) (lf 140753462165680)) (node (node (lf 83417800140907063963435012) (lf 1135014318951071772) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 9150539909450900865052) (lf 1482805) (lf 1482805)) (node (lf 123709890928797) (lf 120958090969136) (lf 123709890928797) (lf 123709890928797)) (lf 17114816731)) (node (node (lf 51129505521685) (lf 109964250431534) (lf 51129505521685) (lf 51129505521685)) (node (lf 8389091357) (lf 1035937877001551916) (lf 8389091357) (lf 8389091357)) (node (lf 15504023779) (lf 1044913185855406094) (lf 15504023779) (lf 15504023779)) (lf 141303956119745)) (node (node (lf 55528894341157) (lf 126457260564582) (lf 55528894341157) (lf 55528894341157)) (node (lf 1459221259480481796) (lf 8265105231896812109908) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638241449) (lf 1071978764487606340) (lf 15638241449) (lf 15638241449)) (lf 3195205))) (node (node (node (lf 4764917767) (lf 3408255) (lf 4764917767) (lf 4764917767)) (node (lf 15839133869) (lf 9150341751067296202780) (lf 15839133869) (lf 15839133869)) (node (lf 52232641470535) (lf 87970862596116) (lf 52232641470535) (lf 52232641470535)) (lf 1859763)) (node (node (lf 6641530511650192507012) (lf 1026907585788018718) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515671) (lf 9372062967922403770396) (lf 1515671) (lf 1515671)) (node (lf 69825364418591) (lf 122059079008326) (lf 69825364418591) (lf 69825364418591)) (lf 141304224719069)) (node (node (lf 88521357582479) (lf 878307492533633076) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592315) (lf 9297996778346138517550) (lf 4362592315) (lf 4362592315)) (node (lf 107598678076773038304034852) (lf 999880487445495828) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3277077)) (node (node (lf 125906229436549) (lf 1008923977362178134) (lf 125906229436549) (lf 125906229436549)) (node (lf 876623) (lf 1466394) (lf 876623) (lf 876623)) (lf 16846282987) (lf 3178833))) (node (node (node (lf 13490266265) (lf 1116999920173121560) (lf 13490266265) (lf 13490266265)) (node (lf 855780697969049742) (lf 7822203199355556839452) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6510256153) (lf 13288128538) (lf 6510256153) (lf 6510256153)) (lf 16980549845)) (node (node (lf 10671546503) (lf 1026913083346157608) (lf 10671546503) (lf 10671546503)) (node (lf 4362543129) (lf 8412499016312405999656) (lf 4362543129) (lf 4362543129)) (node (lf 9371950412022486253726) (lf 127558247841886) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 140203773386943)) (node (node (lf 6509830175) (lf 1008908580441292858) (lf 6509830175) (lf 6509830175)) (node (lf 17114325179) (lf 9298023803242437673012) (lf 17114325179) (lf 17114325179)) (node (lf 61029942616103) (lf 8117360113933724549152) (lf 61029942616103) (lf 61029942616103)) (lf 3309861)) (node (node (lf 15503515811) (lf 1144037463741677664) (lf 15503515811) (lf 15503515811)) (node (lf 1925339) (lf 655411) (lf 1925339) (lf 1925339)) (lf 15906480301) (lf 3244383)))) (node (node (node (node (lf 548883) (lf 3244397) (lf 548883) (lf 548883)) (node (lf 12416524453) (lf 963880281621315608) (lf 12416524453) (lf 12416524453)) (node (lf 16040845519) (lf 990890334245060628) (lf 16040845519) (lf 16040845519)) (lf 16040960177)) (node (node (lf 5436219425) (lf 954870333855924252) (lf 5436219425) (lf 5436219425)) (node (lf 12953460911) (lf 9150449837458353291292) (lf 12953460911) (lf 12953460911)) (node (lf 1810525) (lf 11006410788) (lf 1810525) (lf 1810525)) (lf 1153058410315284664)) (node (node (lf 10404368998033204142098) (lf 1035935128222482476) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 137451705688242) (lf 8264952087519248678956) (lf 137451705688242) (lf 137451705688242)) (node (lf 106390194929471084095471648) (lf 6493974567954688507918) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 17249067257)) (node (node (lf 1008911880453079192) (lf 1135012668542779456) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1153027620231053472) (lf 8412670166292385923136) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 66527500738601) (lf 1062946276330995760) (lf 66527500738601) (lf 66527500738601)) (lf 3424567))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 7315267629) (lf 8412426952121298173980) (lf 7315267629) (lf 7315267629)) (node (lf 7852433429) (lf 90169483231246) (lf 7852433429) (lf 7852433429)) (lf 2023669)) (node (node (lf 83418980840616371454885892) (lf 774706006654812190) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101716973625493) (lf 9150548916650155622428) (lf 101716973625493) (lf 101716973625493)) (node (lf 139103053717661) (lf 130853695766576) (lf 139103053717661) (lf 139103053717661)) (lf 9372081034554964132026)) (node (node (lf 10738704532) (lf 1008913530592428078) (lf 10738704532) (lf 10738704532)) (node (lf 4362444829) (lf 8412724198492798189612) (lf 4362444829) (lf 4362444829)) (node (lf 1876069) (lf 1152999578523009038) (lf 1876069) (lf 1876069)) (lf 3293443)) (node (node (lf 88255274414894044227608580) (lf 139651400097918) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12027664488512300269574) (lf 9298276022413756923988) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712016041) (lf 8781650087062056714310) (lf 16712016041) (lf 16712016041)) (lf 3162439))) (node (node (node (lf 1368199) (lf 878287699444989976) (lf 1368199) (lf 1368199)) (node (lf 3288719375) (lf 6862963500321660567580) (lf 3288719375) (lf 3288719375)) (node (lf 1108007568553951430) (lf 108861583835156) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8389599349)) (node (node (lf 7822230220957683957892) (lf 1144001176099864606) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466519) (lf 8412490003615593103390) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424395685918) (lf 140750776959046) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 1153060609606975724)) (node (node (lf 122608365609119) (lf 1008913530995081268) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228341807) (lf 8412724199592309817390) (lf 4228341807) (lf 4228341807)) (node (lf 134706081112293) (lf 999887084514967578) (lf 134706081112293) (lf 134706081112293)) (lf 3195163)) (node (node (lf 8412526037914533249156) (lf 1117010368419266646) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1486246157188972610) (lf 12013830180) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1639370194860933164) (lf 3293521))) (node (node (node (lf 900812294652477572) (lf 878288799225069596) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 8781505959783715618958) (lf 9297942725255005323292) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1549291054145634328) (lf 15570108442) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 16443416757)) (node (node (lf 2214797335) (lf 1116999921246863400) (lf 2214797335) (lf 2214797335)) (node (lf 8120639513) (lf 1026930677478359080) (lf 8120639513) (lf 8120639513)) (node (lf 53332690051105) (lf 129757942218856) (lf 53332690051105) (lf 53332690051105)) (lf 2105473)) (node (node (lf 6509830169) (lf 1035935129162006586) (lf 6509830169) (lf 6509830169)) (node (lf 1581121) (lf 900825491073138746) (lf 1581121) (lf 1581121)) (node (lf 108203214755541699262988326) (lf 990879885126303776) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3457321)) (node (node (lf 8486285992611741450374) (lf 1117018065000661092) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906611405) (lf 14765416540) (lf 15906611405) (lf 15906611405)) (lf 1957999) (lf 3440993)))) (node (node (node (node (lf 1138821) (lf 3162479) (lf 1138821) (lf 1138821)) (node (lf 15637881001) (lf 8265096191712208519192) (lf 15637881001) (lf 15637881001)) (node (lf 1728595) (lf 135800692441124) (lf 1728595) (lf 1728595)) (lf 17248919785)) (node (node (lf 10134659219) (lf 1008913529384468508) (lf 10134659219) (lf 10134659219)) (node (lf 12953460905) (lf 1008916278163537948) (lf 12953460905) (lf 12953460905)) (node (lf 12839366271999406669852) (lf 122056797306916) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8523849851)) (node (node (lf 1286173) (lf 1135014320024813612) (lf 1286173) (lf 1286173)) (node (lf 4362559533) (lf 8264979109117012951084) (lf 4362559533) (lf 4362559533)) (node (lf 141302345474209) (lf 738668408778031118) (lf 141302345474209) (lf 141302345474209)) (lf 17249050873)) (node (node (lf 811043) (lf 116561655455828) (lf 811043) (lf 811043)) (node (lf 565315) (lf 9150611986836148224064) (lf 565315) (lf 565315)) (node (lf 15638257893) (lf 8560280138883256778800) (lf 15638257893) (lf 15638257893)) (lf 3195197))) (node (node (node (lf 2483200005) (lf 3473785) (lf 2483200005) (lf 2483200005)) (node (lf 3288703013) (lf 6420223628153316507676) (lf 3288703013) (lf 3288703013)) (node (lf 134155184283858) (lf 9530114062) (lf 134155184283858) (lf 134155184283858)) (lf 2007219)) (node (node (lf 99516339626131) (lf 837756401438113822) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098979476296319124) (lf 9150593952646429409308) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9298167940976811278492) (lf 14764703812) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 8658067565)) (node (node (lf 1302559) (lf 1116988374428614702) (lf 1302559) (lf 1302559)) (node (lf 8389042221) (lf 9150611975841031946284) (lf 8389042221) (lf 8389042221)) (node (lf 59930430971973) (lf 792714901499101204) (lf 59930430971973) (lf 59930430971973)) (lf 3162383)) (node (node (lf 99517413499043) (lf 1026937272601968724) (lf 99517413499043) (lf 99517413499043)) (node (lf 7896134315035445444742) (lf 9372063005305799114848) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449976939) (lf 1071978764487606352) (lf 7449976939) (lf 7449976939)) (lf 3293511))) (node (node (node (lf 13355835527) (lf 837753102903230488) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122137102) (lf 8264916049926136627228) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9076798001593970114710) (lf 127553281785876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389566565)) (node (node (lf 5838675991) (lf 878304193193394216) (lf 5838675991) (lf 5838675991)) (node (lf 1368215) (lf 9150593953745941037086) (lf 1368215) (lf 1368215)) (node (lf 140202699612375) (lf 15838576720) (lf 140202699612375) (lf 140202699612375)) (lf 1153060609204256988)) (node (node (lf 999903581619609750) (lf 1116999922052169780) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8523341871) (lf 9372062977818008420398) (lf 8523341871) (lf 8523341871)) (node (lf 1099008067021611234) (lf 990888681219162138) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3326235)) (node (node (lf 3154452519) (lf 1026943869671735392) (lf 3154452519) (lf 3154452519)) (node (lf 1925325) (lf 11812134960) (lf 1925325) (lf 1925325)) (lf 15906726117) (lf 3277145))) (node (node (node (lf 1171471) (lf 878296495806578716) (lf 1171471) (lf 1171471)) (node (lf 3288719405) (lf 8264952078723155656732) (lf 3288719405) (lf 3288719405)) (node (lf 6376104027) (lf 90170691190816) (lf 6376104027) (lf 6376104027)) (lf 1040503)) (node (node (lf 88520954929301) (lf 810742500255236140) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711622837) (lf 9371954888128416448552) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329681) (lf 140753327095916) (lf 70925010329681) (lf 70925010329681)) (lf 70927023808609)) (node (node (lf 106113677910173) (lf 1135014320964337722) (lf 106113677910173) (lf 106113677910173)) (node (lf 70922862469153) (lf 1035937877941076026) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108608413863) (lf 1044923081460154400) (lf 128108608413863) (lf 128108608413863)) (lf 3195179)) (node (node (lf 57728185999397) (lf 1144039662764933220) (lf 57728185999397) (lf 57728185999397)) (node (lf 6376005711) (lf 15570108467) (lf 6376005711) (lf 6376005711)) (lf 13503516619794991923246) (lf 3391845)))) (node (node (node (node (lf 1138823) (lf 3309935) (lf 1138823) (lf 1138823)) (node (lf 1342104577880981538) (lf 9150593950447406153752) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14430134419) (lf 127555362160708) (lf 14430134419) (lf 14430134419)) (lf 140753462198504)) (node (node (lf 29139004497941) (lf 1035935127148740636) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482931) (lf 1135017067730141212) (lf 1482931) (lf 1482931)) (node (lf 123709890978005) (lf 140748495257636) (lf 123709890978005) (lf 123709890978005)) (lf 17114833147)) (node (node (lf 1946378261) (lf 837765197531136046) (lf 1946378261) (lf 1946378261)) (node (lf 3959857181) (lf 9298023798844391161900) (lf 3959857181) (lf 3959857181)) (node (lf 140752589668512) (lf 8117360104038119899150) (lf 140752589668512) (lf 140752589668512)) (lf 17249050817)) (node (node (lf 1351717) (lf 123158725681248) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 1008923977697722454) (lf 1728707) (lf 1728707)) (node (lf 136904835915977) (lf 127550328799300) (lf 136904835915977) (lf 136904835915977)) (lf 3440961))) (node (node (node (lf 1351813) (lf 3391869) (lf 1351813) (lf 1351813)) (node (lf 130304007577765) (lf 7822176177757792567324) (lf 130304007577765) (lf 130304007577765)) (node (lf 134155184283796) (lf 129751902421006) (lf 134155184283796) (lf 134155184283796)) (lf 2056419)) (node (node (lf 117108525703317) (lf 954870333990141982) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123072213014) (lf 9150611967044938924060) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701911) (lf 15972810820) (lf 69825498701911) (lf 69825498701911)) (lf 141304224768237)) (node (node (lf 52229017165847) (lf 1144021519413788718) (lf 52229017165847) (lf 52229017165847)) (node (lf 11658900736126495391788) (lf 9372062976718496792620) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 59930162274341) (lf 8117288049742616723476) (lf 59930162274341) (lf 59930162274341)) (lf 3440913)) (node (node (lf 125905692598437) (lf 1117009268907638868) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638012103) (lf 9530433550) (lf 15638012103) (lf 15638012103)) (lf 16040960235) (lf 3244363))) (node (node (node (lf 13490135175) (lf 963877532842246168) (lf 13490135175) (lf 13490135175)) (node (lf 131404458762415) (lf 9297933718055750565916) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120967255) (lf 10737680410) (lf 8120967255) (lf 8120967255)) (lf 16712114405)) (node (node (lf 10268893319) (lf 954870334661230632) (lf 10268893319) (lf 10268893319)) (node (lf 3825639465) (lf 6862963506918730334248) (lf 3825639465) (lf 3825639465)) (node (lf 8265145767599913156766) (lf 127558113624156) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 115457138711704186634616894)) (node (node (lf 2214846493) (lf 878307492936286266) (lf 2214846493) (lf 2214846493)) (node (lf 12953575583) (lf 9297996781644673400884) (lf 12953575583) (lf 12953575583)) (node (lf 1099008067021611172) (lf 140746078945306) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3326241)) (node (node (lf 11745435815) (lf 1117015865977405536) (lf 11745435815) (lf 11745435815)) (node (lf 1925327) (lf 974916) (lf 1925327) (lf 1925327)) (lf 15906676941) (lf 3277149))) (node (node (node (lf 783713206178758790) (lf 878300893853155356) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3288703017) (lf 7822257242551085383708) (lf 3288703017) (lf 3288703017)) (node (lf 6376087579) (lf 10738073632) (lf 6376087579) (lf 6376087579)) (lf 2089207)) (node (node (lf 101715631349909) (lf 864785695783780396) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416524441) (lf 900815594528817196) (lf 12416524441) (lf 12416524441)) (node (lf 6510321697) (lf 8117234003248553295886) (lf 6510321697) (lf 6510321697)) (lf 70926889590849)) (node (node (lf 123708011454623) (lf 963877535526600768) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744801) (lf 9150593969139103825978) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870068535266394278) (lf 7305703376888051138596) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326251)) (node (node (lf 10920940896786378440740) (lf 1135043454868357240) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7449731143) (lf 15839158380) (lf 7449731143) (lf 7449731143)) (lf 16040943791) (lf 3408231))))))
set_option maxRecDepth 524288 in
private def p27922 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x138a759c03f0206083c0394eb18d4a0c3a757c3a10c951e5e41e87969d5b0bec1c44eab9bea202a754c30702213a9e07e806a9d4b03f406447db907a1f6a408c8111bde1262751c48509c53a7e24286e11d3d3a862428e9f8a22138a74ec3f31d2d3a6e33386ce9d3304a424c4e9780ea012c0404e9584761742749c6830cfe1372748c2cd0c8e15fa404c809074d1d4e40e87529d170dfc1c282dc9cf70a9415180329b87385c6e14e6989f633726d8cdb11cd213c427d8dba9cd336c46da84eb1b7136c6279850709fa36c2732c217020201ba711c06d00d60bfc0824e17828e052c16e481383b206f2272c7eb1025138627283dd09c138560728450940f19fc1b38e228dd719fc3754a038d4a1b3a4f0c29f017a0bd415b430d85420c324c9c1451951260670b8981131e1bc44c949818df21bfc50348cb9cca260470a89dc9173144c25b47c58f8a0f3a459c5b30f91215e6318e6918f20f641f481171d1612dc28982b500ea2f546188ca9060e051442b833311960c344ba485791722574186c36506191a3e33e868e856b215c7418017003e3a044f0818700d20ad403a8c30856b27fc0bf8187030a389c1c582cb18c63a1400b8027023e312c06380c90cde0ad40dd88b300f2041c48f48b39cf622ca4ffc0751cad135e33e84d693c33a0442b8cb11d060fa41ec89e10cfa280c25b89ff01fa312c34786611d2127fe33e8017003e27fa748cca5194e328428084311365280e4f0867d10ae3a0c00b801f030227fe03584d700d127867408857196227fc74789e093ff3a0442b8cb113fe27743798a031d1f0d841c54e8d8cfa16b43e946938cfa1a4a744c30718c5215e3948e8310ae389c1f483d9096e318c7448e8b8246329a744c30711013a1e7438881064a21d2743c327067623ea742c86d00f221e242bc1850302318c713830710ae1c944b848579c4e0c1c4b3846b10ad3a0e7348c789d03005c00f8e7f85f639f617c80689cf722bc10d88b69cf30fa41f084e31ce6137273bc83d1019378e33e8de29ceb0c0c6f14e7380ea0d7c07481549cc716bc7314e7186c21c541c84e6f80ea39b616382c302a939ae1a3834d116e1e244674843908a210a734c0751862399e0458ca49ccb26044c54e638cfa0c043464e6188fe051408747a7830a0e3a2d9c83d0f4d135e2d984d69cbf03a472ec41b08a5396e03a8e3c92330da413348ff91fe246272cc59d03c523fe47f86f91221078e0f185809caf0d7472b451d89ce14722a4c5490c95388633e83011c41395e0ef828b04cd395633e85ab0d19394e33e8e209ca319942ee86cc9c9f19f4180865d0b5e1a32719c6651c65393617c8361052e0e2a725c0c30965375615f8dd50ed139260958c6a92771bfc49d478986ce3712399c7330f11391e0c2812e9c8b0a7c1788669056d1dbe411876e9b8b0a846e24e438bca1b4a720c79f106720d441949e19c82279437889e09c831bf437b8a069c7f073c12442bb853e0aea71ec60704d5389e1508e269c771a7c3674e398ede208c41b4e37853e0bc415b4e358bca091a719c5dd0d9d260671989e10dfe2602719c6fd0e06263a718c0dd1c5f0d7c0aa4d4f860e353a716c6690da138ae18389709c53149c2ab474b906a1d2a713c35b0619200e4118802904b19f433182f70d191cd639a88250c59389629385809c471aa4375478b8e6a1e2c15f476d906a1db23fec8450ff9388632e868c9c3f0a8433f86a90c9523de47b81a30342254247bc90b034a23da70ec29f05690ae614f82b89c37323470cc2331959385e4ff8a030dea262a70ac70113fd09b634f86e884d709ac168826c9c2704b40c84e119c1a02a2707c19903dd38363d58747903a1d1a36bc41b08750ace14f82b28da71b5c31886d29c170a843528312943719f432f8a1891db0a8418648e38cfa382a46ec8e311da119446e455f8cfa286a2acc68103ce14ac2bf43938ab218cc2af438f87260b0c1c74e0b860219843484e098cd6155a1c1c38306fa0b72404c7ad0b261cc639888089c0f203c702c82f0f51380e168838a8fa70bf4349478f8f4e20f43e9478384ae0afc3c188350f1d0ee61ce83b88bfb19f426bc3010d2510fe34185fd07da107426b86a708a20b4c3754439887218d421f4a1f8c62190421b4a1d83c6160a50cc3010d21285e50b8a19143a116450f4e01818610ea6ffc3030d25286e1818690942f285450d845b142d285622f8465142937f603a80829bf707ac293857e9bf3197c3454df780ea0204041806d00d603a41b482ff1b8d37d641d87749be714dc2e74df185e20e326f7c81d0fbd37b61cb853f00760e9a3bec7310ef937ae2df83ec9bd303f40634de780760e5c1d381ad0ecf1eb43f587668eef20f43bb4dc99b921dda6f2c5bd04a208826f1c65d0d1d378601d81f50a7606aa6efc2ff0431377617d83909bb7210441347af90761eba6ecc023003601b26ebc5b90b9d1e1e15f87871bab21143c54dd3841601b26e8c21100d902ee1b6869f01751cde41d87369b9f03ec16e4dcd90761d326e5c74f1b9320f439c4765905e1d923f8c5390b9d1c2e3f987f0817719fc26a870b0dd502ce05980bb0065371e34081e305b9371635483109b87104c0434dc185f606040824dbf83d616122d0c1e30b420ecc2c0456d81c211420dec5230ad906c60d881bd0065) (q (ReplayFast.packedGroup 6 0x3c1e3a983ce9e0b11dc24b4dcf8206373a781c44d01d53b6623b8ed89dff14ec77f4f018f5e1e9277fc3a70aca1e943d783b09c2310b470883a49dfb132c3dac7e90f693bee33386d09df3084403446e18dc2137277bc4e500253bd604a8121021d3bce07180e70065372603d8dc904413bc6010806a9ddf06541104eed8f4a11e43974ed989d6125a75ac72f10153a7e74f82209d633b540344e9f8efe1f12748c79d1091152e0cd854a9d1b09541104e75833200ca732c57b1c1d386607d88349c03207c2fb4dff9b9a11e4087800f0e5d37de23c8dc3812a044a6d7c565076136ae1d885f70f6f207c3db4a15807e082c034484586f63b62420c0fd1bfd09861308dfc907f03dc07f82dc8ae3102c1db454b8a9615c4296483d881a015c04345758aea07ba2b9c573077120ee004807a906b081c10982dc905f103402b808090130e5c404482d80ea370a302c04b1bed10fe302843e905700f47324829881e3ad2409c6791025209e1158e18904719bc700481d88d628520dec679037915be33c856e874b0e5c1d243a9872e0ea21d1c39707450e9e1cb83a68d1319d434446df8cee1b7a36ec6770db90eb61cc83ac87630e641d842ad85360ab21d7c399075d205e1508eb08fe736ac3e0c3f51b5d1e8e2078e9e8ee71e8c3b9479d906a1f023cdc79d0f351dfe3ce877e8eaf1e743ab473d8f3a1cf23ddc83d0f751d8e41e87628e871fcc3a147f990461fe23a0c8230e81201e42088268fef210441f47eb90821fda3c0c8450f0114963f585248faf20743eb472d905e1cb23fac82f100d1f5641787d48f6720bc3d9472f90761cba3f1c83b102d1f0e41d87e28c5b20b431647c1905218b23dfc82b0c5914963fa8524879f1f041e747bd8f7e0f3a3ddc7bd079d1e463e183ce8e5f1eec1e742bf8f220afa009c72f00251cb639680129cd719f473a4e598e4a3a320f1c68103c539563408e589c2b107c70a426d8cfe09b2727c3011ca938963408e249c9b1c547264df98cfa37e23e9c67d0fa5286633e8a189bf71a046fd4a1d8d0228721dec39d077901fe03a807e810f01d4043431385420c4a374c67f0dd1108e1cf84228d2319f4348468d8cfa1a32345c67d0d151bb633f86ec81370a9404d42b7853e0ada2c0c6810b0136fe3408dbe8b0b1a042c2457d8d0215f22bfc6810afd160e340858287770e741dd43b7873a0eda296c3a10a590676151819c8b431a0c2d0408180ea02022b6c6830ad9113e341844e88af1a0c22b44518d06114222ac68308a9020e20980828c7b18f47484a1b8e2e393a1a5c34b1cd516ae2d58a1a8fd320743f44eeb8d0e1652774c40b07d936de2448db69dcf040c10980689db703f474e8213040e385c76d81889dcb11141e783af0f7a20f43d84ee387a20f742594ee184b2383a76fc25905b9207e3f5881e9dbb1b6c2fc4edb9c2e01d41bd828b05ba014c03f4ed181fa3b4276cc3811da93b5e02081cc9dab013402782dc9da33b440644ed38b6e17e2768c02100d1376e1d3878d9c0e173a039c21500e301c400a807283a70afc3168ddb0f19072e0e9801b0395020e03a805504c6020a767c6650da93b3617882fb018d3b2e17980c69b6f121c3254dab9b560ff41ff8db69d93085c16e4ec59d8a31fa763c77d0ea91e4e15f87a30f251d3e41e874e9a0f00b40664cff873e0fb267dccff024604ac67d4cff99fe047c6834ebb9306265437b898c8fbf1f7c40e87aa95fb33740918c6c8d4f1a9c3754afb8d76174257acafb15ea1bdc57e47759d761dd2754c0cd02653a760258dff807a01a2188c2a106ca0c42408c811023604a463548119902048c62f43c5878e0f1435d8810998f19f46ff430f85420c3a0b1ccc708020fd40b18c3688a71a0c2294801906a20020b1c163198e0ff41fa8e9d029a334a6dac2fb00d1357e107810100d1204640885d0904f209c3164a0b81ba0da40aa474d860e357a255c02303990f0e255811282c7331c20083f5186e331c1fa8cd7198e0fd41e18c7f078e08ec0b1813719a21aec3a64163998e0fd41e18c7f0476282c1b88271048e058c754838f0da62c7c35b86bb1b693aa6098872914a1058e13883f507fe31fc66c83f3010a091c132823b14160dc40988162941704a4668416394a2289452b838902c60bec50544ab801a08921e1ccc7078610041fa8c3707ea335c1fa8ec70a2231fc1b8848504e20fcc1e3823b1d520e3c04284ab1d8b046c63444ab80ea1894123890114a217fc25583ec8787331c1e1840107ea3b1c61b83f5090a31fc66b83f5078e08ec7628ea9826e336c35b874d8ba2202c41d874d1d513b161f9808509c6181c76243c3998e0fd41e18cd69d8f0ff41fa8cd29d530f14634811b1d513b161ff83f519b11ea629785ce8787331c1fe83f519a608ec1ff83f507e60f1c1e283c318fe336465a8e9f026e18446348cd5023614dc6f9880b101e20ec417874d0f52043c00183a69d8713fc24b4e2381ba388a406c80d107a1f22760c2d307113afe0ef82689cbf1a0c72f4745905e1d1275ec74d1d7720ec3d24eb9809637f245cc48511711d7e3ce875e9cbb1a0c72e4eb78b8e1714325408580ea0212663ceb7198e330c1fd8eb91869331e66183f7198d3ae61f9814d1d2d3ade6618dad811e31f26d5cdaf1b5a100c6d54daf87f20fdc6d74eb58dce) (ReplayFast.packedGroup 6 0x3f22829c1370882132a828c71f0321413e17a82b2a09b023c6b9504b833a00ca824c05100d9411e2148496a08b01146d7504389f61052820c509082940fe2d283929f4f3e9c20a44ab9e7a10dc0644015802a12aa81ec81f0bf140ee2fb88218efe20823aac05107710f2e293857c8793012c10982071c2e01fa1a0c6b90681003e1e4800f079640dc183875520731df41125037860e048c089503585e60aca2b9c0570ae540ce1028199039140c604b80f9019940be2aa854d0c95369e1fc83f71b4d40b61fc902b8a9e22cc7d9502985d607e23c9c29d06a21e4a2b7c1d90a4615ba813c8490dbd0f3e2dc8235060e0f3c3c887530efa044c0068fe2a04b11e408e810e9f5337346fa8111043e04dc7d45023901a173a3eecec30fb21f746e68e05021e000c1d2502186ba09a280fc0e908a140760a6882ea03738141d14fa5890a14447d24f4f80b23d3a80cc48508121372683c0411a0e074280bc36120253ba61ce8ee8a02b148c0e9501385f60e32808c0e108a5008e00a8022a01f01040668feb805a073a69ac02300d134a62008fea8d9b129433386cc9a3713541b686ec9a3334a468b8d190a6e346a694cd290a7614fc69a4d299a5214e4693500d865e0cd41918b58a01708d461f4b0996123fd4526831514a13fd65848319063e2c2a589c23518e12c265278b0906562c4a58dcff519452c468058b1f16220c5458d500ba0162c4c1908b0aa0170c6c1968b089767030c5d9500983b61e0a803cbc1011a2fb2802cff917a9400e29b8a12a00306ec3384fff8a7e14e465d4ffd8a6e0e9a7fdc08d185d3fe65f4808d17791d9e65a808d186506be3b381ae9fef15e41de4bb38cde0ae25d2cc29011a31425d1ccad187e023466b4b9f81c600ca509cc990a7e33ba508c08d1955283e5078b9f1422117c5094b9f88c611845d24a0f973e283c2358ba297570114200807a97530fdc2788414974f00e41d24a7794ee2a0c1908ab8942f0104063481d942e20745d3846108ba2eaa5d3cba908ce2eca40ec469103a118c5d34ff5888a32a27f9c5b707f21cba25dc47707ee1eea25ac4b507aa12ea073c0e701ba01aa7f8c6db09993fbe0a7814910693fb62228feb808a0eba6fbcdf7015e0c8424d4ef588f23bd27f4c497070337bc3e6841481ff03fc1c081909fcf0e943ef84969e2b10547c387c89dab03f401e837b07023cbc76a80971e293f961e080709fc716e41124fe191660e927efc30714f93f762098dfc9fb7104c75c4fd9809609827ebc1d90b1607fa7eac1c9039a168c4124fd38c0607ac2bf4fd1806639ec0f282dc8d431a8435183ec9f9f177c2d2855686af0d5c36e4fcd8b1206f27e5c265029602127e4c25104453f1e1df80510ae50c3e1ad830e9f8b06141c64f1980ae3c627e1c6970db93f06384836b0c0e09b27dfc6310c6a134422882d30dd53ef6317863b08753eee33489e09f731a7c3754fb7890a103c1f64fb589da10527d9c50108290d961b288169f630f9c2594faf8a221b8620786e09f5b0ebc7bd846101513eae208814d01013ea612680849bff37fc3e34fa78e5e1f1a7d2c6c909613e8e20a8fa18f661f2a7cfc4790f753e7628884b69f3715dc16e4ddb872e376a7c4c66d1f113e6610782050362025c16e4e019c021e427c0c03b1f013e5e3b381aa9ee308bc7b84f959d861f7c1d24f2387fe3c8a7c9cedf1f2305440404f8f8b7208bc75a85ce9f1b10440404f8b807614fc1d44f89838a38727c3c5b90f753e162dc822f04413e0e2dc82208c0b1034028860489df10c42a787df09dd3e0678987671bc1376e29b8dda9c1b025401c8e0c9eb702547ad4f7f8d520d9c374454f8072153a7bec2551b91388e711806a9ef711641d74ec3884e3b0a7bcc53f1e913dd60258edf106a3dd27bbc2dd1eeb040474e4f7381d211523c7c3a50f1e11ba764c2091d913dc62dc8df29edf11fc201872e9ecb012c7b28f668c0b0edc30283b89dbf020476f8dfc9edb0f047b14f6b85ea0ada706c42d1e9638341d24f6988663cc27b3c04b14293d960408dfd020203e476fc3691dbd3d8e01f804b1ba53c1620f845289df13bc7824f6181323d7e22484229ebb06e40194f5b827a3d6623f810e9eaf16f41104f55882602026d7c3ff1b5d3d4e0808ed48047008c0e74f45873a3d127a5c42d1e953d4607c82dc9e9f016c16e4f4d812a02a27a5c0f101513d262db85ce9e8f0fbc365843509713c7678e864a8ae7102c2b9430b8efa004a184c3090616074a7a2c5bf1dd13c7e3318f1e9df300fc77c4f43888a3cca7a0c4450aca2e8279fc06d00463cb279ec0c70cde032279dc14d08223a5a79cc4130106385c74b4f378a2e12da79ac4410ac20ef2130c41304c13cce1ff856507593cc62e185c10c953cbe06380c90cde3872796c1c9039a155415b40ad854e02b2795c445075d3a362de81951d193ca66db864b0b860fb2793c52f074d3c963dd87e49e4716f43dd4f2187fe3bfa78fc2f70d1d3c7604c84229daf00b40e640d19dae0ada065c0d10032032a67fc6cb0d8636dc67f864a9e370d8c40b4f19881a37f21d8c5f71032206c3bb87b31bca00241d84f17809605d40a581471e2b20d40344f138a760e9a2a7c431074915262a785489e23149c2bf4f0f8102014c16e4f0d88361142785c6190ab53c263d58747015d))) (q (q (ReplayFast.packedGroup 6 0xfc8054eaf890a3a9e28984b29d0708e47bc4e7987f23c4c277c8b30829049e09384ee9c3339e40358e1900d939e6027804d1b9e20d40384e7589ea11141fe84ca9cb700f47534e4781fa28526e9c03f1ba538fe1b482689ba300fc6e84e018aa207326ffc3030d1d34962b288089a031d943bc4bb388063802505c4271db127d605a803293e30fb44f6c39f1d5d27a608c8f5a93af04647a649c98cc21a2a375c4d50dd526de7cb83a69327106c227498582f6404a4b5c39d00b639d2498c3fd1e55030e33780c31ed5242e05e906c91cf0fa41f08e7902f6138a463c6510b1e215e17686888d230d4c83f42b98bca09220afc15f0572231c4f688e7130a215c485896b11da0c4c16186310c2e1a42485c60d1cb63a2242bc8c710ae27b2473c8c713da1c9442b48c782be242c4f882b9132627a44c289c912d601d474088c70c2e1834394826b13ae24c413d89b711cd231e03a838b06c20d7c1ae89f5118e24c43788079060e342a4f4c9c9063625aa4e4ce2706c6261413e8930932727c403a82b5130a1bfc65886170c1a3a24135896b12621e2418688ed062627d446382d10c7e01e42bf8d250be627a2485c2b902be382c4b585e51216264c74449a1a0b6189a42bc85712a316bc2fe4857802e007c03489c900d90ae60af83eb07b20ae442b85ed002e00a40e6890b1c1625ac4d089850eda0c744a849a19c1625ac18b890a90af057c11f885713e20a544c2831b065a25ac838895090af17940af476d85e20d2e3348e1c85d71c6c17e8de28573057c1f583d9052617b4485828d1262382c8444161895a14820afc15f05d626141a588570eda0ae40af8161052600a400b81d118ed215e15c815f05d62614741827d126205846ff8029002e242c0e889931c351db60cf876d10ad226661f8c8710cb022c66b48578492242a3b6c2b902be0bac4c28a19069705b4432806713410bae03a8e571262389c4b582eb0522091a0b0c07502c2261472b8e27126225ac83982eb8436242a0b0d07302c2242a0fcc0bd025d0586198831713e2382c4b5415f8572215c0af898505d6231c1a5889910ae057c4c2816113e2059447382e5050609240cf831b12d61e241b189f512621bd40eb83790f3e1db40fc41619c1625ac83a8fbb02c1226615c8898939316b466342eb8572215c014801702be26141758e3e9133215c01480171c7d0bae737830d12d641d406e8105017a058618c889882bf239c014801700ea09240cf81cf1c4e091c4b58271050e0a7449881d7069e057c4638e7306be05544e480d301ba19ec43282eb1baa40a20afce2712d601e447b816102ce057c505886491ef01d41838d0090af239c014801700ea073483a885711ee38c446348f780ea23dc63b8c2f0276318247bc90b11ee28640b3815f1417275c44c80bd1c8d215e4858993002e00a40e68e1b20ea261414c88571416231c0b28a198466321a505c0751415215e48580170052073403a8c77185e022c84742b98572215c12349b79342019c432846b08ce27b447189b690af215c4eb8029002e007c50c820b142a073c08180fd056e19bc8494a1984920ae24aec5b9032a3bdc2e742b990ae275c7f7908d121625744c28a1920ea040c07e909117660ae4849c9b70cc611944f65091a122242a50cc9d7130a085450c909186522542847cc930466335a846c029002e402e10581cc9fdf242c4c98029002e386c0e881cd0422286650c89a092bb01d44ae890b201608d45d1495d852a091a42bc017003e215c7f7818712ba01a2841c4ad0da53fbe42b89851bfe24c413e8fef002e007c034817d030603f4463889900f20cac4a890831e3e27b484686f90dfe27d44f8869f0cd21b3a846c0751885420e03a851719f53fbe149824503763fba6ffc289048d2576123820b0491215e485899309d200a400b80752106386c5d185b9039a08446528c3118c618a41fd85150a2e1c7420a895d194e215c6ff508b86d61bb2841d00b130a242c84181832115420e4c29083118e05e4845c32f1131422610d896aa10f1bd4842c6970dbd420e4c281370312421484183310da627c2841c4ad2105421638e9083866227c2805c2971216264c014801700ea073483a8e1b02f60a3c463893100f2402a50cd08313da198c50c508388d6019c4324fef9fde00a400b9081848e07427f7ce1b048a242a72dc07504e209f4135893093ff00a400b8f1f0bfa073a4c9c277050209fc498898513fe239a4aec0751862264c631494192ba25041968974843f37d46e68223043e0f340068112913b163444e493b9fde01a2491c9811cb6248c49d89368d3b1a7436f507f8d3a130c36f50798cc641e283ec35f071941ee17b82b6a0f30bdc348507785ee198c70e5075802e007c034507383760a4c120507191da0c4c16186311c390d8e1b188eca0db04bc0c1906d026541be0ca8de6a0db02f41f483d905ea0adc7dd866f096141ae33482b6a0d338143de48c1897e130c46048a990f222742f988a8a0cf0e741cf90108e230bf43888e8ea0cb0da4035806d01ce388c08081df05b93986371814f09c5372e0a28e611b962eaa831c479060e40dc7638fc8a0c30b5c134505f85fe0b7282eccc700d1416e03585b100d141660ca8de4a0af015c0194fa988f20c1c81b800d1f5141561f2860886830dcc1a04fc98b7a) (ReplayFast.packedGroup 6 0x32bc20a87c90f9e1f1c3e587d11cee1ddc3cb85b3103e1f543af8fef0bf217dc62586d90ad215ac7f68f230212020485b84111951042623a87af049a2f5c63c8bd517a604dc03e83690c0a055c6318479194e042422084dd0a2232c418482a7046a0c1c1ba833e8613066401f87a91eb5042624083af08de11c400480470856089c184810905d205ca851cc7917aa012c209826304ca020430290a318951ea60e782290f5137960778dad19460fd463c804b072e37f42088413195232bc27c85b7217210526d6d0c71b5a3f74025803f0422023c86e90df1bca01b485e841101020da487050e384521e32870c2690332091c2d281cc9bcb437c64487c90eee39dc108803f1bc9437e12683f521be105428386111915437e108803f0f9239dc3bb8dd721be3e1286ec08f1fba084401f804b1fb6322486e87c91cee1ddc6f2c22f1bae379486fc52f0326436a86ed0bd082237f219fc6b7067d436e12381cc8c0b357c30250d99fde316a86bcc5520fe311286ac0091261434e06e82dca1970abc50b4dad81de36b27eec0ef2196328c63c83f51fba41066468ded1c0a1f2c8204fdda19632ac0778ca307ea31e47ee824d21aa32bc2db85650bee206440d85b30f66434a86ac03f17aa012c2098081078241927eeccab009643547ee8caea1ab37f42088ca921421f243e385b30f5e434e7fe80011b5d43463d78daea19f03e404b80eaa197023c64290cb219b093407950cb990a012c07982511fba3222777cded0f5a1df4741c5b904663bba079c5370b7208bc07980050f1903be85280ef081a012c8658c79191a37b48668cab1f8e0efc1dc85611d0543366f68e050f961eb42728509082a0f1c4138df2a19703bc863c08f218d3ade75b8608a19322cc6f650c798ee05466f6853f02a143162db878ca1871f242d990bb9fde37b462447dd884e11e408e87dca16b11e409183ce907b11e408e8ec28c0b3fb40ab45679fde11b64598ba882a342d43d640f39ee23aac7c240ef8c0a32b463c90bb218632a465783f90a1210543e485b31fde312c3e587d50f9e207c3bb8e770f8e16dc5eb8bd3081a012c1cb8ff318c6120423c8ca702a220f412685f70bf2158436c83b9077a3a841df8441196232ac3438ffd0ac6159c2368471000a10ac07980ef0612089a0a8c39d1eba1034025815302a23e6c8608caa9f370efc4158f9b0771430e3028cad217632bc2db83f918f20e5c85c90a0a17f1f242d98feea177181463c8cad2146312c85f90bb073a3d7441780831abd43062dc82351be542fe63c839719520fdc85085b921731f1c85bd07f18c5428e7068c62a1430fdc27c84148c0b18148504d5f807e012c0a88d5ea13b16f484e4605873a3d7401f90b90f5a428c1df8604a14742dc7fe80051ee2202c6fa90a31f0942f60478ba9190542e685c83bf007e0e747ae8604a15f00fc10790ae9abf357c16e50bb82a6099441e50b989ca3dc485bc08f190942662069098a16b13946ebc22f1bad42ce23c90b2a14b321c0478cac9d071eb440f8e83195e0fe42db90a49d071eb4272808f19123a0c63b481584a217e23cdc79b102942ce08e8496a15b08e42dc90aca1633fcc3e350ada15a429a857c2af039142a6128822f215142b67558eee9d8f08b408d83071f923b1c08850ab827a11fc2654f0788fe3c1c4f445738ae6103402b83b90aee38fa854cf571d563a0a853c53f0472173a71fc82f1c7e3c62852c5f72147093478c50a1811e321a84fc08f18ed427612885f6a137023c6554f5d80ea012c01f8e7a838f071c7ae4ed780323b5a7c8c075073a015c4178f1907da37ec26c83bc80a7014c7c850998d021a0c02b83bca12f0fe484ac5070829424e12e814b00fd3af62a78ebd1de9407678c825d04b24074206805700ca0efc1dc83b700e21a042b686491b9d303e213842d181d424607e8e9ca01b14ec6e3c195136d2e7e0328f1904ba0964417840d073a012c03a803d1fda3a7473d81011eea403431ec6810779019678c825d105e10347ec804b042a084c5cf806507720edc31e80e91b8d2e7e10982151e32097412c882f081a0e747ec804b00ea39ec302900d077a1a042ac8b9ea11f012c01e908d878201b27abc1951ead3ca61f78f28a1130fe420a508787ee41fe23f872e9f2710440258f92822311fc09e8110a0eb038c06e8a16a0e7083c03450718096396a1f3c3e70bd941b63438472810b10440a68084a0c7007401881c8a06f104404343df87a20f7c2f6481786b6205a819c66d1c3940c6318863f0ab540a680683bc9e1f385c787500d8d0603a416e500b89ee10523f1c7e30f8d3b762018edc973f012c03a883500ca2e7a7fbc67d10393fd67028fef885a2e9a7f6c0f91d393f2e06e81048897039422549b7807626da77fc03b1dfd3f1611690629e9740347fa4f2180763c82730c0391e95383608c8e0c93ff11e481b45159bf227fa008c5151cc1003e008800e9f2f10047f64f0385e23f12292c03b1e25016602c8f0287370e6c292498586be26127bcc03d20613d6e01f90328d3b0d34843435386a61a722b7c58b0add3d362058ff69cbb104c7e548138b16204a3c6c78d074d1c6638c8e6a8b8b038472e454b8b8a152a70ac6831c29393e32f8e4e9e5716f411240d181a2072a255c8b3074d112e070844b09553bde33685569db3)) (q (ReplayFast.packedGroup 6 0x18d420d9040a1ef012c839803f1e760e7484c8f5d21ed44362dc8ddaa2170c1c10f51098a263a8a79cc04b20e63ce2883c5b71be5441636c872aa1f70ff483f50f98742066c01950e1853e03326c4c53f0a6e36222ddc5bb08fa1cba772c6650ab92ece17882dc936f14ec4db4a0b88fe2eca0bec057081a0ee40a8cf1903d638fa077c0ef02fa31a20a6c123141503be0be8ca519ae03bc0a88cd90b6e1814649814d105e330c7728f3b19a53b961ff85b717da2fa41cb8ee4829b05f466b8ca502a233642db860519262fb45f480ef072e053466984031dcb41fc3d28fef21c231420a8c17d194a335c0a884131dca3a5a878c099086d3c3e289848510513b960be8cd701de052c0a68cd308fe334c1cb85b91e1e010c02b8cc307fa3b92787cbed17d2104c04190731e1d3f261838fc8a1df025408f810ea1cb012c03f50d7801a3a7a3efc54f0fbe435a3c6c5b90f1943662dc9086a1af11e42188121092d3c5627684771e2943361268eee9e2b0e5c78a50c9a1922ea285dc80d082941a6341867f09c1400e23f8f8e9f6b09442de81951d3d371e29d822b1b8d303e20683b9105e15dc0a5814717c73b246e780708f771eec40c417d82fa03bc79d8ca907ee32b45ea8bd917c632bc2db8ba9181e1f2464685b321c23fbc6254c0f995a00ec29f88270f192f8e79d8ca900962f545ec83971e7241cc6318c8d0b7211fc8348dec8f831aec09184988ec70fdc7da42178e1a09b20bec0ef072e012c79d876302fa1f0487790d717c6424472d9003181e085c79c90e517521f243e385b31bda32546308ff31939303e87883c1219a3c625f1d0bb08da44123e0c17d0ec603bc79d804b007e41cc6f280ed01fa03ec87d843921f2084403683bf08aa1f0479c8f5d17e6303c5f1844513611f061cb87c1220a2ea43e485b321b23fbc2db84bb18a5441666e90c398aa13ec4c9c4ef0a9d05f6077804b02fa04b48488e5b01fa00f46f2900313260a9414f80c6a0070b2416c8dd78b6208624c9c0ef02fa03f46f2804b1cb6424409687631e76375c10b8209077e385c03f818906ba3b248678993061105f63b180ef1e76012c0be9003082637f412690bb1c0a1f2c5d490ad192d400e87290c31751375e8018393049608ec59283c11e3209346eb50d7878e0fdc3028c9682fb1d8c0778f3b009600fc6f280ed21f2084403683bf02c605f45f98bc317a62f8a0bec03f009608440368f3b01da43ec07d907300ea3ce40be8e9700fe0f6c12390d71b9e3f447ad8ed70cda0ada86bc39706ba441427490d7082944160c691010b4a072a881c50719d944061ee83d101863eec258417d809641cc70b817d02ea43fc1238f5aa1ff030c15b90fd8cd212d287cc0ef1e76379407690fb0ec643e432486370c8e3d745e18bf90876155c21685371371435e3e487c70b663fbc86c85b721ad43ee84c8be5178a2f4c5fa50f981de012c8398f390c4543de03a839d081a3c64417814b1c2e3f440f590f59c2a0ef26f2c04b20e600fc6f28069073a103484c882f040a3d740a58f0ea0e700fc0819072a1df2f3c5f990ef17dd43ce0ef8218a1e3326466f8ce721df37b4876c4ed07ee13ba875c80d0ba943a61ae838aa1cf2fd45f98e16a1cb325c8548cea8ec703bc79d8ce921ca326c01d876319c2109c23683a4a1ab1f2c5d44763a1ca326c01d80ef1e7633a4025823721ce1f243e387630b661ebc2928fef074a33bc62c8425025a424472d80fd019607c41df82a70352435466550e79e762ea467450e581de3cec6748bff180243845d490bf18b1438601f804b212203f4102820f1bca385c41745d3874e381c2e950df812a047c05450dd8b6e0ffc3dd49d7885a275a86dc729071d27fe6e689fea1970d8437650b18b6e14fc8584fa982463ea2863c44504c942e622082648d571aac1894f9d88fe1332792c57b0779044608d830702213a562dc8e949abf12147ce47ff8b6e1742372c6e50d5d098e40387ff102503be0778bed01de2f340478bd881df03bc1318ca48ae70e741e04263a17203bc131815182a2324a131c0ef2172098c66c8d5f04a203cc66a83bf0ae5357e85c80ef04c6336463f8cc307fe3c9466984f5088a16dc1cb8d5e9fb704048654f2581de42e41318cd90c460844208803f009608bc1288dd70a5e3c9486d819904d2054c0404f2588223ae2131c0ef2172012c20982631f8e33548668dfc84c703bc63f90b9072e330c1318cd307fa13d422285b91abf31a4215c47f1e4a42aa132c0f10855098e7ed826304ca03bc2098be918fe012c6348e0d18a2357c04050258006373481250bd8f5a13947b850b981de335a7cac42708f204747ca4ff388f23fca85bc5b7216308f43c650a5a1621052851d07f20c31f1c5d450419c3a3de27eec2d320c12f4e2788bd29f0b1eb427285d49baf16e46eb878d101600146fa8f849bcb01ac77c83c09b5b0d7c1c44bd789de37b25e9c44508551f4629f90c48f53202c0028df51f051e5e0c98f828f1f13e485084450f8e1f0c855475f9c721a22302c03b0a7e08e43c6456b853e0a8c0e7442b807210b43c7433f853e0a8c31b86470aae073a077c0ef21490c2601e80f9012e0322084c20f040a0b72077c0ef1b5a328c63c83f5208216e46f2824d1fba08440778dad19460fd463c804b072e3be407685092146) (ReplayFast.packedGroup 6 0x19614683c8808f012c07390931e760e5c7ec804703e2084c103821500ca316c66c8c05180633ac6788c73012a0f246e78e170a4a11fc14587a5032a06246e69087136e045c10e811280cb011c10a806501ce3cec7ec81d31c0a1f2c3d287f3072e2f4c2de861b1416421c8818414808f039c0238e97026e3ae412c804b21263cec7ec86190206316c66c8c05180633ac6788c73012a3af48af8dcf08fe149467187a51c0a37343e5810f2016045c7c88cf88207186402381031d712f4e1cb8cc319aa334c63485bd21f61e94292407d97922f1c16e4047881a039c79d8fd90c320f0403880ed008e316c66c8ceb17a63332023c40d01ce18641e0807107e63cec1cb8fd900fa09648a9861b0452074c02387a50b7a282c784908718a901f630c804b00fa01fc081c24d0462449a03ec40d0c32074c3d280e7078201c408183f31e760e5c7ec807d21ce454c30d8229008e16f48438a0a9e130e5c7f790bf0f4a3dbc6764a0b98ea42fc622425398e6025408f8fef085a0aa478440e781ce3e745cf82531d7209341cb8fd91fbe082c1098215193a2f445e78c9119323e4c2de856518c2282c64b4fdfa2ba3e7607382ab22c53d065e78dfb807e44ca53aca7518dd1dd61cb8f6f1bf513360978d5e84a7012c7ec83f3081a10441298619211e1dd41058c9d192631dc64b90a10c360a343e787c700fe207c3e1813709991dd61298619211e07c40258411081a0fcc7ec861b051a01fc01d877519b233546618e798a7634923bac1371fbe1f243e385b30f8614946428cf119ce33cc27c86db1f3a39e2129c40d0822431c073840d08220aac6248c9104a631da266cc99192231dc64b8c9f0aca13e436d85f5079a1332073c2310eea3d0475c825d0096020401e8b9f0c32423c1e0820b01ce45bc0ca916aa2df3ae412e8bd1179e3dd27a0c7751e82012c03a803d07b639ec20883f3173e3f6412c825d051a3ddc806c39717ca2f345f68c0517ea45945e44f418c32012c03f8775007a2e7c7ec908f078207c410580e71e8232748068cf09e83104422a8fd9143a082c1e0916f193232447a08c96a2df07c420883f3072e06544db8ce7190a33546648c6f22cb13e42de8445085506b615481aca24f449c0e94eff884e314a6fdcc551c1a320a3bac7750557186411f8f63078237ec78c4253a2ca325a0f9c5251c0a1f2c85041d380760e94292842d18ad065e7f78c46808f06541cb8be718a233645f58cc319a633542de8eff0a4a14ec806856503e6011c3d687a51bce07dc0cb877d0b761cbc1558f5708f6094c0e950c7a18e31fa8b5c1f1136e2fe45fe8834a2b332248ac8c46a18f31446618cd309ea431a8acd0bf19151dd63ba91631fb23ae4126861922b229d429287ad0efa3d5c8b58c88a2bf0fe41fb8ceaa2b331bc8ac915ea2db3fbc62a516b9c1a316a8b4cc6718be311463691658a12431a7efc4151fbe42842868cec9fbf322c8058c829cf300ec6378c5f18e631b463484f91cf11dd630c840d1fb20f048b0916322d206543ba82d30586041403881f1136e29d662b8e0d19091dd6208916122c63f64206861922d20f048b2824d22c604bc7ef877503e229d459ad04f00e129d629d81a5190a046c53a477580760e9c3ba8b34a2d300ec6378c5f18e6142473c5165809601fc0ab80dd00e207c47efd165025e23b47ef8195136e459e08d8c84a2cb4034637516398ee31847068c48a2c331a463f8e0d18a1457e7ab8c72966b06547ab8de70552316a571cb3515c6163459b41af8a4a14ec0d7515b8096424c7b3803f2266373a7f6d1552121128e25185ec9f230e1c28b81909eef3fb47bb4dfb8416457430c803f22663d9c12e825900963f6403a83c12132103441780dd05ba0bd40e58dfb0bbe175c1de915b1f221074228515d8c32423a8adc3c1020a0e7417a83ed0bae072a8acc7750a49455e1af8156a2ab08541e05153809601fc0bd8298a2a303e4035514fa24e14928a6c4451741452e2698450a2930cb452f4e9b87ba0f447718e9b096d451e1248298a28b0bec082409988660264064506d8a0e41b2552ca3f154a16345535143808a3c828a0c007126107a67e881e905b93c7610a803d20911b4632e86d09dab0fbc7a384b90d863c72184c03d0612033c15282dc9d4f12140968ea6908b03f44228ed4a27f1ae424e513d877e0eda732c0fd007a01c47328068a27703e4758463b8c7610da7f8c40708fe05147f84f53807a01b47a98070a2733c7c347865f039d44de10a9048a1c30a9487051358a0e13ba847cb9f211d44ce14f82a3039144c609d912aa25f378c347866109712ece14f8bb2a25b09347ab512b860e3f8c006810c86871adc1ba8342a2533dbc3e351278eea3d5a6f2cf631bca0f0407d90f6975b1b6c5d650bfa17e425a892c825039d448e3368f6a9e9f083401f9048877701441dd4eed9dda153a226cf4f089a0ef2422c845142944862db85cca23f14fc29b8c989da300f4768511d9e3e073a768c12d1da13e1629f8f851bd91e3629f878ca2370fd420a51199c0a1f2c84b5117a12e1f2473b91158d6e1ffa889c5372189399602883c084b7096c7325049877e41223cbc52f0f2e073a709c0fd1c2544466e78eb08737015c1db4197832e0e6a887c525116722cc84450cf905e051c87b4b23888a2c8a820d0cf089e)))) (q (q (ReplayFast.packedGroup 6 0xeb423780490ad210bc3df87f90ede15140fe85a515e11e5e73b87770f2e3d2219fd133047e0cfa3f3c3ab1eda014a267c5870781014e029825d808e2f8212cc2330b7214e481184148427011c7ec8cbe80a73f640238cbf008e2f74029410f87fe1b6c2798445099d014e087805304b22e7c0238cb280a7014c01e8b9f0096424c8488edb106a084c78b904080a710440298f9305863dd212cc10f0357011c6328cb518f6012c0d58dfd00fe104409b8cb908fe39d43f487cd214106ae01e8b9f0096096412e8f77042a20d41e09150821f011c62681ab021e1e6c79d8047197232cc4178ba9026e1f24632874f012a11fc1838114821f06ac08780471e7632e422a8cb4821f043c0238cba8357011c647823103551f963ab87ec88ab11547a1478f80d20b147e541ab808e323c0238065021e012c3cd83f90fca103478c8c4d197631ec89681950ef21e3c3b287d50ac20ef4220850901e211c42c4858d03551f963cd83f9021e011c65d8cb30aca1e3c023804b1bfa104465c8cb30aca0e6463d83f921421f243e787c7103e1ebc79985bd1e4613142fa479b808e32d23c7c24d0eeb16f481d8f5688ab1ecc86a43f38466323a1a1c8f9034a2432103c0e108a9043e023810f0b6e081c79d901d196a32e4659839917521f1c7b78c64840f043c0238c8f0466043c0238c7b191e313409282a90c3a330488a879b0685074e0ca8f2a821f011c30c8cbc80cb313401b8c8e808f3f640238c03180a043c02380651ece040407c804b1c8e2e7c7ec8edf1f260fcc66c8ccd191233ac3c78c72808f01940878f63173e0f0408780651ece040407c804b1c8e082c01e8b9f008e0e5c7ec820703a61a0c16a82d90cfe2f346008bed07f2142420a87c90f8e3e1c23a900d0822137403e8ff317e21444606821d846a445a103c19f17fe2fa45e58f410ad614241fc82290a5e10544068f4883a7043c0328f670202012c7238b9f1eca3e4c1f981d3198631fc6698c6909ea039a0e9c39700ca012c0878e47008e2e7c0e985b7040e08741cb80650096043c7238047173e074c2c9c235222e29d210ec5b7072e42843e3907f046a445c30e8c74840f320c62f91291751074e6658c8719ae33a48b28c70821f3f640878c03180a011c67a8c9d00ca00f402590cd00fe074c7ec810f009632740238cf5219a37f42088ceb19b237b470287cb214232220e9cf171db5043e087806521222e7c02591551cb5043e0238065173e043c84781f103a6324c66b8cd51b12330c01d8d2483a70194087908f042607c45cf81d302262f445e78c9118ee32647c985650a6e325c2c990a10fea1f2a0e9c065021e423c109804719362ffc6008f9303a5043e0238065173e0e5c10a8e9d0202043c6498bed17d2335c6618f930b6e37b466987a521f631a2087c065042a3a740808047173e0e5c1fc810f19362f445e78c9118ee16dc7c98509192e11142158c60821f0fe40898065042a3a740808047173e2ffc6008c8719963e4c2848ce918e2039e222813d215611fc08d87e50fce1d3c3d99141021d0196032820b007e3d9c073804b1fb208741038c8901f643dc846420781ce3f64103421d9fb2039c6018c0500ca3d9c025821d212622cc6e740659fb2019464e80e781ce1dd47b380fb21ee082c01f804b21263cec84688b31bca2f4c5e28bc31b9d37965f68be91b9d2f4e85f856714eb187467648b384163d8c025859b1dc11dd607380651892324c79d8567192d0e6e11a912a81cf45843ba83f90736039c6238509082a1f2473b88b318ae08d488348b3849a0fe420a87cf103e2f145e1806518923d9c1058f630b6e22cc62a8f9314170bd42d28289039522ce76e87d18c3a3172073c065008e1dd41cd824d0fa2039c208805300720fe47ec916314ea3d9c7fe8537020a1eb4702830305f6139440f87cb22423b4c20a861f0d621b64274872a8fa33f641fc8fef1c0a1f2c20a85090c3a45621cdc7d1009637f420888b3188e315485087c70f860e6c0258dfd0822315462384f91e32313c03f813707f21114267861d0db63172459c04b1bfa1044073c3f901cd1f46032803f22c51dd60238c59190e383463845d38822014a1e4c509221d0e6e0258f1900fe0f04711406580ca0e6c7ec8cd91fb23cec675804719ea0e5c6f687a521b231ca1cdc0651fb20876644820798b63834639406582260192081c2332225019610380651e76011c66b8ce919de040c29242078226011c66b8c59217e187467b41f39fc6379c19085d283a7321c67481f319dd065e01d87d0822700ec8584065808e044c2088eb900ca09340e98e050f963bbc66b8c870a124222089c0470226074c3d684e5032e335466b8233220d065e0e98e050f963f648af80e7188e428462a4113832e31fc6698c51218e13d40894197808e065c62a90c918b1065e7ec915f01cf3fbc70287cb175210542848c8280cb011c7ec806508223ae412681971dde039a0cbceef18e101968b0915f00ca311462f91690a12044e20683bf21720e6a032c0650b6e039e62c8e0d190d01961cb87750f4a37b40cb916d1e0e3162023c04b01ce011c0898e4721222f445e780648227039c02381131fb232746028f67041608fc8ad825922a5044e30c804701ce3cec6f28c49192e324c7f7810389e222ca023c04b01ce011c5cf8fed1cb5) (q (ReplayFast.packedGroup 6 0x28f42c78a9c937b0adc3178bb31353066476c48dd856e18d404d457f8a5e067400b8029052a07320cec0c305ea0a7c82790331c3a41dc3b680bd0c5e067400f802907b20fa40af84b90afe0a5c0ee8811051e0dec0f7883e8aff030c3b6819d07b2413c05e83e909720bd4819815f1c3a18d483b8297017a030c0ee8811030e23742c789dd137a26a422c8e2313990776450858f10e1067617a8e1d0c6618bc82780bd0eda41dc81985871c4e07745d9835d033a08a414b8a5b0afe183c5ea8af894b728e452d8b8306462af252dca5b0b1a2bac10d8ae694b72e1410d8b52833b0a5c82780bd05ea3874319876d20ee40cc2c38a5b0b0215fc1ce82950c1e06740f083b517aa2c9252dc29515622b8a0f3ca5d0b12296a0eed04f018202f417a903320ee02d414f8e270eda387431786331d9607740f38295170e28e4558cb190b12163c5584b19967a29741938b1895db2b0c2c58a4695172a0c54386f7151528e65768325067628e42c78a8695db2bb41918a490b1e2b12576cb8b0b162bb25c3c29515c62be6542833b06462e1a542cac1150a0c9452c41e783ce2be2765c2d1106a00c40128ecb051e07ba765c031004a0e742c381eb0aea15f257cc1ed03c12b9661e8c8501163352558ca4515ca0cec57c4aad9126223c22d88a2946713045fa4a2b979a04a45f844c19456130455684c71575130626184c1156128ae5168a2b097e28ca72fcca7011a30e22bdc7671941015602a807e8aeb07bc2ba857b2119388e1d984529bd70bd415b866d1db127d60e3903283c303044fa41dd83c207725d0c3ab0aca11142c18207174137a60388e231d96397a6a8d0ed0a9d11be3ea846e972b104c025808300d601b43bf80df20bd1e661058e6483bb0774019433d832a0c1c584833d04f61f9c3cc4b6b80ea104c6f543d787ae3ec25afcf971e0237b21fec5bd1ef9039e1fe80e696b309546f44b33860e3542596cb6b062a2e52295c4d31ee506760f3852b033927c60d28c988fc30f0c3f045d98d86176436589f0965705240a7810895a300f407e8051077e01aa4f2c35f0715274e0eb827b04010d2e179834a938b1c3c6c44335938a0c7419b8335151127164e28a7106762d7a4e2c325064629e2467c337064a2d62460c8c113ca271426388c2918323044e984c1119d2b2e5658b2b159a131c5994acb965a2b2c25f8ad0965b13042618b2c9dc30c5c198832916bd2f1e1f78bc69b5b05dc6d64edb87323c8a53dc22b20b1066e2a6819a8cb70bf453d42e18cb60b82761c48b1ec13ae60a78f0e81cb03947824c138fda304a613c2a1184d13fe09d84ff084e11e47618fe7204a1f6273ac4fb208d10160a2847f09e2101272fc0711c463cbc0dd80c68af301447cd452d842241220cdc19b0af214b2711c0191de137ee14f82f31c2d37a682287b70aca16dc1ff85f69bcb1e943d78d289b13181c1b586e89a4b3ffc647463b8efe09a22ddc63b0b760422602cbff196e10a46264bff885a3bfa5f9c28d1d7d2f4e1ae8369031d2e6614582f921d12db6659804518652d8e5b18b9906522db25b1c331066e2d8a509cbd3142508e665e8ca10472323a5eacbd3197a14e46474bd38a6e14ec64d4bd1851a43ca5e5cfa11f2d2f1e3648f36977b0fbc7d24b5b809640da584c307043e1e5419e4af184563ed2202c405088a3bf46944a7b8e4a168c34648b381c20ecc782858100be018c0f380328f471c9c34742e185c2028c15642638cf2148c131463b8c5e18ea3cdcb091e961e6c538831714e51e6e194831d14f5037e06e80df010114b62e0852c8dc312143708e5f0f451dfe6fe83690101107e20f80e501351d5e330868e87871d5c3bf83c28c930d6c35742cd87b637f2150c7ed0c6e192414f82a505422f0c07e803d21c2031c096843685431fb41508bbd178e047c5ee8f3b17e62bc41838dc31fea1d42150c2cb05820b3c16682a1060e01f2150cbff00ee40143cd87ed17ba22cc31b8649054203f401e843721c122ce3cd829f054a2f1c18382a101fa00f445942a1979e18dc32482a1053e2f0c154843b085a2d6a5cfc03d1bd12bc616682cb05820b3c23f807c94eb07d46e342a385460a7c02081ce941701d415182a5073a415a498c5bf07de3eda459c12d018d1fe607e843a8feb011c07747ed8fda023c5e547ed8fda2ef40458bca8fdb011c5ea47e78eca06a20f9cded0f5a1df4119853f007616e40ca81f2835b065401b81ac8f3708fc3cd47bf864e3f8a3cdc20b1bf51e5e1f78f448b7718dc324843689772a441908a7a893b02a40068f82885f3c3425c4001a226441c00090d110150cfe3d28f26855712ec3e4876283a706540e9425d85ea43fa0e9c095060e1cb43bc81d2835708c40d54213888a334a0d5c30703a5014e17681fa809304ac35d849c808f084c12e8053008e082c01f8f63009215ac2d2833e8093014c7b380fb21ee012c849820b007e373c459908c808f011c63d804900a6011c1558cbc8093011c5ee804903562e7c65941ab808e2f74024879b00a6082c01f8f67008e32cc4178f191f96093417a850921121f2411a8796809306ac3f383990f360fe40298f6304163d9c0cf804704e22f7c5ed8c4d0a1210543e487c70f9643743ea8049197210447c98a0b1d7101263d7858707320eac07684bd088a16ec23d8931040e) (ReplayFast.packedGroup 6 0x299a393c7bf14b9167e18383d794fe2a1c2328a8282730a1c78f898505ea030c0c981f900c60ac43d1819f016a03040aa801b04e2389c14f818700be404c023806705aa0d141b0835d027243e40f081b707ae148482486191b6e12e4367864108a6095c183859f150d095e5898257144a01e4525459f94fe116c5404257808e30aa09cc881114221c443688791d0a0a7433a82ed03ae23dc10187690f021e2c12b81391152166c68442878e52018c14382f50186064c0fc82b10f46055402f837d00360e0c0f081990c3a24521c1c88d08ca2252143c15501820bd4033805f050e030c0c981f905621e8c3938a7c850f0a7c33e90790b520e0c2cf8199050e28e253ec2f505621e8c14f8aa711422adc0f0845903322abc34183828e4f055402f81f90326389c393872111422a1c56281e1036e26a61928a5c8f47223c833889308b6116445187a3112d22466368bf5060e0e0c5458cec850f0a1c0f747bf843629b2031c2f5056e18d404d866d0cc618bc0aa81f9209e064c061829f00ce018c02f810506f626a46e78287036e383c7118aad00662234450845b112107e60c081f88c7f011c61e452998de048c66f41938036064c29481870a9a03f4294454d822e09745584193822e153431f80fd022e0a5430e89850a9a1864061901306c2064c25a8ee30cd21b3c320848909c615b45c18235159631b408d8c82832718748098361022e0a5410a81550b4a26142a6863f0182184c30c80c305ea13a428f9049090a064c70e876d0c6a2bac80884e68327011c0e681931d8a2e0c11a8a5307f210543e48e770eee1efc3ff4a53988228f60458c888c7f0bd431f4a39833207324bac2d905aa2fc4091807c90cb0f4c1f184b28a9b204407e8ab082ab055471389e1003625d414a80471c5e28e430c8a7d14a62c4c2a68a3d046a21922a6c54d187d29f67628a3d0236022c6154a3d98be15346434a398a5206766428c3d033a31ba4bac2f502aa175a48acbfd1765055614a8e27053e18bc334866d02aa28e405e8975122928e614b8295147105563368297052a055451ccae3209d055633680c30cc619a43198297052a006c71380c1017a12d40c3872920260b440aa85290c2616d482485849467295453f8325155126f65098cba92eb2be40aa451d86be0d841be851c922b20d47a9463f84ba061c08245d781fa0ada2a6c307046a2c52294d16718dd07b635c86b71b49071e71c8052833b0c1c09d8a268037161c83c801a82ab2a7c53e832514a5006e4de80c305ea071c00d866d056e278429481ed02aa06742eb854d01fa20422ebc4b51c6618fc2448fcf096515365528465156a1634520419d8cda0bd415b858701fa0672191ce87122a25d419188a4833b149c80982d115ed055600d866d0b0e186c714801b0cda278429480c30e3e12d438a838706fa07b40ce828f137a011c02f8e0f102205545d9868320d228ca0f6c01b0cda27847138295038e26f42a6801b033a161c2938dd303da01442c0454d8a9a175c19188b3947a163454d45d796ee1634574454d95c216345934529833a006c33689e105ea0adc05a8e2701860a7c51c8729030e404c168858700a2389429484530c82191420e8e330a4212e42ef85568a530d8416a87290b0e14a42ab85d70bba108c6db85208a531ca42c3863f0a52153436788b315d70f441ee8acf89721482211c4230d5e192a51cc729030e404c1b0898505ea19b415b80b513c206742c380c31ba6148428f848507820e7420489f509ce0f641f583b309721774459401b9c4e06741478295038e26f400d858701860a7c0af80151dae28e406080bd0562073487c803103322b9c5758acf030e1ca44c283d71ba52b3e14a8b29159e11945bd4acf8dee2b3c2328aa2959f0a5459b898500fe0c8c5818acf020e01e46854b37870e0e0c38f84b514552ca65978b7d04362d3a575cb551712086c59d4ae78cfe0d845d94a3985ea0adc3178295033a3b640cc8bb306f604120e3c28f038d24461ae868103d62eca0e3c01b033a389c17a829515ce19b415b80b5122225c44b981c700be2de2488c2f51c4e067400d829515ce19b415b80b5147224444898aeb038d2be61bd881095ef3c44307855695d7017c5944a399472086c1918a6c95cf2e145a9821b166d26f6105819c80370674105801a91670a3c1b0837d15d5006e14a801a8aff31ec65a81e7811630ca00dc19d03ce006c0208dea83cf14bc0ce8ed7002a2b9c4de857f0b0e030c17a829f039a43e401881e7020a0ac4394901306c226141ebc28f0e52404c290851f07820b546db8ec308123ca4273861f11663ada0f3c19d0a5e07340cc8ae7137a15fc71381e7130a404c16a836106ba0f5c51cc0bd1b810f5e297801500fe3b5c87c81cd01860a7c57b8a3921fa0f5a57bc0310b0e1564459860f09c22be457b8acb163214dc5c1cc710236321a58cc23519792be627084c115ef32e429b8ce887af161c51c8ee307ae36dc25983ef15d7182430f4a3990222bac66d8a3918d12bae575808b18be28e46454aeb988630ac51cc3071515079e4de8e2701860a7c1c186810c5e278438f84b5145628e40f34ae78a5e067414a8ae3802a374a558cab1188a048c6294ab1823e39224d4c2f5053e0adc31789a91b9d26f60ce837b0a5e0bd414a80fd1379296e3788af6939b))) (q (q (ReplayFast.packedGroup 6 0x5061028a38827f00fc00a806c81832f345ec808f17d902d66408cd1011630e2042c3d907d617b2030c3d307ca17b202ec3df033a0f9c2714055830e1ca41c8401b85ea006c02e82d10712015407e8205209d0156060805480bf130c1ac908480ab0bd400d805d05a20e2c3778389030205ec0c38e270186015402f8061010a29fc5148aa1154e28fc32788571062210c34887151555021617a801b00ba0b441c48181030e018402f8055071605ec71387150dde030c1eb86b10ca6057434d8085145a2adc55d8a4106a20bb442b8831106e210c3b786df1f8617bc260882f04d6274c53440858d360a743588653018612d417a849108ca28c45638a470cee130c34888471092212c3fb88010e161af422c850f0f022abc7c48a9d0282021405a8453082e107440384e30a6610442bd40b587560ecc2b78ac2810b3654103808d105e34c2030c05f05ea006c02e82d1071206040c3838b01861c7c2da405f85ea006c02e82d10712198c2eb40558b0e41e402f82f5003601741688389030205ec0c380c3050e244402a806101fa3912030c62f096a14841da813e80bf0bd400d805d05a20e2433685d680bb02142c39079010a07e425480c10036017c2c382f50432018402e8067036601fe444888b0065017e1f0808503f203040c9835f05aa055400d80c3053e04e425a80b50c5e1e8c02f807f0a420ed451b8a49144628fc37e849100f2059c6998e8b1a210ed62c78ac114d628bc551849100f20ed2290caa7158a29b443c8a4709220ed613d8d1e850f0a1c5768abe850f0a1c521858914890a1e2c6858f157902d60fc83e1018602142c384a90182064c16a8ae71c4e0bd414383b50a42017c17a866d056e40cc0dc80c301691486450889d10e1108e1ed9054876b19b414f8e250a4e3c441ce83b5076617ec4fa83e908450a1e17a866d056e006c042858703f203044468e291e22183414343e18036391438f8286810b021438f801b010a0a1c7224345830e1c841c7428781fa0e3a0a0caa3157e119455940858f1614840fc80c115ce030c04285b5112a0f8455b413f88ca28fa042c78b0186389c573815503260d141af80c103f20bd431985210282006c042828701fa3874125838f0c9a185c10c84b507ae16d443a882914522aac553813f147d21d65168ab7148204fc55d4829892235ec2848db28b6b22a455440858f1607e40618521096a03040c9835f02aa2b9c00d8e2705ea04141bf8084850f030c16a81b703f20a1c05a80fd00a20e3c0dd81b703f20bd47c4835f098216d42708ce70c2e091a2dac35f05aa030c80882070c8a10744738b5b105202d42c2805f0b6a1efa260c4bd040e13023c5c2f50cc61c94347414194ce29a42328a6d0e4a3c7a09fc29d0cea075c17688571062210c3c590851f8604fc0a082511a9518ce0fc80c102aa006c71388750272030c51988dd096a18cc47b8491194d23de544821b14bd21d67138155018207e446e82770186389c06081f90036055451988750f02119409c8a5690eb41dc17a8663056e21d443b8a4b04f628d40d9805d03c123765318a6f064a292a329c6530cb22b12459c2ed03ae07fa042c3d711660214454cac508ca2ae2042cf1f010a2aec5348ab70de22a5c658832504f6295c4548a40810b11942488a31158e21e437984c31a6602146dd48b39542299c5548aab0de632c454a8a3304f628fc454c1bb1bad225637e86f3158d22461838d02911b22cc54e4879946201e4536486d845a32b23dfc7bf10da02240468d7690db34b40478d128f7f35ac691808b1b251e8e4e68a988c5f2adc559858f148103060608521803604e60c390da8183045c00d80c30a420e3c09c8810816b0ac405a80c1053e078487c83e307ca419c211459f8b3e35bc08d8d5a8b3f04a40918d4c8adb359c6ba808d1a21153672f8cd08a4303f42a643838706148467d856d011a35222b6ccfb023e02346ae45219a8a047c6ab4383870633ec046812b024634da1c1c12b024634ea12bc12318c506761e883d509c5064e17a801b07122ecc31785d682ab2b9c00d8e2701860bd41ae90e907122ecc0c3817b03021a0c33e9069027225d4260859f182104e638f84b480c7099c7aa82688037055402f806302aa095c09c83d507a60f641e881f90326006c71380c305ea0a7c0f085211c3a0664573828f1cb237f41c1819d09c612d41f7871f0d9e19042b684c1112114860318e2703f20bd409c83d1053e18bc76f838304ae030c33484b50326006c0cec0fd033a18641f844a985ea02d446e438382f638ba12bc72902720f4c1ec82f502aa017c0c38105016a27d471381f9008e38bc0c990130a420d741f784a9052a011c542825716260e0c19285cb144e321c09d8c3e87070c1c5444257949e0c1c12b4139827207e40c9801b1c4e0e0c1c380471c5e06721c1c13900c607e40c9801b1c4e261407e819c850f0e0c450413983f204e40aa819300c60a5c30e82868f032a1c4d48ac48e4f1bdc564463395062ae41928a56850f0bd470e86330c6a030c3b69077016a030402f80fd2092404c80882d1050e2ab4825451d956e2ae41f0c6f115750a1e1f083e911420e0c25c851c833b011c0ce405b80b6102c79241398186389c0c981f9050e3c7c09c83d7052a0a3c3938a57043629a2393c28f052a1c9c2328a550436) (ReplayFast.packedGroup 6 0xf6c37886ff0dfa279c4ca87670bae0a2a589cab515ee393c2ee85e10ac2154c1f283db162618245cc888d162b328411b8c8e962700941ed8b078c0e2bee6fe857a95f326ac4d686f1135d2bde2c38aed956a189a575ca2512492abe55788f095d337f455f4ae7874200c400e8fd515c7197c2ad4ab58c3232ec3078ab495c30f044d24ac78b1226aa55ac04715692b0e018801d104a393c0e44ac1843624e255fcda904aa349a556caad13f52ad61ce8cb3197e2ad46194abd9226243c2c688d0956b2db4559c5bd04aa15941ff4aaf91b21bfc4774aad93f21bfc4c44aab92f626ac37f89ac955303f40664aa7929e1bec4ad439b8e9e1ddc1cd4aa59356117c4cd4aa387c60f6c83384e68aa7154c54f8cda954319a40e747e9804a0f6c3f44a9f953a310c0238cb1011e322a54ec08b19152a6e33782ba95330c844af4a95952a0c5c18d8916952b2404192899093731d84480831d128d1d8618b831511f11d7e42c831710a50b6634082d505b219fc1338608813f214c43b809f11f1154e660839d0aa633cc3b08cb1003a0094846820b193e14943af854719ed1d7e3b08cb10aa633cc1ce8ccf0f4a1ebc3af860f19f11d7e82280471885154e3b08cb10c32161c3b08cb1003a009467b855304523b9c10a806901fa317401c842d0ebe43143098cf88ebf00c400e839f0a5e14fc29e8c9f039e44e441189bf11be0bb43af45538aa61d846588cf7006200741cf8025042a3b640348c9f01fa14fc62e890d11d210b40d089b912a619bc21d45538ec232c400e80250aa6085481f806c8aa7009400e8ee7041a154c8318e47056d1d8666d8cc10ec22a5400e802518ba2a5e07e905a8ec3159c6768f3b067b023462141a9860e065419e828304fa06a410f8760952b330400e839d004a42346798cdb03e200941ed808d181a302462180810efe051c0848dc7193d2a2e18a89769073047c41c49b1936a21744df4839807220e242ec39f073a11ac22f885d202226c2544c6650aad2a16213888e944f221c4af832713210c161828789021a04dc750405981f201620e1ca27188d06de0db81c300652a0e028804d08a52a06028913c816b334464080b5011e011c6534a7f97962ea225dc4bb062a0cb45444a7d847a3262526ca4d22922942535c479024239d2533c5131c25039e27a80e694c7032c87880c694af0fdc8054a31946204a40928c528d4f1c6c3534a559b22292e1278d2a949341dc0664a478ab608fc2ab4a459cda41f21ffc3ff1b550da617f83688e0f1a7c32e87070d9d290e2578efa947f0be414b8e7094731c7c1788a37851e43a2518cc4702563202517c6a50da928a66b384fb1ac9289e63d8c8b18fe42fc6444a25927a1bfc49c4a23a15e00b47ed426d8e1209b23afc75f04051ef680d87bc81c3038406e84e685170d741458390820b0414169838c943303a48a54a0f837e0e4a4fac5eb1d9d27c61fc90a493a71944344434984fa0d241bc49cd807a37a2148c2f905220e2a4d4c1811d5925d61788388926f0764100465b8cbe196a496c7d3141d005e0138017018d24a66268c7b023231923c9c0d50f252456178838a81ef03dc00d48558b4a0f02315c855125224b423188e3126d1416282913e8a8f00ec2dc82331bb5150e2a1862b0a8d24461278d8c91ef0554413c8271935239e03c8d1891bb0c8452648b398ca31bc0008c72913b2c1c13e8b20911b2274446436983be0da22fad1050be922a640c8edc8bd307d473c4161830605822edc5db0bd20fb244ec89d163e1bc458e489d8df21bd459e488d96822c8437f8b3e911313ec844487987123ab473e48758b7208cc2e748718cce10da35fc6bf0d8a27b2425c35b1be1211e1b98990907f1eac6f787ad09ca04ac35d849b0b9b0f342e6470b84561c2a41cc09508f210c42a787a50f5637343a38def1bed20a62408dc2900f28941868a4e89b3136480f47f783b617cc0de40bd817a413a13cc1d704f207ea3f4c2891bf904fe105813f1bb201c40e4866d13c11f3602883bf00dd1f161388d730f8a03bc68a47c5811a35e23d1c08d1a291e2e17c83de8f031594385c2510ee914b601f852c89970fd422284f109951b7e2dc823515f51af683280808d4f0bf4346469b86c21a9a1b4c36921a51a4617b866301a241da2f8c6611bfd0b6e14f801b05ae0b6c827883f1d591326331907a875b11141e683c709e21a443f484c90be22ea47d083ac8d231f345d442098412013c0268be2841301ac03682091b9d194e1fd83f91881191e25284368c6f16f41ff87c48c671d840d445d782fe0202151c5d7184e08d4151452185423092260c58b13e10a8e5f484c1054216dc2e485210546187488b8c088983130460145fb8c9e22cc37885278ee620e442b452197d20a8480285c90a410a9614f82a5173d14860778bdc8983175c2908c270982149c80285b905472fe4323863717ba155c6ed803900762f0c5e7820b0545149e0238526898313047fc45d78b9216d61508be88a4f03bc60c45218c16184c80284c18fea2f72248c08b1861105e02383d707210fae6238c29011631421f3c6af13d90f86785855c87bf0d74147839087b3319465b81211899050601f814087af0d7c1ae90e4827f082c09f43b59b02447c6be41f98a7236320cecca71902023c6684193943231da0aac22f1c35)) (q (ReplayFast.packedGroup 6 0x1840f581f1160e2c7c83b8b371402292c3c4891112ed2cde2a986ff06362ba4590c78912e52c7e2a989590dea0c6c4ad878912852c7658e8a090df6278a58ec7010dea279a4aac7010e062802368c95514021c0c4f14377850607aa160c28b156a154c16083731b190b0655a855305820ddc14f86690da227b434f86a516260c5c4b986f912f12c4e58985e512252c4e37c8a4b12351b461b98c1a86ef2ad42a9837703d607c434682c1156a154c1f283d3074200ac1ed839106e6306c6be8cff1b160e7c27e86d110e200741cf802f073a033406790110306277c4d88abf88b6271a368cd8b08721b446a142c183d607c455a855307ca0f4c1d0801d073e00ac1ed802f0cfa19746f18f1f1cd60b043468cff086e03341b98d8b1a8635f4368c4290552252a346c031003a15440e74301860223921bbc37318310c0637d8fc111e507ae55f81eb06ee378c78f82c106022354368831511ad07ae55f868d1f82154c0f58377162623bc2d889aa96271be447985b1135d0dde1bb81eb11b216c44bd46478cce191a55fc37703d6154c55f85af15db16c45554ae9940a1bd45004abf86ee07ac2a98aaf14ab16b446d468d86ee07ac55a8553004a0f6c34688d911a62afc4788b130e0223943058d1b14a92afe2a98ab503d60ddc34688d9157e00c42f285dd11a21a4419488d4957f234c46c802507b62abc47787030df2239447980bb0c162956043882c8da319f41f283d3074200ac1ed86a519fe1b42525c6ff0df2179450449c58aa626444c686f10dfa265468d89828d1b0ddc0f58ab50aa61a3430585af15d60b34416ca5504aa094468e468d9c161a341bb882c92230c1c6aa482d86961794416484780f23472416c82d1372257c1948942905b26e447e468d842207aa1c8c37306ea358a1bbc1eb156a0ddc1c8868d04220902346c5a700c10e461bb82f903d62ad41c58ab506c20d74012835f07b6021c1d0839d0c16179472a8391121e246c47a85f314a90e461088b1486ef07ac55a83a1006200741ce83770d1a182c2f285dd11a223a40e6876d11aa069c6be838b05a216141c8468d803a00946da437783d62ad42a988f10c160ddc47786f10dfa23cc47283610dda13444708e8f05f6118c428437783d62ad4305859905fa23ac1c590e90e220e4446988f30be636420f5c28b156a36342a9837703d617943468373120107ae1bb882d00c207ac7278ae683d7154c1458ab51b1a07ac4238aaf05e624444a383371201244637f82811225211e4c88281122d20b61bb828b156a36342a9884703d60ddc41683010aa624444aa898d0dfa260a4aac6ff0e02277a488c55306ee07ac2f0882d06020bcc1458ab51b1a0e841cf83730d7226344a38da30de20ce41908995110e257c25386711c3d20b61458ab51b1a154c1b988d886ef07ac00e80251cfd07ae0f5828b156a36342a9837706e6179434688d11202243c5708b991c9a36a447a85f312351a361458ab5045a36322c0c45b12fd0dde57683770c0e0a2c55a8d8d1b3e1604166c02505990dde145837715da367c0f58ab51b1a307c610842317a21a3479c808f1ae11a366c68581811a349a2bac93d127e1bc449c437783d60a2c55a8553004a0f6c1bb8581155e23643468b130c622714469857515d116060f5828b156a36341c8838a8aeb307c6108031004a234c0f7882d1222349a1c8c8eb004a0f6c1ae836106be234c4798423010e17cc525437783d60a2c55a8d8d0aa600941ed8d7106ee23641c88e7107be0d7c21188d3010e2afa0f5c3a1073a078c2c081eb11a60a2c55a802507b624446fe8d2685172ad42c3828b12aa15d42f285dd163a0e84018801d073a27e44f789130afa078c30188ef039a24e40d182731af92c762ba85dd0bca0a8c1458587156a0f941e983a10062007401583db073a2c742c78b1f0cfe1a7c67f8e2d03a22c84594c6010af92c8658a890e963f17742f2855316421be458f8b2911d628e4211862694730be4018801d147207445e84b2987420e742c08b27858a380a590c3a1073a27f40f188f2963f0e841ce898903c6236258ec5dd0aa60e841ce89eb0afa160430082c505a227dc1c586f9130d15d61ce858707420a2c4aa8b1d163e15f4301858103e200c400e80250ae92c7e1ce89f90b1e27ac42a89a6963b255414585870aa62c744fc8aad13f623ac3788e4d13f92c761d0839d0afa0e841ce81e30c0223bc47886f111e525562c383a1073a25542c082c50d252c4e47886f511e52c1e1b9832d1afa27cc0d288f092ab161c412828b12aa2c1c2f2865d121e1a9c1948988960f161c145855313f62c1c4fe86f50fa62622583c28b13f6161c55a8b070e222622583c825065a255257dc4d1089d2b1e33f869f13d91e2e4c68589130d0a2e1458587073a1e2c1e08ac695ef26b4196894895c32e647268422958f2b1c4d2478b92a20a2c2c3839d0f16162c570478b8b0e007401288e90b124174477428b8b0e2ad42a9802507b617842ee828b15ce1e2c47888ef0de223cc58386268f17161c1ce83c10f15028e0518d408f1716344d5428b96262bdc72785dd0bc22ad401283db15f6181c6508553004a0f6c1458a01122628143b382810de602044c689df02fe1e2a145c553004a0f6c1078b1d122e28243b382810dee02044c889e302fe0a2a58ec553004a) (ReplayFast.packedGroup 6 0xc545904a95936a277c234845b10c6419c4e3495592aa279c37c89de92ab1c0c37d8a048d9f239437d88f28c87255432e85d9014612b415e80630aa62a5432186ce952b197433e89ed0e0e1a94553831512d22a2637d897892ab0ab4490c7fb1359037615e80a30bb2078c031855312aa0374544892110592a265578a2513e61bfc4f74a258b4e0e4a4aac3a1095a255477289d90e0627ba4aac92113b21bec38389f681bb0af42a980dd13e61bfc4f7882d934a1fee1ce87338b5a0f0206ec0630aa6248465e80dd0d5f1adc50040dd8aa6018c15e892103e2176437f895901ba0ca448b42bd83c6018c2a983a1057a1abc2ae83930cca292a357c0a30bb2078c1568991095a12bc4c1897d0d5e236450d87fa8d5f078c4c381e30bb2028c1568991095e25f425689830ff60af40f182ad1322176405184ad13061abc4a381a500c6197436786a51666257a357c1e300c6154c33490770d9e263434f86f713290af60f180630aa61abc15e89908d5f1abc05185d903c612b4257898312fa078c018801d0e6611944c68e2122491cce0f187330ff711944c647338b5a25ea357c0a30bb2078c031855307421abc25686650d9e260c2ab869f132a1bdc2d1898c8d5f078c4c882ad80c60af42a940a383c6018c051882d0da626420f6c15912fd028e031855303da028a0acc39f073a2bea051c0630da6028c2ec81e30aa6056442382ad026215164aa89e303061abc43442ad833e280417483a1073a06ec0df8e55052625644f98aad0caa162429185450ff61ccc1568373013a362c21c84291381211e0318cbd046a245a28dc55314021be450481e3074200c400e839f039a07243368e1f152a25da0acc06302b20b061f9891682b3154c50086f9141225544f1802507b60374149815906d6181c0ef8d1b010209ba0acc55301ba0a4c50086f9141225544f1802507b628940ac81791bfa233413e884682b3254c38888cd09aa146a06ec55314021be4504895513c6018c35788690306254c1608a250e2223341b680dd09aa0562160c2890581254e01283db010237f43038d1a8d5f03b41bb40bd817a0ddc149824a81471abc54490771512254c4ac8063124227cc47881a501460c0c3498ab58b5a26b2051c39f014629263308436814721a400e802f13822924051492187422482544c06307422a24550c65f0b46155a545ce1f15152a26018801d1e3e073c4a9c4d71359248632f855c8d5f018c36945d98d5e1762416c06303da154a388c16500f230b2357c1e3110e154c34686af11461be4455867f0d3e0a8c4f687890cd2220c18a887e8d5f078c443868d00c6154c35788970df61c1c45546af83c6221c3468719109e129444783e307a60e7c1ce912f058e114c22e88928d1b154c1f183d3003a0e7c01788a709721bfc45185f11e3e1984324c0c70875176603185530da607b445345d78cce0e7c21d4575806200743328aa087e70fcc65e4377803a009403442cd803a0094035426d9546147a0f1c1e304da0e3a160c6070c4909b601283db051e37f42bf4239852a0e3a0f1c1e300c609b417e859904720a5438890e90846189211cc1e304da16b433e82a3003a08e41bd8e188473018c0f1826d0b5e00c400e8fd50b320bf411c871121d20b3447a8423105909b616080630aa60ddc166806f051e0d745cc90e905e2418c11c891312121bdc136860712350dde16081e300c6154c00e80250af60a5c309837b1632244c1368377121109b637b86fd123609b448b42c1852a018c12341eb89aa281a0f1c0630aa632f40f582951632078c17e8e530d6e245a0f1c1eb052a018c58c8cbb03c6244c55e82c1123615261d0839d16510b0603181e303d60a5458c88d10aa60e8437889171976163c544890c83c70e841ce81e315c20a5c31042bd8d6e32f20f5c39d003a00942bd82cd17324232031c06303d60a2e0f885428407080c14589e70de2278a145c6f70dfa2822101ca01140a1bcc4ef406f804a0f6c2eb406380c60af4305828b156a154c03782f1071643a41b082cd105a15d2037c28b00c60a8c101806f07ca0f8c1cf82d506c20d6c357854880df080c2d281eb03e22ad4145801d004a0e2c17d806e840707ac0f8868d0c162ad41458b2704060b0481082cc858309ac4168933123a06946c1808d1a2d018e30582a30516080c0f581f1156a154c1f183d300560f6c2f285dd05821db40d08c171b06361c2ec838f164e36142808025045a094448488f502fe0d7403142bd8c160a2c1018ab505fa0af42f290e9059a20b411688f4857b0a2c17e81eb03e2007401882a30cfa19244f691390cc6196c3058ab5071643a41ad82cd105a24cc48e82bd124119261458ab505fa0f941f187110c920e2a2a1c01d068700941ce908c858300c400e8e0085170b04101828b045a2402145cab504820b0410181eb051609ec492428b92220b041a181c5130e07ac145819f0b92150c4c487fb0ee63c7c4c682ed1fad24461d0839d0c0636fa1a1c1eb03e200c400e83430bc2073a1a1cab504810af60d28b3284072ad465041fd84060af40fe41a1868606840d1895286ef061c03442c185162ad42a9836f05820ddc6c68911149716942d18aaa922307ac0f8801d006224440e7819f06ee0b0414582e50b92080c3b58f1f0fd62cdc2a189f292230ddc55a85530582))))) (q (q (q (ReplayFast.packedGroup 6 0x416a16fc39f104509e60fd85530db209e416f85b115f10b7e2a981fb0db215cc57c42798a8623c40fd8a0112b2195417180871322154c36c858704f227cc0d28af90b3627ec2918fd70ed21dac3fe87eb0fee204c2a0893d0bde1724147862484f307ec2a986d90b4a2be20fdc2631cb226b428d882d04c639642a986f303f6267c172899883f7154c379826305fa19dc1cf839d133e1f4c2c385990b5e269c46d81d91e3e252414d82df034a07ec4cd845320ce14ac069885b117a0b841ac878683f7069416f81d90aa61bcc4cf82790ee611740fd885b04e204e213cc8050fee28dc4934263810e06f63fd897a810f154c04386d90dea2484494408786de154c0438a0904c6280419989f3037a161c2c48549155906f60438a090aa6098c368836f14020ba419989f3155605644e8839f073a151430381bd15d620143b9846308b60f0443489c10b62208c5578959034a09e22a2c0871412154c13186d1140205644e8839f1efe25dc231845b10d22704411831512b106f62f786070c022bac55681db03790cce1b782630666106226bc01d004a01b2260c5970a911066555855286670e7442a42638a36098a172c01d073e00bc2f886610eae151417b864884c7021c55a80871412098c4fd8825135a135c4ac89f30062007447881cf0981098e2cc854883d716b44e440878aa61c0404381eb163a3624354831b12d107ae0438333166e168c28d87fb122226bc0ac8d890c621a543548dff1cc6236c4cc89a510b6266c4b189a705ca076432c80d70cf6106414e83472029021e1998b37010e16142d185d503d61fec4d741eb82b207ac68d820d0d2a1fec28d85ef11b626644d2899b12c6180432c8419053a098c4d345d589ae26bc10686311cc516162a987010b09021e59b85530e02021c2c2cb1d12a21a342ea89d90a37161428d468d8b5a267a2eac52f11ca00c400e88250a92073c4a784c113b5168e1cf86610a8a1a3421b451b9c9e168c573408786662cdc3fd888b166e1fec28d80868b0b178406e4545873e129c5244087804a0f6c04389270e2222f228dcb370ff6009400e818300d510ee1d0839d134e395446d43d984362baa18fc08104d50c460ea855307420e742c28aad03b607645758aaf06d62fca106c36d0dd5028e337843c80c7018c05181c5989a047c6324063838a018c0518117003a00bc06785f1018d078e330843a838b3c7c031c0a300c6078c10681e3038a0c7c188851b053e19a4563431f83c6154c37f81e30146018c4f641e38146045c03181e3144e078c4c681c505462b1c33485448623211c2a241c58146078c2a9831f131a26543788991038a0c442ea83d88623078c18f81c5128e26342a989950de226444aa80a3022e007401784a5019e0c420e2c55303c60c7c4c689950de2264442381c4863f154c05180630fd2028c10680638146045c0f180630aa60074017878912aa0c7c49486a5017a1b34067851b05790c7e2a981e30f122554051811700c60074017898d132a1bc44c886a5017a1b344a380cf063d25564aa8eba93db0c644bb492995d21bfc37c8a08838b078c2a9829f0cd22b1c4ca86f71306028c1cf839d07b224a40e284a50a2621644be844f08ba25fa423c063017a028c0f185530da60a7c3348ac7005e045c00e8847132a1bdc4c184a513da0322501c5b91d6a3a524f6c0fd18f6046c6324847853e19a456387e98df20c644bc45458146045c0f18553003a00bc1ce8545019e031c33385c50baa12942ec89550cdb19fc34f8643854627b22ecc97f08be260a2eac0a3022e007401780cf0aff199c1cf84368a8b078c031851b128e0c7e36983118aa6078c0518545132a1bdc4c184a512fa029418f895f1e361a9401283db1a720c4408d88bb010e34f467e8513028a351a2a2c31f0f12257a28dc553073e1be428d86670875146e03186d30146045c2a983e307a612cc28d837506560c6469e895b1286144c503451b87221e2418c8943014a25921c8c9c3014a256a15ec32b12ad083618c8972838b19a47b540bd8cd2280a051c1e300c6154c018801d0bb2028c15e80bd0c8607141c8851b095a255433f869f054627b4719857503a20834123451b806200745768a4b039d0e460e28643057a018c1d083910aae199428d8957065a280228dc0630aa6190c0f183910742155c3328cbd057a1b44704852f017a0e7437f86f9108e27045048229037e15242ea8aaf12a62ab4405858d0f5e3674693845b1a510e4605e801d038a00c40e781d100c60a4c31441c580c6154c65e86b703890ab61d08ef6838b0ab42a9864303c6018c2ec80a3057a1abc5508aaf017a280428d81c513e6163c65d42ad9542154c15e864300c6176405186af017a00c400e8a8b0cda0734156854507221fa42bf4aa180c6154c32185d901460af43578cbd017a07040dd88470dfe27bc2e589129517176405e802513c23be2321c0bd00c600c400e89510583447406ec3a1154102f606e907701ba0af405185d900c6154c32186ff0d5e02f416046af8d5e154a321c0dd057a028c2ec80630aa6190c357c4ad0cd238ec4aa46438aa6018c3578cbc81bb018c2a98643157a32f4357864301ba14bc55e85d90146154c15e86d1094e19c41d0839f0dfe1be44ac8a8b14112af62a982bd0c86176405184ad095e2a54381895712aa) (q (ReplayFast.packedGroup 6 0xc400e81cf05ee198c0e3861d0d1d071e0298a010062034c00e9079039d034e0298a010742197c06981c7148e155c30d8ac2838f034c0298a01004a16a46e840d380a6280432f83a1003a00942ad85a900d9014e47882cf00a6034c49e81d70dde09c41d0839d0c2a186c30e83cb0aae0e4c4fd864d033e16340e3885681a7014c1678031003a186c144861d055a07241c94053810e264414780871322038450483610cfe0b3c47882ed0cea09c41d08031004a24f403081d71efe1ba44bb8631053a0d3c1f082950982067c83181ef13f62ecc2c680d31baa014a167c2cf127a0c0c043806101c226445048f7f0a550c0e47882cf127a075c4f9858f06050b3e47882cf03b224444fd42cf93e623c42c782cf06071bbc46388370ede0bb41388200859f021c1478990854b0a9442241eb859e07aa177c36106650b96389895285c7119442e4059812e0162170c22d1f910afe1cc863685370cc4467406f81e201ba02fc6f300bd036e06d84a884f31c8484142638cba1a9a130c41d09b1085e1b0821680ab1ac402a4239846625720e9c23103a5083611a9130840737347d441af807606ba0f5c2c7089905fe08e84fe81471444370406f8072275a030c055010e264414b86130a8501562a9801d004a0e7403780a302fe01541018a3f041a0bec73880610c264232030c0a30aa605fc02a820300de083417d83df00c23dfc0f586fd01b325a406c890883d7154c0bf8055014601bc101820d05f639c4170897280c3028c037823880ab028c037820d05f6147c03082951ce201541af8aa280c3028c037820d05f607ac1ce841710aa0384030901713ee246c2e58898841b07ac0fdc01d004a0e7482d83c083d705fc051806f0aa6135c51f8af883430a3c1c7417f81460bf403780e1071a0d841ad8f1f12b60c844bc4159834223a446a81a711a1036610d892e81ab075c0ec89348147098c2a9808700de263437e89830a3e021c2a9898d0dfa260c051894705c60a6c070899509a213544bf88bb15320364043898d0cea154c070899507420e7c3548e1f1efe36242f7860115d62ab41aa81db057e200c7e6845b130e19ac4be40a381c2021c4ca855307420e7c78f898d0dfa260c05180d51c3e289a06ac08700de3c7c4c685530dfa260c05183e307a619bc56740a3810e03844ca80a312fa26340ac858081470e7c06284a7014501be043806f01aa05fc4c181eb03db0c0c4bd85ad0d2507ae42c81eb08ce25f20f5c1eb12f505fe070808701aa2654037815912fe07b4172897d030605fa0f6c0d5010e01bc172897d07c60f4c00e802f110e12e424a8f1f128e033c0528c5282ff117442c40d580de03841f183d301aa0b940c284b9030a00bc00e818701922ac426488ab10fe1e24190888281ab01bc07080d505960d841ad833312f2198c190895a81ab035403782fd0715035603782fd01c20f8c1e98031003a00bc28d8295052e1a4406a817f0eae0334258813282ff07b43c4891b067622aa06ac29506f606040fd406f8aa609e437e806f01aa0dec14a817f030a07ee47681ed83da21dc19388fc83db0cec192888282ff080c4848789064a25a206ac06f0aa609e437e867501c2021c1d08025132a260c0bf885905de07b44af829d01aa27141b684d5041a17bc30386010c26183c130815b0c622bac556855701a60d3c0ed8987057e200c7e640d5810e09e42a986fd130605fc42c81ed12be0a7417780e1132a01bc1388675117603541a881fb06220d4406a829d05de09c433a82bf0ede0ce446c8293051a0f64480433985de1a1c10041fb8bde181c3008aeb155a01e480441ed81c2021c4ca8a0709a2118c4bf417f8aa609e437e8087130603844ca81830f1205fa037c0e1010e01bc4ca8789010e01bc2a982790dfa260c070899502fe060c42c846303d905fe0438a2680df154c13c86fd004a0f6c19c81fb00de080c44b8177118a020471e8969125e01e4448827b1c9a2392037c67501c205fc0c2818710de22ac441884f06a21524037829d05de03542f7860110f6227c03c81db0f261e0c402827704f63f3443b88731136169c2f08a0e83f703842cb818503f622aa2cbc5530f12080a19cce27067116161ad891486730384193897906c2245419c89428a93061c00e8025134101be1b0806f030e0074012860704de077c0344545820e01e4615427981c2021c4c68a0506c209e4178838b010e263413c82f1053e038450283610cfe00742a28181052e3ac22a2c0e1140a228c3c4832712e509e6043898d12ae1514043898d01c228141b0801d004a39346da838a83f70d846e240e1810e154c36c81fb04060384378898d04f2255c2a481850672228a2a4c5530de2255c1c78545852a0cdc48943e79226086c4b942e1852a0a3c560891284f307ec043855301c21bc44c686d904060bc413c83df1096154c378897312720e3c14a821b122509e62a986f1030a228c1938e2712e503862a981fb0db2080c04383e307a60074017899104f20b8407083e7030a12e4453854181922ac21f3c55303f61b641018087132209e417883df127a0f9c78187a706b614ae14a89770436245a1f3c55303f61b6410182e107c60f4c56740e187c60f6c0c3801b01c2147a170c279003a009416f82e10ae601aa199c3e507c60b541ad83e685c309e416f801d004a) (ReplayFast.packedGroup 6 0xdda02ac28302e2359a029c055003a0094036839d0e66015400e802500da0e7442a805f00aa0074012806920ce273c47780d501c2021c018839f13de162c029819f039e208c0ea89bf03fa11643b489df0ffa210c39487130ade263450284450d39014e06a852300aa017c477858b01c2195c00e802500d2419c4e7867900da021c0c1805303f207fc0d181e283ff0e746c081fd1afe30543b984430d6618b20fcc05500be23bc00e802500da021c0c1805304fe078e125891283ab0154029827b050624e44c6835d059e25d206ac05f00aa0074012806d010e090c0c18053006223ac4fc8725060616b44c489eb20f20a0c0fc81cf0769017e02a801d004a01b4043824300d2419c07086ef0c9e035402f81d503fe078a121c39d0b360f020ffc2ed03b21634293820083c7276c22f89ca83ab035402a801d004a01a483381d480bf035402a801d004a01a4833805f03ab238422f88e483070e7430b83c080bf0a0c17680d501c2193c04386ef00aa0074012806900da014c0ea83110b0e166c2d28857106e1dbc13f827b00be276c4ec81831fae06941ae819f05b6253a02fc0870dde038432783110b0e215c41b876f00aa0074012806d0b4a166c30b80d503aa0bb4029827b00be07640ff819f03c6091448641e3833e021c38a868501c21bbc02981a50486091c47c405f81c2021c02f893483ab035402a801d004a01a483385d882cb117c4bf40d581c2193c02a801d004a01a483380870dde01b41ce84e90e521c4c42a83c10b0e185c308859b01aa05941768857106e1dbc141897f130e26247eb81a5128e0b7c22d897c82cb038432780870dde0154029839511d6238446c88f304fa0ba434b834d11a61a2441888430d3a1b7413584c50fea32f44f8833881ab038404386ef00aa035446c88f3069a0a740b288ad06360c3446b40d581c2193c04386ef00a60bb442b88370ede08040ea80d481c3021c3778055003a0094036839d11e203843918729140226441e0885505da0a0c2c3859b064e0ab2070c055003a0094034839f13c6038407e906713a2117c22c8a0103c62702070c9e300aa021c00e802500d203843878a0120ce117c4e840e193c603844c8817100aa23c4141805307c60f6c50482b301d213746b440e180aa0074012806900a60bec070838913c6021c38a8a0905660154478805307c600941ed835d0efe0d7c49e84e3119a09ec03c8d2081c3278c043871514120acc02a801d004a01a41f183d307b605ec0c084e3114e12dc57e408780aa0074012806900a6021c17d80e0867319e41ce8d9b183a15a42238734830724bc394892480bf1bbc48889890e2a1c944fe89f90c9e215c418884300be23240c18353061a25ba0c1c4bd097e060c4e542b3897a130c25f88cd03062742121c2431212244c48d88c71062210c02f82b3116107e619c81f919790ce629d853f1b310ace1af801d005e0bc470e82b3071236b433780f701910cce4be8169111d038674780e0859f0074012806901f6006a06ac2cf01a90c9e41b89fb0ede24da192c1871bb90c7e0778ca08623007402a83428607197c00e802500da01a42d4855e859f00941ed82ce85ef0dac6e742e3974603bc6118c27004a0f6c04080ef1c2e363c8268da082df022463f405582de01544d642cd930624bc38888c483b726c40ed846908ce277a0edc86305c6219a0aac1db02aa271c23589ce83b7218c433845f10bd03a61f1839f07b60e74227845301d2138a0c1c39f073a03a422b415588c611844ef405582aa0e741e081db05ee1b6402a8053003a0094166867d0e5601ac0608e5b0a2e060c17fcab111150bbe35e8dfc859b0a8c17b81f100a600941ed843b05de17bc2f98927059a0da418f42ef803a009403582f703b6014c1d0839d1caa05544bd86d907ca0f6c17f82ef06061824657430385fe2f44196894903760cc448142ef850209f4481892717a206ec57b41db82de0074012805300d60a8c1ed81db1cae02040bd80c106d1076e0b7801d004a014c0aa82f70db20be403583a1073a39540f883e507b6182431183251bbe015439487250d2e1bbc151843b1356249c0ed85f3060621244008fcd134a0c442aa82ee864b05bc17c80550e520b44188c053003a009403583e307a60e244d48e5b111612dc55843038be60d5a17bc155073a0bdc1e089ae85ef05541ce83c100aa1c4c387801d004a01ac1ce89ab133e11944cc85c5154905be0aa857282db0bdc0b6816f13050bde42c817110c5055618180550c2e16c402982f702aa015430b80251ba2092a17bc30300aa185c02982f6860716c44d64155804a2e8c6e8815512050bde01283db1bfa1dfc75f861101de018a167c63b04d50ab650089d313e50a7617483790f3e20cc344864f0ca227ca0ebce4106f1018631d8dfc80a7014c14b80870c3a014c1058053052e021c30d861500c2326465d803b19e226f485b8cee810f021c02a899081c301540708a0880c3014c14982970ae601840eb8a250c3610620ebc3e507a6075a030c3e507a601840ebc5ed17aa26920e3cda90416447a069ca0513aa116c4e140538a86014c30e805480c30e84571405387420e7447880d313e6071c0eb80531932162c4fd857d0c2a0182029c1d701a627cc0298a0111e2069483c895883af014c50085ad09ad071e06980531402))) (q (q (ReplayFast.packedGroup 6 0x2820c1c31512d1059e02f898d02e2277a074c1db014326c483380a0819f014c334865d0cce018c00e802f026a03344d89067014202964ef8459139d02862328abe80c7014c03180a10cce19740ed40a1819e017c031816d0322304c0298ac70142213c074846111250286050805f00c605b40c88c1300a603041d0839f0149033e050805f00c605b40c88c1300a60e841cf8897145602960b3864a8143017c031816d0322014c2a980a1130602940838a1b11ca0a0c63c40a5912e017c0c8801d005e3cf451840a18aa6017c031819102da014c00e802f014204bc06480cf0cba19a40528954819f1bec6098053020e2b1c26488ab13860e4406740a180be018c0c8816d00a615fc42c8887003a00bc064897d0926028469f40cf892634fa052c01d005e033c3818fc1137e228c4ab89390926029413e8d4482d719442c4868881b3017c029855301b239ac029410780be014c06cc66d12a901fe33e867f12a9018e029806301fa419c2bf8ab11126223c22c889680c7018c033805f00a62044443889710e60a0c0b880551ac615fc542406380620074012802f00c6204403f406380620074012802f01fa2ac403f405f80a60f941e983a10062007401583db00be03640c182d305aa0b2c1af816b020e090412385eb19fe018c0c5801b039e03f403382fe80c700ac1d083e503060b5416583db07a6014c02f80d9020e091c67f8063068a061a083c02501b200740298107068a07ec03541878afe00740178541111d041e0c1816b06b60d7c01283db0efe036402f806300a60e7c0c581070cce1fe20b5c05f07c6060c1ad836106be0f6c16182d105960b5416980d900a60e7c1ce838f0e42090c35f84e305c6115c11a88fd10ee2b2c484816b1a9d041e44788bf12ca24142a281071256318c72b827f11bd060e06c801d00a600940c18721064a39f41c5418381b20074012887901b2018c0298183136a061c4e181fd0e3e0e2a0fec38505fa154c37b89be830f017c0c1886500c6223c06c8053004a1c347dc838b1f56085c1c141838306061c0fe4217803a00bc766418780a6007402f8025005e0e7407e80c700d21db410883c08307175c02941678d82204206cc0530e3e014c15181670cce2b1c14a828f102e036448d893f043625e206cc0d900a6154c37b82eb00a60a541478817030503660298295051e205c0c380d883ff014c0d0c39f0c8d061e029839f0c8e059e0298295051e205c0318965120a086c495412f8afe014a02fc053003a0e7c01781a1025e0a8c02f84ad04f207fc1228f03202621c4066405f825e0a8c02f81a100a6018c00e8025136a12bc0f186d3048a39f41c6412f80be014c031839f0e42061c4da405f8342014c02f871f071d017e10b805303420a8c097824502ce017c1c6424587ca0f4c1d0802b07b60b5467f8130825f04bc029806304c609141be83610da612bc4e1426382ce017a122c12f0342014c031839f071a1c340c389c2825f014c1cf818700a6018c10b812f0aa5085e38f805282cf13a40d0805300c6078c1228217138613a41f183db130a404c27188bf06b6059c2618d4f12c90916386901683c702fc0f1424385aa0b2c35f8246842f1c6c4d841a18342014a0f1c66701c106860c08185073e0bac0ed81878cce12bc21b412f8dee0bac4df40e1873e12bc21e406381c207c400e802500c6014c09781599f7601a2097c05300c63914212801d005e0324082c0f90035018e08280e1084a014c0978865030e1c7c031843103e200c400e8158830f061c00e8425005e04bc06780530e3e06841f541599c8607240ac8c94830f061c082801d01c207c41cf8025073a01b403480fb1cb2114c55f89de830f014c38f801d084a04bc082886501c207c41f1839f004a0f6c1ce806902f603ec22984df1b6104be0c381e3030204ba0f1c0e103e20dda0c3c0530e3e00740178425019a060417d805301c226141c6838f06c22a8c14a8159003a03840f88031073a07246308c9118ee039c64b410580a604140c284ad026104162128053003a00bc0828e4503c60324169801a820b007407081f1084a009401780cf00d2014c39082fb030e04120acc1f1006200740e483a102b219942ee855c83ff014c0c284ad0269078e7228721003a00bc7818df1030e03220eac46910d6116c83389d4834708c464e418387ce24e2070c18301c21bbc02983a1073a395414b8a1b03aa27e40d1821703fe28144d585b10c4217944898a39127217cc13b8cae83ab060c1d0839d1caa03843778ae100a603840c181e3052e1bbc21281d503ff169c2ee862083ab0a8c0298ac714360a5c17c86ef00620074017838b03aa0b4c0fc81d1003638dc06487a703b507f60128e5a83f338d402941e380a60a5c2128031003a19943348e4d03aa38d40e841d5852e1bbc17c83db004a43a46fe8b27071e007410c905b0b62061c07e8181135e219437b8383112d068e1d0839d1caa2b820c1c05307420e7c0d188f30cfe1a7c0ea88e50546192c32e818283ab068c479836101c21bbc00e802500d2061c80941a381c21bbc02981a311ca075447786d903c6061c234885083c7007401281a100d238c413641a1804a0f6c0d08dfc83ab1fec46d41a38dee23bc52a82628307119447740e180a61c7c2a940d5a00e2f62043c02507b63afc6fe405f85f2) (ReplayFast.packedGroup 6 0x16c41518ac70aea19a42cd802500623f040f782e50cfe0074017905b02c2017c3888dcf06ce0ae43cd407f805600bc029839d07820074012905b02c2166c2d8858700c6154c02f89bf11be26ec19982e90df20a0c0ec89c3040202ec7e08771117e24ac3a180790121018e02f802b037a2634029801d004a01fc82d906712fe116c031407f8ae6017c4bd4063834225f202ac1ff005500be029871d0057017c029802b005e154c38b898d00be00ac017855300a6015436086c713060e841cf82a30c961a0c0b2402f80be00ac02982a3019e25544c68ac70cce03a2015c05500be014c1f283e307a60e841cf802b07b600bc377807f054633fc03184b30cce2b1c32589550d4a3c7c3cd8087048d018e01583a107ca015402f802f00fe0f6c1e98053054633fc3778031003a018c04f80a10d5e255434f8e33210102860298031003a009450d80dd039e3eec82d8824813f018c01583a107ca015402f802f00fe0f6c1e98053054633fc377839f0496027c06c89b90cba1c1c3258aa70d4a0312031c02b07420f9402a805f005e01fc1ed83d300a60a8c67f86ef00c6027c043895501420a4c08389b90f121c0c4b440a180a63f0402f9146810f00ac1d083e500aa017c017807f07b60f4c0298375054633fc1cf865d0e0e192c55386a5062a2a24043409fa0ee1aba031c02b07420f9402a805f005e01fc1ed83d300a60a8c67f86ef006200740318575158e0b044aa406380560e841f2805500be00bc03f83db07a6014c1518cff0dde00c400e829314360354357866503a100be02a805307420e7c2a986c70d82018c151864b005e12bc33e8683013e0284195894d08be255a050c8a308be224a04fc94f0656225a017c553005e19f434180a1014a26c2017c02f013e1a0c7fb409f80a6015436086c70c8500be031805500a61b1c00e839f005e12bc324406380a6015436086c707420e7c14f864b0d060b2433e906b02aa0f8c1e98fbb1c95015602a805300c6027c32e812f01c2154a097c1f100be014c37789551f82390c14c409f80c60a8c02a8053158e038404f805f0aa61a2c4aa40e18c3a0a2a031c2a300aa017c029801d004a0e740318ac701aa236436785530c3a423206ac2a300a62b1c02f83a1073a0a4c1468a1b1caa255421185530c3618742ab820b01aa243448988f5121e246c2c485f3038e36f206ac42307e6284c4fb89eb126617cc6788cf50a8e3272031c05500be014c1d08031003a0e74332865d0cd2018c4c388d9128e0a4c72a890103a226240d3878b1932187404fc6190da5018e02986690cba199c031809f129611944ab409f81aa027c0298669003a199c0178ea8813f014c333801d005e19a406a80cd00c605c432e866500aa017c018802507b603840c88293051a07446fe81070e06154c30d83eb0326027a070c32b10e5035603180530cba199c02a80d511de119446f40d580a619a432e86670526028408340c5865223f2031c05f00a6260c03180c502da05a444b83651f7625a44a7805f062a260a062c05500a603144a780870cce197454a408780be260c151805307420e7c56389e7069a021c32586a503050316151805500be014c3348ac7018a186c30c8553104a2552062c0530cd2017c4c180550da60a8c56389e7069a09c41d0839d0dde185430e87170aae15f44ef89d902ce276a043c98304e20e84340867d00fe276c4ef855305d2186c30e83790aae1e7c4ec883302d5018e02f805500a600941ed808100c6021c78d82cc810f014c352805f130623141ed8025010200c400e818d031e3eec4a7832912120a4c1448e430bca27d40e7892f0c3a239c4ec406380c62044098889680c725a402f898300a606340c78fbb062a253a02ac1350aa60154031805307420e7438b8709010e07e406a8e55018a041c070857f03b503860f180a0818b057402f80530cd23eec1a580c5031e07041b2812f01c205644b9896d12de059e17481d702d5056618b875f042e244a097c34d068e25e2070c2810486244a06ac05300c60074012815900c604bc0998055003a00bc55440c5818a0382043c0531c6a04d42a98053074200740128167010e17742ab85a70b4a01b2043c2a3026a154c029801d004a0e740c386bf0c1a185c16a80d5010e42320c3c1350aa6059c02f890100aa018c0298031003a28bc36a895f0c7223dc0e681d104363eec492818f17a6077c6fd826682cf017c48080530062007433286690d8a261c4a381d1104e069c11d8c8c826b017c0298031003a1bbc06789550d3e38b47218fc11ca2074406c89871202251c49281a704ee323206cc0d90e06041e4ab8329122503664848329129d033e0298a1b00a61974377801d004a0364034405580be014c06781070dde0a8c563895500aa39ac0b6405580a61bbc02f82a3158e25540d28a1b026a1b3c28d816709fa01520b3c05313b2059c0c341a5943600c400e8e431fa9061e6b081a520ee253a0b3c27d05060c04469413580a6286c02f801d004a07b403441078aa6041c02982a30e2e059c0fd8e351225041e03180cf020e154c0c38c1300a607f41d0839f03f607e409a88fd0d4a03043254135826a014c3b08fbb018a090e429821788d224120fec0530aa6017c0fd8e35120107ee63c8bcd0d7e08ec3e241078d0a041a0c3c05300c6017c0b681e30d0a)) (q (ReplayFast.packedGroup 6 0x70c2898fad13390c963078e5f0af60c940468c2b064f048c00143258c1e15ec122ce5f18c6095c001c479084e13ec0698003092d08de11681230682442c3ca421f88ee04ac7f44053994a0c9465a4009864e00242098e97026e3974476860b0756014c06ec3c120e1014e1208413009637f4126805305c603746478c611d7a00e408f8307045a3254527821f07de0cfc12240dd846e065406e81c5023e0ca206ec237032a037463283299f0231ba171cc4d05c6315a029cc8d195632840298c4a864f011c004c60f0011029e0578467014d014e29d82a9046241ba004c60b064e15ec1fa8329187a30bc61881f50a4a14ec11b87ad0f4a38147c087310f5e1f2c004859500a60eba194c60b064e15ec19483f5011a3234655803b1e261e9470287af0f9634a41958e5f1f660cbe3068cb08657182c1d583c11636396c00f81c286530c9c3058329187a30bc61881af18510ca61cc8045011a3234625801318c50c9e2bd860b194a0c96649831994ea33520d7c1f5046e0aa40d740d981b2318a067c237055200dc06740dd8456037218ac47909f6109c0918fe8862330c461b808f00bd087601d8164802700dc0ca83070462087404a801281b3095c06c43039bca3fba180c40519510bfe01e913a85fb0c1c634416f82de329217ccdcf00e5000e3ec800313fd069e6348be917da0eac2df83ef034e3a9c0968eb9086a10cc45c88ed0d860c1c4b0864b0a960f02176c12318d10bae5f48bed1e7230dc7cb8cd285d334147158d2d0d0e34ba172cc4b189a0b8e53a8c4885bf08b461842db81fa3f92030c04b00c10b5621a8f68859f109c29b83a283ff07fc32542cd886604b475242cb823e0c1c6e140a38386144c79d8eb9014630ac47682bd060e141c4b342c998762fd479c42c197b23ce461842bf987e300479c42bd9886303479c42b997e22fbc79c8c38856711e43e042ad823e30aa14fc50719c9006600c8fea8403170c100429da17e315214bc56718950a3e2de8814851730cc79d8cb88507011c6204281825a0a94533427f884e347a13cc4810f39052e0a590e484db39dc74a42638b72092e11987f0848b16fc25181c6832715940c942438aca041a009c013079a40e2101c2030f8d087608f8095032a0c1c39687511b85085e091910a841b0f541e886e7029e139a0ffc40f03fd080624681868177048c05d41ff891a171c0c341fd8d7617340f041fb8a1a13e467641f984a22c220f7c37106ea32c20f6c4850822061a0e9c03703a507a64108edc83c7012c17741e18d763a620efc1290a09017e02f8c7c836f03b48364107808a041a00ec01d036d076e00e85da83b3007477941d7803a07a20eac01d03c1071e00e8b6a8387007449841bd803a3d720d8c01d1e5106b600e8e7a8353007435041a7803a3eda0d2c01d1fa1068600e843e830f00741f640b3803a02ca0b5c01d036100ce00e8032814b16e47418eab0fe1017e0528c7b00be05ac11a85b90c2632140c1cddb1be600144058df500c608920b5c05f18f617243fa8c2d191205ac5ac8c8482d7187410e8c8a80bf172402f40a5814a31ea05fc77f02ae0202052c0a5190e02fc0b58047185a011430c8ab31909041e12a85bd07fd02fe05f803f179a1fb40b38183188e061c0834193845a09442de83b0830f0fbc62381c30ace1b242668c82820f320441c8c5e817f02fc3078047185a18646428c89208a1ecc3e590970c362a7205fc03f179a1fb463c810702ce02fc6448183972a182c1e040bf87ea061c3be87770f9e206484e818300960fbc77c90971752322c64186c9177a02fc6af418785c2317a083cc79179a1fb40b38075009608b40c38c890826020c3bf8081020e04dc62f881102620c1c4034187845a320462f88110175060e2b28c8482e33fbc3d6877d02db08c47464169a06a2cd2052cc7b014a321c63b816902d7183c6444169808e30b40228f210c3232120b2c4271fc2410a052cc770462059c63d80a518f206540b281690c1632220b4ca7b0efa1f3c84b8617153d059e63c808d185905967c08c8482c33eb420a41598dbe13943e7904282ab093c856413588f2003c86b412f8fb229aa083c01d00963e647bb40e98d5a0c4a070c00f2169037601b82a90351036623c80d281ab00ec2f440d3884e13ec7f340cf823e06a2062c7c90eee29ea05ec74500fd02ee2de8479060e0f0c15f40b1846206b2055c4851f5d02960778d7281431aec2e883c52175027e08d820c810f021c6c5842d1a89021e21384291a8501fe05880030155018e1838c5e80bf31fc63d8c79011a1fd46164055803a0dac0f4405388be1052018c03b189100be1638ec080573e2c70390a6804b0d642639084803b00ac01780530ff60074012871900d500be02a803113560154031802f0aa61be402f81d51385017e02a8031054600bc0158053158e3efc4cc845b133500c6015802f00a60e741e0801d004a416c0b0906700c6154c03f803100be034c37c88a306320cbc4b98b130179017e015802f00a60e741e0801d004a416c0b080630aa6027c37c81d48063017c0188086813f0af4451408780a60a8c5638669005602ec017839d07820074012905b02c2018c437832b1169017e02982a3158e19a47e0802b005e0e741e0801d004a416c0b08063123a0cac43d403180c6014c1ce802b0782) (ReplayFast.packedGroup 6 0xa6c2c48b9a83ff01441958e5b02f218342fe8123012e034c02080fd0b7e183c16c83090546066c20585e703fe2f4c12b8e4d02ee0d6c30485a1028e36c417f881d017205ac46088c300f20b2212bc18f061a053c6d8830083ff01040c285190dce07fc05c8a1f02d60c4c4c0894106761d320ffc0cd0ce23b0c01381fe838f08b4658412382f2034c020832b01fa16fc30782d90612183450b802d03a217942fe81c705da397c12b8123011a30aa0e3c003067a336c6348c37194a071c2a6433d8676397c35c868715890cee19e8cb086731474188c8950e4e2b120bcc3330655025e069832b01fa16fc30782d90c1a0a8c04b88ed0666083c084838b1ef2287c0bc818f02920c420bcc17900b21462199c05110810cbe24686e48223102c300811086570cbc195860f066620bc0b743358d0618f2199c0d3055e0144041816e86570cac197c60f00a2102c3bf816e865716fc30780d305b204c404b42d98816426416c40838546102c78c80830c0640a2194ccb119b6023415e432596ca0c745b940038af6000c66a43119b62290c18040038622365c0018d588633093c3154311811a30f2184ca0b1e710c061808b2d17010c06180832d06422dc2180cb5d06362d8217fcb4516a20c845a1416f82de059e0b382ef811e124204bc2ef040a083c18485bb00a2010404b42ef808215ac0e7802d0332031c7ed8f5081d712ec5398a79063629c204bc097089603e483a80ea85db0bb46684237866a297c46e8a4e84070534588829b16ce0c745ba415795b22b3419b8ad2829b0dbc7708b10828f053c37384e0822b0c1c12088ed15bd01ee08a8007800e01ea088c4db0779037e3ee8c6281a7034c64980df1f8e034c08881470632034c65a4147808e329206fc0d30012330a069c11102ae034c03a8fc70096104c06f40d381a604440a38c8f192a318484f8f3b192e1d8c3e487db0299055e00480d31921051e0238c8c81bf3a5c6fe879704c20c02069c2ef1f8e0444023807501a605740a380df038602d484d85250f5637bc047883d18c5037e0a380d302220bbc7e38047213617241508525011e1e946e6815d21323f1c02580470826318c65489e91896020c040877f007a037c0ab414781a6044406cc08f05fd034e1778fc70222011c0698f3b190a08dc63d40d385de3f1c08880470406034c06c8237190903667e3804b008e104c03a8e971bfa051c06c8a750622337a06cccab1952149470287cb14ae0cba069cfc701b2123c01d8a7519ce31bc23f852901a5036601d804701b1080e1018c7b1f8e012c20980751d2e37f40a38cb706231e5c243845106033d347e983bc84070bfc63d84130456319403b828b04061d8a17fc04719410bbe00481111966011c651860b14ea332215cc08f194508de53a8c78834f33543438cda82230bfc17782b9060208dc7e381a70222324c0e18cd5186e31a429d813b02be40c40e18313060e08c447d88b70bd639bc7c489411ce602ac5224111846e324c0d382b9046e0bbc17f8fc715ca31a466981110ea238142924301846e334417f82ef046e324c634803b1f2905be0b78c3685ff08dc65a42ef834e08dc63f42eb8012014a172c23119210b2e0458c348573069c0048cc3186a022c02f41a7846e069c7e380511926335465a853b032a08c44db8de703e20aa44208c5084cf14ec2558a56846f08dc0d38fc7187a30bc619853b0a4a1eb4398860f0c1a30c462181f51dd508de0d3860f0c1a3f1c2bd8a1107f602346468cb1007644d47894219811a30ea0d3c0090c1e014e6618c35011a328a004c053034e104c004860b075600fc02381bd009603041334053846e086430580528433069c209804b0efe020411b80090756017c04785c90542020c03a860b195603046468ca10a4a1e946e682b90386318c654815713d20b1c625821905fd0ae600483ab00be08dc0478ca1191a182c65585250f4a37340d3804b0826020409b80b5057200f41728ef518c50ae600482370756182c0d3804b0182104c2e482a104cf0f0417740df80961dfc16380df04323ac211bc047034f00241d582370c1e069a11bc0090756017c045860f0621071e12781c6834f05bc18840a389de1492004c0090146069c0de8bed1e71069e0518009034e314461b82370c1e3294127803f0c160eac6348307023e02546e58cd303863ae400f88ed211a247c1028266834f00240518c37046e183c652824f008a100463481a719a60bac0a287b90e7a01ea11bc0a3186e183c652824f0a9a183466d821798d2071e1838236814700242e482a1014601dc2098f3b1d2e3ce409b860d042e0fbc0e384750b920a841fa82c9181a13dc20a87c70f86132a10bc4130b920a8479c860d009637f412680771e76011c2e482a105820b245e48c0d0572295c3e3822d042d028e2e482a100120eac19283ef060202341658ba50652028c7534329864a183c0048301011a0b2c16f8ba501fa04b401f80990c160eac61d844f0782273459142cb8602182c004808d064a183c2bd85c905420eac61582cb0592070c1e080a3085a265a165c5c9054211fc30682bd14ae1f243a782ca86030c943078c630652312c18081c31d7218345338e8107150c061808c3086530c943078c63023e15ec01c80951862011430583f507560f047f784050f4a1eac65487af0e8e)))) (q (q (q (ReplayFast.packedGroup 6 0x183c17580039f8e17242da85bf0816005c02883350006007436186cb01a6066c325848507de070c0138f5f094a007a02dcb2b00d100760018017038601d4307816f0006034c00b805120e6183475c851301a6183c0e180750a2a0e2c46580b6802f0a8c307840b00a20cd4069803f00060fbc0cd85bf003a005c36586c90d8633fc325838f004e00a42ee85e503a238dc07b812d0109005e00e860f002e18341c740178c1a034c01f840b00a20cd41848003003a183c1f785bf00b61e5c15a8e2720e61f4c1c590e905a60d84304806702721e9c03484b9085e109419181bb002e020c036831905d101b604682ad1749019e028907307160d7c1b0803f056a102c19a8309096e060403583b311820864669405b803a183c2058051066a034c01f800307de066c2df8489090e36dc81785ed0fa6016c09c849f200201a202dc0d3000600740cd840b00a20cd46db8489090e40bc01f87d30c1e41cc1c582d3010211441db835f21d20c3c34d8309096a062c337843500ce02dc19c806d00b6052417f807904f60b02040c487007e04b40c084a1013605e4338401d8c1e007403a816f0816014419a800301021b2c069819b0d86192c00e8029004e00fc2ee85e503a2073417982cd20d5021621980c88103183400e80750c1e034c00183ef0b7e021404085ed010e06ec04b80b78676336a04bc0d30a2a183c4c089230f122504744827d128a0c844c7408781a6000c1f7801d00ea0fa404280810052014401f81cf00d2242c06184b8810b183c0b74081803a178406985550d1600a430780510102070410180750f120c4c186836311da260432082d31962071c19d8451113a22bc6dc84c7120d0206839803f10823cb200ec60f0816014400e816f017e0b1c040401d80060fbc2df840b00a20cd4069819b19fe3ba42448487205e17b43068db7007e41cc349801d000603a430686710942127c21a80eb060201b60368c75023e3172036c50709e6334a02ec8250bfa072a02dcadb15b21bc456b401f8816112424584df1dd2137400f8110808300e4629403389da33b2001c0d30c1e000c2aa803f00a200cc02e860d0bc217740998ab100da41cc15b804107160d6c11b404181a61554028806d20e60adc0cd85df156204cc2ee85e10c1a0a8c20583350b7e010402d80670ae2107c05b405b82ee062402d851880db034c2ef85dd0bc21834028838f010a448c036804181a600fc0e4802900810216028803f00d201b6107806c80bb157c02885ab00d100ce02880d3007e000c02e8033020a0704034403380ba102c028833501a600fc00185550c1e066c2df860d0bc2177432d838f01fa0c2442090731cb6298c72b81b51c9a0e2c3d3860906b616840a38db1103a02e4019820d05fe09dc15a405d80a2034c01f80030c1e01740e081b900d221040ea807502dd017602880d3007e000c02e80850bbe177409880fd0082009c0668a1f0626080a042c1bf108204c202ec05101a6000c2aa860f0bc2288c02e806d810205ba02ec0d3007e03f453140419e8a03a41014003808204cc069860f00a200fc306804100da025c0d4906b056e0204042863502de000c0d9803301b6026c16980e307160622001c16f01a606a415b866f0c6241ac264803f00d203ec00d8ab1062601740c2800314660a1c04386030281025e069806d0c1e014401f860d0082072c0e8820f005a17f40408ab1016e382c3cd8b99012e000c0688123063a1a1c543412394c2086c53840d18d0e297204bc33b012d02de11b878911da0d6c0688157111901b602880d30082183c558806d099206a40ff81bb0102057c0ee800280db010455885e50bce034c028860d00da020e041887d114a02dc71383211101020e7a2816b084203a404d80eb05a60a42040c40b01021dfc041406d80822ac42f285e701a6183c028803f0c1a067c034806d039e00a466381a11e8a03a4075838f05f643a40bd8139029a0c4409141ff81a6014401f801d8376007406d806883430144205860103420ef20d4c03f041e0bd40344191805e45120c2c1c719e6296452e858f146905060a08a6504e628ea0abc15706622b1437c8ac882af2a4c54886f1151d050613a8a6d0dfe29ba091ccf314ee0a1c6d883b309c103460e380b702d6293205bc8a510fa0cb4442405d94be293c18d8a5080830cac07e860d00ba209406982af05620cac151860f0336102c2df80b70bca178c716869f03521a8c3528075003e00a40688e5b0282287c020881d02ae16846d886091232138a020c041004e032408b8075030a000c19488ff0d0e25c418b898a816f01740698041024602dc0bcc05100d206cc0dd80850065048e069805d055e0ac4195860d0c1e05dc02881230a3105de0c589e50321048e30682a30336102c2df833500b6102c19a82a30312048c2c2832f0c95055e4d989dd08d221820a4caf514b62bca02dc30d029e052419782dd0c96112402d414d94822ae455b8abb0c5e17ec53441238816112424583bd0c02139a04bc74d038e293a02ec32b0c1a034c07e812300ba17946838a1f148501760bc860d0bfa01441958e5b0246025c069804101fa16fc30782d9061207fc68385ed143e0c4c0a68bd304ae39340bb805d1b62055c17f807905be08365988b0f06422c5a0a6c117030a146410683b3000605345888b63064a) (ReplayFast.packedGroup 6 0x30dc1278cc301e6335c12180b880a7330c1088bed19a6057c0918c5080270a8c009805100a62c5464787671e32055c206824d19761dfc0fa808518ca045465e80031d7d014e009802b00a6021c7fd8053010e033c06a83bf0ca604bc62085bd04a242a453d870b187e1ddc2b0861710321d546218edd081230ea097c053011a021a06acffb011a29d461e40cf80063f1c7fd808d187a151c61f4087992630dc0ca822b02aa335c0018cd9080e3a3438587790ac21d946f08cd5077e185c3aa8409010d014e02882a31e7603bc78c8157081a20bc00183ef1fba01ac0a885170d920ef42288261083612c2009c013196a323c659839907ea02341458053197e2bc423f8c6480a732d41cc8003197a06a4830401380a6004c79d80ef03a2000c30b87f3010e031e08880970b7a094414e80a59dba1f8c52b4097825e316a043cc9319a6336404b8cda8027014c00980870006185c0468c2f188602946204087811a2e8c0f98c2e8027014c0158c371926330c127804502aa335c001861719b6004c1b980c680a7014c65a8c8f196632ec1cc83f5010e023465f828b0006319465e8bd52005014e0298f3b01de000c3f980d5019e0b8c01e80fd006503566488c9d03263262067c1af019e31ba029c0d500a602340018c3d187e151c61740d59926330c66a81f301aa02e466b412f8ace33aa090c56719cd0446676856718b9014e0468053185e30f406a8c4081bb0efc07b80dd0b3a04d2063c03d01fa04b404c905b0042013c54180c71e5e0b0c178826f14ce084c5a440dd877e014401e80fd025a20ac07b8f2f0b3a38541dd40cd8a2e00f407e812d1c26062c1bf8385029500ce025905b07820442018c03b0c0a0f1c0b2402b806232dc018819b1e7600ac15180331e32055c41780cd0006369c0628c4d02423192066c40d009601d41f886230c0617fc1de82611dd100ce018819b00ee00ac019828b196611dc06e80030c2e32fc0668cc081bb0e640e88c4d197a01dc14581a9025e3192019c031033601dc0158033051632fc6598455197500ce025807700ea000c20983f1197a37f42ff818708ea2f841458cb3197601b41fb839917aa3e3a018c19b1e7600ac0778003006200cc0628c530ace3372019c19b01de000c01580310066074430b8c5319c642fc6724033833603bc0018f3b005600c40198cdd03b2338a019c0dd033500c60cd80ef00063cec015915f0066433c062803118aa39a43ef8c6c8063159c0188164818b012c206877f1e323afc848403383363cec0778003005605240e88617018a00cc0ee81e90a3210e42b38427175a31720f4cced205a31520eecceb1aa2316a0a4c19b1e7603bc001802b22be0f048388149218607662b38c5708aa313a0a4d15f029233aa0cdc7670a9a0764015808d174a00e40cd81dd1f8e184461a833b07ea40aa0cdc039011a066c00181dd8ca605920cdcc3d03362e8a019c501006507662a681dd000600ac046865303b107762a680fd007a00ac0ee805120b62e8c04680eb187907760158163011a076618a8c2a839f08bc43640c98e3a4142012ce91004900ae65a802b072e073c0778f3b000633446698cd908ee03220e8c04b007a2a5a04bc6db012d073e0158c37049e085c668413588121d5207bc03d01fa1f32035c6290006189a015ccb500d600ac077861719b500ae0358cdb0c2e335c3088cd9186e00ac66182ed008a101c2db8cd101ee31a2015ccd1084e33642db802b0a5a324a035c13501de012c79d800319a233546698cd909d6100c23b8067192600ec0fa853b0a4a035440487a5198615843e1840d105e414c1de40679e76334c66a804b007e433c1e0908d198601ac1028066826b08b466a81cf186e33642038cd1026a31a20e7ccd1000603ac66b41c7985e087461c41c38cfe01b406240d1998e3c7c2fe8df91a69028605083c5079a03420e0c3fb07ee30ea0dfc3fb186906ee1fd8158837309b43e441b587ea2f5a0d4d0d918c906863d684e510e9057e222815e833714dc0824185862a318a090c4fb085211e4090417b811a05e61708c2a81ef1aec1cc84791f3e1cbc3d887d901ed05ae88587a482bf0c0c65a41358b7a094409a8fc48293316c67184f10291056e65183ad07320aaa0abc04b077e4264607414d9e0241120a5cf2f005a00220a4c429043d051e85a8c628283433c6598be100da32fc2db839907ee428c632413f81de05ba091c5171c26048c420412182423fa209cc08f0f4504ce2788bd68263015c2068e3f02a243d44b540c18182078a091c04f009a3a2a088c04b00d50416218883f0a9d03de1598f7b093503ae29b8427217a0e8a074cc8901160a0a071c08f1951036e0458c3a81a730cc0458c7a81a30e0424c409784a2025a064c4030b7a094406440cd8b7a094476d88a881931eec76e40c58dda422c0a540c387ae0e2a05fc047195d025e2de809714f502e60018cd8816f16f412a81e902d902960629096813742fc53f8c4b15a2014a009cc51196a0e5c0098c68812f20842fc40038c16000a030c04700c1021e115878080bb37e402e408584660292041c04b1df1020620481ea80db06f479c40678bde2e82013c03f027d007e1cb8eec802f101c1fe400983b2056a001c5c90012000c2908016803b006450b401781a600fc0018009002e2f941e08b94802f)) (q (ReplayFast.packedGroup 6 0x3a4c1408f3b1892323c6178c9100723ff41fd87a51c0a1ebc3e58d29082a1104055811c819b017c06780cd001232dc66f8cc5192a06d430e8140819b00242428513019a03f4140812d0c723a4c7c88e9a819b00240a8815f02aa08cc0a982331e760e64066415f9976055e6788a7d032d05566268c4f036a141c3e841539966065c66640cd806e1e345b68c33197e033463241518012327464c8c49191e42fc30e8c9e819f017c79d8587019e052c0a4c1491929052e07e80090a260a040968a6707821a0c7c8892c829332dc6718c3922863312067c5870726017c79d800902923ffc11e84cf164a052c4d1861f05260a5414480370dde2bbc5c68b4b02a207dc1a488b30f4202543a08091008a033a0a8ccb3222633320a5cc4d18b600ec8894149991e32746178c91189200e40a68ffc828f43ac84a4143837630b20a0c4fb053d045623e8114826b1a1c621407b80f6173a097c04b1f1a10440a98dfd1d7e1e3c134408587f20212012c1070ad2095404a85b707320fe408f8235079e0c1c88584810906088c40587790ef61ddc7a487ff0f661d4c40c86571a5204340128ed2814f025408f80a6823b141c64f411588f61e72066c095019904261728c911992313c61a8109006e0aa412a80b1032a1dd43bc858b0fcd04260848c348217002415c805e816305b468080b0821305b464840f389f6142464040e198c20c5464a40a58b7a095405240c3a22a442c4054057890a0fbc2088075030e170484c882f00ae054416a80c3077903760d08dec81ab08c48a7402b8b7200aa067c0370a7208e2066c19504663a3401b830a8193025412a85b707f608d41839117023e442c111880b0ef61ddc7a487ff0ea6206429885350d6620a408685f90f3a050c81340c785522832062cc9918ae074c63740c3890a112426981b10d9612c205ec6850b6e3d242e885890d6217d205cc1fb190613dc64540af89e233a204dc4f11cd100ae08e8479046a00aa043c48f0a0628a2042cfa32089002e2db82550466065474f800b1b9101ee406911a806702f43bc402b80560782007c4790b7a06ac118877d001e1e42015c3070fc1007611a80e080271aec27d80a08013004c650802b003a000c0048f3b002600cc0628297195100ce015801d00060024009803303a2185c6588caf217e312a019c02b003a000c0048f3b002632ac6548caf08aa328a00ec0090fea004c65040098af600cc00980090006185c658802b00f60fbc6188caf212e42fc3e487c7189616cc3d780fd025a02141088551003a026c1578ca90a2605da042c12d191a037401d8ca3074a34a42128eaf1635019e0a280951fe21f947ac4009802600cc151802b00f62f646188cad07f6019c646803f042241246518a7f195200246588625212a3ae43e482090b6616947f78c4b01fa04b45338915003900266188ca3008a0fec5ec80091896318c041c0391fde025408f87a50f5638143d787470f96058203dc02b00260912033c23d1f0a065c35b8caf0c220cea019c013194201ac009802b0066000c0338cab0d92318c6188caf00f6312c01c8095023e3fbc2b3842d0f4a1eac6548dcd0f5e1d1c82280af19461024135830504aa0c1c5a38337221501ee36483ef17b204b45e38d5f07d200240664067802600ac65380330006194c0c2403380d6004c0198bd9195632b40338009189601b601c85b9046a376a004c03f0a2e0a8c07e812d1c26048c064818b06fe0ad45958109001206cc83a4067995a32ac2a38c8c80c30aa41e0805382d22da2019c01300560e5c6188cad194e0fec0a3402b994a004e009802b0066433c65a8be1196601b403090cf196601dc145804b088a3cec041820717c201b465f907300ce070c0298cc080cf185c0a08cbc80c332fc65a83f5032632ea029c0c306e61b6c5c940338ece00ae0298f3b01de000c033802b03a2185c063402b8056014c07783ef0006004c867804b007e0a8c035908d0a2e1b2410283c1006641c403083dd178e12c40c081751f7a238c39582f721c9019e02980ef0006004c8678f3b19a6330c66c80670106074430b80ed18a2336c21684450b7a094476e84f308de206a033c05301de000c66c80670025014e009802b00a601ec2968085011a31040438c43212e1f243bb8178810f08445e082a3024630a47f787ad0efa05ea042c2a3000618440b1808d057e310c35b81b9212901ee015806b0a2e014c1cb801300f6194c31183ef0d9202346208c2b0b7a0b843bc877d1c0a1e4423a8bc7096204b42128ba7185101ee1518003039e023415f8c3d1ee216e402dc80b1bb637d40028fe3060e30aa029c05b005630dc1278397002614b4661840100f633642de80530c2e336c0428cd318d20b843bc877d0eee1ecc39d88191a522eac1478441026e1b6428984e0810b3e5c3db8edc80a700ac1cb8c3700b6004c2968cc300f609ac1168211049e123c151815d048e189456e86ef0a2e2c040298aff097a16942d6850f16062c143f78833118d01ee200822d049e000c3088cd719b616e435b8a031d2a202c39b8df51756088c0858c6880b700ac00982a300d6145c66a8c37049e2fb401f808500a203cc66b800307de1b2466c840718d20c1c170877b0efa1ddc3a9873b10320a3c36c807b19a612142048d5f09c605d402d407b88fe051403d408599aa) (ReplayFast.packedGroup 6 0x22c64140279c32009c1e04005800a082c02480130fea00040318c3d024229fc62b83331991018e02480130fea00040e084f1082a1f2473b90c08093004c3fa8001038201243e4841500c6026a024ce770091018e0008bf5000a082c009850719da048c62a8fef0f5a1394024c00119ce00c68608012800b004c50987f500020704002809b09de37b41d184271929001601880130fea01840098a130fea00040e0804900b60014572405b89e22f5c63b404989e210543e487cf0b661cc46f683a70746326401c842518923b4407e812d03e23e442ca8687193d00c6009800119ce151c64b4013802600ae138800900b5004e0008cb9006232dc5d487c90fb6328402384f100260144069802b1c8e0124626403199763284023801301a600ac0288a1501da000465c8ba90f9239dc0238c33163216e42e886b719820e1c28b80310c2a32fa018cba90f961f543e387370f9e207c3e487771cee13c41fb80bd04aa11c47698f83098e20ea015c001197232ec27883f704b2323a009c001194232cc65c8011808e29fc61940018026023c0098011000201e4077806d0a1203bc045802b1a05004e0088001002601e407780090102018c02f808d0a5a00c2040c00918f101e60048ca100b7023c63d40138022004c077800100b601e404780ef00121efc07785370a06022c13f83a30f5a1eac2728def03f901e60008011002603bc03c805b80c6016c00480eb0f7d016e0048d67010e343c6b582cf07f613ba009c0110002020402d80090b3e08ec00940818012016c27d8d550056358a018c0311a1901e6047806d8116347a031c0090ad90186004816e80b700246b7808f1b1501262148048808333147e380808023000400880b5008e1aec0798143025208d4050401180220a8c000805b081e01040288fc7066a0184031803f004e391c12f837b029e1b9c5ff84390c2a1b4c35d80d1169a2e4456a8bb1175e01e437c82bc80c70004008805b008201447e380610492185450983930da61aec11a8b3880c3337c2dc82350a8e376c64a80391c8e314a020c04700c20564020406187ea06fa020c05b02ba0044138800100c2082c2dc82350c260f0466f80711bb603f4020405b8022011c000865300c6014402d8f4f1c8e056466f806d18a5016e02d808199c6044c64a4063808e194c0ac80010022018c66f8ce3046a445c30e8ce480c7011c2c385370782018c02d8105041601c407e8c5b189e2d6461440639872338c5ac8cc480b7011c329802382ca00ec0704011800232dc0238c3307f60074632400180c60004008802301023f1c0238ae50106022c2dc823500b637ca041c04715ca16e411a8182810300440118001008e184c02f85b90a120b2c5728537046a01ea000c01100020202031c011027e00440314081827e018e63d804f82ce023c18f404d85a60b5c04085591e220732011c0470022034a002c08b0a12028c6174001802203a401180470ca6000400880250b6e011c2968ae50a6e08d48629107000a202c2728df50f9e089420a850900c5009602380d28047011c00880e90022034c011808b022630ba011c11318ed000600880e90022000411a91170c3a2a7a000c04700be079c57282cb046a0002008c00900460144204833500223ae4012802780a20a8c01f820b20e6096c88840258022008c7e3800900a2102419a82810a263cec1c98615004e284c11a8249165e141c0124027991e30cc6928cc1047a0fec35b814680230024011805108120cd4151851300220efc10a8f4f0eaa15dc17c837b029e3a8c1b59146802300240118051004e28548398409066a0a0479d8011009a08d4041404d809a32fa008c0090502082c01f82a31e76121425e80112222013c03e82290107020c62b8c5b185231142db9107060e09544058df50445020e01c910d19e230f46378fef04aa047c0b5407d83323b648918f5a809f2f7c5ed8c33197e32ec62680c918c9009e02780271975013e0558022804f055c64c40238012008c30980231d72144c242840f1d26002415180cd007e0f0470c402598ba01b467940238012008c2898f3b090a009c0128281025a18e474d8e92804b194c0128ccd197e0a0c62d8c73008a020a012c04d046a009488b8c5c804b42fc6678c43180e302c0128c74809b330458c9116804f1874004402380460024066820b1e7630f467882db18ae31bc5fd8bf71992047c12a823501860092011c5870c3e1bbc00480cd0416161c16d8f3b019e008c0368c5a804700242c3803f04164234026804f05b60a8c79d84bd078201c475980231b9e01f43398bc1178a2ee406440238012082c03883870a2612140a780110dc606342709101004e2a0c01186350c8a291a067ccb317be2f6c6198cbf189a009463240cd801209c40ae848f00c102ae004805108120cd41408587072602ac004805108120cd41408547197e01946268c650b6e0aa4125880f09ca1d143e780a7211102ae0048c9d1892323c2db80391fde10b429b90bf1bb61eb464f84e5070e44843588b6306620aec3378b8e80c3017c0668061192a02ac004861319bd02ae0308547047a098c0ca880b1bea3f8c1838d5a80c3002403080ab0c2626f406e8cba815700243098c9880c3161c1c980ab0a8e00242c380ab0a72121420785131d260a040308c4c81570024242840f0a26))) (q (q (ReplayFast.packedGroup 6 0x4c61d401b808e00040088051142a03e40768509047e082c01f8c2b02360c1c01481c90562278400d81d505320d8c440402988120144023801100022f0431f83ef0b920a8400180290ab2061c1de82d508822ef409a8470800b011c0088c35078200146d74031802218fc023850921121f242d98525185d008e0118080805b00fc03a80010b920a8400180570261008e00a80230022011c6164023808e0004011820b1cca186c0088c29217e310a012c2a51c25008e0008011008e18fc61785251c0a1f2c84b80218c36310a00ac047186600460468011002a00040018619195d00460008003002a32bc51e80150002000c0108ce309f600441058cbf07f639944c98c5a80430054000800300ee294c01180010022082c00a8003197e3994010809680470004008823f04160054001803f004603a200ac08b0029008600480510812285419a80fb0059005603b80610022000401283fb0c32008400a805f190a01442139043142a01243e580ed19161f5483640158002186411f820b091e186c732814117fe42243e487cb0b661f542a783a318ae3174297906d002a03b450a40218002004430c820b004a123c63d8cbb0c3639946028889004233043e580510faa06dc50a402580ee01840088001004a14b401880510006082c11f804900ba013c0268053153e321464180b90a3e1a1c36d8bb72116432c14c4053802201440248e470222029414e404f9902339472390bf18a50136008803f041614b40008003047e01442048335009a012450a80ed07f600b454f8c850a0e1a1c84b85bd04aa1f3c3e5881f0faa17dc79a8470805b2854000823f041600fc2e482a11c8e41cc796807d005a00a46e7837b029e0a6402a91088093186c0004031802200940288001011a31ec6508cb71c8e00c465c84f10c3633046268c65038a019a018c00107de004411f820b00a241cc723852d197600fc289848508123cb430d802900ba330463281870a0e1a1c18386ab16fd00960088001007e01dc02f8061041608fc30c80239cca0f047598f3e8043330465985070109004604580230022008403b8166804700440108c7b18ee320c02f83fb09e2159c20a8c470f9200f42d98525226e3212010c001001218640008003004232fc64e8ceb19e200ec133804919f1008601083fb0062008c02480250db6295c3e785bd04aa40f2024c0010c360022011c0010012186c0114031872e325c5d485bd0f8e421c630402599e611b4292402399ce33b488c8524804300040048cb9191e02dc30d8cc080230fec008840900a200841df83b90ac2008c000800318ee322412a82310ee90086008802118f600040018c771912010c642402187f600040048021004a014420483350b920a84070803b006200f407e8e651276016441a837b031e13a420a87c90b6614941d2842719bd00c601d800100120fec5ff83a51c0a1f2c20a861b028100960108c8f00020fec65b90430f921ddc001816d197d0086000800900a2102419a8003050200940108025006205c462b804384aa0352020c53b016100c60008009189242fc30d8c9e804b0fec0008003197e323c65d8c4d00ca31940e2823104aa1dd40ca82a90162442c2c586328023017c0088023801218640004021993a316c01d825280230004001801107f601dc01080230292337a010c14b00220f041fd8077004a00c40108108806305a40008003193a316c678853b0552014c2f08b0c804b009401082e4804b000400181a2804301140a58011072e090c06240118002000c65f8cb3048632ea000c00100221fd40108271001204e2010c02100221fd4000808b187d00860008c8700420094008803119c20c9c6384031800200443fa8c3f180200c462c8e47050201446748a7f199500c600880010fea30fc1fd8039085a3fbc3d287ab1c0a1ebc3a387cb082a31c404a811f015203b42308a151a52014466540218042009600080091ad90086010800100221fd401283fb187d00960088001062a059401d8d52804300443fa8001187e0004670801107f6000464d803b004210543e485b31e260e947f78425190e316467782151da100860008c9b004230046438281015d0086008803b000231647f782a90f5631c43a380a68023000465e400b881a0302002c0431ba5000600587f500c2002c3fa800500220004045802105063f1c61a80e7185500861cb85b717521f1c009d08718550006008800100161fd406d4011800a004c02f852d0026001400587f5000200440e0805a80270004002800b0fea00440e080130042009478a8c38804b14b478a8cc5080a31aa010c00100161fd40e081c70002001400587f503823c5464a8b5f0081004e000800500161fd400882710382004c01080910e7e14b461a8bbb177e08d42dc84f1072e01ec7d3853d0a660452010c0050016004c296839714fe2ea43e390d918cd004e000800b0fea07040098133185d004e00282150002002c3fa81c1002600f407b80fd025a21040108f2f01fe13a45eb8a7f1921004e000800b0fea07042b38133189100462c9861319d5002e00280011972002c63d804f004a002e004801119663d3c005401180220022005cc8f0012011c61983f71f8e32fc632847f028a002a002c0130fea0a8c0308013000a1fd400081c1009213c420a87c91cee00c457240499876) (ReplayFast.packedGroup 6 0x28845cb8bb500820b9c06b873f0e9603d2013c0010012009c014c6130055009e0028053006e00e4000800f801e00560f98030801f001429b858700120a8c011803f041616e4013825f06f6438c14c4001809e001c00180891cce0004003c00700a9000600a86130c2a0124000850b009a014c02b83750d6e1c141cd884c800f01dc003800f009e00140bf804c801f01dc0074013998e004a00bc7990011003e003800f006614b402880050012109c0148a15006e03b47f787ab0fae095400b80530c36012400084fd08e5005e01c801680670a8c003800f0066101c004861900a6007600e804c8067001c01f848f0bde008c0028009078200d40158e19084e082c2b282d100e2160c07e84391739005e36f812b046a202c4078df50e8a1272007c0070062101c007804c802720944e480ca802303c40634007802205740b78011000e006c0098017002a1864029825517561ce43a78777013e013200bc52d0069004e0088007003600c4009803d226e006c00a8035008a06541188016802b04ec0264013806200dc0788005085a0494154803302d9001e0ae816f002a006c009804300a2101c50a80ed04aa186c024850b06ea0574026805702760c1c0b9875b0eb21d3c39b800702190036092842d0f5a1eac3be87471cc201fc0068221063a089a021c02b00a6001412a823521821ea488940158062001400d804300550046005804f002a0042000c001034d015e0008ec480ab000466c40538002335a027c00118fd01360008c688093000466d40418002024a01dc00119a500de0008c50806b000466140318002324a016c001194900ae0008cd4804700045f6401b800230da00ac001001230dc10a8015077e412407b8073006a31446348cb501da10b41d287ab0e8e437a00ac001001208545f48bed1986005409680fd0502048c152818919a6336c09b8f970f6a043a00ac0010012314465a842d0072186466b83a50f5a1df400085b704aa08d417e82228023000400d801119a2000400a8c7f186e008c649802980a2391a011c00119aa32d4011812d0c36069c66d8bed0bde00f407e80250502014477382a500d206246698693051a346c36d825516ad008e000803b0206335a00dc01b0022002c0008023186e335463f8ca518a20a8c0288cb5085a00a46698c69000200e404a847f028a43bc3a887451c0a0ea4297853b1926082c11f8a15039603b4056402980022fb465a805107de335461b8c51081212142898c69023e0104649803f041608fc50a861b0052034412e81a7117222840ed81ca8053082c11f8a15030205d403e8dcf05320dac8844023800230dc0008c7f194a024c39f800119ae335465a853718a210b41cb85b7080e2f9c5f58fef0f7a1eb4272873122421a6401185130a2e334c66d81a708f61ad42c885630f39008e0008cb518a2335c7f785b7080e0e5c3d2802319a641fc6344023800231440118cd719aa32d429b8fef0f5a139489086b1096a16dc2038397085a1ef434c881f17ce2fac12a8ed30bee1b642b190190dae193413c8c6880470004028811718d202540118a15196a03b401c8e108047000466b8cd5192600dc11e91131969004600d800b00460042012c12d0049008e00085ef18fe329466a8cc30aca00041e08cc3025a2fb416d803d050203f472d8a1d0132334c541914c803709c400ac001001231fa009c0011986000466a80010aca041c61b4011800a000461b8c5119aa330c0a68fee801700046684005996a0006000800500360042000c0050002000c05f8010800b004c04780230022011c00480290026005400280010b920a846538ca9024e312c01e802b077e002a015c011008e008c653802902b632a2014c0130046004400a808f008e329c023804b1f1a04dc06f40238026023c00880470012004c2848015000a00042e482a100460efc2068a8108820994625803d0181008e00a8011008e008c65480130a120e5c1fc8ca316360eb42158c62804700540098011011e000403a841107de12140c385c10402011c00285c905422f642848023077e2a04220844904ca06c462586cb1e8e0b542588c63177a1e9c18981ef060e2dba011c04717b2000403a841107de12140c385c1009600142e482a10006174c6fe877f18c63b241348e0d058a0794625803d1d3a0b54010c1d70166039476a40158026036400840138022011c004800500be0efc000800302f90046008801305dd00460088013001230b2009c0010c3200160098005002a006e0478047001200040018c88802b004c02380050002000c6574013800a0044000800318810016002808f00260e5c002827100120fe400a80f3190242243e485bd1f3e317a00ac00504e2002402f8015003601d401f80090002000c016812f0261006e0088c2c802b004c00282710012321453a8c76802700ac002c023000a00542848013194e222421387c90fb642cc63140158026008c0028011186232ac5ec850921121f242d98fef1896000400a803f000a008c0ae85c9054200b408583c108aa078c20880e2802b004c002802319560f2464640139942001601180050a12005484487c90fb6000402380111872109c0ef8020800b008c00a80470022142484487c90b663fbc018839718520fe4008863f0a1216f47d3847521121f2c3ea87c70f5e001400d80470022)) (q (ReplayFast.packedGroup 4 0x2c00ac00300271fd4002400b8002011c0168001000e00140238009009e01543fa800b002601aa005c001008e015400287f50012013c003800b00272ef4007c0130075002e00a803100aa08b40268001008e002402780490a1607bc12885bd000a012c00b8037001e01bc07887490e8a207c3ae8edd001605ca00bc04d0002011c004804f03de00143fa8551042200fc011804b00ea015c0fc8ec7054e00ec7bc900f003210446fe877f0202069200ac007000200143fa83ef00aa094401180470012013c151804b00ea06541158a7b0ef237d43a287650f0a37840158015007610442428bbd030e07bc2e0828503e2174c6fe877f009a09a403782c503ca00dc01e857900423a7200ac001008e002402780139d8e0132007c04d023200da006c00d07490006000801a800f000400d8047001206740048006801704dc7c6803a800f00b40028055009e08b4003803501760132003c82f026e1f740264001800e000c00080530012004c005800f006e00540158f1d006a100400e401580a6002c0078037000200142c380170029003e0008005001e00ac7e38035080216e400f804c801f001401c800e80270004004805300460014013803d01fa04b40128f9101320a940248189143200a407e809d001209c40ae85870a6e1a1c00b80130726) (ReplayFast.packedGroup 3 0x8003009d000600480470001000e0088001000e004c0188005001e002c21280370072000c02a80170b7a0944078800c801f008c00583ef0006005c00081bd05aa0064007805480230044003c007002a0002008c15d0022005c1b880570002057400580050fea011c1f78433086a012c03a803d035a008c7988019007613d400d840d030e128424f804d151a04f401791571459006e000800b000a1fd41f78433086a012c03a803d035a008c7988019007600d4073804c803301d40f640178002011c0164011833e002c54d8001008e0904118815d006e00b4154801106e20644585400b8002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27922 : (runProg 6 (evenMask 217) (s27922,get4 s27922 0) p27922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 49] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h21 h30 h36 h38 h44 h56 h68 h70 h77 h85 h98 h104 h108 h120
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s27922 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3787,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1014 u4 4),Z4724,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1971 37),(R (R Z6092 u6 6) u70 70),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u120 Z2837 120)⟩,⟨⟨(R Z348 u72 72),Z4142,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u8 Z1215 8),Z5130,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z2294 37),(R (R Z6940 u6 6) u70 70),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u68 Z605 68),Z4328,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1429 91),Z5424,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2449,(R Z7053 u77 77),Z2449,Z2449⟩,Z3280⟩,⟨⟨Z815,Z4526,Z815,Z815⟩,⟨Z1649,Z5691,Z1649,Z1649⟩,⟨Z2644,Z7509,Z2644,Z2644⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5044,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u121 Z2109 121),(R Z6556 u98 98),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u120 Z2907 120)⟩,⟨⟨Z472,Z4178,Z472,Z472⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5158,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2362,(R (R (R Z6972 u6 6) u70 70) u98 98),Z2362,Z2362⟩,(R u121 Z3136 121)⟩,⟨⟨Z678,Z4376,Z678,Z678⟩,⟨(R u30 Z1507 30),Z5463,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7113,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3306⟩,⟨⟨Z894,(R Z4566 u36 36),Z894,Z894⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5763 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2683,(R (R Z7745 u98 98) u104 104),Z2683,Z2683⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u94 94),Z5081,(R (R (R Z1142 u70 70) u85 85) u94 94),(R (R (R Z1142 u70 70) u85 85) u94 94)⟩,⟨Z2170,(R (R Z6899 u6 6) u70 70),Z2170,Z2170⟩,(R u121 Z2940 121)⟩,⟨⟨Z499,Z4222,Z499,Z499⟩,⟨(R u91 Z1378 91),Z5181,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2389,(R (R (R Z7000 u6 6) u70 70) u98 98),Z2389,Z2389⟩,Z3187⟩,⟨⟨Z737,Z4422,Z737,Z737⟩,⟨(R u30 Z1524 30),Z5508,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2563,(R Z7205 u98 98),Z2563,Z2563⟩,Z3395⟩,⟨⟨Z924,Z4616,Z924,Z924⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z6032 u6 6) u70 70),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,(R u101 Z2732 101),Z3666⟩⟩,⟨⟨⟨(R u68 Z181 68),Z4094,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1184,Z5102,Z1184,Z1184⟩,⟨(R u44 Z2230 44),(R (R (R Z6918 u6 6) u70 70) u77 77),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u91 Z548 91),Z4284,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1397 27),(R Z5317 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2431,(R (R Z7024 u6 6) u70 70),Z2431,Z2431⟩,Z3245⟩,⟨⟨(R u8 Z782 8),(R Z4474 u36 36),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u91 Z1586 91),Z5601,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2594,Z7399,Z2594,Z2594⟩,Z3488⟩,⟨⟨(R u91 Z970 91),Z4666,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1897 101),(R (R (R Z6064 u6 6) u70 70) u98 98),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u120 Z2792 120),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3799,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1025 68),Z4732,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u101 Z1995 101),(R (R Z6098 u6 6) u70 70),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2858⟩,⟨⟨(R u8 Z361 8),(R Z4150 u36 36),(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u120 Z1231 120),Z5136,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u101 Z2310 101),(R (R Z6944 u6 6) u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3074⟩,⟨⟨Z628,Z4344,Z628,Z628⟩,⟨(R u21 Z1461 21),Z5431,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u44 Z2453 44),(R Z7064 u77 77),(R u44 Z2453 44),(R u44 Z2453 44)⟩,(R u120 Z3292 120)⟩,⟨⟨(R Z824 u72 72),Z4536,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1653 u94 94),Z5697,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2649,(R Z7542 u104 104),Z2649,Z2649⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,Z5064,Z1095,Z1095⟩,⟨(R u44 Z2130 44),(R (R Z6884 u6 6) u70 70),(R u44 Z2130 44),(R u44 Z2130 44)⟩,(R u120 (R Z2911 u104 104) 120)⟩,⟨⟨Z481,Z4186,Z481,Z481⟩,⟨(R u30 Z1324 30),Z5163,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2369,(R (R Z6977 u6 6) u70 70),Z2369,Z2369⟩,(R u121 Z3144 121)⟩,⟨⟨(R u30 Z687 30),Z4386,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 Z1511 30),(R Z5470 u36 36),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u121 Z2519 121),(R Z7134 u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R u120 Z3310 120)⟩,⟨⟨Z904,(R Z4578 u36 36),Z904,Z904⟩,⟨(R Z1737 u38 38),Z5793,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2687,(R Z7764 u98 98),Z2687,Z2687⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u94 94),Z5086,(R (R (R Z1146 u70 70) u85 85) u94 94),(R (R (R Z1146 u70 70) u85 85) u94 94)⟩,⟨Z2207,(R (R Z6903 u6 6) u70 70),Z2207,Z2207⟩,(R u121 Z2944 121)⟩,⟨⟨Z507,Z4236,Z507,Z507⟩,⟨(R u91 Z1382 91),Z5192,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2403,(R (R Z7005 u6 6) u70 70),Z2403,Z2403⟩,Z3198⟩,⟨⟨Z757,(R Z4432 u36 36),Z757,Z757⟩,⟨(R u27 Z1558 27),Z5534,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2568,(R Z7266 u104 104),Z2568,Z2568⟩,Z3418⟩,⟨⟨Z930,Z4626,Z930,Z930⟩,⟨(R u37 Z1882 37),(R (R (R Z6040 u6 6) u70 70) u77 77),(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2753,Z3690⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z4116,(R (R u68 Z188 68) u72 72),(R (R u68 Z188 68) u72 72)⟩,⟨(R Z1196 u85 85),Z5108,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2239 44),(R (R (R (R Z6924 u6 6) u70 70) u77 77) u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z557 91),Z4292,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1401 27),(R Z5353 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2435,(R (R Z7028 u6 6) u70 70),Z2435,Z2435⟩,Z3259⟩,⟨⟨(R u8 Z791 8),Z4488,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u91 Z1596 91),(R Z5611 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2606,Z7429,Z2606,Z2606⟩,Z3508⟩,⟨⟨(R u91 Z979 91),Z4674,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1902 101),(R (R (R Z6070 u6 6) u70 70) u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2796,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3814,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1031 68),(R Z5014 u36 36),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u101 Z1999 101),(R Z6276 u77 77),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u120 Z2890 120)⟩,⟨⟨(R u8 (R (R Z374 u4 4) u6 6) 8),Z4158,(R u8 (R (R Z374 u4 4) u6 6) 8),(R u8 (R (R Z374 u4 4) u6 6) 8)⟩,⟨Z1238,Z5146,Z1238,Z1238⟩,⟨Z2341,(R (R Z6950 u6 6) u70 70),Z2341,Z2341⟩,(R Z3102 u108 108)⟩,⟨⟨(R Z642 u5 5),Z4358,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R (R Z1496 u77 77) u94 94),Z5441,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2464,Z7076,Z2464,Z2464⟩,Z3297⟩,⟨⟨(R Z829 u72 72),Z4548,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1657,Z5723,Z1657,Z1657⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z7650 u98 98),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u30 (R u21 Z1100 21) 30),Z5070,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨Z2135,(R (R Z6889 u6 6) u70 70),Z2135,Z2135⟩,(R u121 Z2931 121)⟩,⟨⟨Z485,Z4196,Z485,Z485⟩,⟨Z1353,Z5171,Z1353,Z1353⟩,⟨Z2376,(R (R Z6981 u6 6) u70 70),Z2376,Z2376⟩,Z3158⟩,⟨⟨(R (R (R Z721 u70 70) u77 77) u94 94),Z4398,(R (R (R Z721 u70 70) u77 77) u94 94),(R (R (R Z721 u70 70) u77 77) u94 94)⟩,⟨(R u30 Z1515 30),Z5492,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2542,Z7158,Z2542,Z2542⟩,Z3326⟩,⟨⟨Z910,Z4592,Z910,Z910⟩,⟨(R Z1788 u36 36),Z5816,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u120 Z2692 120),(R Z7803 u104 104),(R u120 Z2692 120),(R u120 Z2692 120)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4060,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u21 Z1152 21),Z5091,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2219 u108 108),(R (R (R Z6909 u6 6) u70 70) u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 Z2948 57)⟩,⟨⟨Z511,Z4256,Z511,Z511⟩,⟨(R u91 Z1387 91),Z5221,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2414,(R (R (R Z7010 u6 6) u70 70) u104 104),Z2414,Z2414⟩,(R Z3207 u94 94)⟩,⟨⟨Z768,Z4446,Z768,Z768⟩,⟨(R u27 Z1565 27),Z5570,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2580,(R (R Z7310 u77 77) u98 98),Z2580,Z2580⟩,Z3445⟩,⟨⟨Z934,Z4644,Z934,Z934⟩,⟨(R u101 Z1889 101),(R (R Z6048 u6 6) u70 70),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R (R Z2777 u38 38) u56 56),Z3696⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u72 72),Z4126,(R (R u68 Z192 68) u72 72),(R (R u68 Z192 68) u72 72)⟩,⟨Z1201,Z5115,Z1201,Z1201⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R (R Z6929 u6 6) u70 70) u77 77),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z2998⟩,⟨⟨(R u44 Z578 44),Z4308,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1421 91),Z5391,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2440 44),(R (R Z7032 u6 6) u70 70),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3265⟩,⟨⟨(R u8 Z797 8),Z4502,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u30 Z1620 30),Z5656,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2621,(R Z7449 u98 98),Z2621,Z2621⟩,Z3514⟩,⟨⟨Z989,Z4686,Z989,Z989⟩,⟨(R (R (R Z1957 u70 70) u98 98) u104 104),(R (R Z6080 u6 6) u70 70),(R (R (R Z1957 u70 70) u98 98) u104 104),(R (R (R Z1957 u70 70) u98 98) u104 104)⟩,Z2817,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1037,Z5026,Z1037,Z1037⟩,⟨(R u57 Z2067 57),(R Z6454 u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u120 Z2898 120)⟩,⟨⟨(R u65 Z441 65),Z4166,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1248 u72 72),(R Z5151 u36 36),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2353 u38 38),(R (R Z6955 u6 6) u70 70),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u57 Z3111 57)⟩,⟨⟨Z672,Z4366,Z672,Z672⟩,⟨(R u30 Z1503 30),Z5451,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7091,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3302⟩,⟨⟨(R u65 Z859 65),(R Z4556 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5741,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u120 Z2678 120),Z7682,(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,Z5076,Z1108,Z1108⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6895 u6 6) u70 70),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R u121 Z2935 121)⟩,⟨⟨Z492,Z4210,Z492,Z492⟩,⟨Z1357,Z5176,Z1357,Z1357⟩,⟨Z2380,(R (R (R Z6996 u6 6) u70 70) u98 98),Z2380,Z2380⟩,(R u30 Z3174 30)⟩,⟨⟨Z725,Z4412,Z725,Z725⟩,⟨(R u30 Z1519 30),Z5497,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2554,(R (R Z7178 u77 77) u98 98),Z2554,Z2554⟩,Z3384⟩,⟨⟨Z918,Z4600,Z918,Z918⟩,⟨Z1814,(R (R Z5878 u6 6) u70 70),Z1814,Z1814⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7811 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4080,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1180,Z5096,Z1180,Z1180⟩,⟨(R u44 Z2224 44),(R (R Z6914 u6 6) u70 70),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u27 Z531 27),Z4272,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1391 91),Z5296,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2421,(R (R (R Z7014 u6 6) u70 70) u104 104),Z2421,Z2421⟩,Z3211⟩,⟨⟨Z775,Z4464,Z775,Z775⟩,⟨(R u27 Z1572 27),Z5587,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2590 u98 98),(R Z7339 u77 77),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3469⟩,⟨⟨(R u27 Z945 27),Z4652,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1893 101),(R (R Z6056 u6 6) u70 70),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u120 Z2781 120),Z3742⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4134,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1206,Z5125,Z1206,Z1206⟩,⟨(R u37 Z2285 37),(R (R Z6934 u6 6) u70 70),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u68 Z593 68),Z4320,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u91 Z1425 91),Z5410,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2444,(R (R Z7036 u6 6) u70 70),Z2444,Z2444⟩,Z3271⟩,⟨⟨Z807,Z4512,Z807,Z807⟩,⟨Z1631,(R Z5669 u36 36),Z1631,Z1631⟩,⟨Z2632,(R Z7465 u104 104),Z2632,Z2632⟩,Z3521⟩,⟨⟨(R Z1010 u4 4),Z4700,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u37 Z1961 37),(R (R Z6086 u6 6) u70 70),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z2830 u56 56),Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1015 u4 4),Z4726,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u37 Z1972 37),(R (R Z6094 u6 6) u70 70),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u120 Z2839 120)⟩,⟨⟨(R Z349 u72 72),Z4144,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u8 Z1218 8),Z5131,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z2296 37),(R (R Z6941 u6 6) u70 70),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u68 Z608 68),(R Z4332 u36 36),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1430 91),Z5425,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2450,(R Z7056 u77 77),Z2450,Z2450⟩,Z3283⟩,⟨⟨Z816,Z4528,Z816,Z816⟩,⟨Z1650,Z5693,Z1650,Z1650⟩,⟨Z2645,(R (R Z7523 u98 98) u104 104),Z2645,Z2645⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5057,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2112,(R Z6560 u98 98),Z2112,Z2112⟩,(R u120 (R Z2908 u104 104) 120)⟩,⟨⟨Z475,Z4180,Z475,Z475⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5159,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2365,(R (R Z6973 u6 6) u70 70),Z2365,Z2365⟩,(R u121 Z3137 121)⟩,⟨⟨(R u30 Z681 30),Z4378,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u30 Z1508 30),(R Z5465 u36 36),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u57 Z2490 57),Z7114,(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R u120 Z3307 120)⟩,⟨⟨Z896,(R Z4567 u36 36),Z896,Z896⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5765 u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u120 Z2684 120),(R Z7755 u98 98),(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z3620⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨(R (R Z1143 u85 85) u94 94),Z5082,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u44 Z2172 44),(R (R Z6900 u6 6) u70 70),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2941 121)⟩,⟨⟨Z501,Z4226,Z501,Z501⟩,⟨(R u91 Z1379 91),Z5184,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2392,(R (R (R Z7001 u6 6) u70 70) u104 104),Z2392,Z2392⟩,Z3192⟩,⟨⟨Z738,Z4424,Z738,Z738⟩,⟨(R u30 Z1526 30),Z5514,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2564,(R Z7228 u98 98),Z2564,Z2564⟩,Z3397⟩,⟨⟨Z926,Z4620,Z926,Z926⟩,⟨(R u37 Z1878 37),(R (R Z6034 u6 6) u70 70),(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u101 Z2734 101),Z3668⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4096,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1193,Z5103,Z1193,Z1193⟩,⟨(R u44 Z2233 44),(R (R (R Z6920 u6 6) u70 70) u77 77),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u91 Z550 91),Z4286,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1398 27),Z5321,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2432,(R (R Z7025 u6 6) u70 70),Z2432,Z2432⟩,Z3247⟩,⟨⟨Z784,(R Z4476 u36 36),Z784,Z784⟩,⟨(R u91 Z1590 91),Z5602,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2595,(R Z7424 u98 98),Z2595,Z2595⟩,Z3489⟩,⟨⟨(R u91 Z971 91),Z4668,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1898 101),(R (R Z6066 u6 6) u70 70),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u120 Z2793 120),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3810,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1027 68),Z4906,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1996 101),(R (R Z6099 u6 6) u70 70),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u120 Z2886 120)⟩,⟨⟨(R u8 Z362 8),(R Z4152 u36 36),(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1232,Z5137,Z1232,Z1232⟩,⟨(R u101 Z2313 101),(R (R Z6945 u6 6) u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3099 u108 108)⟩,⟨⟨Z634,Z4346,Z634,Z634⟩,⟨(R u21 Z1467 21),Z5432,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u44 Z2454 44),(R Z7067 u77 77),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3293⟩,⟨⟨(R Z825 u72 72),Z4542,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1654 u94 94),Z5700,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2651,(R Z7646 u98 98),Z2651,Z2651⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3839,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1096 21),Z5065,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u44 Z2131 44),(R (R (R Z6885 u6 6) u70 70) u77 77),(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R u57 Z2916 57)⟩,⟨⟨Z482,Z4188,Z482,Z482⟩,⟨Z1327,Z5164,Z1327,Z1327⟩,⟨Z2370,(R (R Z6978 u6 6) u70 70),Z2370,Z2370⟩,(R u121 Z3149 121)⟩,⟨⟨(R u30 Z690 30),Z4388,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u30 Z1512 30),Z5481,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u121 Z2529 121),(R Z7135 u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3313⟩,⟨⟨Z906,(R Z4580 u36 36),Z906,Z906⟩,⟨Z1765,Z5799,Z1765,Z1765⟩,⟨Z2688,(R Z7771 u104 104),Z2688,Z2688⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3885,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1147 u70 70) u94 94),Z5088,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2211,(R (R Z6905 u6 6) u70 70),Z2211,Z2211⟩,(R u121 Z2945 121)⟩,⟨⟨Z508,Z4246,Z508,Z508⟩,⟨(R u91 Z1383 91),Z5214,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2404,(R (R Z7006 u6 6) u70 70),Z2404,Z2404⟩,Z3201⟩,⟨⟨Z758,Z4436,Z758,Z758⟩,⟨(R u27 Z1559 27),(R Z5545 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2571,(R Z7295 u77 77),Z2571,Z2571⟩,Z3434⟩,⟨⟨Z931,Z4632,Z931,Z931⟩,⟨(R u37 Z1883 37),(R (R Z6042 u6 6) u70 70),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2771,Z3691⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z4120,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨(R Z1197 u85 85),Z5109,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2242 44),(R (R (R Z6926 u6 6) u70 70) u77 77),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z2980 121)⟩,⟨⟨Z560,Z4296,Z560,Z560⟩,⟨(R u27 Z1402 27),Z5357,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2436 44),(R (R Z7029 u6 6) u70 70),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3260⟩,⟨⟨(R u8 Z792 8),Z4490,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u91 Z1597 91),Z5636,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2613,Z7430,Z2613,Z2613⟩,Z3509⟩,⟨⟨(R u91 Z980 91),Z4676,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1903 101),(R (R (R Z6071 u6 6) u70 70) u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2797,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3816,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u68 Z1032 68),(R Z5018 u36 36),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z2000 101),(R Z6318 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u120 Z2892 120)⟩,⟨⟨(R u8 (R (R Z379 u4 4) u6 6) 8),Z4160,(R u8 (R (R Z379 u4 4) u6 6) 8),(R u8 (R (R Z379 u4 4) u6 6) 8)⟩,⟨(R u120 Z1240 120),Z5147,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2342,(R (R (R Z6951 u6 6) u70 70) u104 104),Z2342,Z2342⟩,(R Z3103 u108 108)⟩,⟨⟨(R Z643 u5 5),Z4360,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z5443,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨Z2465,Z7078,Z2465,Z2465⟩,(R u120 Z3298 120)⟩,⟨⟨Z830,Z4550,Z830,Z830⟩,⟨(R Z1658 u94 94),Z5731,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z7663 u104 104),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1102 21),Z5072,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2150,(R (R (R Z6891 u6 6) u70 70) u98 98),Z2150,Z2150⟩,(R u121 Z2932 121)⟩,⟨⟨Z486,Z4198,Z486,Z486⟩,⟨(R Z1354 u94 94),Z5172,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2377,(R (R (R Z6992 u6 6) u70 70) u98 98),Z2377,Z2377⟩,(R u30 Z3167 30)⟩,⟨⟨(R (R (R Z722 u70 70) u77 77) u94 94),Z4400,(R (R (R Z722 u70 70) u77 77) u94 94),(R (R (R Z722 u70 70) u77 77) u94 94)⟩,⟨(R u30 Z1516 30),Z5493,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2547,Z7162,Z2547,Z2547⟩,Z3339⟩,⟨⟨Z911,Z4594,Z911,Z911⟩,⟨Z1799,Z5820,Z1799,Z1799⟩,⟨Z2693,(R Z7804 u104 104),Z2693,Z2693⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4064,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1163 21),(R Z5092 u36 36),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z2220 u108 108),(R (R Z6911 u6 6) u70 70),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 Z2949 57)⟩,⟨⟨Z512,Z4260,Z512,Z512⟩,⟨(R u91 Z1388 91),Z5240,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2415,(R (R (R Z7011 u6 6) u70 70) u104 104),Z2415,Z2415⟩,(R Z3208 u94 94)⟩,⟨⟨Z770,Z4448,Z770,Z770⟩,⟨(R u27 Z1566 27),Z5574,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2582,(R Z7317 u77 77),Z2582,Z2582⟩,Z3446⟩,⟨⟨Z935,Z4646,Z935,Z935⟩,⟨(R u101 Z1890 101),(R (R Z6053 u6 6) u70 70),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R Z2778 u38 38),Z3726⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u72 72),Z4128,(R (R u68 Z193 68) u72 72),(R (R u68 Z193 68) u72 72)⟩,⟨Z1202,Z5116,Z1202,Z1202⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R (R Z6930 u6 6) u70 70) u77 77),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z2999⟩,⟨⟨(R u44 Z584 44),Z4312,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u91 Z1422 91),Z5400,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2441 44),(R (R Z7033 u6 6) u70 70),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3267⟩,⟨⟨Z800,Z4504,Z800,Z800⟩,⟨(R u30 Z1621 30),Z5660,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2626,(R Z7450 u98 98),Z2626,Z2626⟩,Z3515⟩,⟨⟨Z993,Z4688,Z993,Z993⟩,⟨Z1958,(R (R Z6082 u6 6) u70 70),Z1958,Z1958⟩,Z2824,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1044 21),Z5029,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u121 Z2093 121),(R Z6456 u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u120 Z2900 120)⟩,⟨⟨(R Z455 u77 77),Z4168,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5152 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2354 u38 38),(R (R Z6956 u6 6) u70 70),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u30 Z674 30),Z4368,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u30 Z1504 30),Z5452,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R Z2484 u108 108),Z7092,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3303⟩,⟨⟨(R u65 Z866 65),(R Z4560 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5745,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u120 Z2679 120),(R (R Z7733 u98 98) u104 104),(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z3604⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u30 Z1110 30),Z5077,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z6896 u6 6) u70 70),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R u121 Z2937 121)⟩,⟨⟨Z496,Z4212,Z496,Z496⟩,⟨(R Z1358 u94 94),Z5177,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2381,(R (R (R Z6997 u6 6) u70 70) u98 98),Z2381,Z2381⟩,(R u30 Z3178 30)⟩,⟨⟨Z726,Z4414,Z726,Z726⟩,⟨(R u30 Z1520 30),Z5498,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2557,(R (R Z7180 u77 77) u104 104),Z2557,Z2557⟩,Z3388⟩,⟨⟨Z920,Z4604,Z920,Z920⟩,⟨Z1815,(R (R Z6029 u6 6) u70 70),Z1815,Z1815⟩,⟨(R u37 Z2714 37),Z7836,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4084 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1181,Z5097,Z1181,Z1181⟩,⟨(R u44 Z2226 44),(R (R Z6915 u6 6) u70 70),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u91 Z541 91),(R Z4276 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1392 91),Z5297,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2427,(R (R (R Z7015 u6 6) u70 70) u104 104),Z2427,Z2427⟩,Z3219⟩,⟨⟨(R Z776 u77 77),Z4468,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u91 Z1580 91),Z5589,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2591 u98 98),(R (R Z7356 u77 77) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3470⟩,⟨⟨(R u27 Z954 27),Z4656,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1894 101),(R (R (R Z6061 u6 6) u70 70) u98 98),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2784,Z3743⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4136,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u8 Z1207 8),Z5127,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u37 Z2287 37),(R (R (R Z6936 u6 6) u70 70) u98 98),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u68 Z596 68),Z4322,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u91 Z1426 91),Z5415,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2446 44),(R Z7037 u77 77),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3274⟩,⟨⟨Z809,(R Z4516 u36 36),Z809,Z809⟩,⟨Z1640,Z5674,Z1640,Z1640⟩,⟨Z2639,Z7475,Z2639,Z2639⟩,Z3522⟩,⟨⟨Z1011,Z4704,Z1011,Z1011⟩,⟨(R u37 Z1962 37),(R (R Z6087 u6 6) u70 70),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u120 Z2833 120),Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3792,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u68 Z1018 68),Z4728,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1973 37),(R (R Z6096 u6 6) u70 70),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u120 Z2840 120)⟩,⟨⟨(R Z350 u72 72),Z4146,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1223 u56 56),Z5132,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z2304 101),(R (R Z6942 u6 6) u70 70),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3052⟩,⟨⟨(R Z614 u108 108),Z4336,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1447,Z5428,Z1447,Z1447⟩,⟨Z2451,(R (R Z7060 u77 77) u104 104),Z2451,Z2451⟩,(R Z3290 u56 56)⟩,⟨⟨Z819,Z4530,Z819,Z819⟩,⟨Z1651,Z5695,Z1651,Z1651⟩,⟨Z2646,(R Z7525 u98 98),Z2646,Z2646⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5058,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2117,(R Z6570 u104 104),Z2117,Z2117⟩,(R u120 (R Z2909 u104 104) 120)⟩,⟨⟨Z478,Z4182,Z478,Z478⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5160,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2367,(R (R (R Z6974 u6 6) u70 70) u104 104),Z2367,Z2367⟩,(R u121 Z3138 121)⟩,⟨⟨(R u30 Z683 30),Z4380,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u30 Z1509 30),(R Z5467 u36 36),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2511,Z7116,Z2511,Z2511⟩,(R u120 Z3308 120)⟩,⟨⟨Z898,(R Z4568 u36 36),Z898,Z898⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5771 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u120 Z2685 120),(R Z7756 u98 98),(R u120 Z2685 120),(R u120 Z2685 120)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3881,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1144 u70 70) u85 85),Z5083,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u44 Z2175 44),(R (R (R Z6901 u6 6) u70 70) u77 77),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2942 121)⟩,⟨⟨Z504,Z4228,Z504,Z504⟩,⟨(R u91 Z1380 91),Z5190,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2394,(R (R Z7003 u6 6) u70 70),Z2394,Z2394⟩,Z3195⟩,⟨⟨Z739,Z4426,Z739,Z739⟩,⟨Z1553,Z5525,Z1553,Z1553⟩,⟨Z2565,Z7232,Z2565,Z2565⟩,Z3415⟩,⟨⟨Z927,Z4622,Z927,Z927⟩,⟨(R u37 Z1879 37),(R (R Z6036 u6 6) u70 70),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u101 Z2738 101),Z3670⟩⟩,⟨⟨⟨(R u68 Z183 68),Z4098,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1194,Z5104,Z1194,Z1194⟩,⟨(R u44 Z2235 44),(R (R (R (R Z6922 u6 6) u70 70) u77 77) u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z554 91),Z4288,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1399 27),Z5322,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2433,(R (R Z7026 u6 6) u70 70),Z2433,Z2433⟩,Z3251⟩,⟨⟨(R u8 Z785 8),Z4480,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u91 Z1591 91),Z5605,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2600,(R Z7426 u104 104),Z2600,Z2600⟩,Z3491⟩,⟨⟨(R u91 Z973 91),Z4670,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1899 101),(R (R Z6068 u6 6) u70 70),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u120 Z2794 120),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3811,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1028,Z4953,Z1028,Z1028⟩,⟨(R u101 Z1997 101),(R (R Z6100 u6 6) u70 70),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u120 Z2887 120)⟩,⟨⟨(R u8 Z363 8),Z4154,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u120 Z1234 120),Z5141,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u101 Z2316 101),(R (R Z6947 u6 6) u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3100⟩,⟨⟨(R Z639 u5 5),Z4348,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R (R (R Z1494 u77 77) u85 85) u94 94),(R Z5433 u36 36),(R (R (R Z1494 u77 77) u85 85) u94 94),(R (R (R Z1494 u77 77) u85 85) u94 94)⟩,⟨Z2455,Z7068,Z2455,Z2455⟩,Z3294⟩,⟨⟨(R Z827 u72 72),Z4544,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1655 u94 94),(R Z5711 u36 36),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2656,(R Z7648 u98 98),Z2656,Z2656⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3841,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 (R u21 Z1097 21) 30),Z5066,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u44 Z2132 44),(R (R Z6886 u6 6) u70 70),(R u44 Z2132 44),(R u44 Z2132 44)⟩,(R u57 Z2929 57)⟩,⟨⟨Z483,Z4192,Z483,Z483⟩,⟨Z1331,Z5165,Z1331,Z1331⟩,⟨Z2371,(R (R Z6979 u6 6) u70 70),Z2371,Z2371⟩,(R u121 Z3150 121)⟩,⟨⟨Z710,Z4390,Z710,Z710⟩,⟨(R u30 Z1513 30),Z5487,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2537,(R Z7148 u104 104),Z2537,Z2537⟩,Z3321⟩,⟨⟨Z908,(R Z4584 u36 36),Z908,Z908⟩,⟨(R Z1786 u36 36),Z5801,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u120 Z2690 120),(R Z7774 u104 104),(R u120 Z2690 120),(R u120 Z2690 120)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3888,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1148,Z5089,Z1148,Z1148⟩,⟨Z2214,(R (R (R Z6907 u6 6) u70 70) u98 98),Z2214,Z2214⟩,Z2946⟩,⟨⟨Z509,Z4248,Z509,Z509⟩,⟨(R u91 Z1384 91),Z5215,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2406,(R (R Z7007 u6 6) u70 70),Z2406,Z2406⟩,Z3205⟩,⟨⟨Z759,Z4440,Z759,Z759⟩,⟨(R u27 Z1560 27),Z5557,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2574,(R (R Z7297 u77 77) u98 98),Z2574,Z2574⟩,Z3441⟩,⟨⟨Z932,Z4638,Z932,Z932⟩,⟨(R u37 Z1885 37),(R (R Z6044 u6 6) u70 70),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R (R Z2774 u38 38) u56 56),Z3692⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z4122,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨(R Z1198 u85 85),Z5112,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R (R Z6927 u6 6) u70 70) u77 77),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R u121 Z2981 121)⟩,⟨⟨Z565,Z4302,Z565,Z565⟩,⟨(R u27 Z1403 27),Z5361,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2437,(R (R Z7030 u6 6) u70 70),Z2437,Z2437⟩,Z3262⟩,⟨⟨(R u8 Z794 8),Z4492,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1598 91),Z5641,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2616,Z7431,Z2616,Z2616⟩,Z3510⟩,⟨⟨(R u91 Z982 91),Z4682,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1904 101),(R (R (R Z6072 u6 6) u70 70) u104 104),(R u101 Z1904 101),(R u101 Z1904 101)⟩,Z2804,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u68 Z1034 68),Z5021,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6353,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u120 Z2894 120)⟩,⟨⟨(R u1 Z411 1),Z4162,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u120 Z1242 120),(R Z5148 u36 36),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2348,(R (R Z6953 u6 6) u70 70),Z2348,Z2348⟩,Z3105⟩,⟨⟨(R Z644 u5 5),Z4362,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u30 Z1501 30),(R Z5444 u36 36),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2471,Z7079,Z2471,Z2471⟩,(R u120 Z3299 120)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4552,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1659,Z5736,Z1659,Z1659⟩,⟨(R (R Z2673 u36 36) u56 56),Z7673,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3598⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨(R u30 (R u21 Z1104 21) 30),Z5073,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨Z2162,(R (R Z6892 u6 6) u70 70),Z2162,Z2162⟩,(R u121 Z2933 121)⟩,⟨⟨Z488,Z4204,Z488,Z488⟩,⟨(R Z1355 u94 94),Z5173,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2378,(R (R (R (R Z6993 u6 6) u70 70) u98 98) u104 104),Z2378,Z2378⟩,Z3169⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4404,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u30 Z1517 30),Z5494,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2552,Z7167,Z2552,Z2552⟩,Z3341⟩,⟨⟨Z913,Z4596,Z913,Z913⟩,⟨Z1801,Z5825,Z1801,Z1801⟩,⟨Z2697,(R Z7807 u104 104),Z2697,Z2697⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4066,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1164 21),Z5093,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2221 u108 108),(R (R Z6912 u6 6) u70 70),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u27 Z518 27),Z4264,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1389 91),Z5283,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2418,(R (R (R Z7012 u6 6) u70 70) u104 104),Z2418,Z2418⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z771 u77 77),Z4452,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u27 Z1570 27),Z5576,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2585,(R (R Z7333 u77 77) u98 98),Z2585,Z2585⟩,Z3447⟩,⟨⟨Z936,Z4648,Z936,Z936⟩,⟨(R u101 Z1891 101),(R (R Z6054 u6 6) u70 70),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R (R Z2779 u38 38) u56 56),Z3727⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4130,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1203,(R Z5117 u36 36),Z1203,Z1203⟩,⟨Z2276,(R (R (R Z6931 u6 6) u70 70) u77 77),Z2276,Z2276⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z586 u4 4),Z4316,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u91 Z1423 91),Z5401,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2442 44),(R (R Z7034 u6 6) u70 70),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3268⟩,⟨⟨Z804,Z4506,Z804,Z804⟩,⟨(R u30 Z1622 30),Z5661,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2627,(R Z7462 u104 104),Z2627,Z2627⟩,Z3517⟩,⟨⟨Z1002,Z4690,Z1002,Z1002⟩,⟨(R u37 Z1959 37),(R (R Z6084 u6 6) u70 70),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z2827 u56 56),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1051 21),Z5033,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u121 Z2102 121),(R (R Z6537 u98 98) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u120 Z2903 120)⟩,⟨⟨Z459,Z4170,Z459,Z459⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5154 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2355 u38 38),(R (R Z6957 u6 6) u70 70),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u57 Z3118 57)⟩,⟨⟨Z675,Z4372,Z675,Z675⟩,⟨(R u30 Z1505 30),Z5461,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R Z2485 u104 104),(R Z7108 u98 98),(R Z2485 u104 104),(R Z2485 u104 104)⟩,(R u120 Z3304 120)⟩,⟨⟨(R Z878 u85 85),(R Z4562 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5756 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u120 Z2680 120),(R Z7737 u98 98),(R u120 Z2680 120),(R u120 Z2680 120)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3868,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u30 Z1113 30),(R Z5078 u36 36),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R Z2168 u98 98),(R (R Z6897 u6 6) u70 70),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u121 Z2938 121)⟩,⟨⟨Z497,(R Z4216 u36 36),Z497,Z497⟩,⟨(R u27 Z1364 27),Z5178,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2382,(R (R (R Z6998 u6 6) u70 70) u98 98),Z2382,Z2382⟩,Z3179⟩,⟨⟨Z728,Z4416,Z728,Z728⟩,⟨(R u30 Z1521 30),Z5506,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2558,(R Z7192 u98 98),Z2558,Z2558⟩,Z3390⟩,⟨⟨Z921,Z4610,Z921,Z921⟩,⟨Z1817,(R (R Z6030 u6 6) u70 70),Z1817,Z1817⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7849,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3663⟩⟩,⟨⟨⟨(R u68 Z175 68),Z4088,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1182,Z5099,Z1182,Z1182⟩,⟨(R u44 Z2227 44),(R (R Z6916 u6 6) u70 70),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u91 Z544 91),Z4278,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1393 91),Z5313,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2429,(R (R Z7022 u6 6) u70 70),Z2429,Z2429⟩,Z3233⟩,⟨⟨Z777,Z4470,Z777,Z777⟩,⟨(R u91 Z1584 91),Z5591,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2592 u98 98),(R (R Z7371 u77 77) u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3471⟩,⟨⟨(R u91 Z964 91),Z4662,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1895 101),(R (R (R Z6062 u6 6) u70 70) u98 98),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u120 Z2790 120),Z3745⟩⟩,⟨⟨⟨Z346,Z4138,Z346,Z346⟩,⟨(R u8 Z1209 8),(R Z5128 u36 36),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 Z2290 37),(R (R Z6937 u6 6) u70 70),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u68 Z602 68),Z4324,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u91 Z1427 91),Z5417,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2447 44),(R Z7043 u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3276⟩,⟨⟨Z810,Z4520,Z810,Z810⟩,⟨Z1641,Z5687,Z1641,Z1641⟩,⟨Z2641,(R Z7502 u98 98),Z2641,Z2641⟩,Z3524⟩,⟨⟨(R Z1012 u4 4),Z4708,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u37 Z1969 37),(R (R Z6088 u6 6) u70 70),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u120 Z2834 120),Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3795,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1021 68),Z4730,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1974 37),(R (R Z6097 u6 6) u70 70),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u120 Z2841 120)⟩,⟨⟨Z352,Z4148,Z352,Z352⟩,⟨Z1229,Z5135,Z1229,Z1229⟩,⟨(R u101 Z2307 101),(R (R Z6943 u6 6) u70 70),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u44 Z3069 44)⟩,⟨⟨Z621,Z4338,Z621,Z621⟩,⟨(R u30 (R u21 Z1455 21) 30),Z5430,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨(R u44 Z2452 44),(R Z7062 u77 77),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3291⟩,⟨⟨Z822,Z4532,Z822,Z822⟩,⟨Z1652,Z5696,Z1652,Z1652⟩,⟨Z2647,(R Z7529 u98 98),Z2647,Z2647⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5061,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u44 Z2128 44),(R Z6618 u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u120 (R Z2910 u104 104) 120)⟩,⟨⟨Z480,Z4184,Z480,Z480⟩,⟨Z1307,Z5162,Z1307,Z1307⟩,⟨Z2368,(R (R Z6976 u6 6) u70 70),Z2368,Z2368⟩,(R u121 Z3143 121)⟩,⟨⟨Z684,(R Z4384 u36 36),Z684,Z684⟩,⟨(R u30 Z1510 30),(R Z5468 u36 36),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u121 Z2516 121),(R Z7133 u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3309⟩,⟨⟨Z901,(R Z4572 u36 36),Z901,Z901⟩,⟨(R (R Z1735 u36 36) u38 38),Z5789,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u120 Z2686 120),(R Z7761 u98 98),(R u120 Z2686 120),(R u120 Z2686 120)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3882,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u94 94),Z5085,(R (R (R Z1145 u70 70) u85 85) u94 94),(R (R (R Z1145 u70 70) u85 85) u94 94)⟩,⟨Z2181,(R (R Z6902 u6 6) u70 70),Z2181,Z2181⟩,(R u121 Z2943 121)⟩,⟨⟨Z506,Z4230,Z506,Z506⟩,⟨(R u91 Z1381 91),Z5191,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2401,(R (R Z7004 u6 6) u70 70),Z2401,Z2401⟩,Z3196⟩,⟨⟨Z755,Z4428,Z755,Z755⟩,⟨(R u27 Z1554 27),Z5530,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2567,(R Z7252 u98 98),Z2567,Z2567⟩,Z3417⟩,⟨⟨Z929,Z4624,Z929,Z929⟩,⟨(R u37 Z1880 37),(R (R (R Z6038 u6 6) u70 70) u77 77),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u101 Z2740 101),Z3689⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4112,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R Z1195 u85 85),Z5106,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2236 44),(R (R (R Z6923 u6 6) u70 70) u77 77),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z555 91),Z4290,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1400 27),Z5334,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2434,(R (R Z7027 u6 6) u70 70),Z2434,Z2434⟩,Z3257⟩,⟨⟨(R u8 Z786 8),Z4486,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u91 Z1592 91),Z5606,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2601,Z7428,Z2601,Z2601⟩,Z3495⟩,⟨⟨(R u91 Z977 91),Z4672,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1901 101),(R (R (R Z6069 u6 6) u70 70) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u120 Z2795 120),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3813,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1029 68),(R Z5013 u36 36),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1998 101),Z6210,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u120 Z2889 120)⟩,⟨⟨(R u8 Z373 8),Z4156,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u120 Z1236 120),Z5145,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2329,(R (R (R Z6949 u6 6) u70 70) u98 98),Z2329,Z2329⟩,(R Z3101 u108 108)⟩,⟨⟨(R Z640 u5 5),Z4352,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5436,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2459,Z7070,Z2459,Z2459⟩,(R u120 Z3295 120)⟩,⟨⟨(R Z828 u72 72),Z4546,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1656 u94 94),Z5719,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2662,(R Z7649 u98 98),Z2662,Z2662⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1099 21),Z5067,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u44 Z2133 44),(R (R Z6887 u6 6) u70 70),(R u44 Z2133 44),(R u44 Z2133 44)⟩,(R u121 Z2930 121)⟩,⟨⟨Z484,Z4194,Z484,Z484⟩,⟨Z1347,Z5169,Z1347,Z1347⟩,⟨Z2374,(R (R Z6980 u6 6) u70 70),Z2374,Z2374⟩,Z3155⟩,⟨⟨(R (R (R Z718 u70 70) u77 77) u94 94),Z4396,(R (R (R Z718 u70 70) u77 77) u94 94),(R (R (R Z718 u70 70) u77 77) u94 94)⟩,⟨(R u30 Z1514 30),Z5488,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2541,(R Z7151 u104 104),Z2541,Z2541⟩,Z3325⟩,⟨⟨Z909,(R Z4588 u36 36),Z909,Z909⟩,⟨(R Z1787 u36 36),Z5814,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u120 Z2691 120),Z7789,(R u120 Z2691 120),(R u120 Z2691 120)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4052,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u21 Z1151 21),Z5090,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2217 u108 108),(R (R Z6908 u6 6) u70 70),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z2947 57)⟩,⟨⟨Z510,Z4250,Z510,Z510⟩,⟨(R u91 Z1385 91),Z5216,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2407,(R (R Z7008 u6 6) u70 70),Z2407,Z2407⟩,(R Z3206 u94 94)⟩,⟨⟨Z760,Z4444,Z760,Z760⟩,⟨(R u27 Z1564 27),Z5566,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2578,(R Z7302 u77 77),Z2578,Z2578⟩,Z3443⟩,⟨⟨Z933,Z4640,Z933,Z933⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6046 u6 6) u70 70),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R (R Z2776 u38 38) u56 56),Z3694⟩⟩,⟨⟨⟨(R u68 Z191 68),Z4124,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨Z1199,Z5113,Z1199,Z1199⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R (R Z6928 u6 6) u70 70) u77 77),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u44 Z572 44),Z4304,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u27 Z1404 27),(R Z5376 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2439,(R (R Z7031 u6 6) u70 70),Z2439,Z2439⟩,Z3264⟩,⟨⟨(R u8 Z795 8),Z4496,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1606,(R Z5653 u36 36),Z1606,Z1606⟩,⟨Z2618,(R Z7447 u98 98),Z2618,Z2618⟩,Z3512⟩,⟨⟨Z985,Z4684,Z985,Z985⟩,⟨(R u101 Z1939 101),(R (R Z6078 u6 6) u70 70),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2806,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3818,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1035 68),Z5022,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z2064,(R Z6364 u98 98),Z2064,Z2064⟩,(R u120 Z2896 120)⟩,⟨⟨(R u65 Z434 65),Z4164,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u120 Z1245 120),(R Z5150 u36 36),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R Z2351 u38 38),(R (R Z6954 u6 6) u70 70),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨Z671,Z4364,Z671,Z671⟩,⟨(R u30 Z1502 30),Z5447,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2477,(R Z7085 u98 98),Z2477,Z2477⟩,(R u120 Z3301 120)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4554 u36 36),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5740,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u120 Z2674 120),Z7674,(R u120 Z2674 120),(R u120 Z2674 120)⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u30 Z1106 30),Z5074,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R (R Z6893 u6 6) u70 70) u104 104),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 Z2934 121)⟩,⟨⟨Z491,Z4206,Z491,Z491⟩,⟨(R Z1356 u94 94),Z5175,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2379,(R (R (R Z6995 u6 6) u70 70) u98 98),Z2379,Z2379⟩,(R u30 Z3173 30)⟩,⟨⟨Z724,Z4410,Z724,Z724⟩,⟨(R u30 Z1518 30),Z5496,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2553,(R Z7176 u77 77),Z2553,Z2553⟩,Z3382⟩,⟨⟨Z914,Z4598,Z914,Z914⟩,⟨Z1813,Z5851,Z1813,Z1813⟩,⟨(R u37 Z2703 37),(R Z7810 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4074,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1173,Z5095,Z1173,Z1173⟩,⟨Z2222,(R (R Z6913 u6 6) u70 70),Z2222,Z2222⟩,(R u57 Z2951 57)⟩,⟨⟨(R u27 Z522 27),Z4268,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1390 91),Z5295,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2420,(R (R (R Z7013 u6 6) u70 70) u104 104),Z2420,Z2420⟩,(R Z3210 u94 94)⟩,⟨⟨(R Z773 u77 77),Z4460,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u27 Z1571 27),Z5585,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2588 u98 98),(R Z7337 u77 77),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3449⟩,⟨⟨(R u27 Z941 27),Z4650,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1892 101),(R (R Z6055 u6 6) u70 70),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u120 Z2780 120),Z3729⟩⟩,⟨⟨⟨Z300,Z4132,Z300,Z300⟩,⟨(R u8 Z1204 8),Z5120,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u37 Z2278 37),(R (R Z6932 u6 6) u70 70),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z592,Z4318,Z592,Z592⟩,⟨(R u91 Z1424 91),Z5402,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2443,(R (R Z7035 u6 6) u70 70),Z2443,Z2443⟩,Z3270⟩,⟨⟨Z806,Z4508,Z806,Z806⟩,⟨Z1626,(R Z5667 u36 36),Z1626,Z1626⟩,⟨Z2630,(R Z7464 u104 104),Z2630,Z2630⟩,Z3519⟩,⟨⟨Z1004,Z4692,Z1004,Z1004⟩,⟨(R u37 Z1960 37),(R (R Z6085 u6 6) u70 70),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R Z2829 u56 56),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3824,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5039,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u121 Z2106 121),(R Z6554 u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u120 (R Z2906 u104 104) 120)⟩,⟨⟨Z471,Z4172,Z471,Z471⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5155 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2356,(R (R Z6958 u6 6) u70 70),Z2356,Z2356⟩,(R u121 Z3132 121)⟩,⟨⟨(R u30 Z677 30),Z4374,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u30 Z1506 30),Z5462,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7112,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,(R u120 Z3305 120)⟩,⟨⟨Z883,(R Z4564 u36 36),Z883,Z883⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5761 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2681,(R (R Z7744 u98 98) u104 104),Z2681,Z2681⟩,Z3616⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3874,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1134,Z5079,Z1134,Z1134⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6898 u6 6) u70 70),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R u121 Z2939 121)⟩,⟨⟨Z498,Z4220,Z498,Z498⟩,⟨(R u27 Z1377 27),Z5180,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2388,(R (R (R Z6999 u6 6) u70 70) u98 98),Z2388,Z2388⟩,Z3186⟩,⟨⟨Z731,Z4420,Z731,Z731⟩,⟨(R u30 Z1522 30),Z5507,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨Z2560,Z7196,Z2560,Z2560⟩,Z3394⟩,⟨⟨Z922,Z4612,Z922,Z922⟩,⟨(R u68 Z1854 68),(R (R Z6031 u6 6) u70 70),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u101 Z2729 101),Z3665⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4092,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1183,Z5100,Z1183,Z1183⟩,⟨(R u44 Z2229 44),(R (R (R Z6917 u6 6) u70 70) u77 77),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u91 Z546 91),Z4280,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1396 27),Z5315,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2430,(R (R Z7023 u6 6) u70 70),Z2430,Z2430⟩,Z3234⟩,⟨⟨(R u8 Z779 8),Z4472,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u91 Z1585 91),Z5596,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2593 u98 98),(R (R Z7376 u77 77) u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3475⟩,⟨⟨(R u91 Z967 91),Z4664,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1896 101),(R (R (R Z6063 u6 6) u70 70) u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u120 Z2791 120),Z3746⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4140,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u8 Z1213 8),Z5129,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u37 Z2291 37),(R (R (R Z6938 u6 6) u70 70) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z603,Z4326,Z603,Z603⟩,⟨(R u91 Z1428 91),(R Z5421 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2448 44),Z7047,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3277⟩,⟨⟨Z813,Z4524,Z813,Z813⟩,⟨Z1642,Z5690,Z1642,Z1642⟩,⟨Z2642,Z7503,Z2642,Z2642⟩,Z3525⟩,⟨⟨(R Z1013 u4 4),Z4722,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u37 Z1970 37),(R (R Z6090 u6 6) u70 70),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u120 Z2836 120),Z3786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27922 ok27922)
