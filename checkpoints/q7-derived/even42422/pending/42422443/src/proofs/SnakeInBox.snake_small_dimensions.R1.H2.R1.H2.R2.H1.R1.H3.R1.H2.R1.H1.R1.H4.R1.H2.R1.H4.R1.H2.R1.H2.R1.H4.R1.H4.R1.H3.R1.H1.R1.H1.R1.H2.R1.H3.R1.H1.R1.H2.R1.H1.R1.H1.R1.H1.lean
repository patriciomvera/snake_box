import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s18726 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15302459492) (lf 57349) (lf 57349)) (node (lf 1062946280693858444) (lf 130851279847436) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 140202699612319) (lf 141303956250849)) (node (node (lf 106507) (lf 8855274910680699322396) (lf 106507) (lf 106507)) (node (lf 12953526425) (lf 130852890460196) (lf 12953526425) (lf 12953526425)) (lf 7315742819) (lf 3162443)) (node (node (lf 1261038683667202056) (lf 9372080988917983051816) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 179226167328774) (lf 70926083956785) (lf 16107724912)) (node (node (lf 88255274378863047984037892) (lf 9150621013826612281444) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14967038163) (lf 8658067565) (lf 1080990367493259366))) (node (node (node (lf 1335443) (lf 136354743648356) (lf 1335443) (lf 1335443)) (node (lf 11216124826914795126824) (lf 96766553096206) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 15101321425) (lf 3227913)) (node (node (lf 7527046286980775231620) (lf 9150548916650155622428) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8389091381) (lf 130856648556636) (lf 8389091381) (lf 8389091381)) (lf 139104396091627) (lf 3318163)) (node (node (lf 120409073901723) (lf 9371909854331165917228) (lf 120409073901723) (lf 120409073901723)) (lf 1925339) (lf 2056437) (lf 1144021518340046878)) (node (node (lf 8412526037914533249156) (lf 78074452492296) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 16711753881) (lf 2089087) (lf 138548935098396))) (node (node (node (lf 11074084997) (lf 8264852999531353325596) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 122055723565076) (lf 1482805) (lf 1482805)) (lf 827429) (lf 3490073)) (node (node (lf 46730922074131) (lf 9371720695450234617886) (lf 46730922074131) (lf 46730922074131)) (node (lf 8523341871) (lf 120958090969136) (lf 8523341871) (lf 8523341871)) (lf 62129856897071) (lf 3539315)) (node (node (lf 6241361933) (lf 9298023803242437673012) (lf 6241361933) (lf 6241361933)) (lf 909391) (lf 16980582645) (lf 1026927929907249210)) (node (node (lf 3288670245) (lf 8781641045777941495816) (lf 3288670245) (lf 3288670245)) (lf 14967070875) (lf 70927023841377) (lf 131952670539816))) (node (node (node (lf 1122313) (lf 6862963500321660567580) (lf 1122313) (lf 1122313)) (node (lf 1564839) (lf 90170288537626) (lf 1564839) (lf 1564839)) (lf 130857387704486) (lf 3473719)) (node (node (lf 2080579607) (lf 9371810772940340330536) (lf 2080579607) (lf 2080579607)) (node (lf 8657575985) (lf 140753327095916) (lf 8657575985) (lf 8657575985)) (lf 1974385) (lf 13087506460)) (node (node (lf 105014032031887) (lf 9372026958916594040896) (lf 105014032031887) (lf 105014032031887)) (lf 131956429430988) (lf 140754200461496) (lf 136352865214584)) (node (node (lf 26941055082509) (lf 114358605185036) (lf 26941055082509) (lf 26941055082509)) (lf 139103322218653) (lf 70926620958785) (lf 125356405981236)))) (node (node (node (node (lf 9518673074317735018500) (lf 16913072252) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 131403519221927) (lf 8781587004781436207116) (lf 131403519221927) (lf 131403519221927)) (lf 1144037465621446814) (lf 9482770506747171700960)) (node (node (lf 1171595) (lf 9298023790048298139676) (lf 1171595) (lf 1171595)) (node (lf 16711622809) (lf 1802332) (lf 16711622809) (lf 16711622809)) (lf 16040943843) (lf 3211601)) (node (node (lf 101715094446217) (lf 7084387488397454164012) (lf 101715094446217) (lf 101715094446217)) (lf 13960290440) (lf 141303419363537) (lf 109964250251288)) (node (node (lf 99517413499043) (lf 9298276031209849946212) (lf 99517413499043) (lf 99517413499043)) (lf 16711950551) (lf 141304224768221) (lf 1135039060579942512))) (node (node (node (lf 1089541) (lf 136354877866086) (lf 1089541) (lf 1089541)) (node (lf 132503030849709) (lf 130851414065166) (lf 132503030849709) (lf 132503030849709)) (lf 17248821469) (lf 3195149)) (node (node (lf 9961593105863866925062) (lf 9150593952646429409308) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362510381) (lf 140752387571806) (lf 4362510381) (lf 4362510381)) (lf 139104396091621) (lf 3211625)) (node (node (lf 8043618171440365453450) (lf 9371954890327439704108) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 14832771277) (lf 2056403) (lf 1080971124227833896)) (node (node (lf 6912598055) (lf 6493947543058389352456) (lf 6912598055) (lf 6912598055)) (lf 1117015867253129368) (lf 141304358985951) (lf 123155906297886))) (node (node (node (lf 1105927) (lf 6346436651858344083484) (lf 1105927) (lf 1105927)) (node (lf 134702322458773) (lf 90169885884436) (lf 134702322458773) (lf 134702322458773)) (lf 134156258156770) (lf 3244315)) (node (node (lf 99516071190675) (lf 8264916056523206393896) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953575583) (lf 140749300564016) (lf 12953575583) (lf 12953575583)) (lf 110620845065368920025317422) (lf 3449251)) (node (node (lf 121506572181645) (lf 9298023806540972556346) (lf 121506572181645) (lf 121506572181645)) (lf 7449731087) (lf 16980549861) (lf 1080969473014235200)) (node (node (lf 92919941079177) (lf 81373255860236) (lf 92919941079177) (lf 92919941079177)) (lf 1810525) (lf 70927023808577) (lf 98967589650476))) (node (node (node (lf 1188972293469052932) (lf 8412490002516081475612) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 3825639449) (lf 129752707727386) (lf 3825639449) (lf 3825639449)) (lf 8121098343) (lf 3547567)) (node (node (lf 14429659287) (lf 1117002670025932840) (lf 14429659287) (lf 14429659287)) (node (lf 106115624272048) (lf 8781641067768174051376) (lf 106115624272048) (lf 106115624272048)) (lf 62129856946225) (lf 13087653934)) (node (node (lf 855771350710796430) (lf 1035953272043389028) (lf 855771350710796430) (lf 855771350710796430)) (lf 14698602707) (lf 17114833147) (lf 1135023667417153620)) (node (node (lf 59926672416781) (lf 130851279847436) (lf 59926672416781) (lf 59926672416781)) (lf 9298167940976811344028) (lf 141304359002337) (lf 105565599039546)))) (node (node (node (node (lf 1335429) (lf 123159664394326) (lf 1335429) (lf 1335429)) (node (lf 131403384938639) (lf 8707863078881247084556) (lf 131403384938639) (lf 131403384938639)) (lf 70925010329681) (lf 3252619)) (node (node (lf 1206988890263601156) (lf 1035937875927810076) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 137451705688218) (lf 2097280) (lf 137451705688218) (lf 137451705688218)) (lf 68727060930667) (lf 3391829)) (node (node (lf 828746454143238280) (lf 8855301941074556616748) (lf 828746454143238280) (lf 828746454143238280)) (lf 876635) (lf 141303419347121) (lf 756690508633669660)) (node (node (lf 125905692598437) (lf 9372063014101892137072) (lf 125905692598437) (lf 125905692598437)) (lf 15101239497) (lf 141304224653533) (lf 92369446043676))) (node (node (node (lf 1409392645) (lf 139654083887216) (lf 1409392645) (lf 1409392645)) (node (lf 106114751766697) (lf 84672327663636) (lf 106114751766697) (lf 106114751766697)) (lf 15772459235) (lf 3162383)) (node (node (lf 783713206178758790) (lf 9298185919634883772444) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8389042221) (lf 129753378816036) (lf 8389042221) (lf 8389042221)) (lf 139104127590573) (lf 3244397)) (node (node (lf 1946378261) (lf 9298276000423524368428) (lf 1946378261) (lf 1946378261)) (lf 14832738445) (lf 8389599349) (lf 109964250480692)) (node (node (lf 15503532199) (lf 122054918258696) (lf 15503532199) (lf 15503532199)) (lf 6241869851) (lf 1153061709118554334) (lf 139648580960286))) (node (node (node (lf 73735) (lf 7895963154052764991516) (lf 73735) (lf 73735)) (node (lf 1098979476296204436) (lf 120956211920916) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1099008066820260004) (lf 3309861)) (node (node (lf 99516071190661) (lf 9297969753449839362088) (lf 99516071190661) (lf 99516071190661)) (node (lf 17114325179) (lf 130855843250256) (lf 17114325179) (lf 17114325179)) (lf 132507192058031) (lf 3219847)) (node (node (lf 990878240020267148) (lf 9298185936127558189114) (lf 990878240020267148) (lf 990878240020267148)) (lf 184725470322766) (lf 16443547829) (lf 1144021520621748288)) (node (node (lf 101716705222793) (lf 84671790792716) (lf 101716705222793) (lf 101716705222793)) (lf 68725718556701) (lf 70926889590897) (lf 123156845821996))) (node (node (node (lf 110512261111941) (lf 8412499009715336232988) (lf 110512261111941) (lf 110512261111941)) (node (lf 3825541145) (lf 8191345245313766752282) (lf 3825541145) (lf 3825541145)) (lf 7584129065) (lf 3260741)) (node (node (lf 14429708439) (lf 9371954888128416448552) (lf 14429708439) (lf 14429708439)) (node (lf 1153027620231119024) (lf 8781650099156684619868) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 62129856716849) (lf 1638595)) (node (node (lf 999903581552427150) (lf 1080990367828803686) (lf 999903581552427150) (lf 999903581552427150)) (lf 12544308438262509879316) (lf 17114816747) (lf 1026943873429831776)) (node (node (lf 97318390243469) (lf 8191093036038052151308) (lf 97318390243469) (lf 97318390243469)) (lf 1826911) (lf 141304358904033) (lf 138550948364346)))) (node (node (node (node (lf 1597575) (lf 138553498501216) (lf 1597575) (lf 1597575)) (node (lf 35737416622125) (lf 9445804899425009385484) (lf 35737416622125) (lf 35737416622125)) (lf 1585337444088905808) (lf 3547567)) (node (node (lf 774704907278172292) (lf 8412670146501176623132) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362559517) (lf 130853695766576) (lf 4362559517) (lf 4362559517)) (lf 13429788193594314407980) (lf 3539287)) (node (node (lf 85232590957989897410068490) (lf 1026930677746794540) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1925325) (lf 1153054011731837104) (lf 1080949681804935196)) (node (node (lf 125906229436549) (lf 76974940848136) (lf 125906229436549) (lf 125906229436549)) (lf 16711852185) (lf 1153060609606975708) (lf 125354795368476))) (node (node (node (lf 172037) (lf 6641584554839210524696) (lf 172037) (lf 172037)) (node (lf 1080961229026328744) (lf 1212436) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1876069) (lf 3326223)) (node (node (lf 10403094675) (lf 9298275991627431346204) (lf 10403094675) (lf 10403094675)) (node (lf 4362592287) (lf 8191345250811324891172) (lf 4362592287) (lf 4362592287)) (lf 9298240007368015970476) (lf 3244399)) (node (node (lf 6241361947) (lf 8264979113515059462196) (lf 6241361947) (lf 6241361947)) (lf 6376005711) (lf 8389566565) (lf 1116999922052169780)) (node (node (lf 15503581351) (lf 120955406614536) (lf 15503581351) (lf 15503581351)) (lf 16846135515) (lf 1148555359906676926) (lf 105564391079976))) (node (node (node (lf 11208302727) (lf 8855193845887406506012) (lf 11208302727) (lf 11208302727)) (node (lf 1396149973103722518) (lf 8707655917696434176020) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 15973802210) (lf 3391797)) (node (node (lf 7822122132367603810436) (lf 7822284270745919422504) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9371810785588751483038) (lf 129757271130206) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1080995317913796782) (lf 3506559)) (node (node (lf 34636696870927) (lf 9298167925027583557696) (lf 34636696870927) (lf 34636696870927)) (lf 132506252353737) (lf 1693423836756607032) (lf 125357748936804)) (node (node (lf 828759099802173576) (lf 9445426597056309575692) (lf 828759099802173576) (lf 828759099802173576)) (lf 12839492372788973043740) (lf 70926889525313) (lf 138550008840236))) (node (node (node (lf 900812293645844612) (lf 9297969746852769595420) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12416622761) (lf 114360215797796) (lf 12416622761) (lf 12416622761)) (lf 1621361844068073512) (lf 3211591)) (node (node (lf 31337759285257) (lf 8855473075661373751336) (lf 31337759285257) (lf 31337759285257)) (lf 21744091220) (lf 62129722499121) (lf 15033983072)) (node (node (lf 1351717) (lf 1135043458961997944) (lf 1351717) (lf 1351717)) (lf 16443416725) (lf 16846119099) (lf 1035953265466703883)) (node (node (lf 96768634421388) (lf 114358605185036) (lf 96768634421388) (lf 96768634421388)) (lf 69825364418591) (lf 141304224751809) (lf 131954281152576))))) (node (node (node (node (node (lf 155653) (lf 15436677222) (lf 155653) (lf 155653)) (node (lf 1433647) (lf 140746884644876) (lf 1433647) (lf 1433647)) (lf 1144037465621479638) (lf 141303956250817)) (node (node (lf 122891) (lf 9150422815860589019164) (lf 122891) (lf 122891)) (node (lf 16711688377) (lf 140748495257636) (lf 16711688377) (lf 16711688377)) (lf 16040960235) (lf 3244363)) (node (node (lf 84122774184073) (lf 6862999537914772619308) (lf 84122774184073) (lf 84122774184073)) (lf 179227241070598) (lf 141303419363565) (lf 16644595832)) (node (node (lf 88255274414894044227608580) (lf 9298194966416557129828) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 122060220809366) (lf 8658067549) (lf 1117024658312331376))) (node (node (node (lf 1597587) (lf 138553766936676) (lf 1597587) (lf 1597587)) (node (lf 11216124835161333661736) (lf 120955809267726) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 17248821471) (lf 3293449)) (node (node (lf 1171471) (lf 9371909845535072895004) (lf 1171471) (lf 1171471)) (node (lf 3959791645) (lf 140752253354076) (lf 3959791645) (lf 3959791645)) (lf 132507057873069) (lf 3375457)) (node (node (lf 6862900449933387776138) (lf 8412724198492798189612) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1794187) (lf 2007267) (lf 109962438205480)) (node (node (lf 8412526040113556504708) (lf 81372987424776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1117015867253227720) (lf 70927023726687) (lf 139648446742556))) (node (node (node (lf 10000375941) (lf 8412426952121298173980) (lf 10000375941) (lf 10000375941)) (node (lf 3557072917) (lf 129752305074196) (lf 3557072917) (lf 3557072917)) (lf 7315693605) (lf 3522841)) (node (node (lf 46731190542357) (lf 9298023791147809767454) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341855) (lf 122057602613296) (lf 8523341855) (lf 8523341855)) (lf 61030076833839) (lf 3252619)) (node (node (lf 86322065875085) (lf 9298167918430513791028) (lf 86322065875085) (lf 86322065875085)) (lf 647183) (lf 16712114405) (lf 1144021520219095098)) (node (node (lf 2751766537) (lf 9445723832432693313544) (lf 2751766537) (lf 2751766537)) (lf 14698569883) (lf 70927023841345) (lf 136350717116456))) (node (node (node (lf 1188963496369373188) (lf 7084324429206577840156) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1564823) (lf 1261594) (lf 1564823) (lf 1564823)) (lf 7584145509) (lf 3277117)) (node (node (lf 5838675991) (lf 1026930677478359080) (lf 5838675991) (lf 5838675991)) (node (lf 11806492703664705568816) (lf 8191291214212866113584) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 7584211053) (lf 13087522846)) (node (node (lf 122606218076303) (lf 9298276011418640646208) (lf 122606218076303) (lf 122606218076303)) (lf 131956429430984) (lf 2056315) (lf 138551888470140)) (node (node (lf 59926672416805) (lf 120955675049996) (lf 59926672416805) (lf 59926672416805)) (lf 139103053717661) (lf 116061638510497148122693696) (lf 131953475846196)))) (node (node (node (node (lf 1106053) (lf 17047289982) (lf 1106053) (lf 1106053)) (node (lf 105015240155279) (lf 8191345237617185357836) (lf 105015240155279) (lf 105015240155279)) (lf 1843297) (lf 9482770506747171569856)) (node (node (lf 1269899) (lf 954873082634993692) (lf 1269899) (lf 1269899)) (node (lf 9150449853405299277976) (lf 1818718) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 16846282987) (lf 3244369)) (node (node (lf 10268876937) (lf 9150422824656682041388) (lf 10268876937) (lf 10268876937)) (lf 745551) (lf 141303419363505) (lf 1008913529116033048)) (node (node (lf 125906229436579) (lf 9150666050922397696102) (lf 125906229436579) (lf 125906229436579)) (lf 16711868617) (lf 139105067180253) (lf 1144046259834699888))) (node (node (node (lf 872488965) (lf 138553901154406) (lf 872488965) (lf 872488965)) (node (lf 106114751783081) (lf 140747018862606) (lf 106114751783081) (lf 106114751783081)) (lf 141302345474257) (lf 3244301)) (node (node (lf 86871016292486) (lf 9371954881531346681884) (lf 86871016292486) (lf 86871016292486)) (node (lf 4362510365) (lf 130857722298476) (lf 4362510365) (lf 4362510365)) (lf 132507057823949) (lf 3309929)) (node (node (lf 8043618172539877081226) (lf 8486529189186280128556) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 15906513101) (lf 1859795) (lf 1116999921246863400)) (node (node (lf 11342766243) (lf 90169080578056) (lf 11342766243) (lf 11342766243)) (lf 1117015867118911640) (lf 141304358887647) (lf 125354929586206))) (node (node (node (lf 1006706695) (lf 6862945485923151052828) (lf 1006706695) (lf 1006706695)) (node (lf 101167217803412) (lf 7674584206371291693076) (lf 101167217803412) (lf 101167217803412)) (lf 1099008066820260004) (lf 3326235)) (node (node (lf 99516339626131) (lf 8412490009113151242280) (lf 99516339626131) (lf 99516339626131)) (node (lf 17114341567) (lf 120960238452816) (lf 17114341567) (lf 17114341567)) (lf 140203907735787) (lf 3506553)) (node (node (lf 86321998758028) (lf 9298167921729048674362) (lf 86321998758028) (lf 86321998758028)) (lf 1712209) (lf 16980549845) (lf 1116998270033264704)) (node (node (lf 101716705222821) (lf 6493920523659648335884) (lf 101716705222821) (lf 101716705222821)) (lf 68725987057749) (lf 70927023743073) (lf 102266124582956))) (node (node (node (lf 92919001325703) (lf 8855211860285916020764) (lf 92919001325703) (lf 92919001325703)) (node (lf 8120639541) (lf 130852219371546) (lf 8120639541) (lf 8120639541)) (lf 7584145449) (lf 3178821)) (node (node (lf 10671546515) (lf 1135017068535447592) (lf 10671546515) (lf 10671546515)) (node (lf 1153027620231119024) (lf 8191345275000580702288) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 8657969263) (lf 13087703092)) (node (node (lf 999886538786652302) (lf 1080989268317175908) (lf 999886538786652302) (lf 999886538786652302)) (lf 8043744303020015894674) (lf 16980599019) (lf 1144030866671910996)) (node (node (lf 3020201997) (lf 140746884644876) (lf 3020201997) (lf 3020201997)) (lf 9298167940976811278492) (lf 141304359002305) (lf 125356808634426)))) (node (node (node (node (lf 1597573) (lf 139652339056726) (lf 1597573) (lf 1597573)) (node (lf 1071961176731410598) (lf 8781650055176219508748) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 70925010313297) (lf 3318163)) (node (node (lf 1206988891270258698) (lf 1080973872201596956) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 16778748058) (lf 120958090969136) (lf 16778748058) (lf 16778748058)) (lf 68726792429613) (lf 3359063)) (node (node (lf 1269787) (lf 9150449846254446313516) (lf 1269787) (lf 1269787)) (lf 1486246157188972554) (lf 132507057660081) (lf 109961632899100)) (node (node (lf 99517145063557) (lf 9372081028500401651824) (lf 99517145063557) (lf 99517145063557)) (lf 16711950549) (lf 139104664527069) (lf 94568469331996))) (node (node (node (lf 2483134469) (lf 138555109113976) (lf 2483134469) (lf 2483134469)) (node (lf 132503030833321) (lf 8707556838504631844884) (lf 132503030833321) (lf 132503030833321)) (lf 15772475619) (lf 3211535)) (node (node (lf 1812111379) (lf 8855473069064303984668) (lf 1812111379) (lf 1812111379)) (node (lf 8389042205) (lf 130852890460196) (lf 8389042205) (lf 8389042205)) (lf 9298240007368016167116) (lf 3260781)) (node (node (lf 51129237069845) (lf 9372062976718496792620) (lf 51129237069845) (lf 51129237069845)) (lf 15906480269) (lf 8121131109) (lf 963877534721294388)) (node (node (lf 11745419427) (lf 140746616209416) (lf 11745419427) (lf 11745419427)) (lf 6376087579) (lf 1153061709118554302) (lf 94569274638376))) (node (node (node (lf 122887) (lf 8264898035527627112476) (lf 122887) (lf 122887)) (node (lf 134152566636692) (lf 129752305074196) (lf 134152566636692) (lf 134152566636692)) (lf 134156258156708) (lf 3178801)) (node (node (lf 117110136316053) (lf 7084387486198430908456) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226783) (lf 122060555403356) (lf 12819226783) (lf 12819226783)) (lf 140203907735727) (lf 3416479)) (node (node (lf 120956816359564) (lf 9298194943326812946490) (lf 120956816359564) (lf 120956816359564)) (lf 1513271053890756686) (lf 16443416757) (lf 116561655914580)) (node (node (lf 828759099802173604) (lf 8117261023746805940236) (lf 828759099802173604) (lf 828759099802173604)) (lf 12839492374438441861204) (lf 70926889590881) (lf 125355869110316))) (node (node (node (lf 110512261243017) (lf 6862999529118679597084) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120639529) (lf 8781713113267584204826) (lf 8120639529) (lf 8120639529)) (lf 8120999977) (lf 3293509)) (node (node (lf 14429642887) (lf 8486529186987256873000) (lf 14429642887) (lf 14429642887)) (lf 140750441873584) (lf 8657969261) (lf 14228676692)) (node (node (lf 1306097770557636643) (lf 1117019164847833190) (lf 1306097770557636643) (lf 1306097770557636643)) (lf 14832804051) (lf 17114816731) (lf 1080987068958376032)) (node (node (lf 130304007577765) (lf 8707601870102859120652) (lf 130304007577765) (lf 130304007577765)) (lf 69825498701911) (lf 141304358904001) (lf 13423345728)))) (node (node (node (node (lf 1204363) (lf 139653010145376) (lf 1204363) (lf 1204363)) (node (lf 62126769446959) (lf 81373390077966) (lf 62126769446959) (lf 62126769446959)) (lf 15101321437) (lf 3383707)) (node (node (lf 918820095354028164) (lf 9150539909450900865052) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8389140539) (lf 122059750096976) (lf 8389140539) (lf 8389140539)) (lf 13429788191944845590572) (lf 3195229)) (node (node (lf 102815008792731) (lf 1080973873275338796) (lf 102815008792731) (lf 102815008792731)) (lf 1679499) (lf 1085498367919390896) (lf 1116978478823964700)) (node (node (lf 6641602578041397330052) (lf 76974940848136) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 16711950537) (lf 1153060609606910172) (lf 126454307012636))) (node (node (node (lf 303109) (lf 9297915701458217795608) (lf 303109) (lf 303109)) (node (lf 1080969475564880044) (lf 96766955749396) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 827491) (lf 3277077)) (node (node (lf 14161240211) (lf 9372062967922403770396) (lf 14161240211) (lf 14161240211)) (node (lf 8523358271) (lf 8707854084876131860516) (lf 8523358271) (lf 8523358271)) (lf 9298226494919463764140) (lf 3285391)) (node (node (lf 1946329101) (lf 9297996781644673400884) (lf 1946329101) (lf 1946329101)) (lf 7449747535) (lf 8389566517) (lf 1135014320561684532)) (node (node (lf 15503515783) (lf 130851011411976) (lf 15503515783) (lf 15503515783)) (lf 14832853147) (lf 2105473) (lf 13423149096))) (node (node (node (lf 10134610055) (lf 9150341751067296202780) (lf 10134610055) (lf 10134610055)) (node (lf 1564857) (lf 8191345242015231868948) (lf 1564857) (lf 1564857)) (lf 130857387704486) (lf 3522869)) (node (node (lf 7822230220957885309074) (lf 7896071247040891846696) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1581121) (lf 130856782774366) (lf 1581121) (lf 1581121)) (lf 1144046262788374702) (lf 3309953)) (node (node (lf 52228882915343) (lf 9298185939426093072448) (lf 52228882915343) (lf 52228882915343)) (lf 1080987069898653896) (lf 17249018101) (lf 126457260105830)) (node (node (lf 828759099802157192) (lf 90169349013516) (lf 828759099802157192) (lf 828759099802157192)) (lf 123709890977949) (lf 70926889394241) (lf 139649520484396))) (node (node (node (lf 7379454317793297612932) (lf 7084387479601361141788) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12416622745) (lf 120957285662756) (lf 12416622745) (lf 12416622745)) (lf 1621361844068057128) (lf 3227975)) (node (node (lf 1261021641035644936) (lf 9150620980841263448104) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 21743960068) (lf 8657969233) (lf 15301959780)) (node (node (lf 29139809902627) (lf 8855464092651374805076) (lf 29139809902627) (lf 29139809902627)) (lf 1098999269653364884) (lf 9372081034554964132026) (lf 1080989267981631588)) (node (node (lf 129754184655012) (lf 120955675049996) (lf 129754184655012) (lf 129754184655012)) (lf 140202833862875) (lf 141304224686305) (lf 136352327729216))))) (node (node (node (node (node (lf 155655) (lf 16107765872) (lf 155655) (lf 155655)) (node (lf 61026184060943) (lf 8117360102938608271372) (lf 61026184060943) (lf 61026184060943)) (lf 1008928926708973726) (lf 141303956119745)) (node (node (lf 221195) (lf 9297996768450533867548) (lf 221195) (lf 221195)) (node (lf 12416524441) (lf 1441840) (lf 12416524441) (lf 12416524441)) (lf 15906726115) (lf 3342667)) (node (node (lf 10268893333) (lf 7084360466799689891884) (lf 10268893333) (lf 10268893333)) (lf 179227241136134) (lf 132507192107217) (lf 16913031292)) (node (node (lf 95119098552483) (lf 9150666049822886068324) (lf 95119098552483) (lf 95119098552483)) (lf 14430150857) (lf 8389501021) (lf 1117024662070427760))) (node (node (node (lf 1597603) (lf 139653278580836) (lf 1597603) (lf 1597603)) (node (lf 97318524526761) (lf 122055320911886) (lf 97318524526761) (lf 97318524526761)) (lf 141302345490641) (lf 3326217)) (node (node (lf 25840603750407) (lf 8412724189696705167388) (lf 25840603750407) (lf 25840603750407)) (node (lf 8389091373) (lf 129757271130206) (lf 8389091373) (lf 8389091373)) (lf 130307900350637) (lf 3440993)) (node (node (lf 8043492070650799079562) (lf 8486511174787770613804) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1925259) (lf 2007251) (lf 109964250382376)) (node (node (lf 8412526040113757855876) (lf 8781316786604770230280) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1117015867253227672) (lf 14093889002893577404478) (lf 13423067166))) (node (node (node (lf 11074117765) (lf 9150296715071022415900) (lf 11074117765) (lf 11074117765)) (node (lf 11363716797751741415444) (lf 130851816718356) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 130307497681061) (lf 3162395)) (node (node (lf 46732801155093) (lf 1135017067864358942) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953575611) (lf 129754184122416) (lf 12953575611) (lf 12953575611)) (lf 69826438291503) (lf 3375481)) (node (node (lf 121506572230805) (lf 9298185932829023305780) (lf 121506572230805) (lf 121506572230805)) (lf 7449862223) (lf 16712114389) (lf 1008913531800387648)) (node (node (lf 3288670217) (lf 78074720927756) (lf 3288670217) (lf 3288670217)) (lf 16846119067) (lf 70927023808625) (lf 138549740404776))) (node (node (node (lf 1188972292462395396) (lf 900814493943431196) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1368215) (lf 114359544709146) (lf 1368215) (lf 1368215)) (lf 8121016421) (lf 3350935)) (node (node (lf 5838725143) (lf 1035937876733116456) (lf 5838725143) (lf 5838725143)) (node (lf 141300197744817) (lf 8191345257408394657840) (lf 141300197744817) (lf 141300197744817)) (lf 70926084202605) (lf 13087604776)) (node (node (lf 122606218043535) (lf 9372062987713613070400) (lf 122606218043535) (lf 122606218043535)) (lf 5839167571) (lf 8523849851) (lf 139651400097918)) (node (node (lf 3288702989) (lf 122055186694156) (lf 3288702989) (lf 3288702989)) (lf 9298167940976811344076) (lf 141304359002361) (lf 136351522422836)))) (node (node (node (node (lf 1138821) (lf 123159530176596) (lf 1138821) (lf 1138821)) (node (lf 131404458762415) (lf 8781641047976964751372) (lf 131404458762415) (lf 131404458762415)) (lf 53332690051153) (lf 9482770504547611443392)) (node (node (lf 1155085) (lf 1008916278163537948) (lf 1155085) (lf 1155085)) (node (lf 12752216218) (lf 1933420) (lf 12752216218) (lf 12752216218)) (lf 1126030764565946594) (lf 3293521)) (node (node (lf 12416393365) (lf 9297996777246626889772) (lf 12416393365) (lf 12416393365)) (lf 876623) (lf 132507191877809) (lf 1135014318682636312)) (node (node (lf 99517413531813) (lf 9372026979807314968678) (lf 99517413531813) (lf 99517413531813)) (lf 14430052505) (lf 141304224719085) (lf 1135043454868357240))) (node (node (node (lf 2483101701) (lf 136355548954736) (lf 2483101701) (lf 2483101701)) (node (lf 132503030849705) (lf 84672327663636) (lf 132503030849705) (lf 132503030849705)) (lf 17248821457) (lf 3293453)) (node (node (lf 95667109314694) (lf 8486529180390187106332) (lf 95667109314694) (lf 95667109314694)) (node (lf 8389140533) (lf 140753327095916) (lf 8389140533) (lf 8389140533)) (lf 132507057823917) (lf 3178861)) (node (node (lf 1286173) (lf 9150611975841031946284) (lf 1286173) (lf 1286173)) (lf 14027432077) (lf 137455329886418) (lf 878307491996762156)) (node (node (lf 11745435815) (lf 1114120) (lf 11745435815) (lf 11745435815)) (lf 1794139) (lf 140204578824415) (lf 131951999451166))) (node (node (node (lf 1543577607) (lf 900812294920142876) (lf 1543577607) (lf 1543577607)) (node (lf 134152768102564) (lf 8707601874500905631764) (lf 134152768102564) (lf 134152768102564)) (lf 129757741858980) (lf 3440927)) (node (node (lf 117110136283283) (lf 8486276985408123666472) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819325103) (lf 122059750096976) (lf 12819325103) (lf 12819325103)) (lf 132507192090799) (lf 3539321)) (node (node (lf 120956816408724) (lf 8486529196882861523002) (lf 120956816408724) (lf 120956816408724)) (lf 1513271053890756686) (lf 16980549813) (lf 1116999922857476160)) (node (node (lf 97318121808009) (lf 8117234002149041668108) (lf 97318121808009) (lf 97318121808009)) (lf 53332555767837) (lf 70927023743041) (lf 105564659515436))) (node (node (node (lf 110511187370119) (lf 9150359765465805717532) (lf 110511187370119) (lf 110511187370119)) (node (lf 4362543129) (lf 140747824168986) (lf 4362543129) (lf 4362543129)) (lf 8121016361) (lf 3195205)) (node (node (lf 14429642899) (lf 1144024267790204968) (lf 14429642899) (lf 14429642899)) (node (lf 140750441922744) (lf 8781641085360360095824) (lf 140750441922744) (lf 140750441922744)) (lf 7584211025) (lf 13087752250)) (node (node (lf 999903581552459926) (lf 1117018065336205412) (lf 999903581552459926) (lf 999903581552459926)) (lf 1744981) (lf 16980599003) (lf 1008923977362178134)) (node (node (lf 7315234853) (lf 90169349013516) (lf 7315234853) (lf 7315234853)) (lf 9298154428528259072156) (lf 141304358969585) (lf 131953878499386)))) (node (node (node (node (lf 1204359) (lf 125359358771296) (lf 1204359) (lf 1204359)) (node (lf 1450033) (lf 8781713105571002810380) (lf 1450033) (lf 1450033)) (lf 12987084341976450695248) (lf 3326211)) (node (node (lf 9887652997285959254020) (lf 1117002669220626460) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362559541) (lf 122057602613296) (lf 4362559541) (lf 4362559541)) (lf 13429788193594314408036) (lf 3408215)) (node (node (lf 85232590831888008332066826) (lf 9298023798844391161900) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1679555) (lf 141303419117745) (lf 109964250284060)) (node (node (lf 125906229469349) (lf 9372081032898448162936) (lf 125906229469349) (lf 125906229469349)) (lf 16711852233) (lf 9445872513900345131228) (lf 105563585773596))) (node (node (node (lf 106501) (lf 139654620758136) (lf 106501) (lf 106501)) (node (lf 132504104607917) (lf 8781343814799604269076) (lf 132504104607917) (lf 132504104607917)) (lf 15504007331) (lf 3244303)) (node (node (lf 1812127763) (lf 9150620974244193681436) (lf 1812127763) (lf 1812127763)) (node (lf 8388976669) (lf 140748495257636) (lf 8388976669) (lf 8388976669)) (lf 9298240007368016167084) (lf 3309933)) (node (node (lf 1946378253) (lf 9372080991117006307372) (lf 1946378253) (lf 1946378253)) (lf 1062970472298815628) (lf 8121131093) (lf 1008913530995081268)) (node (node (lf 15503515811) (lf 8117306057544056471560) (lf 15503515811) (lf 15503515811)) (lf 14967087323) (lf 1153061709118423230) (lf 98967321215016))) (node (node (node (lf 9597689991) (lf 8412471988117571960860) (lf 9597689991) (lf 9597689991)) (node (lf 466967) (lf 130851816718356) (lf 466967) (lf 466967)) (lf 1892455) (lf 3211569)) (node (node (lf 117110136348821) (lf 9297996775047603634216) (lf 117110136348821) (lf 117110136348821)) (node (lf 17114325167) (lf 129757136912476) (lf 17114325167) (lf 17114325167)) (lf 140203773485231) (lf 3359103)) (node (node (lf 1302559) (lf 1117002671636545600) (lf 1302559) (lf 1302559)) (lf 123709085556937) (lf 9298276040562678857908) (lf 117661167542358)) (node (node (lf 792726454291169416) (lf 8191048000041778364428) (lf 792726454291169416) (lf 792726454291169416)) (lf 12839366271999406669852) (lf 70926889590849) (lf 131952938975276))) (node (node (node (lf 756688309476966532) (lf 7084360458003596869660) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8120639513) (lf 1343524) (lf 8120639513) (lf 8120639513)) (lf 8121098281) (lf 3342661)) (node (node (lf 7895918115861830975622) (lf 8855464068462118993960) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1728707) (lf 7584194641) (lf 14362894422)) (node (node (lf 11208532131) (lf 1135033563357347942) (lf 11208532131) (lf 11208532131)) (lf 16443482325) (lf 17114816699) (lf 1135030264486920288)) (node (node (lf 130304007577741) (lf 9445471633052583362572) (lf 130304007577741) (lf 130304007577741)) (lf 53332690001951) (lf 141304224751857) (lf 123158187999296)))) (node (node (node (node (lf 1335435) (lf 126459138850916) (lf 1335435) (lf 1335435)) (node (lf 11215908654132681343016) (lf 90169483231246) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 123710025212113) (lf 3178761)) (node (node (lf 918828891447050372) (lf 8265105201110486532124) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3959857197) (lf 122060555403356) (lf 3959857197) (lf 3959857197)) (lf 13429788193594314358828) (lf 3277149)) (node (node (lf 120407194837147) (lf 1117002670294368300) (lf 120407194837147) (lf 120407194837147)) (lf 1794243) (lf 1153054011731607728) (lf 1144021518205829148)) (node (node (lf 8412526040113757855906) (lf 8117197971152999383048) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 15101141145) (lf 1139548161054703836) (lf 131951865233436))) (node (node (node (lf 9463472261) (lf 6198817663272125448220) (lf 9463472261) (lf 9463472261)) (node (lf 1080969475564880040) (lf 114359142055956) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 893029) (lf 3375385)) (node (node (lf 945840594210685075) (lf 7895981169550786134046) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 8523341883) (lf 8781641061171104284708) (lf 8523341883) (lf 8523341883)) (lf 9298240007367613317292) (lf 3309935)) (node (node (lf 51129237020685) (lf 8265006135112823734324) (lf 51129237020685) (lf 51129237020685)) (lf 5436465167) (lf 7852564565) (lf 1144021519816441908)) (node (node (lf 8486285992611741450374) (lf 8117360100739585015816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14967070931) (lf 70927023841401) (lf 125355600674856))) (node (node (node (lf 11208351879) (lf 9297915703657241051164) (lf 11208351879) (lf 11208351879)) (node (lf 1515687) (lf 9445723839029763080212) (lf 1515687) (lf 1515687)) (lf 15503999142) (lf 3359031)) (node (node (lf 7822230218758660702340) (lf 8265006128515753967656) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362592305) (lf 140752387571806) (lf 4362592305) (lf 4362592305)) (lf 1144046262788341934) (lf 13087473688)) (node (node (lf 10551960982613777399830) (lf 9150666030031676768320) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 123159329734856) (lf 16712114361) (lf 126457260564582)) (node (node (lf 1417261) (lf 1146892) (lf 1417261) (lf 1417261)) (lf 121510733455517) (lf 70926621089889) (lf 102266661453876))) (node (node (node (lf 900812294652502150) (lf 900822190524940316) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16711622837) (lf 122056797306916) (lf 16711622837) (lf 16711622837)) (lf 1925227) (lf 3293511)) (node (node (lf 1261038683667218452) (lf 9298194933431208296488) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 21744091140) (lf 8657969201) (lf 15302418532)) (node (node (lf 55528894308389) (lf 9150611997831264501844) (lf 55528894308389) (lf 55528894308389)) (lf 1761367) (lf 2072701) (lf 1117018065000661092)) (node (node (lf 129754184654988) (lf 122055186694156) (lf 129754184654988) (lf 129754184654988)) (lf 123710025195679) (lf 141304224686273) (lf 138551351017536))))) (node (node (node (node (node (lf 286739) (lf 16644636792) (lf 286739) (lf 286739)) (node (lf 97318524477583) (lf 8707655913298387664908) (lf 97318524477583) (lf 97318524477583)) (lf 1144037465621479582) (lf 141303419248833)) (node (node (lf 1155211) (lf 8855301932278463594524) (lf 1155211) (lf 1155211)) (node (lf 16711622825) (lf 1704016) (lf 16711622825) (lf 16711622825)) (lf 16846266603) (lf 3178833)) (node (node (lf 10268893321) (lf 9297969755648862617644) (lf 10268893321) (lf 10268893321)) (lf 14027399305) (lf 132507192107185) (lf 17047249022)) (node (node (lf 99517145063587) (lf 9298240002412830916708) (lf 99517145063587) (lf 99517145063587)) (lf 15101255881) (lf 141304224768237) (lf 1135039056821846128))) (node (node (node (lf 7158066364012550996100) (lf 131956831289446) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106114751783085) (lf 129751902421006) (lf 106114751783085) (lf 106114751783085)) (lf 15101305041) (lf 3178765)) (node (node (lf 9961593097067773902854) (lf 8855446047466539712540) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8389091357) (lf 130856782774366) (lf 8389091357) (lf 8389091357)) (lf 139104127639725) (lf 3514795)) (node (node (lf 8043618172539944263818) (lf 9298167914032467279916) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1053962173263921290) (lf 2056419) (lf 1026927928699289640)) (node (node (lf 3154452519) (lf 84671522357256) (lf 3154452519) (lf 3154452519)) (lf 1117010369560772760) (lf 14093889002893577273406) (lf 117658348077086))) (node (node (node (lf 11074183301) (lf 9371657643955939688476) (lf 11074183301) (lf 11074183301)) (node (lf 101716973625493) (lf 140747421515796) (lf 101716973625493) (lf 101716973625493)) (lf 134706081079461) (lf 3195163)) (node (node (lf 83418980840616371454885892) (lf 900814494748737576) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953575599) (lf 130853695766576) (lf 12953575599) (lf 12953575599)) (lf 110621361578709332567834702) (lf 3408249)) (node (node (lf 121506572230797) (lf 8265006138411358617658) (lf 121506572230797) (lf 121506572230797)) (lf 6375989263) (lf 16712114357) (lf 1026927930309902400)) (node (node (lf 97318121824421) (lf 5682263784414951669772) (lf 97318121824421) (lf 97318121824421)) (lf 9224371956933029675162) (lf 70927023808609) (lf 139649252048936))) (node (node (node (lf 1188972293469052934) (lf 8264916049926136627228) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 104465954029718) (lf 120956614574106) (lf 104465954029718) (lf 104465954029718)) (lf 6913040425) (lf 3522881)) (node (node (lf 10671562903) (lf 1080973873006903336) (lf 10671562903) (lf 10671562903)) (node (lf 141300197695665) (lf 8707854091473201627184) (lf 141300197695665) (lf 141300197695665)) (lf 62129856946257) (lf 13087637548)) (node (node (lf 122608365592719) (lf 9372081002112122585152) (lf 122608365592719) (lf 122608365592719)) (lf 14430150867) (lf 8523833403) (lf 1008922877850550356)) (node (node (lf 7315267629) (lf 129751768203276) (lf 7315267629) (lf 7315267629)) (lf 8265136760400524181660) (lf 141304359002353) (lf 138550545711156)))) (node (node (node (node (lf 1204357) (lf 138552693194836) (lf 1204357) (lf 1204357)) (node (lf 131403519221903) (lf 9445723834631716569100) (lf 131403519221903) (lf 131403519221903)) (lf 70925010329693) (lf 9482761497348356702400)) (node (node (lf 1206980094170578948) (lf 1026930676673052700) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16778772667) (lf 1949806) (lf 16778772667) (lf 16778772667)) (lf 1941613) (lf 3342673)) (node (node (lf 12416393353) (lf 8265006130714777223212) (lf 12416393353) (lf 12416393353)) (lf 647179) (lf 141303419347153) (lf 1144021517937393688)) (node (node (lf 95119098552453) (lf 9298276037806919712880) (lf 95119098552453) (lf 95119098552453)) (lf 16711868569) (lf 141304224719069) (lf 1144050657881211000))) (node (node (node (lf 73733) (lf 138554572243056) (lf 73733) (lf 73733)) (node (lf 132504104607919) (lf 6051225691885624573972) (lf 132504104607919) (lf 132504104607919)) (lf 15504023779) (lf 3326221)) (node (node (lf 95668115988618) (lf 9150611967044938924060) (lf 95668115988618) (lf 95668115988618)) (node (lf 8389140525) (lf 140753461313646) (lf 8389140525) (lf 8389140525)) (lf 139104396091565) (lf 3195245)) (node (node (lf 15944730714125) (lf 9298185928430976794668) (lf 15944730714125) (lf 15944730714125)) (lf 15906611405) (lf 2007157) (lf 1026927928967725100)) (node (node (lf 11342766215) (lf 120955406614536) (lf 11342766215) (lf 11342766215)) (lf 6376104027) (lf 140203773386943) (lf 136350046027806))) (node (node (node (lf 2617319431) (lf 7822176177757792567324) (lf 2617319431) (lf 2617319431)) (node (lf 134152768102548) (lf 96766955749396) (lf 134152768102548) (lf 134152768102548)) (lf 134155788370084) (lf 3457315)) (node (node (lf 99516339658901) (lf 7084360464600666636328) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819325087) (lf 129756331606096) (lf 12819325087) (lf 12819325087)) (lf 140203907735783) (lf 3187075)) (node (node (lf 120956816408716) (lf 9150611983537613340730) (lf 120956816408716) (lf 120956816408716)) (lf 184724396580942) (lf 16443547861) (lf 1135012668542779456)) (node (node (lf 101716168319113) (lf 9445399575458545303564) (lf 101716168319113) (lf 101716168319113)) (lf 68725987057693) (lf 70927023611969) (lf 13423181868))) (node (node (node (lf 92919001325701) (lf 9371720694350722990108) (lf 92919001325701) (lf 92919001325701)) (node (lf 8120705081) (lf 8707601877799440515098) (lf 8120705081) (lf 8120705081)) (lf 8121098341) (lf 3227973)) (node (node (lf 10671546503) (lf 9298167911833444024360) (lf 10671546503) (lf 10671546503)) (node (lf 140750441922736) (lf 8707863122861712195676) (lf 140750441922736) (lf 140750441922736)) (lf 7584210993) (lf 13087801408)) (node (node (lf 999903581552459918) (lf 1135032463845720164) (lf 999903581552459918) (lf 999903581552459918)) (lf 6241820693) (lf 16980598971) (lf 1135024766928781398)) (node (node (lf 7315234829) (lf 7674584201973245181964) (lf 7315234829) (lf 7315234829)) (lf 9298167940976408625308) (lf 141304358969537) (lf 136351925076026)))) (node (node (node (node (lf 1335431) (lf 136354475212896) (lf 1335431) (lf 1335431)) (node (lf 26941189365801) (lf 9445795892225754628108) (lf 26941189365801) (lf 26941189365801)) (lf 1585337444088922204) (lf 3514795)) (node (node (lf 112711552966797) (lf 1135017067730141212) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362559533) (lf 129754184122416) (lf 4362559533) (lf 4362559533)) (lf 13429734148749317144620) (lf 3490135)) (node (node (lf 85232590957988797898440714) (lf 9371810775139363586092) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1794253) (lf 1153054011731837136) (lf 1035913685531148316)) (node (node (lf 125906229502117) (lf 5682227753418909384712) (lf 125906229502117) (lf 125906229502117)) (lf 14295834777) (lf 1153060609606975724) (lf 123155772080156))) (node (node (node (lf 2483200005) (lf 139654889193596) (lf 2483200005) (lf 2483200005)) (node (lf 132504104607913) (lf 90169885884436) (lf 132504104607913) (lf 132504104607913)) (lf 8634112179769926238370) (lf 3293455)) (node (node (lf 10134659219) (lf 9150666010240467468316) (lf 10134659219) (lf 10134659219)) (node (lf 11658900736126092673052) (lf 8117360116132747804708) (lf 11658900736126092673052) (lf 11658900736126092673052)) (lf 8855504637150434525356) (lf 3211631)) (node (node (lf 51129237069837) (lf 7084387492795500675124) (lf 51129237069837) (lf 51129237069837)) (lf 663631) (lf 8121131061) (lf 1026927929504596020)) (node (node (lf 11745419399) (lf 96766150443016) (lf 11745419399) (lf 11745419399)) (lf 14832853203) (lf 1153061708313116862) (lf 102265856147496))) (node (node (node (lf 10134560903) (lf 8486258964412544385052) (lf 10134560903) (lf 10134560903)) (node (lf 516119) (lf 8191147083631627206676) (lf 516119) (lf 516119)) (lf 909415) (lf 3309873)) (node (node (lf 6641530511650192507012) (lf 900825489865179176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 17114325151) (lf 130856648556636) (lf 17114325151) (lf 17114325151)) (lf 1144046262788374758) (lf 3383707)) (node (node (lf 17044242358287) (lf 1135017070146060352) (lf 17044242358287) (lf 17044242358287)) (lf 132505178579145) (lf 2039929) (lf 123158725681248)) (node (node (lf 828755251310133384) (lf 8781343810401557757964) (lf 828755251310133384) (lf 828755251310133384)) (lf 12839492374438441861148) (lf 70926889525345) (lf 136350985551916))) (node (node (node (lf 900803497552822404) (lf 8855247889082935050268) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12953526453) (lf 96768029491236) (lf 12953526453) (lf 12953526453)) (lf 1621357445350457384) (lf 3162439)) (node (node (lf 13745439023113) (lf 9150611973642008690728) (lf 13745439023113) (lf 13745439023113)) (lf 1859779) (lf 7584194609) (lf 15033524320)) (node (node (lf 15235063971) (lf 1117024662405972080) (lf 15235063971) (lf 15235063971)) (lf 14832803989) (lf 16846250171) (lf 1144037463741677664)) (node (node (lf 130303739076749) (lf 96766418878476) (lf 130303739076749) (lf 130303739076749)) (lf 69825498701855) (lf 141304224751841) (lf 125357211287616)))) (node (node (node (node (lf 1597579) (lf 131956697071716) (lf 1597579) (lf 1597579)) (node (lf 91882494649641645491191848) (lf 1163278) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 141302345490653) (lf 3211529)) (node (node (lf 918828892453707914) (lf 8412679153700431380508) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3959857181) (lf 129757136912476) (lf 3959857181) (lf 3959857181)) (lf 132507057873125) (lf 3293533)) (node (node (lf 102815008776339) (lf 8265105209906579554348) (lf 102815008776339) (lf 102815008776339)) (lf 1925315) (lf 1666398940121808978) (lf 1008913529518686238)) (node (node (lf 8412490009117514285188) (lf 8781280757807751200776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 16711950489) (lf 1153060609204256988) (lf 136349911810076))) (node (node (node (lf 10000343173) (lf 7895918118056491204636) (lf 10000343173) (lf 10000343173)) (node (lf 1080969475564863656) (lf 120956211920916) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 7315693605) (lf 3424537)) (node (node (lf 1220629) (lf 8264916051025648255006) (lf 1220629) (lf 1220629)) (node (lf 4228243487) (lf 114361021104176) (lf 4228243487) (lf 4228243487)) (lf 1957999) (lf 3482023)) (node (node (lf 6241361941) (lf 8412580087702768582708) (lf 6241361941) (lf 6241361941)) (lf 778319) (lf 7852433461) (lf 963877535123947578)) (node (node (lf 1384489) (lf 8781442887394336833544) (lf 1384489) (lf 1384489)) (lf 16846151899) (lf 70927023841393) (lf 126455112319016))) (node (node (node (lf 747680011046158471) (lf 6641602571436743295004) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1515671) (lf 8781713109969049321492) (lf 1515671) (lf 1515671)) (lf 15973802150) (lf 3424567)) (node (node (lf 7822230220957885309060) (lf 9298023796645367906344) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362543153) (lf 130857722298476) (lf 4362543153) (lf 4362543153)) (lf 1144045712696983726) (lf 10470121500)) (node (node (lf 87421577519247) (lf 9298239982621621616704) (lf 87421577519247) (lf 87421577519247)) (lf 131955422757064) (lf 17249018041) (lf 131954818703472)) (node (node (lf 3288703013) (lf 96766418878476) (lf 3288703013) (lf 3288703013)) (lf 139103053766813) (lf 70926621089857) (lf 105565196386356))) (node (node (node (lf 900812294652502148) (lf 8412553052910864777244) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12953526441) (lf 129753378816036) (lf 12953526441) (lf 12953526441)) (lf 7449976939) (lf 3342663)) (node (node (lf 10330428896601853558792) (lf 9150666016837537234984) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 178127595274244) (lf 7583965233) (lf 15436636262)) (node (node (lf 55528894341157) (lf 8855473108646722584676) (lf 55528894341157) (lf 55528894341157)) (lf 1540282755446358038) (lf 70926889492573) (lf 1144039662764933220)) (node (node (lf 129753983254668) (lf 129751768203276) (lf 129753983254668) (lf 129753983254668)) (lf 140202833862815) (lf 141304224555201) (lf 139650862661696))))))
set_option maxRecDepth 524288 in
private def p18726 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x166c049888909320b84536800313d50c3e187830d138a2be4511472d83ce08545d2872d084a21aa396c30f061a1cb44d78af9133121ae2d58509080e0f040a7886a8e5b079c10a82ef0b36024c5ce89eb05c207f448a40938b021614551406983ce2fa45ef8343061e0c34194841d0e5a01a44e289111342024c20e83290b0228ac284830706b524464e281e7173a16041b08509145501a60aa841d0652079c1868163122201a424c835d060e266400189a680d310741da832900d124460f38911173a2772488c3b500d315f40348bda8e5b10741da81e706860c3c1868bab080e1cb44e28be714551cb619481e7061e0c345d2872d13322f9c4d9472d8112085417781e717b62e744f582e103fa1cb4265891097b715f42c08bdb13d52fa61a08a8e97a7021c1da841d080e0ca41b0835d015e2f4c16a83e50bce26425f3c58101252f860058be08cdf1b0c3378b2296fb106c5be4be5838a2c2a5f1c017033d2f8600b819a97bf0cdc543406980d2058c5d5469b806a10f4590441f8d361a22034c0891756059c20f406780d200040334bdd84c60ba25c0cb1f087a2e025edc035061e0fac1f2812d06da2dec04a4bd9870a0d725ebc5090b560d6c1c284028c8b1914367866a97ab06b41094b839706191436786ad163d2f4e1c28404975b16ac5d64bd180aa00f403c441f876a107c2d583e508060d9c1ba8bcf064e0bdc296828d0af52f3e24584890a592f3604480ae968b002c00b8b44979706841238266979316bc2034bc78a46149c2ce4bc5899a0c9a5e1c5ab09b52f06284886b83fa21aa5dfc56f051d2ef617b852c8d6b0a04174430b881e0f5a001c30f06161ab435a86cf0d4219143168115000602525ddc24701b92e0e187830b17052ee62ba828e976f0cb404d809f008a07ea5dac0ab0016026a5d9c42506c118be332862e976301543ad469b8da21a6a5d7cb1b07ad2eb6211840697570ed42d5841f080d2ea62a585969747021c5d14ba7811602e42cf4ba581122e8a5cec02b17392e8e02a80aa974300ac0484b9d861a2e72355c6ab05f92e7e0158064973b2e740484af98b0a07bc0a0809389322be4049469f97321a7a5cecaf909312c9e01581c5164d2e6e0df82228caf1a8432b4b7f806a2dfa5ccc6a10d692e5e19084048997132c1934b95849e09341468047031202e40134b93850e07623c6c0cf0f0709ec127474b8a120d823a4c7490e961e342ec87828c6318c4367861c8d0b1a141894b918cda1a225c7c03501220d3c5c6c62f0cca1a3a3a7c62b00ca188636186208dab1d3c36a4b8b8da21aba5c4c2cb0be60bc25c3c2c905d105a612f825b02d11b5e36b86d4970b0ecc0ad8114970702cc08a466d8da219b25c0c6b105f92dfe5bd808e96fb0ddc1f34b7b85f62de631786650ce92dde33d86c30c692dd6085807696e706c422e4b7185960bb25b7c26302212db61b9852c96d70a1c5a44b6985aa13625a5c54916952d5e130825b03b10bae13f82cb046e0baa32fc2870ac119360d8865c82bb057412c865f0c99274e09f89d28c832d5c320465b85020bb230cc6190cb52d762b485b08da7149c22446918da61a425abc0bf0116021c5ab40ff96ba03fa5b3c2770f0f1534127471788da1c5a3a7c6d70d891d263a785d50ba21d223a7c7870bbe1d3a5b2c4af0b352d8e217845896c315242cc4b5f8116021c0a54b5d8c2e1b2a5a9c08b16a5196609a8a2c82df1964363416b82d6098c0b74b5796ae04f409989d08c83022c043864096b7152425484490a4e16525acc54d0b31199e30c86668c8319045164b578116021c4f18a3f025e299a5aac42707cd1b2621784488c7f1b2431f4b53858a0a325a8c07506112d3e2a3827d0ac118f631e80fc969b0f2c5284b4b8952165a32ec42f08b9196636986588c37186c32e825889a306e4268845e969315042b04641939204de09b8a3e8c2f185c3204b47810e00740068b4583fa067a349c6d70d2526462b485b28c771aec31d459f877604922cdc59f0a42166a4c7c56f0525112e2a4859d0a4e112a229c54b0b3911360da843508b50bce226852308a50bbe179825b05dd25764ae898f0b8626425a1c0b902492d062a78448967f0a140ec4b3d808a2bda59dc0870086026a59cc2e705ca099a355c67308ee184e30986aa966f021c0fb8333008a027259acb1f16672c8c358c6b116631b0c3374b2f84c20baa596c3310086052404d465f8d92197a595c1f101392ca62d5842509b60c8420141db8362117a0eac1d504ba076a3adc08901591c8e391846d0eb52c9e0488221164b18a4368865495ef021c57b4b23887a00bc17e4b218122184631586110cde0bf258fc43d092d2c7613b82ec96371aec34e4b19888600ec17e4b1789060c9a58ac51306c12c4e33986518d421942588c505090612da587c20501512c361e08326812302040484b0b80a20192054c0830151060601d81c108820602584c28503a519de3678676960f13a424b4b05839a01e2581c05301512c06195850506bd262e16b856913152bfe367863095fb1b3c3224afb8c8e1b443194af98d6a1a843164af7865a027257ac36506fd262e1ff85e90b6923fe0d8826685c70ae417144618372118247dc8ff131611c447d48ff88c6119c47f4af388c625da0c7c1b108b503a61c180e9075506160c2818f004d) (ReplayFast.packedGroup 6 0x5c2342c6390d0931262a88c4898bf02dc1334c5d89ee2cd262dc56f052131660858654830300ec0c04c578856019262acbb705f9314e4ea816582ca02aa628c42f0a590bfe01d844305fd313e0298343014d31363278312989719b45914b7d876a05245be4c49832e0932623cba305a62ec2622c1671745301e0948c0702492c3e1a48b0e98870cc40a3809a98570bec1b68c2a9883081453686350c9e2be2611c265042506065da8b130301167e611859e987f0b3c0944bd980722f6261ec163174530ee0fa809c9873187461bc67715f12c1e3198b8b160d18de26486bd0c6d30d620d83e48213099c0848654960f11fc5834c33821e041c1334c31868a18524eac0ab13aa1d6a308c611012930be166828e985b042c538c05514e130ae20d83e6985305940b3826693ab0b4c4ea4c27808201545824c25817204a2611c16118430c9c0948577051d307e1da83e4983b187c31486ce983719bc3154c198316009a60bc25b02d930561d98114982710a41f24bbb821a2eea604c05b00ba099a4d0c16113411a5605c86db02520584604437f86ca0dfc1b886910d29304600b81a0820b04340828266981f011c1264c0d8172302e01f837702160362586c48301162c32604cbbf07d9301e1678bbe980b070c5854c038096018a600c611011d2ffe01e809a97fb0ccc0fb804501412de65bc8b2a97f72fec5364b2181ae154c06c41e1806a07842208b2097f718cc5fcc62901212fde24384850a592fd606b80d90aa609325f9c55104a52fc6181820308aa13625eec9110a5a121c1934ba586822e925bbc34717b92746010819e8e8b274412740df86062ddc53640db81be003c06d4437886e1d125f7c1dd01212fa61978447088a2fa25f6c3c30a591d1619784b30b17164c2c589110e8a14b25f5c45506052fa648883eb07ce162c5b64be7859a2efa35dcbe70d752f1624181f317892f9e3a88ba097bf04f41b7869697bb056c0534bdb865e16442594bd986de0bea5ebc60f0c1a15a42dc42d185a215d42dc4bd3885e116a57cc34115f12f1628384b696ff0d245bf4bc180a2002433a82fa9773071403289e105f5192e1d986850c9604525d2c44117492ede33b866a976b110417e4ba585fa115c3358b9d8cee0c0a5cdc04503e202625c2c0b3026604522a5c5790a952e0e57f80a6936726cc03a4b7f80962c3a5a1c47100c92cb61d7868496570dbc17f4b258d7a1322581c3b1022f02cc08b4af988ae0c0a579c6bd0cf929c602081cd00e91b6e05c81248d9f00ac04746c3841e1d6a360c04b014d1afe02580a88d4f15d4168828e8d430814536400582b61a0400280a68d2f02045bf4625866e1892341c33706a11a060428b84826f04bc09b4669810e2caa08cc0850231045e04281168ccb11945794115810a0452053c083014d023e040808e812b020404a46438cd2190a004c6650011192e332864a8c73199431c467b8d4e1a5a0b9c6bf02e5198635086da8c9f1b0c33d46158d9e185228fc6c10a3d0c4e34183128c2b1a0418942598cc209620b9c64f02e5002630a800894db0d0c0418b0285d717cc175459f8116167a093c08b024d048e04581228253022c094412b811604aa058c08901610496045812486d70bd41b5409f810e027a050c087014102660438098886f0bdc21b40ab811202aa04ec0870139026e043809a94d717d45b54a65810e2cb2515c36d07cd2786336861e92230ee448849d5840e099a35ec6a10d792746023819e9367015c4d94625810218924d9c05904cd1ac617e86b1092d01fe01a807e8c4b00ac03f442b8cca189203fc3510d1218a4047407d80fa002c03f4211865210ac1b041a580a22e7a0cec1a500220672056c08900ba084405649a78a9216724d0c15f04cd24461db852c90d7004c19346d193c204d453246478da2191a001c337000613dc5674067838a019a3a8c61f0c531b44314474d832207523a2c2f5064d1aee0158be48d3b1a7435d86708e5b0ed41f346b38d66282c09c89d48d6704d40a08a708d5f15cc2da4663805607140488b250445195602a803f00e901a60448068815f0a045ee81108007000c057454b859e0a42057c33f1515000e5ef83410686000c2108215015e152c32a8663065a04b4511813f1676286a331ca230282271232ac12d011219545db85ac8cab0f040b18089024e101c5e48bb88b5b16b40a0813913a116b64f1813514cd152e096854b0b5a28a4043832d02c62ed22d6caa1027229aa2a5caa1028227a2057c12d06520ed41f583e7015e152c5eb85970b5a2f6420140af876a28a404480af13d22f4c5968163148a04c453540af811204b409a813b14d629140b18b4280072f7c5f48003065a02bc32a859b0cc62a34170832d042a195417780930ff9198e1968a910cab10943a540af815e0d0c50f430f865a0d82057c0af15190ade3ff87f50b8e1fea057c1e717d2000c04383b517be10741968361015e058c0aa82150a120bbc1ae8b2d061a0c3c170858109321abc35986d10d76195433182b704821cb4056800b002e006457b8327099607ec2458403070a0f945a58b9b03411cb626984cd08060c9c3a287510b8e0e2c3a6430f861a29b45c18a46815f02bc269840680d302ac05780191789000e54681e717d22f7c1a18215061a01a4187872d02aa058c0a78bc105de)) (q (ReplayFast.packedGroup 6 0x2f726a6c32f09660c841f24411952210445454d4b80a231925e1c511041e120c5e14d49876618526a3c05115f13516538810f18a701546294d43802a02aa5f6c3c517d9350605c812a9a7f15441264d3d8a42149c2274d3b847208ec13f81d69a73115c27585a31319195608186549a5b00d469686829a4313ac6904d37860e3492121c03704851a161a38684978300bc5e04625805618925d2c03b174934d628a8210965700e45954b298a122ca267ac2c90cb5336601f8cd887df0d0c1f742bd857a33d2699c32d013d2df61988b7c98d70cc46354d31906a1ffc2ea88369a5f34b41a847458e8a0672696cb9105f930360a28c0c99ff16d426d4b6996d2135a648c04119fd2de601a8b7919212fc627a8bf0945733445158c3a974f05145d3406380a2018a695c337199934a6194842706b930d61da8c34869b2e441a64d27883a0d82692c32b0a260d7a620c05318812c160208b048f27054c3c94d2388ae1aaa690c457104d2c561958b149a3f03240134d1d96860d4219cc339081a0d3a68dc42706c107a60f4869a977b0bd45de4d19838a315c591459f801e004c2cf4d178676139c1a84d1588ae200a689c50d06bd34461d7833f0c2931c626c84dd05ae122c1ff85b48a970cc463841218242152a687c347014d315e62b867498630ebc618449788fe138c24b4d0d80aa1b0a685c3330141342605c812289ab13541934d078116021c2d6478387ea0392069c55301a61e0a5afc0cf16bd341613a829e9a0709dc680c54d04993316067814a8a6f14dc6624cff839a067a67ec5650b4d33ee16684da99f30b546404cf78e2211d438d4cf58ace169a60ec02b00963074032425184f215440ca825099e710e430c4cf185920bb2677c4ff06a133b613e824e99d709f42a3824c81530d0c05446f78df21bdc0134b75807e2dd2674c5430cbd31ee63d8682816b02d40708114809f013402746c182862cea110cb7f040a0882329c3470d810886329822099cf09ec125441f80a62be21ebc41f07ad3396085807c97c7002c5f14c05805a3012671c341199933860058af699bf00f457b4c3980a230e45854cdd8662051c5ff4cdb84f2092a66cc0b70206037266bc447088a14b21a9c40d06720d4a639c31718e5319601786890d0e1a2c33686770c42319417e430186860c025f8ccb1197502a60298aff0cee2fc40544cd5865a19a2669c42106b9334601a82fa860319dc57f80530602029c1be8ca286b70ca4213835a999f0cbc19084a107d933360288302999710741ae4a2b825a28aa664c2fb0d3a0f4a663c42d06c5319e05d836a84ab2cc417c4101865e319a072c0e515e903ee080825501f53316135855899870cb45ff4c0f81b602e42a3827d181e0362638c14718e13306183810b0755304607483a2809f013c30d437186ca0dc25f7c62917dd2ed6164816d04be0bb21bfc0e506fd2e0e3cf879908e61e425b7c00b182113c6278835085030a045b782ec82df05bc122497380762ed2482c04701ba00840d04863852e1f7a430c3430601217e19e834e8d83056c360429f8a6a156214cc8610532217c14a88628533218414c829f1209246e4b988e908d22392484c04b17060192481c91b123211bc48e486190c2240c1558908921b07940f78ac4920f330448a8907052a2432660ccc112120a844824cc185360ab44814063805e018a65fc035012132f63de8475103d001657e8aff068e0012121c1c10486060a65dc43d05f932e62818c82980327845854619806a3002076c0ed004d147e30c851e996f0fcc57a4cb58dae1a8a659c33d06a132c65c88350995f0c8418b8503096522ce23688b292e711d423589729773012c0324afb805e2ee2340cafb0d01317e0238c5f01b132b66568caf12d611cc4bb4caf88e211d44b64cad91ce23a423788e2995713fc3414ca98c4e0242653c50906b5329623f833b0c29328e0aa8404994319b45ec4c9f8c5618a4598868905f60d3c1b6840b07d10fbe029830287d30fa418b83ee993b0cb404d4c9b865a0d7a584c07700f206b45844b03807a12f2180c05306010f6658180c705420f6264cc58507b12e161d88b8491870b844614c978d3a0f6264ac2fb19271a741ea4c91806204f40474c8f97220bea61dc035011d12f61998c3a83372d3c0cd44b5896a0c6425e4c8d8782049a2b6c0270366099a2b5c56b0ada0c9a2d2c4ab08910b0616085a48347002c00b81a2991715942d24c89899616ca643c54d0f19321664288e911ca11944714c85990a11cc2368968990b25cc233896c9907120c25c4c818ad216d2185c3af06151a16041815b07661a140534c7f876a0c9a63ec50709b131ee31c8a6c98f32be42768c7888ef11dc309867c98f331b43414c7785ae16e2633c42918cd31d61f383ef075a15f430a86ad093119a60228668972f2e5c20182d70b6530fe61f86da98e70c8425b4c7187760f9a637c32107cd31ae0218149014131a61b9837517ed2e0e5c1861c8d1f14ac24646398c721a3a626caf908fe3132632cc650605189619b8c6b0c49319e2c883e497f30cdc0158c6717f231a2636c64f0d1531a6028861f0cf231a2635c051011e189c31586770c4231a6181846b0349319e0158683171b2e34048464b8166192a632c4671615194e57f865298c710f427b86b080f7005403d4c618782) (ReplayFast.packedGroup 6 0xd404680550112309c19780ab08be10dc435832102420eec0b6814b0cb2097c17e824b087212dc117829890d7309c19780351b36025409689b307ce0e744358075047e004c6678326936700d41b6839705f601d46b7865890d70e441ce842907da01d46788bbf001e097c6584437984e00d4114886b06420eec0b6825f020e26cc008865905fa10e421b486b865e00d46cd8095025a21ac69183e700260e5c03a486b865e0e441ce83ed00ea129c4354da182da02aa691c32f064e129c5bd4c27806a354c04a862b16622a245ec8a388cb319d4317865901291af635e84c68cb304ec32c4a6194fe11045308aaa820734346138bb11b4206fc0ed822d150e348c54084ed0205368603e820d841a2ec26cfc2071865348e01a8441151e29862768d22825f00d454789a1025e28dc2768d9c825f00d40978d9b012926862768d9d134229826cec4411a45366e3158b3105fa110453a4d998b2e3476291848c92ef0504511491b923625dc4b8846d11cd18d6319863515fe19b431086871a3a0bf26cbc3071a51318663081289b0b361417e4d9580a62e926c9c44114fd28ae1948c45083a189c3358a2a983b00d404786270cee186460e846707dd072e0e581c704cd36463c884670f352d5619483bb06ee2d526c7c4411575355621c836d1aa936360f58a749b170cdc1a7456d8ada06dc1334cf3865e12d46ac8cf307d50d6e183835a988b107462246438c8603f2679c12d19e51cb620e872c9b131a6c5464d87839a3392592c457164a19ca6c2cc370cd5360e11c823f058e2ce432d420984ce082411e8d818596136a106c207041630ca104c209041935f61838b04998f14546634ce5860e33926bcc30719a5083610682668d3707bc34d4d758a1a32d26b8c36d183d35be007801318412f2e023801700b62f2a6b4c42106c5349e1948d269abb10b41b04cb58652346a658c12902d932960738110856f168415b85c90b9e205a358c47f087a138c3584c998a4e16d2647c47f09c61252625c13b02822972622c3b5060125562e185bd12a913962728d5c987b11fc2718b34984b323c1a84379862a0d82086c10d06f20eaa611c3e516db0dd45b64b7b806a0f941f5836d025a2dea34ac14507761a5260fc329083a307a58fc4e7067632c24dbc47f09c62c7a001c9b700062afa5ddc36f075e32625d1c0471775299e19f8a6683d30bdc0bb80268007000c0f48ba2980306e422f4bef87060e8a5d7c3bb02552e8e4db8ace86cf0d9c1c144178b4e32d420b4b0982160ddc1d54ac584ee099a4dbc003136e2a5c0e7c035039d26e601a8d2d0d0610e43448bef033d26de0018991866e00d467786890c520794048469f805e2c8c0e28c00893b1a7c24e474189ce360239bc24701b51aae2f589908c97034c12784f58a9a0fa2001c003150d001e30382ee8007001c001864b09e919463358b228c970cdc30fc02f17e1000e00189b689f315dc14944f5958a000e0018a8c869b0d3430f41c9867635e2001c9ad09f2072400141b3866e06ca0c1c08503050d36336897284c700e4631421f97b226e20f1c1431849073e19b8bf0836701440d941c998961a220d9cc650d05001e0038a86830b0d0422b843d09d211fc17e86b10d5619cc10b8b2483070ec4652400793ba2a340038a848303098c61140eb810a192a003c0eb09f2001c08781071aea13d454741198a561122075c4f9000e0cdc07584f91ae22a245458a75081a0d3458c40eb80aa00f403a81c9039e02245d18c4702aa35844d080eb1ad204646c180d701ba04b41b6843d05f22a2c5318a890ce20ecc2c2840d175d046601e8d69039e0cc404e82e9051a06140c8843d0e821cdc14a8746800f00f46228bb1000e04640c0805516120bcc28d8073087a23d40e08a74830302b4619411982162ec45d18155188a30f4044811917aa084c5e881b3073a0e341cb8d7d1b050466622803d00aa02b46c28d66800f2ec41018ba302aa30f401e805500ea06fc6c28d6f14ca10f45318a7515122c6401d81e303020ec4339866b000e195c3288afd0232087c14a81829b0b2e8c0aa8c3d1ade35c46c1ca8914c6191451c4d75974602b44d08d749b03110c6ae4d7f88fe2b1a6bec03d06620ed45ff83e50806321c4c885690342163c2248bbd08620c9a6bdc18d19b535e601c8bf09aef10f424e4d75988e05b45d14d7386a21a243368039197535c601e833103f60272001c00306a135be62281651ac135b6239882c9ad720b4413c46d104d35a60c3818d004e0c5404e4d67986601d26b2c4ff0d062e465c889729ac709840b64d61839e07241334d5f979e136a5cec0e704cd13d622b84f5066e1a0c5f8868700022e72081c45712e103d608180b701e9047e075811e861b10f427c803b03c62fc418686b09abb11fc3584d4985aa0b1c3054d4382c6350c09544998b02126224dcb990935036605c814301b1299e0428d48823f0b3c08f816c945b050c684413d84162f34164823a826f04dc516813d14cd28b609b8a2c9833066460c49d1801e27426a0c1531a82053a0b2c05b02c9356e18486f09ab30c5c19084b893ab01744ea4d5784162f326aac32f096a333c25d4d53828204ec51f4d5182822a82649c36f19262f625bdcb7b01292e160f58ab28c8b2f643228b84971b2e341a84d4f881a104c5544bdd865e))) (q (q (ReplayFast.packedGroup 6 0x262c25948f5867a19ac5988aff0cee1a2c627886107ea0d3a460c18d118106ae0d5802691e715c42d847ed81122c5a3f2c31918dd1f8e3f18ab7038a26d23f1c1c1038626f20bec04314ca12f40be8a8d0b0a2a223f0c5151ab91ee64a1829512b10f1e2958527078d109628a84248c9b11ac47b444b8896193447a846511f11936239846d12fd112e23a846908de23ca0d8c43d1b2505f619686c10086299425e808702fa263c0d8844b0b3614543dc87e10b3a1934381856a8fc315042a687e48f731ee42ce8541052a1fba3dcc2950dda15aa225c1b114ca010c25e859b0a2a0cb4360898f010e112c3dc87e1052a11d43db47e1931e1ee416d87e108ea1ed23f0c5570b3615342ce856917751ee63f68701052a1f8c2a6856b0b39112e0d88a65008612f42cd8515065a1b044c78cd51182112c3f682950fc5112e66a88c10362299402184bd065a1b044c7846f08961fac14a87e08363299402184bd0b3614541968af719aa06c411887f90f721fec237844b0fed1ee6326859a8363299402184bd0b36145466a81b10b361ee43e085f90f8611bc22587bc8363299402184bd0b3614540d887f9176211d43fd4bbb885a18325d8c59b065a19362fb83608363299402184bd0b36145419685ff06c105f60be8833036220bc5d887c508de11a4411864d10552ec60d8882f02fa11d441941b182fa2ec4419417d901233540218af7097a05f43e28233105e06c441582f308c6208a0d8c28703620c1c0eb417d99d61f9c179882302fa10f453f4bb788d620ba5d8c04315ee08d43fe851510120d6440c85e115211096212830e97230a3414780b9078a2b325a0c04b164b00bc68c4b1f865a35e257dcc4f0c72362a4b0c4db09ae06e422e495d8a7e2b324a2cc6d196524de19080a887df023c1f7807e91130cac444492186ea30d248fc07d00f20164619434d869a2ee22a7c54f06f614ac5a048c184f2340245fc27904cd0ac615882a5126d22f645e891f117e0fe449448bd924222f41f988c092430fd41fb892092770a5c15782a9127519f64ad895d128a2582038c0710cf9256e2d0895a821b15740864af3865a344a29fc0b9187d091629f824481eb0ca4665405780ae03d2566c08b18412ace2b8832694f310b46534a7180962bea06fc0530b56136c26b820308aa037a530c347010618521f7c6270c5619dc59883ef08c60bf235ccb370d7109c65c88cee82bb11ac69540f7857e09c40d380f702b9292626b8b690d5d27ce2898d888993107c579834189c6115c23f8341099127be16a85b293db003c00a8078936f20741094993928a25744afc94512bd256e4c9895d128a256a4c9c5c50b9a16fc4b1495f8bb226524a2c5df0b9225124adc5c50b7a257a4a2c5d5132524fe49f895b0552251249fc2af056224fa4d9c43d088227ca4d0c13f177524b66a08c8c9257058c20348cb877a0efc19085ab0a0632e425b84d70b1a3142444c50506c102560158094886b06d421a845c848b09a4062824490f716f43fe486b80a20cdc6328cee903b1d6c16980aa8fbf0fec19347bf865e164465c47798662346a3a0c04b1a1d1af6241832f18fd1ae601480028d6f11a423a87be8c3300d430c8091025a327a358c7df0fd20a843fe4695841e120c63e46598782350a32ac889054221ea325c43308b5060e0c1868680031ac44db8001186e1ab2314c1db16c611340cf414f8172053a309c6bd0cf90b9e173860e8b3f09ec32544e788360e045cb4479805226b223bc511085216441978d4d18d212ca097c44108ae070c097443f810a0ec4028834118990cee5db8d468533014457c8bb71645081e0288ba483a30cc40448c430776051c2cf41c988ae138c0e1843f025f11dc67141098a9a094a038c61308f100a60148c2d0d2a0724038812f05e629d425a802902122c64335844308fe00a45328d0d18b207440ed8c5315962b3461884570ef101c60e4802900e204265d88cdf040e082c112810880e304bc558812f159e04bc0148d0d18b200ec0df8a6080530cec14c802900e234344f4433b8caa00a46868ab2805300a45d8833b0cb2337a19dc02900aa35f40e4420d8d6e1ae4336864f05fa000457c41c98caa01c44ed40298caa00a40e4829914f107260148655041a0a640e48a48841b00a432a812f041a293414cca711762311c6cf420d80521954097820d173619a41988d45025a00e4314420d825e2ac2014c65500e200a410689ee80532ec410582070e8200a432a807100aa0a646b3402989ce0cec23f80291762080c5928cba8e8304bc03889fe8cab195434acd0d151d1966112830717a119560978d0d1762081c22f817905e6115c220881c8c532a9454f840d06de0ebc64a44b5963e2c6221bc03b0e810a660e689ec845b10344f2412f960601c44ee41219256232c236892c8227039c5fa40718d362a3469b807082131954084407180e23622081c0350c5219b404782fd05f604b46aa4071841a36345d8820b040e040c6868121037e07340e8807100e608b41128c53053200d45438a8f011a0154097843701562684089814f1b4202dc5fa4437865e015409783770d2a33646d042999a7e340425a412f950e04bc0554121824208361068a708243048402a80ab02c600d40468c59184e052c32c832f076a30aa090cd0d1762316410582070206) (ReplayFast.packedGroup 6 0x1e341728b390c0617e41f480c903962e6c0e381b50b5a275432641b59126213438a846b036a22420e3cd070e25064e44b887d054a21920c5c18b0326215c2348858832711d4459418b90b622dc23588b4801b064c090811f01a609ec0e384ab046a00342a8824f0f1a2e6c151818b066a33d411383e7085e12a432d82cb056910be06984ab001a15443c682a303160cd41f381c7044e33d40908b9b04f6093c08f8235032610bc28384f487cf0fa45a58527077216941f344f58b360ad6684838d0b5a0ad4236879a885f098432d4227885e089c32d4335801a1544255818b0a2a09ec127810b0611062e1518121001a15443c6827b049e047c2558235038e064c069818b066a196c2fe88a2866b0c945cd82c905ca34242d683e917d21b4c5a5418b801a10bc0c5822784c211720c5c121001a09ec2a8818b0956064c113865a864b21342368890854700342a8827b049e0c9425581c70326181c32d8cf504c20a8c085833486d70dac2bd852c8547181c32d82cb04c209ec2a8824f019204840cc811f073a0a8c0f48c19063a0c7c5de857b089b12a422442a38cba1c8a006c11f02420c942558235038e064c00680d309ea0344067819f02ea141c41282a3073a10d464242a3902a1fac2e3856705462154438889904e611b429a8559115a1b1422686d7097e0b02151c23505461f4a283c2cb158913d625582350242064c5f1827b0a0e13d458281108a0f33d459c8175145513d613d8111095608d4090819313a20c94006811f008232440ba8ac516720b2c1ce8307086a13d41f681230db6167c2d688ac89570c940908193047200340cb8cbd038d112e06481e908b90f460368335979a017a192c1c7032608bc192833508ea209a19ac6b70f810c9616381b9158908262358828838f047c3f781c704121f5c0e382a30f3d0a9e2558357066908260c9800d024209ec0cb82350df61df445781bd054e06d422e845f09120822153c00d023e253c5b382a71311071e006878d0aa220820d5c0cf0221064e09081cd032a08dc1188187038e064c0068325100100360068121030e071c0c981cd04f608c41158237064a06ac47f81db16e60b2c24484da864b09ec08880c9073a0c241bc83610636009c02f813d117d0c8e0678152850310e422583d0801b003409081f303e21aca006c121001a00440238a2a801b0c8c1ce81210872067c0ba89d117c6003408f8b3919ea196c16582c71b060c9406782811afa10d41f684f59606027428b831909bd0fb60a98baf02950c9621c8be313a207a40cf80d31736048c283832509ea0fb2283c44d0a0e1ace6c4843d13cd0fb619287e512220f9c19784df0652145a192c5ad1b2104de09b8325138e04e44e643258262274a15ac2b5109621741528848856b102435988bd056a0a8c46a4323900e11cc3dd4129909a11cc44a40bd849e149405e400d88720484069800d003a0c6c1918b5f0252067c0f98235037a0c945b383ed1a0d0c965af832506460c6c09080d304f6092468383e707da17fc32d859704c2149c104845a8243034c68181210636339c067832307da341c36f4665819e341c094c71b08e61c42090c27b049a148c67380cf1a0633ac69f811f02520484332845d0e561b6c4a682a311591b6e36d88208ccb09ec126852319d634fc11b81d708ba01cc0dbc1ab12da25a4234896a83571994401412184f633ac69f8121046e08c40eb80731205048667380cf04f609342918d0319d634fc22e81bd046a1d14090412984f6339c06780c901a2340c6758d3f023e034c09481ab036a06f411a81b7101a04820dbc72b036d20360de82350e8b1d14232847311551d16498886d054e242a395c72b054a0ad4425847311051cae39582a310ba11cc45c472b92a6119c46a41b7836e0ad415189508db711b43de464d98c2048a0dbc8b110fe0a9443441b5836a06da094c315063a0fb40948b3b0c2b16b4370444b88e611bc39443d18e561e14238877c823f09ec162811f101e09320dec44b11f626143268980836f06ec0d7411f858a2d4c13d898b0cb60ba436d8615177e1a9c14785210a4e099c0e581b7037a00640dd8745023d0f3e1e883cf10191d1613d889d046a144422487449157215c46682b511f9228e451880308da225448e82b512f1228e42688eb056a231a44ec4230c120e8411c8197108f211c44e88e708ce25c244ec96b108f211c44e846b12d12276471884788c611c447241bd836e09ec162828f04ce0ba429081cb0aee149c353865b131606f411384db08b1089e11a850b16c61d120dbc27b058a0a3c1338521049e0ba40e585770a4e2efc4c58b53044e06dc1178745035e0c54420c4b908911b6e407878c8c2b2adc16286150db60a3230ac31d0c2920fe41f8841113a0fe4455484187ee0fd4451483f908220fc1f98846962f01740554ab784f60b14127880f8a420a3a1e6c7a1101e0f3440c4a2b84f6093c08885511921047e162898b02e2047c174805d0052009c0238110931705d41334959983234fa0d7c0d11a3d06ae0d781aa928b011464e43d38d0631b44304353875e10341b78bd90cd619c45988d1116361a2c1e9849106a5250e2458326861715fc1854615862e2e42053c08315fe185405383ad194523e60298af909da251247bc3b514551a5624180ad041e1a5432e8bcd09b6)) (q (ReplayFast.packedGroup 6 0x2f3208fc02b01221d440d240d3919e234c15088de81a3119438140bd8fce0a543f84097857e038430d406f8b7a1f1a036c2c7045e0bc2035c03d1a1500360208be300f1001e13d800d000e0984174405f8aca0fdc161841680230fdc1618cfc800f003408f827b0022017c0038cc500d6151c5a78227049e17e41d0810b00da31240c9406d83b2223c3c884710f3901ae02f8007198a02f4008800d04f601ac068831b062a01b44ac8b8280db0cd4008805f017a001c662800d00d60b24172806d07a204a2036c27b01a6047c008805f017a001c662806d001a01ac0688d3f1892064c1ce83e9054e025a035c27b03a62cfc037806b00e6061c3898715004d034602f8007198a00445c1805f000e331403680bd00220cd416482e50a0e047c068865d02420f4413d85511a7e0664069895903d20c7418f838d06d5048638d87170e21034613d855118920034036805f000e331400883230d922f4c65c82ee80db0b9419a801100be001c662827b1a022d9c006806d012e0624656818b05920484177859101a2199437d40d181a20f44225418982162cfa090c01100be02f40038cc504f634045b3800d00da025c068818b168e11745a281e8812f065432e818a80db00342fe82ee800f017c05e800d01a6021c04b8331000e321c3c680cf03560bbc292854719ce01042148c3518260c7403682b503120272036c06d17dd001e04b800d01a60bbc00381210bf206d2003c5fd000e0fa2090c09700220cc400682ef036e31ac0e380d308520fa44608120838f025c2058a650b3d048645488a708ea214a04bc097190e09ec6808bfd0b3617f42fc801104f634046438045013231243cf879d08de1e6204bc00d012e0bba050c5d30b8222ea04bc1c701a6017c19a809700220b241728507001a098c59f80a107420e7c1c78409107e048456940a1817e034c050843902520e741c6830d107e092444d88451172228429e82a4849314cc239884f107a217415288508143034405f82a304922ff405083230d9204a2191c3251129028613d80d3073a0e34304883f0646312422486c9014210c41968534864722bc421889911620c3444f8531054b0f2c1bf42a381a609ec69f88991162215409487e3073a0f3a131c10b038f09ec02f8097017a339c1278111008a148c2a38551036e0c540e38099031a0e8a0e3c045010e01b40138189013106de6738127808a026a04bc0cf0299017e19a82c90a0e003408f80d300be11f418c8321024e04ac643878d019e06ac00782ef0a42148c2a3855119ce304c19183f513a207740fb89ed091a0e741c68bc9038e13d428b8ae514b6098c577405f866a0b24283800d023e034c02f8317024e04ac643878d019e06ac17785230a8e1544673809702a604040fe89d100e607f440487cf121a06dc24989fe836f0a943f540978176025c4e8807305de06dc1f38c10836f181c5b981b680bf0b94283800d01a6017c643878d019e06ac17785230a8e1544673804109521824151832307ea0e8c22e8307166e14d626f851a8a2f161455244f5904620cc23987c48953003402f81ab019e339c3c685510082151c1778607073a10a41918cad07eb063404e43a388ba3212151c3bb07c9017e006805f000e0a8c08f83350592048c68480bb191a0e0c1d142bd8daa0af2094c129111d0e8e13d824f0a8e034c1d142a3823e0cd4164812704f6342412785510a46339c5b38011001a0a8c25d818d05de32bc22d8d910f310f3e1e5830d9152229423988528547047c19a82c904f63424006811104f6342412785510246003c039809b03fa0a8a02fc2e5023e0cd4164827b1a12093c2a885470a462d9c283800d09b60bbc304839d0619004619a82c905ca141c006811f04f604b402f82ef0c0e18140088d09024e093c19085230aa20e7426d830d88b606da008c12d017a0f34043830d063e0c641e780a10016004415a43cf825a0c3418c83cd07ea2cec673430d84f6003402f82ef0c0e17fc1e683cf095231242558429061912ae19984b2879f0f341e784a9825a12a402280988953339c0688098879f00341e783f584f63124006805f05de181c302818d073a32b21e7c48f03f5017e09683350592047c1e78d0900be0f36531813513b90c3654f813914d1017e1e7810b095204b406983f507d2021c19a82c9079e0344283800d04f612ac18a833307ce000c02f83cd013206bc0c4824d0a4a0e0c0e38ab915ca2bac1868aee895704b459d44a9825a0f3c1968b3a885f117c64243f5801a0bbc2fe85f9066a0b241e782e5025a09ec680808701a22cec04c8315189223040c48bcd195a06bc036805e879f0cd41648507023e2d9c673827b02220104096859f079e32341f3809b026d0f3e673827b02220104096859f0c82093c2a3852501a60f3c04d8099062a0c5c0c48127017a0ad40368c10879f034c1e6827b049e1494096859f0706071c6a98a0a879b04b41e783cc87cf0c5c20341c7838e0f9c3d883f30f4d0f9e1fa83f710250cd613d800d05d10b96006827b058e0ba215ac27b035e009c673804102210326164816c817b09ec06480bc835709ec0d542a39a12048c4e88ce6833f05d40cf42278c062d3a072c3f901c9071e40d881107f21ea20dac60507d10486445889707962232006c11f01a609ec090800d0a8e2d3c1d0839f049e) (ReplayFast.packedGroup 6 0xe2c1f286f30dea100c1e583f31539031607d80110dde0aec37882af0dba0c2403080e10b76167c18f83150c020e1c1c887030dea1bcc2988d0501fe1b1405f80c50dae1bac6458d7b04a212fc25d851a80231bc407086070c0609fc07d859f004a004c00c8023055e1c0c37b86dd04ea105c36286d700222e1c37142c1898a0b0207dc0e10a8603ea157c073061103ee38380e10bda17c4378830900e6018401280130032008c38186ef0dee1b741378417055e0ab436586e70dd6185c0c68279049602fc07d45438be61c1a227c31f062a0bdc2278543032221022cfc59f0e0a03842d285ad0a3e356a2d6c2f70b3e2dcc37f870501c2169438081cd08d2118c381844f0df9169618a80130a2214541198d5b013a073417986fd1b1226ca2cfc70501c2167c38185291ab61454320452980260064294459f8e0a0384372858708ea1c022c3c55705ee142c22c85468a53169403c4371872e0e3437986f507961e0c1b886e3017e329228fc42d06f1113e17b844e86cb0edc1b2408186422e5a03fc08100fd095e2e0825685470bd415142b1855e0ac2122c5cd0489139e01a82fc8023170400844ad86521cb206cc04301b110262a0840888770b2c35540e18afa038206fc34301bd0e2618b88ca86cb14a427342eb80ba2f2a03fc33700fd0916270895e8487077c121424185ee2dca0cdc70501c32a4412080e1004a004c00c80230e06174c37b40e1848a0e74070870703360d9412282eb06b2004c00c8b5086cb2a44070824106ca066c16582ed07122a4412085d10b3e066a1c4c2410e0509161208761048a2a442e8875e86cb1e3c2e8878a848b09040cd8a91048a0bac2d6424584820914392861b0b0d091612085ad15210906136819b05062a44070824116e20912120c19b01c20c7418a801300460d9412083890eee202c1d083950e1e0f943b580dd018a2d321c4c28317120bac37882cb002600641d0807503560c24290850d0b650d960cd828306ca03845a7873c86cb2dc40cd426982b6298a122c78b0bae1dda0cdc19b0ddd038e256819105e5038607087050bfe2a42070ca9101c2038c2ea8a910b7e038432a80e381c616fc2e0877281c71e242e5877481c3038412283a107360e54386838b0eea2d3c3b4876f0e760fcc07180c504d22bd43218698848b1d8c070c0e115221704122877101c20e6c3ac42458aca2a442e0853906ca0e841cd83950e160e2c5a787670eda091439a4365952217041b2875707261d4a1b2c565152217043ab8539073e2d3c1c487090e621d54122c365088210ec28f82448bab0e6c3b1419b8e0a1754326866481c303840cd46659522176c5a782ad0e69066e674819a8cab0e6c3af464d8baa09b61cd86f081c312b4219409784da0bdc0708097034e1bfc5b986e48bab2a442ea870288670bdc21944518aa211422cac5410ad21652163c31f058e3602320c31506f218de1cd835e8c370bdc30d45478ace1bfa140c2810a8d167e17b825d04fe11742cf461b899e1162309c25d165d18262b48bbc8c0b2dac381406d863e0bac13f806d09bd17fe2de87028b5b1d843b185bd0ec9159e2b386e483370bdc01280130336113e2a1844e8b4b0e8403a459f8f0a1e0423687288b0f1d84236875c8af72dcc37f456788da1c0a2a9c55304a5151e3bd872708ea1df229ecae103da2ad229ac4750e050fbe1a1803501020fba113c1c5044d0c360988039061914ce2a484488a2f02241df8942869b070c1a64507807e050c04c40ff81c609d407f855889eb195414a82ad1109137619581f30a2612e2268c3af081e3322258c65d123512a6048865d09ad019621c82fd0cd619d4598867708561a2c0328682893b0efc66b449383ca2b2223bc26108ba2da20b4c16919e1112e25785f50b350666142819884af0fcc36b869319fa095c65b44359aa6272409f89e28867150c22442c9878224aa12ac25506250ae616482c71799038607082b90c35105e29885d30ab110262fc81aa87eb12c44d343e787c6114a167c11b059e316a118c27f04620ba21ecc27705d107ae1da83ea83732acc64441a9981202c204bc1a9012d024626b81b909b500ce01981eb01210f4621a845d05ee009a064c0e701910f3e0a28b5487472dfc10283490c6d04062c8832f0a2207cc23b84b91ab2111c5fb837302010cd648681e713ed0c9619a8324871f0c5c1ae4199835a06620e0c1c11b3906ee22f84d103761d6a1bfc5a3068a115c3098d4686d7097c12d8170866b0cd448a85bd12250cd62e485c312610c9649a89170baa24ca191c27704fe068218dc5870b1a2ef2186c0b307620dbc5ec866b0ce22bf431d8b1b07b10c2e2b58ba885cb0ebc53042c388422c520aec00b04521d6a032c02f00a2057403242bf8afe127418542b58cd624dc15242a78d02194a152c66b16620c04345840b1b150a8e1de832684f70d6440b42118a120842124c0350491098e40e816c849f0cac5884249815232a211cc43917b5089e0258bb90c622c3a110c4e90441071e0b682d709ba06de26d843308b906d6289832b0d2a2c5209ec75b00b608e409e81ca80bf0f2c2e0805e83570a0c2b041a585961aba0ccc2d3173903961fc82c301ca33f433d86d881e7151c67640ed81e603b20c9c3071ad106261838af2830f11a4380412992b6264c4b341218426)))) (q (q (q (ReplayFast.packedGroup 6 0x5c204ac0070d5e2acc2da4023866e008c34140919ada207a03ac4b1195901ce492892308ce2322036c02b0e9e025202fc40d15f5008e6368302803f0b2c14185ef05d9006627b84e315d1004e102803517f5001e003802300be0d6437840078de2008c1cd839d000e004c00c85490df90066072805f003e2a4400382f700321724226877c8033001c304806d0efd004e17b801300320c2403a8b7301a21bfa036c05f000e0bdc226405f803e2a4403680070dde1c0402f85df0e061504304405f803e2a4403686ef0e021734383401f80be007c01180070bf6061a02fc023000e17dc381401f8046001c2f485fb003e1bfa011c06d00461bba012c13514c5008e01280130032008c37b805f000e03842f080f080bf2a44003805f0b12163c5de405f800e004c18a805f013a026c036831d004a0bd400c80230dde1bdc05f84af08962d9438185bb0bce024437580730a6e15bc1678be70d8a0f9c37184070dd21a4c3798783012e1bd436e838d01d1024602f80bf000e0c54009809b013a2d942f3870700da1bbc22587030b7612bc012802300321bdc2a68c870122167436e86f30ac603ec68240bf804a008c00980190dee0c5404e809b000e0de405f86eb190e230403a8d5a817f01b4377800701fe04442a080be81ff0a5408340bf80da1bbc00382f705ea14b414a856f0dd9017e036800705ee0bd405f86ef02de150407f8a910bea0de4296831b0ade1bb414a86eb04fa09340bf823f02f2017c37e417f839a356a0bcc00702de150407f8a910bea1c0423886e482df0094011801300321bdc03686ef042a001c38185e115220444375854d0c1218342d28586822301b4377870304de178400385370d9a199c17182950dc61bb416782ab0dc1041e00386ed0e022f9c10d86e880e70094009801900461bdc38187070dda01cc37582bd0a6d024606a809081f70aec36286d700e6169a05fc0bf01f603fe07086f881f702fc00382f705ea03ec2b7852c81f703ec07286e7052e1bb207dca91000e0c6c0fe40c983ce2a3205fc0070a8202fc38186f9152201b42f086ee817f032405f80070a9a1baa05fc00702a6150438180bf000e16342dd85490a5e01b40b78179040203ec39782a90e8d03ee0bf86e681cb01b437740e180da1bbc00385cf0c121c1a064c007063a008c603861481230bd41f1837a803f0bdc00f845880db01b400382f7004a004c17a80190046024454880c90ad210ec07086f701ca1c042ee852d01e3150438140e5800e15a40df82f705ea133c29686ff0a82159a070c007019210ec03681bf01c21c0413684cf0a8d038600380c90ad201b40df82f705ea138429685490a820a02064c0911522001c38380e10e02171406440e1800e0bdc07085490899038604880e10df209b4381806d08e61bf2070ca91000e171c064c4090e05024603680070bfa17e429a870080e703c4048406d800e1b94036843b02221c1c37f80c90e0203842fc807281c3001c54885c50c090326003843b0e0e08dc2fe8a6b15221c0c37885c70df20d6428e406d8dca001c17b80c916e617f403640c98dca007c16380c904fe001c2f582f081930c7c17b8237045603fa008cb851401001e00886e5031e00440708013003201d403c839d0742066c003860b0c36151a003c01100260064070807500f20e34083810f07420e74382819b0b76063c2cf85f3000e03ec12081ad063a100c13985590d8a0394064873304ae1cf2072c76d0eee03945c3871e81930acc15080c90e7e0b1435a40c98d261e0c12b87210e861c7408d80c884830044009801901c201d403c83970de506b600880130032038403a807907421c0a070c18f05ee1c140708d5b0a1e142422c86ff00221b94233856708661bf2078c3f107e603c437a405f832e017a0cac0350c21063e3808195031e1c0a0cac01108ea1b92048c3f70dc5007e18f8013003e0064011809107a2135a0c7c7050022038428f85291ab5017e17b84508023004417b805f089e1c0438184690af5017e02f81ad00221bf40c7870108c61bfa0c7c2f708b9017e008831f00be136c08887010dfe118c37e844f00e711a4381405f80221c14070805f0bde1c043818073063e0bdc07f407380e6044617b818e81ff2dcc26c407388d21bfa02fc6e90e0a038417b82f500be16ac2d4852d08461bbc0088701043603842cf831d062a009400980190046183c37b82410a8a1bfc1f286f309820f2c574405f8dde004418f824109b20b4414d86ec80231c140708011085a0c54008835d060e017c039801101c2143c2cf80e10b760bdc5b986ff0dde1b7413f86030be6076407f87030e0e06b413a85590aca0944374405f862a00441ae80e10b3e0c7401280130032008c1838b5702220e542f6838b1726100c13281ad0eb605c438386f70de6017c371411185ee2dcc2cf81d5055a1bfc3758703032a119437e4073862a00441ae80e10a1e167c14283a100e603fc0ea8b3f02f2099408880bf04d60e5c07085bb004a004c00c80230dee1bcc157870304de0a7a157c6c50d8e1a4c348837084d703842dd870302de1bac00386ee82df09ac0b7853681e30bd4078838284a31b5416040ff85ee14bc298853908921df207dc53b0a621ce2062c1ad0eb50046378801101f61684070831d062a009400980190046031430586f7072a) (ReplayFast.packedGroup 6 0x73e0028a3c83830874111820308c63334182833f06fa2ca450840ef89fa03ba0dfc42d0e9504e60028ace81b335ac23a8208819b0014543404782ee011c04482eb03d2068406c80cb019a04e20a7c04701ba053c09c41b9895234f40d485b483671f043de846f0f8506be00289f8835b01440178c5705f906a6130865d16d1066e5fb8022831f26dc3ad418781160eec01141838c3a2f920bfcca10cf104c6243813082f310e4273400f801e301a0b8c61d00c505be1988668827b12245b641398e6e317a098c3bf004501ae242806a820f0cc40438056820710a42c8833103ea14446ac84b918d20f9207fc593124103ee13b824a806b02e429f803480f7003c03d40f18262298a003c0070a2d03b600381b881d3001c18540e7800e15b206fc00701d9036600381ae8137001c3f6407f800e2c32039c0070d7901ae0038bdc80cb001c26a405f800e15aa02bc00718fd00d60038acc804f001c2654023800e0c9a010c007004d007616b84010129001600281cf00bd0016002805f00463624083801d03e6008419787bf178a10e469684fb15210086010803382822a22010c02907de287a00ec107039a00a402081f300ae04b40198021003a13b409d8a44803b0cbc3148035066e1a0c6968c2513721a2421c836d003a05dc081819d01e606f4667858a8043001c083802900ae00cc197812d03e6073401084e109da13ec55781350b22298c6ac80b912b9008602089b90042302a02bc3ef00fe13b4514403392ee23e46a8402393222a12002c0570046001403289dd006626ac51b8029027601aa02bc023066e00140398035006629dc53f8a3703ca2e345ef8b8f09c2015c0738a7a80e7277c6b289da804701cc011806500be00cc4d58029143a0fbc09a8c0d14c501ce011806500be01cc019c9730cea18bc0194073935629ec014814100d70fbc50e405f800a277202bca770a022a0a011c00513ba2a140f08a74800b008c00280ff00ca0cc433489ad007a2c0c04e81dd151a287c06f8a8f086e29d2002c023000a01cc035848f02e22a12002c0230662041c5ff812d19ba298c07f807300ae00140b88a96800b001c0438b370d7a120c5428a75000a00ec27085010135015e19b8a2102f2289a011c10700d6008c06c8a8901e2015c01e84bd00be07c406fca7501f605bc074405f810600f404e8507062e28e41a98bd9054a2a2a02bc10700d6008c06c8a8901e2298c02f83b1151604e40b7805714ea2a44334850b0632037a078c03d097a2a3206cc107004601ac01e84bd151203645468a8f1a2e12d43448a750cda2e6c5ec81431471036601e84bd1512298c06c8a8f0306345a06cc05301e1008e542802300d604f45444023950a2a24039810700d603640114179966e09c450e41718662021c0b884ff066e1a0c3438aff189e2a340aa8ba71ae628e20b8ca6309fe001c06480530d061a243438a8d17162bfc6278b7702aa2a2c63f8bab08fa126454840058d061a1c0028a8a81372a2c54888f5013505be19b8b19088600ec15a84e11a5d04f627f80c9067a0d443448b8b151a16146bb40fb951a2c6453a40d9800e0ccc58680fb01b104961b783d481f72a24655800706662c34241868d0d0e03ec3308aff0cee13842818c4f10c22a446a78a8b0b060b841fc85e281b303fc5118a2506721a243368bd91436050c5fe8a1d00760bec1b6810b01b101ce07f812480d703fc50f40578b06104c1eb885e8047298c035800700a60cdc2418333010e0c3451c805f15160c9c1de83bf09fe09c41e9802318f629d41be8455040607dc66b84df071210042d787df1522015c6b0841300e5017e0ad805e80d7298c0ee806b029a001c0ee806b025a014c19b84830666021c0ef8a7509fe33bc1e9802318f61a1c1be84550406085c10c8aff000a313c545815500ae0c9c26f83890b5e1f7c1778a911ac2104c46e4125866e287c5478a850d4218e427840ff80ca11e407f41138af20a4a088c03b0381041e03289ac81ff0cdc032834b135a2a1435c827114e903a647a8a8a80cb03a4032402d805a0d3207dc0a90d0d03c663c8aaa80cb03fc017833700ca36245f889e680cb03fc07881b301f613b40178107065e04440328bc48223138419b89e909f6352c557834f01cf102c073410780a2041c088811308d6118c5cf89e109cd044e0288d2b0cf219fc336842b1686139a088c48309c20cdc4f184fb1a9627ac1a7822d1786037c4e2410793d2354431240fb81e203fc0d989db17f213b427d81dd15022a0c3df80fa820330a40d440ff81e203fc0808331066e00bc3348bf114fd040607880ff0366040419b802f022213b40834111805e0cdc5f8802f09c2014419b8a9f09f6352c31a8aad06722a940888a27189e037c0aa8321175904460f8820f0279041e5f88aaa82030cdc30f8a7e81ff021c07881f5036603fc0838007066e13b427d8d4b069e040435e87bf082104060808aae820f07d427684fb15021efc54140ff83660ccc078866901f7138419b8a7b09da13ec6a58a8115060ce42418a7d01be2f0c50e40f190d62a12077c2e1044503a64b989e11809039e2c8832f19e607745bd8619064208e2072c1e5197d038600380b90086078c092853f02e20dac07380ef16422e5406b40d18b86172441940bf88fe13a41d1409b84720bf204bc36b0226)) (q (ReplayFast.packedGroup 6 0x70c53d41578612120c0b84097812e002209ec249015207743358179049d03e607c8a388267258422e8261012904960fb803681f3002404b80cd0612120c1858307015219ac10f40f7926e0622053c421066900260048a5301ee029c00480f911ee2f7c54f40f981ee029c0048125005e10844f383350266108419a8a97188a060a07bc00914a6029c004812501ee36244f340f781ee03e4099c13306de29c454b413380c20ce207cc32d084e2a5c09e81e914c503de196850d15e6335465a8361037e0bcc1c8839b154a00bc54f81b1155a0dbc4bd897d0ba21342053c13900131a6c10480a70012049407b8421066a2d0451d40f7824a082400480a708422d0459189cb0cd614341a840a7839e002634d8209019a1084092800908422d04591866b014e311454940a7866a31144f1400997b219ac33b886106fa0d0c33a842b0ce218ec017804b01062bf457f836f07e20c046278a6d00c62ee407b80a7075a05640ab81a701f202cc0998481001209640b98bc081ef313c5368c0301ee2ee2104ca390d36090c092820916822b0a104c2090456090c569850d06de27941968cd515e60bcc21e8361037e2aa41c884f312f505c6054817084871a6c1a3822b04120494017808304862a241b783af04aa0abe5a08a8484ab0cb42868cd515e60d84179843d081609546648491072225ea121c209057627ea115c1cf0402082415d81e0841304945a080cd1aea2a120d4c6ad066d04f60c3854b091604f2092c125135906262108300824b36240668d9713ba0494521832d1986337c51f81dd025a0c1c58f8a7906be13845208a47087a0afa092c0cd13ba365c0928a9f198604b41968307163e29e455282091559049606689dd0312365c5448cdf03ba330c096832d060e2c7c53c835d081606a401c843d18c60c4409241a99592082454a41899b2e06244e480390a1a0c1c0c98cc706c6278c4f389e513d6102c1b783af0afe33220d2c1a5055e25820c8c4a9035202520a8c0cd06560c2424181b9095206a4115809505f606440a841438612120c1a9814282a3022c0a8813704850d4e157896108ee3202089c4f90226008a1a8c93706010d3e194805684f709ec4bc434d83ca1aea1a5c5830b0a2ab219ec97912ea11b44754339952626bc5a08a9e866f15fc2798494866b143418741e9838a012c0178b25177207a45524327868e09a448487ad08ea1eba18fc1f51a65091624180cd0656021c0118cc307b60c32115c4a9035232020a1c0cd06560c2424184dd037212ca04bc0cd061232d203fc483019a0cac0458023078a01fc18480b9028608ac5168245012d0c760eb81bc8637365451b41819b2a29da0a2c08d02820f340a28a88806f0f0c1e28cd718e5002601b8008807700ec0c0431786422922159c25d05650bee17d8c82862b0f0c63341b5836a0332127c24f0199026e17d809a80ff0bec03f430d91120332185cb0101990c2628280cc860b10e40de430396ba16c42b983e480e3115c03842ff82aa2e9c13442fb8656033217cc4ef08fe079c59a4227805e089a17bc43d171619b464782f90afa35c20f5c4eb050103a620e84ad01d207aa002c0050da10bd60028a0885d7001420c42e3800a105216dc00515d90b4e0028ae285a30014568420d800a292a0c0c44303da1392088cb3709de044453a417b887a0832052c0a5159104fe0f6836f027e05ea0a2c3bb028a00d20a3c333010e04c40b18659185e2f32070c181042d0266021808702861b0404c831701c1041e1688106801f0cc41dd81471886003c1f542d181fe0d945fb42cf84ca358a162c2cd04590a3e2bb82c4845b0a3c2bb822c859710d40a987a0858f07d419984bd013e010c0a642c58af2008a0bdc58508860bfc0bd86730622126a0bdcc9705fd031e1e0892c814b16042c18ae6801302cc04280c7022a05ec0528008858310f41798986840b081426442bd800a2afa15dc9a10d3a2f6215bcbc70a650a4e47985b10ae6008a09ac1350d9d0a362a08292845b08b4146808b004503fe19780fe803b021c19680270a12134c00e8bcc856b123c19a42b384ca2752157c5230a4e1662155c2d5179906360c680bc855324a448785c3124d037e06f8382854b2d3c0d58238853f0ef424e429d8fee20842e48824852f1e843cb85db0f290a4e5a7865f03390a0641688310b7a20ba13ac86f10da171c433427384e61e62126c24d04ea177c2e6883484eb20b42e488308437098c10d427388de1e7a138c88711020a5443b426f89ea21cc43c829b10e9034669880d110f61fea037c7c500de1f0a136c2d7012902863d080a10f2d09ae15b8d3084c7098c14e886284c71f7415487e884a309443dc894a84a3094415682a1128d094649c829b127909363fc87fb0b8a1ffa0d9c1b30123024423a8471104102f635880bd05360ab43ee424585ae0b4c26d424399ee1c62120cc4b139e04fc50742398472241c1588941053a2522094c95b025219f412285d112c908e616d893b120d07c622081f0845b15e414740ef838a03ba115c6a719f60a3a10cc21911b9088e02181431a15087616b8c8084371f243e582950f99086647785c311e1085e13180aa83e307c4595412596561a740924209881e0ebc6494201800a2a6a0f8cb13048507a631886528187030c66841e38152189a0f0c0051595) (ReplayFast.packedGroup 6 0xbfc0c98018806301fc066817d01e1006600c809303c201fc5328030803300c400c807f020600240be80eb02920f3c66189bf01c626a2075c03100fe05f40218019020600240498ae903062bda018c019068e040c0048093001a004c0188a05141a267407b8a0f09c6168c0ac403180fe004c0818009001a0f3c018899f132e038e23f80530d0900c609a807e803300c4066807f01d609a405183f102d608540818009012631040928019138210f466f8ce50f5a038c3d54125988201fc0048149198626ea087c37703ba31d2075c07f065a1b0203fc10f019a05ec00780cd07e2028c03f830702d609a43d2407f94c60d1c092815b020601fc23f80ea80ff01fc0ad819383261d02007c427001d03c60498ac081d7298c07880ea82b311fc0ac41938c6619b4591810282f705ec09241918532040a0bdc009001a28040a1c0390285056622b817b098d050e081805315f210f462a4125824a050c0ac81ce8307077400041598206056423f842700a61a140078a3082ff337c11a835a828700344e4412581262942088c321090a121c2508c228217143c1b04103821e060c085814302222a344d6812f044e13ac5428103152104460878a8d028609140888a8e821f024c5444059846601e403e8059021e0494217414382860624004800d140203340bf851306b6060c006820713350626049800d13f5061e04981e0830729d407c8b37151906061b282a282ff00344fb8031988200c20b9cb6d026d05c62108519061d05660048a54810302040a2840282af336c1258277047d05161df85710045024e0a28157150a042c06680f902fa335418d804b0125055e0a28151844e042a0a2c9ad00122a3c0a28111951a03e458180cd19be07dc0888180828b10f407c80cd163e0024547847f019a03e466f81dd0106125c3568c311515050e00689fe81872ccc061413d960e2dfa099c00d13f903e600689dc81b305ec1a040c3887a323a05dca59025e335452640358cde0c4a018c009001a2802009c1af001b003407c8013019a36241958031187604b405d83c1006902ee0188025187500c605d80310c4e19dc6a340138026362400680f9019a108458a80c2817700344d6409780be3662018c009001a01fc00680f9011610840188b151b1100c61a68a98801b033409980d9021600340048133006203dc183809714ba362427585131009025e22b830719ca076c401400d801a35e41958d88801b04cc018800d060e29046c38b7514fa01245d2400d80a604cc018800d01ee291c6c38ba51505003604b80bb02660c1c018831b1b1207340f9800c81770c1c004814319c9025e2d184eb08ae04cc07b8307001200c421c8b63012e02ec6c38d3d05e616c4289898c8177290c28989708037006c05d8bed0335004e009810a826b3394183842706ee2c241b1838f14d604da07cc0f91b1102460488c3881f300c451c8a8b01f203344d6810b0692020c1e781350c4e18bc57f86770d7e2a2459684c3199904d6195802b028a023a07cca63135a04d43138677083e042a061ca4f0063042c07c8d470cf219b4018867f0856030c60140f981f226b2092cb49073204da04bc47f012d03e608580f9024a03341838009027a050e0ed8d14827b0334183807d027a27cc656413d873e27cc1b1413786520f9207cc0f90267042c092ca8500270794009410b80122a3a07cc0090872033407c8b7901b22a8207ccd89019a144c1ad80f7001210e45bc8aa316c6348207bc307198d03664f9835a815311fc271837e812302445b180d881330cac1b0409382fe2be2045c00905a101fe00489ba80f720e4156883a8013002403d83091b1101ee03d8009090604f203dcd89001301ec054807b0012277404c80cd163e26b2004c07f001205f4066407f80f606bc286807f13ce03dc328407f80f606bc2868193133101ee00480a301f201ec03f8a65012501ee07c830900f600bc051808b02d60c2c186839b064e2792045c07b01f2033419583090906018404581870046042c185830d037e0e6c0c884b3034a27ac0d9824d16ae0252085c0f9090603341958187019a0cac0df814281f301ec4ee8009019a05f404cc2af151901ee03d89dd00122994051807f0127120c066832b010e008c1e381bf090603341958023061204cc18b407f8086088c0fb807e80f701ec06689dd135a0cb4004817d060e337c64d8a7919ca2d9417780e301262a7c54b8aad05c2160c4ab40938146002404c8093069610f44b74093814605ac54e82690126231204bc2e5035101ee0048a650012025c1e780f9196a14244cc80a302d6109c1bb8307007e042c6608b4f01ba0bbc03d8b6b13ce277c53189e513d6056c2c088c281f3025c286835b1331025e0048a65035d0026004809701530334210830c812f03e4054808d0012033419583090906025c185830d037e0e6c0a8824f03ba078c5d040a9824a03e40048137090600bc18480a90c3a2ee40e28a3a826f04940048159139100de0f98036824b03e409280090612120c05481570cd6030e0618c1c824b049404b80f90012298c059813702b200bc1848483015218743358bd917ca2a4a09bca6313ca04dc1534125812e03e4092800882b303341958309090607d466a81bf0372093a092c483019a0cac0458023005e0c24054861d0cd62ee45ec89e3024a))) (q (q (ReplayFast.packedGroup 6 0x29c58a84271a4a0e441ce82b3010e0cac289839b036a117c0af80eb00662b14049826704fe04cc08e818a81d7002419583c5026900ce004808905860cac0da8b15085a0a4c2898d250736093401940db9a722a82049c12d063e036c21a405780a2024a019c009014e0cac2898b15084e3494216839b073a0e44090803316b22d84075813300ae047406d843504e609c2075c00906560484075403380122c54053815f0566021c19585131a4a0e6c0da845f070e0e4418a812100662fdc07f8551117e06f207fc555094a08e2019c009162a10b415980870656144c05384271a4a0e6c0da845f073a0e44090815f0266015c08e8033117e09bc06d82408067062c01989ea806f00240f98b151a4a0e1c1c88315014e057c289832b010e0acc01b81cb026608fc2438ac519ae0672075c0bd094e086a053c0090586021c19580ab002a0484091812b06420eec1e28009036a04b4055800b097a012400a8d25162a144c1958391085a0e741cd83ed01ba2d6458e84b909ba12cc0a881dd0872065404fc9f5174a2862049ca13174a27c2043c009041605845e64053887a363a025c0a30096014c58f80a7135a075407f82f303621ef2029c05308420c3c0a6815a80a70534004804b010e028c64e8cc3001626b4055875b103a05545ea82f30362014c0e287bc8097022400480a3065a03ac098814d01260bbc0898c9d013e02f4005804a810f0cb40438d791359028e19680a3024d021e004832d02d633540188a9f087a0a6404381ac82d7014456a8b2515250366004802902d62aec06c8abc82d726b41038ad682b70024196815a82d333843ad416789c2191405d8a5e82bb28d451781c91465056e64e815d013d028e051800882970024159820f0d8614340a3823d0016005c32e8322828f0024107850d09b1028e078814c8097012c051824a826300241958147029a327404f800b094e12bc055813307fa0c3a092c0f1001103a648682b513fd01ae0048089065200642428131076a01aa003c0071b2e26b45478a8505f22a32013cd971359001e5448a8b001202240668329083a059c6cb89ad076a0d3c244847d000e01cc1088d2701ea009c26684030eb603a41c683850702049400a800b179e153406e814b15ee07740ad8a8482cf14341b0415b98ba2a320acc14d19390226044800882a304a43a4809482930a644d6404f8c9e351a026c04d009e18f20a1c5211a3900c601882b30a1a083c1b08bcd18e20ffc0db413d851e0a4209ac4870265031e0b182c90d4e031a099c089004501ae0358591024b109c0b94121845a05841668bcc82330cc404f83e1047103ae19580ea81ff070c0e28a7680d703fc19483b500460604035410f91aa234414a88de82130f2c1f982570d460b8a033cc3b0ea2019a01dc03b0bb6173c480410384ca016c0c740f982ce355a07bccf303ba32fc5bd862b06422cc40bc84b281e30cb40b18659058a2f32075c50f1765038e2d981670555038631b824c81af351c16840bf855224542e78934814709740c7409d85aa025204bc0e10eb5024e0048147058d020e1d78009166e07d40be831f0a262c541598d3b025a102c21684611926020a045cc77055616e2043c1c31579020e5238d39148901660c7805b02da048202bc33303ea144c58a84b7097210b45b0405394c6191451d404b8612120c0fb810917e612aa01dc8e10b82237a01cc525023100c628a8bb2805b157c17340198112015a004c009143d004e00a800b01ad003600a8ba28013004c0818b41012600240068019005a270200cc00d0026040c00480930032081416d4019802603e40068019020600240498b1f040a2bc2006c1030062004c004800d0072081417a4039806200240068a01009600c400c81328063004c01d810303ce00c405f822108ce04f2018c03b0026040c01880cd163e2df44d18039030900ee00482d10206004c5a0800900622c7c4dd40318032002456d802d9882004e081805300760064009802d00620b4c213833108fe0d2404184e300b2295c0a4810f18d501660a1803080a7014c081848f005a022c009808719aa0bcc2138331001200f45ff8cdf060e03dc1ad83dd00b1022e01d802d00260cc400480a300a600f404e8c4302d6021c213830701ee0d6c0bf838f060608a411983e5123e263c16c4087807600641004053807600c400c8103053226c201dc02d0206021c029803b0061021e15e802d002605bc0298013005a2df4018808b010e083401c8d84811710f40814087820607b401880010205020607a802300fe0e1404b8c1e80ff020401140138026006400689fd005a00c4025c10300a600ee57c82f70cf100c60168031001a040c004801914260bd41948d79133e2c8c622866a8063002454c801900122b6c045802d16fa002458f8031005e00e44d24031820633540078b7d01ea10f41da8331010e008c23e841b061e138421280a317020bf43398b99092a15f460f8375070a094c202811302d20ac2016c0190012024c006803105b62ba45068af119aa2c7c55e802d138100c60c4801901262b4c01d818701262c7c01889bc807700640498ad3030e0184078803199aa10940c88103012626d401d89c2803300640a88031001200344f481030032012c23f86850062024c00689e301c601fc1e78a6281c7004c018c07f0062) (ReplayFast.packedGroup 6 0x14c24782b3005226b44d982f308be32d402b816501f21084133802d024e13cc2bf897f08ae2832008c00900a6033401b8031005232d44d680110b0a016e066803700a6021409a803180121b0c02d820f0566025401880f902020c640e5814a810b002401b8053091e0acc0148085014f083c050c1ff1a7502160048053005203fc4d64035801200dc1f8809500a6000401489ad006a0a644eb403580120ecc04280370052014c1f88095135a280423f83450069025600482b30002083c3618bcd00b6071a01bc00900a6033401489ad0a1a00dc0508a0108fe025432840a180120334286851500a600a409389ac806f00240298037019a14345098029029102560048001005226b453380a913ad02060048089065204cc09b83a500be1a3c1c14037819a00dc28a850d091e022420e8329076a020201bc009019a14340298029135a00440048053012a0334286802913d215fc01b4095801203342868515000200a44d689d9143210fc5074053819a022466a8053028e056c286851502fa0cb42478001014208d4089814d0126025405e40a1801202240a3815b0a1a145466a817d065a000457b800b0eb62074117813d029a024c11c80958496154c60f801281270224004805f07be165c0a18132810f0bcc18e40759a4e012a029c009000205f464d830f19aa123c3bc8047029a002c699875b0d8608941cd82f3180206f2023c17d0002056201bc0c31359004e12f8c16800303340008d350a2a10b4187809280230a6450640018112000407d80a70022021c00980370842109c1cd835906aa166c078809509e60a0201bc0eb006e00240538029135a0004093858101fd00de34d80a68027002405380fb000234a40438033018e00442cd804701e2160407585b706c60acc01b82cb04ce04340298b4f035601d43ad8bcd0026046c05e40758b0208a405f81ef13f5014e0198d29018e0ea41b383aa806f099c0828289006d011e0048047010e00cc05380fb000234a406380110b360acc06d80f105e616dc0298581059602e413381cb01422e8c1c980748143002415982670396091c5d180a107260a2a050c2350261011e04380a701f6000469480c70022166c06d80f1008e16dc029c65b073e0342023c009010e00cc05380011a52031c05080db0566014c0e58009008e116c6428393169e2412029c009014e03ec0008d29010e00cc06380110b3603c405080b901b616dc1598053025604841c98b4f04ce0374141800b08be1d6c423893f0b0208a4497412b801200a40eb8279050e09fc0948233127e0c92090c009190a06ec65640f18d36283a050c153086a10f43cc40018112002409081d10022166c04380f1065a025466a80fb014e04ac1b080a101b60e6c0948ad70a7a0002095c00901f6074466a832d0022014c179859b02fa029c01489ad09c214340ad814715ae047423f81330286094c0a7822f046a05a2090c00901f6074466a832d0022014c179859b024205f405382b3005226b46898c9b09c2056c0a3811d026611f4325814304a604ac64281ab029f24fc59a412b846608dc11c40fb81f60cb43f0800901f60cb466a83c9018e029c0088087056616142cd812b02a2053c1b080db0736117c21e82c1130611a44c4414f80120f2400880fb0b360cb40908cd502fa029c01484e10a1a056c0a3811d026611f40a1825302be07740a7415f966a26b20a8c00901f600441e4859b065a048466a817d1a26326c0ad8147023a04cc0a1825302a208d405e41518012326c0a7caf700161d6c1178238828f00240558bcd001608a457b412b99aa0bca07dc00902a203ec13e855d028e0e7c1c980870792024c0538011056616142cd82cb0172303c0a780dd001602ac08d81ff054903ee004814701f60d6415980870792024c06380db08be029c019812b0afe057c0e58c8516b60cf20afc009014e0f240638093010e051c06d812b01f60d6421e82b308be16dc00882f3190a08dc14e40fb80120acc04381470792024c06380db08be16dc0a880a70066004407d812b037a09fc12640fb80120acc22f83c905e6072c2c2859b01f505460048033010e0acc13341478792024c07580a7025615fc09ac009005226b434d80fe82630024159822f158a2f843ad412b801200a44d6869b024f0a6450c4123850a0a1c1d240ff8186280207dc82b176e1f12075c50d01f5024e00480c70066021c1598515085a024c07540c78012058c092865908420b245e68575041e031c4f740fb80120d8418c80870566083c26d8147179a11740b18c988127002428a80330022021c159820f1672024a063c009085a031a075c2671672157c5eb40db80120acc286820f179a31c422e8527091233fa053c0111519028604480090022021c159832d02fa335464d830f012a03ec2cd82ed05e60e1c1c8839b04fe15540de831508be083c6af409f873604a2049c23d0476072c0ff40838242002201bc43502a60282019c00900b6057c05540118012022407580a702be0b0c0438d25162a144c19581b5056600a44d68427072210b41ce839b08be0a4c01b8267006609fc562809301fe121400881bd16c2020c56e81eb154d020e044800900520cac0da8b15085a0a4c159851308be109c04180db154500460088a01037a2d840f58051013d0046182819509ce0cec00840ff8012)) (q (ReplayFast.packedGroup 6 0x27c1af400580c22cf459b8045000a299436081030012001c0df80a7001a007400b80d9002609ac5a780bc802f001c006801d167a06fc0538061166e01140028a6500121b040818017031a2a440e28032802f001c59e81bf014e018459b8045000a299400486c10206004e0c6800514ca001c0068359003a2cf40df80a700c22cdc0228009014a2a42006cb3d000e06fc0538061166e01140028a6500120c3c64d8421073600440948a90800f018459e8b37008a00143608007020a015c04b830f1936005402e8391073a0e6c5d180dd010a065c0d9400780c22cf459b8045000a299400486c102060774216830f001a03140cb8007038a1f143db82a10f690036216835d008a018459e8b37000a299400486c102062514009800d01aa0e5401b8047046202f2009c03100b6042406b80fb04ba00dc06580e6801b10b418784e10062018459e8b37008a0014532800903ba005402e8ba304ce011c2ab8007151e0714029400789c2001c06380b28013017c229859b07ea16740df854d006e00ac042800d0211001e59a80b2800b0014694800f020601140308cb509c2109c1e48b3d03ba25140968b3714c6004c003802d075a0ee41db83dd0072015c0188091012e002404585bb0706005c02e855701e6030c02c83a104a2068417584390d4a18fc0e2847b021e1aa4027864705be01ec14d8117016a03f201cc1bf003a029c548826b01e602f2019c03b043100b62138d2900460f941ba8373072a2f3c004c057012e011c02e8008800f0f240034013800a003c03083c9166e004c003c3f1000d004e02f8945166e0f9c1ef8427001e32d401680f3190e1e1c12f801300d20202016cb37128a0f7c011802d00be0f9c213800f196a00cc24680ad00d21334009805b010a2dba019c0450a5605dc06f81a10056048c042402d886214ca002cb37167a25140518005032e0adc0a6803300720e0c2a78061018a020c054802c812302cc61e80908153016405e40a59012029405481c511d902a605285c3038a235a02cc0eb050602a2016c061022602bc07480a6800b01844a2814d0066028c59b8b3d017e03c407a82310056030c02c8011021a04a4135800506b2202c4aa802c81e301840518945029a00cc05f8045166e03c408980f3006e2dbc038805b023a008c266830f0736326a089c05900220434094826b000a0d64405802d014a16f40e288e8821b2ab45518add0576291a078c04501d6029c07881bf006d02fe0228b3700be114c2cd859d085a06fc2ad85250a9a0e0c01b83a5005602fa02cc42d037e016430540e9885a0e9202cc08b0ae20f140114001800203a2003c001000d002600080590011025e00080970011022e045800881c7038c00441098002063c004401980320022044c0890289041600081708207022408940a580020292080c0890525007600e8008815f000405740df8112037a07fc217001103ee0008bd481f3000424940f580022d5a076c08901d903c600083d881d70ae400440e78112039a04dc09b0011036e58b800881b3000456440d7903a0022039c08900e5000e00480010005031e0008d7e80cb022403240c580021d3202fc08900bd02b6056800880d301a400440c380022e4a05fc001167d02c6058800880bb017400440bb8002281a059c001152d008e04480228157000410940a980020ba2053c00105dd028600082f0813b00040fe4095800207e2049c00103f502460008ac6811f000454240878002074a042c00103b1015602a800880ff00040ea40218112008203acbcd001101c6055800880b71d6c00440578002146201ac009000200d2029c0711a8d013e46d88d902122382023c0090572352430582d7179900de004800103422dbc0ba818e806b067c5f1818e8063002400081028057002402e80c480530004309401181120024136809d1799001600285d30b8e17844b34005800a173c2ed8994800b258c2e08964800300040028b151a4a0e6c00481b50a2600a44d680110056024400481b5151d00166c4801080030024008808d000200140188029135a00ac04786270cee002401480d7135900c6008869b001200c40da81388063002410781b500220234014850d056600c405040118012004401a81b513fe002406680350d86002c6ba8046806b00d401b89fd019a0b0c01b801113cd00de066803702fa00d4008800115b2012c04480cd006e0cb469a877902b6024c20e80f5076a307c1c2807e806f02240048cd502fa0cb40008513162a0c7c25e81f500ea013a01ac0890012033400083f1006a0cb40be8cd5006e144c58a831f097a07d4027c00b029a044c0ab80ab1a6a2ed408c4037806a033466a8011006e0c3c270815b028e04b40aa805315be0024066817d002200a44d68215017602cc60a804f0c91014e0048001005226b4539812f14dd00de0048035019a33540be8011000200a44d68215081600dc0ad8147025a0554213804700161d6c10180d9075e324c0b3815c806f002401a80cd006e02ac0058779008d00de00480cd006a326c66a83f105660004014839b0026117c0434035940200440668035065627fa01ac0cd0fc20024159845f1406022422b83f1002203342dd85a309d60a4c4c6851313fd00b613d85c912ad0046004848f056600a402980370022029c004801100b615f40668037006a) (ReplayFast.packedGroup 6 0xc0058001000d000e00280030361001e00380091231002e00180050125001e001800505e5000e00180068013000c0054001800a0002001c053000600160048005001a0332003c0850199001621680cc800701ac0668005017600e40d68001000e000c066802f142e014401c804b009e188c30e8a150cae19dc0e0400d8656042a001c08f019a001c04f80030013001c548400385be0b74001800906c60c3c02c4009801a143c2848009153e0a645504009819200e400289dd17be0504036804d00cd000e066800f0006023404e8033001a003c06680030012050404680c90f25000e00680110006278a008c011000600cc4e440118006279c09f808513b5003e00580cd001a001c02a807f065601c41af850f154600fc0228a47008207c4541400b80f20332004c00d1511001e066800703ba003c000832b0012002c02a807f01ae03ec008802d073e020a008c00b002601fa005c08f0b76033400380010656005c007800b006e009c032400b811e16ec066800700020cac00b800f00160344012839b00fa07143f987c50b861f1a005c0150022002c02d8013801e001c0ee80cd0b7600041958009002e020404880d08023004c007800703ba000400480350056004200ac013000e077406685bb003a2d3c0ce4013800e0774066800f0b7600041958009088e005c00c80130016016c0848081005216ec2b08014803316ec066800700020cac00b800f03ba0024015865f02120154044827f01a1004e066800f000e07740008009065616ec009810917c22d3c00c8277012100662dd80cd002e005600780d080270334003800106561114223805d02ea008400d84470b7609742b080cd01b60cac00b800f00520b3c094829f093e008a008c24f00c20422007c011000e003c0474011801a033400380010656017c0ee85bb15ee002c0538b5900b62f9c1314007803203342dd80150656005c0098007095e007a003c0130b76033400a832b002e004400383590049004e2dd80a68023004c00c80cd0b7600ec1968c9b19a62cec00880cf01aa005418584a3169e008c01883a706d20e0a00ac0030075004600680cd00760cb41ae85bb19a6004400980150032326c5b280a7008603441cf839301b900ee0668013011600ce03c803e805b01e403d40278506024200fc0cd01c20d82009c00d003203342dd80a7002600cc5b2859b08420cac01380e08027003406685bb003e00b41968013002100b6006801f0b76029c00c80cd086a054c016801106560272016c0cd08420a5a00fc00d0b76029c016843502a6007a016c5bb014e033401680f3003a033401d808f065a0b8402b81c501a500b62dd802c807700f401d4033801a2d9404c859a804f33e410e8074804b00943ff87fd0b821fd2012c025106e176c40d40258b86173c40c401f8f461e542e187a0803b00ac1438089010a021a00cc0cd00321f6c00e87cd0b9a173c3ea87d106b21f3a00ec0190fb603342dd809105061f3c3eb85c50b8e1f541ac87d0803303342dd8019002f005c0084019819a00643ea83570f9d006600680cd065600643e685df0bb21f5c02387d88033033400f87d70f9e17741aa87d0802f007400b85af06c203b4269840100e9003e0f289dc801b0034001800d151a003c04789dd18360392007c02701990036050800f13ba006409680cd065e020c0478c3b0c5a195c0f2800d0a1e023c0778a9080330cbc0668083001a00cc1dd83ad001e277427080190276023c61d86270c562bf431080630d2e03040f28a63022a05540244019819a003c4ee832f010600cc1dd808f03ca00640e2807d012a00944244019801e27740f2800d17d20c2400c832f006603342878101077628e41bb83e9095e0a341e68275152100ce197800d00e6008a00cc00d065e006420d8072801f0334007832f001a143c184801d00d2109c041808f019a2cdc0e2807d0a1e0c24053809700162bdc2578033152101960e2806e801b028400680cd061e01dc4ee400d811e003417080a1065e0334041800d011e13f404d81e500c9026e06680a1061e2772006c0a1019a0cbc0068083061e164456e80a3005e012c19f8051009e187450c867701362fac18b40a381f200e408f40a1884e0332030c05d00aa068c5f1827900c1027e2168a9080b3022c03c4049807201645cf8203009202c2048c0eb014100de0758036811701ac4ee408980560182001c003000b0cb4044800501090226000809315ee00f404781c500fa1eca01dc07900750006001808f03ce00040ee808f167a077c558408580aa01fc03c8041008a01c2041c07906b9020612e825b015501fe02a805a807f015401f807100b6011601d819900890186030808480fb018403f4045808a26b201dc03b135901ee03e89ac80f30c1c4d6403d807a26b201fc03f1359010602089ac80ab01544d64007800e0d8203bc32f01ed01ce18c811080cf019c047406b869a023a034c073020d0196331808e80b32c9c04740158172005200ec01d0201015e041810280a71a7c047404f807230e2025c0391615011e2f28594808b015403b403b80aa01e201cc1c5011d00de13f80a0805b029c0684015802a02dc07f401d8112038a00bc3fb07fe019403a4013824a012a006c07300d5002618482fa800f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18726 : (runProg 6 (evenMask 217) (s18726,get4 s18726 0) p18726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h34 h36 h38 h52 h72 h80 h85 h94 h98 h99 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6297 u16 16) u21 21) u80 80) u85 85)
  have u89 := (R (R (R (R Z6298 u16 16) u21 21) u80 80) u85 85)
  have u59 := (R (R (R (R Z6299 u16 16) u21 21) u80 80) u85 85)
  have u123 := (R (R (R (R Z6300 u16 16) u21 21) u80 80) u85 85)
  have u30 := (R (R (R (R (R Z7412 u16 16) u21 21) u80 80) u85 85) u94 94)
  have u35 := (R (R (R (R (R Z7414 u16 16) u21 21) u80 80) u85 85) u99 99)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s18726 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1147 u94 94),(R (R Z6969 u21 21) u85 85),(R Z1147 u94 94),(R Z1147 u94 94)⟩,Z2424,Z3307⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z5134,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1426 91),(R (R Z7409 u16 16) u80 80),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u37 Z2706 37),Z3661⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5417,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,(R (R u35 (R Z1787 u33 33) 35) u36 36),Z2879,(R (R Z4036 u8 8) u72 72)⟩,⟨⟨Z906,Z5854,Z906,Z906⟩,(R u108 Z2197 108),(R u30 Z3173 30),Z4696⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4891 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1224 u8 8),(R (R Z7070 u16 16) u80 80),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u108 Z2466 108),Z3353⟩,⟨⟨Z298,Z5169,Z298,Z298⟩,⟨(R u30 Z1507 30),(R (R Z7477 u16 16) u80 80),(R u30 Z1507 30),(R u30 Z1507 30)⟩,Z2781,Z3756⟩,⟨⟨Z660,Z5487,Z660,Z660⟩,(R u101 Z1901 101),(R u121 Z2931 121),Z4252⟩,⟨⟨Z933,(R (R Z6733 u16 16) u80 80),Z933,Z933⟩,(R u108 Z2269 108),Z3211,(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5066,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1307,(R (R Z7197 u16 16) u80 80),Z1307,Z1307⟩,(R u52 (R u34 Z2557 34) 52),Z3437⟩,⟨⟨Z463,Z5221,Z463,Z463⟩,⟨(R u27 Z1571 27),(R (R Z7572 u21 21) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2813,Z3841⟩,⟨⟨(R u30 Z691 30),Z5606,(R u30 Z691 30),(R u30 Z691 30)⟩,(R u37 (R u35 Z1970 35) 37),(R u121 Z2973 121),Z4492⟩,⟨⟨(R u52 Z1002 52),Z6872,(R u52 Z1002 52),(R u52 Z1002 52)⟩,(R u101 Z2317 101),Z3267,(R (R Z4795 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5090,Z141,Z141⟩,⟨(R u91 Z1387 91),(R (R Z7293 u16 16) u80 80),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R Z2646 u99 99) u123 123),Z3577⟩,⟨⟨(R u27 Z518 27),Z5372,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u30 Z1621 30),(R (R Z7631 u21 21) u85 85),(R u30 Z1621 30),(R u30 Z1621 30)⟩,Z2859,(R (R Z3980 u8 8) u72 72)⟩,⟨⟨Z764,Z5749,Z764,Z764⟩,(R (R Z2061 u72 72) u103 103),(R (R Z3100 u116 116) u123 123),(R Z4580 u36 36)⟩,⟨⟨Z1107,(R (R Z6938 u16 16) u80 80),Z1107,Z1107⟩,Z2371,Z3283,(R (R Z4832 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R (R Z4866 u8 8) u36 36) u72 72),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1181,Z7014,Z1181,Z1181⟩,(R Z2433 u103 103),Z3311⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z5146,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1430 91),(R (R (R (R Z7417 u16 16) u21 21) u80 80) u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u101 Z2738 101),Z3690⟩,⟨⟨Z605,Z5443,Z605,Z605⟩,(R (R (R Z1867 u98 98) u99 99) u116 116),Z2893,(R Z4084 u36 36)⟩,⟨⟨Z914,Z5860,Z914,Z914⟩,(R u108 Z2255 108),Z3187,Z4716⟩⟩,⟨⟨⟨Z35,(R (R Z4895 u8 8) u72 72),Z35,Z35⟩,⟨Z1231,(R (R Z7080 u16 16) u80 80),Z1231,Z1231⟩,(R u108 Z2473 108),Z3373⟩,⟨⟨(R Z323 u8 8),Z5175,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u30 Z1511 30),(R (R Z7482 u16 16) u80 80),(R u30 Z1511 30),(R u30 Z1511 30)⟩,Z2790,Z3794⟩,⟨⟨Z669,Z5493,Z669,Z669⟩,(R u101 Z1933 101),(R u121 Z2940 121),Z4300⟩,⟨⟨(R u27 Z954 27),Z6767,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u108 Z2274 108),Z3240,(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z5073,Z88,Z88⟩,⟨Z1353,(R (R Z7202 u21 21) u85 85),Z1353,Z1353⟩,(R (R Z2588 u98 98) u116 116),Z3445⟩,⟨⟨Z488,Z5320,Z488,Z488⟩,⟨(R u91 Z1585 91),(R (R Z7577 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2829,Z3861⟩,⟨⟨Z715,Z5661,Z715,Z715⟩,(R u37 Z1974 37),(R u121 Z2977 121),Z4538⟩,⟨⟨Z1018,(R (R Z6902 u16 16) u80 80),Z1018,Z1018⟩,Z2329,Z3271,(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5096,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u27 Z1397 27),(R (R Z7304 u16 16) u80 80),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u52 Z2652 52),Z3620⟩,⟨⟨(R u91 Z548 91),(R Z5379 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1653 u80 80) u94 94),Z7676,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,Z2863,(R (R Z3996 u8 8) u72 72)⟩,⟨⟨(R Z771 u80 80),(R Z5774 u36 36),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u121 Z2102 121),(R u121 Z3132 121),Z4616⟩,⟨⟨Z1111,(R (R Z6944 u16 16) u80 80),Z1111,Z1111⟩,Z2378,Z3293,(R (R Z4838 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4876 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1193,Z7028,Z1193,Z1193⟩,Z2443,Z3322⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z5152 u36 36),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R Z1496 u89 89) u94 94),(R (R (R (R Z7422 u16 16) u21 21) u80 80) u85 85),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,Z2755,Z3708⟩,⟨⟨(R Z612 u80 80),Z5460,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u37 Z1885 37),Z2900,Z4126⟩,⟨⟨Z922,Z5870,Z922,Z922⟩,(R u108 Z2260 108),Z3198,(R (R Z4752 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4900 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1238,(R (R Z7175 u21 21) u85 85),Z1238,Z1238⟩,(R u121 Z2519 121),Z3382⟩,⟨⟨(R Z352 u103 103),Z5181,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u30 Z1518 30),(R (R Z7498 u21 21) u85 85),(R u30 Z1518 30),(R u30 Z1518 30)⟩,Z2797,Z3813⟩,⟨⟨(R u30 Z677 30),Z5506,(R u30 Z677 30),(R u30 Z677 30)⟩,(R u101 Z1940 101),(R u57 Z2947 57),(R Z4432 u36 36)⟩,⟨⟨(R u91 Z971 91),(R (R Z6788 u16 16) u80 80),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u37 Z2285 37),(R Z3258 u123 123),(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z5080,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R Z1357 u89 89),(R (R Z7221 u21 21) u85 85),(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R Z2592 u98 98),Z3495⟩,⟨⟨Z499,Z5350,Z499,Z499⟩,⟨(R u91 Z1592 91),(R (R Z7610 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2839,Z3868⟩,⟨⟨(R Z722 u94 94),Z5696,(R Z722 u94 94),(R Z722 u94 94)⟩,(R (R (R Z2034 u8 8) u36 36) u38 38),(R u121 Z2981 121),Z4552⟩,⟨⟨Z1032,(R (R Z6917 u16 16) u80 80),Z1032,Z1032⟩,Z2348,Z3275,(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨Z183,Z5109,Z183,Z183⟩,⟨(R u27 Z1402 27),Z7383,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u52 Z2660 52),Z3637⟩,⟨⟨(R u91 Z557 91),Z5402,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1657 u80 80),Z7835,(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2869,(R (R (R Z4012 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z775 u80 80),(R Z5779 u36 36),(R Z775 u80 80),(R Z775 u80 80)⟩,(R Z2140 u44 44),(R u121 Z3142 121),Z4652⟩,⟨⟨Z1133,Z6954,Z1133,Z1133⟩,Z2382,Z3298,(R (R Z4847 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4887 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1203,Z7036,Z1203,Z1203⟩,(R (R Z2461 u16 16) u44 44),Z3339⟩,⟨⟨(R Z294 u72 72),Z5159,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u30 Z1503 30),(R (R Z7432 u16 16) u80 80),(R u30 Z1503 30),(R u30 Z1503 30)⟩,(R Z2777 u38 38),Z3724⟩,⟨⟨Z644,(R Z5467 u36 36),Z644,Z644⟩,(R u101 Z1892 101),(R Z2907 u116 116),Z4174⟩,⟨⟨Z929,(R (R Z6716 u16 16) u80 80),Z929,Z929⟩,(R u108 Z2265 108),(R Z3207 u94 94),(R (R Z4762 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4939,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z1250 u72 72),(R (R (R (R Z7189 u16 16) u21 21) u80 80) u85 85),(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2541,Z3390⟩,⟨⟨(R u65 Z437 65),Z5190,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1559 27),Z7552,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2803,Z3821⟩,⟨⟨(R u30 Z681 30),Z5591,(R u30 Z681 30),(R u30 Z681 30)⟩,(R u37 Z1960 37),(R u57 Z2951 57),Z4460⟩,⟨⟨(R u91 Z980 91),(R (R Z6812 u21 21) u85 85),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z2310 101),(R Z3263 u123 123),(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5084,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7235,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R (R (R Z2641 u99 99) u116 116) u123 123),Z3564⟩,⟨⟨Z507,Z5364,Z507,Z507⟩,⟨Z1603,(R (R Z7624 u21 21) u85 85),Z1603,Z1603⟩,(R Z2855 u103 103),Z3885⟩,⟨⟨Z738,Z5736,Z738,Z738⟩,Z2054,(R (R Z3075 u44 44) u59 59),(R Z4568 u36 36)⟩,⟨⟨(R Z1040 u116 116),Z6931,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R Z2354 u38 38),Z3279,(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5125,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z1422 91),(R (R Z7403 u16 16) u80 80),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u52 (R Z2672 u36 36) 52),Z3644⟩,⟨⟨Z579,Z5408,Z579,Z579⟩,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z2875,(R (R Z4024 u8 8) u72 72)⟩,⟨⟨Z883,(R Z5786 u36 36),Z883,Z883⟩,(R u108 Z2159 108),(R u121 Z3150 121),Z4673⟩,⟨⟨(R (R Z1142 u85 85) u94 94),(R (R Z6963 u21 21) u85 85),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,Z2401,Z3303,(R (R Z4855 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1148,(R (R Z6970 u21 21) u85 85),Z1148,Z1148⟩,(R Z2429 u103 103),Z3308⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z5135,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1427 91),(R (R Z7410 u16 16) u80 80),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u101 Z2729 101),Z3665⟩,⟨⟨Z593,Z5431,Z593,Z593⟩,(R (R u35 (R Z1788 u33 33) 35) u36 36),Z2887,(R (R Z4040 u8 8) u72 72)⟩,⟨⟨Z909,Z5855,Z909,Z909⟩,(R (R Z2222 u99 99) u123 123),(R u30 Z3174 30),Z4710⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4892 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1227 u8 8),(R (R Z7076 u16 16) u80 80),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u108 Z2467 108),Z3357⟩,⟨⟨Z300,Z5171,Z300,Z300⟩,⟨(R u30 Z1508 30),(R (R Z7478 u16 16) u80 80),(R u30 Z1508 30),(R u30 Z1508 30)⟩,Z2783,Z3758⟩,⟨⟨Z665,Z5488,Z665,Z665⟩,(R u101 Z1902 101),(R u121 Z2932 121),(R Z4274 u36 36)⟩,⟨⟨Z934,(R (R Z6749 u16 16) u80 80),Z934,Z934⟩,(R u108 Z2270 108),Z3219,(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5067,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 Z1324 30),(R (R Z7199 u16 16) u80 80),(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u34 Z2560 34),Z3439⟩,⟨⟨Z472,Z5266,Z472,Z472⟩,⟨(R u27 Z1572 27),(R (R Z7573 u21 21) u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2819,Z3854⟩,⟨⟨Z702,Z5636,Z702,Z702⟩,(R u37 (R u35 Z1971 35) 37),(R u121 Z2974 121),Z4512⟩,⟨⟨(R u52 Z1005 52),Z6873,(R u52 Z1005 52),(R u52 Z1005 52)⟩,(R u101 Z2320 101),Z3268,(R (R Z4796 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5091,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1388 91),(R (R (R (R Z7294 u16 16) u21 21) u80 80) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u52 Z2648 52),Z3602⟩,⟨⟨(R u27 Z522 27),(R Z5376 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1631 u16 16),Z7662,(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u52 Z2860 52),(R (R Z3984 u8 8) u72 72)⟩,⟨⟨Z765,Z5750,Z765,Z765⟩,(R (R Z2062 u72 72) u103 103),Z3105,(R Z4584 u36 36)⟩,⟨⟨Z1108,(R (R Z6940 u16 16) u80 80),Z1108,Z1108⟩,Z2374,Z3288,(R (R Z4834 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1182,Z7022,Z1182,Z1182⟩,Z2435,Z3313⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z5148 u36 36),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1446,(R (R (R (R Z7418 u16 16) u21 21) u80 80) u85 85),Z1446,Z1446⟩,(R u101 Z2740 101),Z3691⟩,⟨⟨(R u108 Z606 108),Z5451,(R u108 Z606 108),(R u108 Z606 108)⟩,(R u37 Z1879 37),Z2894,Z4096⟩,⟨⟨Z918,Z5863,Z918,Z918⟩,(R u108 Z2257 108),Z3192,Z4720⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4896 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1232,(R (R Z7081 u16 16) u80 80),Z1232,Z1232⟩,Z2475,Z3375⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5177,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u30 Z1512 30),(R (R Z7486 u16 16) u80 80),(R u30 Z1512 30),(R u30 Z1512 30)⟩,Z2791,Z3799⟩,⟨⟨Z670,Z5494,Z670,Z670⟩,(R u101 Z1934 101),(R u121 Z2942 121),Z4304⟩,⟨⟨(R u91 Z964 91),(R (R Z6779 u16 16) u80 80),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u108 Z2275 108),Z3245,(R (R Z4778 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5076,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1354 u89 89) u94 94),Z7207,(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,(R Z2589 u116 116),Z3449⟩,⟨⟨Z491,Z5321,Z491,Z491⟩,⟨(R u91 Z1586 91),(R (R Z7606 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2834,Z3863⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z5691,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,Z2011,(R u121 Z2978 121),Z4542⟩,⟨⟨Z1026,Z6905,Z1026,Z1026⟩,Z2341,Z3272,(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,Z5098,Z175,Z175⟩,⟨(R u27 Z1398 27),(R (R Z7305 u16 16) u80 80),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u52 Z2654 52),Z3632⟩,⟨⟨(R u91 Z550 91),(R Z5380 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1654 u94 94),Z7803,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u52 Z2864 52),(R (R Z4000 u8 8) u72 72)⟩,⟨⟨(R Z772 u80 80),(R Z5775 u36 36),(R Z772 u80 80),(R Z772 u80 80)⟩,Z2112,(R u121 Z3136 121),Z4620⟩,⟨⟨(R u30 Z1112 30),(R (R Z6945 u16 16) u80 80),(R u30 Z1112 30),(R u30 Z1112 30)⟩,Z2379,Z3294,(R (R Z4843 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4882 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1196 u85 85),Z7029,(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2449,Z3326⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z5153 u36 36),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R (R Z1498 u85 85) u89 89) u94 94),(R (R Z7428 u16 16) u80 80),(R (R (R Z1498 u85 85) u89 89) u94 94),(R (R (R Z1498 u85 85) u89 89) u94 94)⟩,Z2771,Z3716⟩,⟨⟨Z618,Z5461,Z618,Z618⟩,(R (R u37 (R Z1888 u33 33) 37) u38 38),Z2901,(R Z4150 u36 36)⟩,⟨⟨Z923,Z5871,Z923,Z923⟩,(R u108 Z2261 108),Z3201,(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4901 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1240,Z7185,Z1240,Z1240⟩,(R u121 Z2525 121),Z3384⟩,⟨⟨(R u1 Z411 1),Z5183,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u30 Z1519 30),(R (R Z7499 u21 21) u85 85),(R u30 Z1519 30),(R u30 Z1519 30)⟩,Z2800,Z3814⟩,⟨⟨Z678,Z5507,Z678,Z678⟩,(R u101 Z1941 101),(R u57 Z2948 57),Z4440⟩,⟨⟨(R u91 Z973 91),(R (R Z6792 u16 16) u80 80),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u37 Z2291 37),(R Z3259 u123 123),(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z5081,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R (R Z1358 u89 89) u94 94),(R (R Z7224 u21 21) u85 85),(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,(R (R Z2593 u98 98) u116 116),Z3545⟩,⟨⟨Z501,Z5352,Z501,Z501⟩,⟨(R u91 Z1596 91),(R (R Z7618 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2841,Z3875⟩,⟨⟨(R (R Z723 u80 80) u94 94),Z5700,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,(R (R Z2035 u8 8) u38 38),(R u121 Z2982 121),(R Z4556 u36 36)⟩,⟨⟨(R Z1037 u116 116),Z6926,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R Z2350 u38 38),Z3276,(R (R Z4807 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z5115,Z187,Z187⟩,⟨(R u27 Z1403 27),Z7395,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u52 Z2662 52),Z3639⟩,⟨⟨(R u91 Z558 91),Z5403,(R u91 Z558 91),(R u91 Z558 91)⟩,(R (R Z1658 u80 80) u94 94),(R u52 Z2870 52),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R (R Z852 u21 21) u25 25),(R Z5780 u36 36),(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,(R u108 Z2144 108),(R u121 Z3143 121),Z4660⟩,⟨⟨Z1134,Z6956,Z1134,Z1134⟩,Z2388,Z3299,(R (R (R Z4849 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4888 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1210,(R (R Z7038 u16 16) u80 80),Z1210,Z1210⟩,(R u108 Z2462 108),Z3341⟩,⟨⟨(R Z295 u72 72),Z5162,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u30 Z1504 30),(R (R Z7463 u16 16) u80 80),(R u30 Z1504 30),(R u30 Z1504 30)⟩,(R Z2778 u38 38),Z3743⟩,⟨⟨Z647,(R Z5469 u36 36),Z647,Z647⟩,(R u101 Z1893 101),(R Z2908 u116 116),Z4178⟩,⟨⟨Z930,(R (R Z6718 u21 21) u85 85),Z930,Z930⟩,(R u108 Z2266 108),(R Z3208 u94 94),(R (R Z4763 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4950,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1251 u72 72),(R (R Z7190 u16 16) u80 80),(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R u52 (R u34 Z2544 34) 52),Z3417⟩,⟨⟨(R u65 Z450 65),Z5191,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1560 27),Z7554,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2804,Z3823⟩,⟨⟨(R u30 Z688 30),Z5596,(R u30 Z688 30),(R u30 Z688 30)⟩,(R u37 Z1961 37),(R u57 Z2953 57),Z4464⟩,⟨⟨(R u91 Z982 91),(R (R Z6816 u21 21) u85 85),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u101 Z2311 101),Z3264,(R (R (R Z4789 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5085,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1379 91),Z7278,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R Z2642 u116 116) u123 123),Z3570⟩,⟨⟨Z508,Z5365,Z508,Z508⟩,⟨Z1606,(R (R Z7625 u21 21) u85 85),Z1606,Z1606⟩,(R Z2856 u103 103),Z3891⟩,⟨⟨Z739,Z5741,Z739,Z739⟩,(R Z2058 u103 103),(R u108 Z3090 108),(R Z4570 u36 36)⟩,⟨⟨(R Z1041 u116 116),(R (R Z6932 u16 16) u80 80),(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z2359,Z3280,(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,Z5127,Z191,Z191⟩,⟨(R u91 Z1423 91),(R (R Z7405 u16 16) u80 80),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u52 (R Z2673 u36 36) 52),Z3645⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5409,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R u52 Z2876 52),(R (R Z4026 u8 8) u72 72)⟩,⟨⟨Z885,Z5803,Z885,Z885⟩,(R Z2168 u98 98),Z3155,Z4680⟩,⟨⟨(R (R Z1143 u85 85) u94 94),(R (R Z6965 u21 21) u85 85),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,Z2411,Z3304,(R (R Z4856 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1158,Z6976,Z1158,Z1158⟩,(R Z2430 u103 103),Z3309⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z5136,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1428 91),(R (R (R (R Z7411 u16 16) u21 21) u80 80) u85 85),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u101 Z2732 101),Z3670⟩,⟨⟨(R u108 Z595 108),Z5432,(R u108 Z595 108),(R u108 Z595 108)⟩,(R (R u35 (R Z1789 u33 33) 35) u36 36),Z2888,(R (R Z4044 u8 8) u72 72)⟩,⟨⟨Z910,Z5857,Z910,Z910⟩,(R u108 Z2251 108),(R u30 Z3178 30),Z4712⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4893 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1228,(R (R Z7077 u16 16) u80 80),Z1228,Z1228⟩,Z2469,Z3359⟩,⟨⟨Z317,Z5172,Z317,Z317⟩,⟨(R u30 Z1509 30),(R (R Z7480 u16 16) u80 80),(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2786,Z3760⟩,⟨⟨Z666,Z5489,Z666,Z666⟩,(R u101 Z1903 101),(R u121 Z2933 121),(R Z4276 u36 36)⟩,⟨⟨Z935,Z6762,Z935,Z935⟩,(R u108 Z2272 108),(R Z3233 u59 59),(R (R (R Z4774 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5070,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1331 u25 25),(R (R Z7200 u16 16) u80 80),(R Z1331 u25 25),(R Z1331 u25 25)⟩,Z2574,Z3441⟩,⟨⟨Z475,(R Z5275 u36 36),Z475,Z475⟩,⟨(R u91 Z1580 91),(R (R Z7575 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2824,Z3858⟩,⟨⟨Z704,Z5641,Z704,Z704⟩,(R u37 Z1972 37),(R u121 Z2975 121),Z4528⟩,⟨⟨(R u52 Z1008 52),(R (R Z6886 u16 16) u80 80),(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R u101 Z2322 101),Z3269,(R (R Z4797 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z5092 u36 36),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1390 91),(R (R Z7299 u16 16) u80 80),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u52 Z2649 52),Z3613⟩,⟨⟨(R u27 Z531 27),(R Z5377 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1641,Z7673,Z1641,Z1641⟩,Z2861,(R (R Z3988 u8 8) u72 72)⟩,⟨⟨Z768,Z5751,Z768,Z768⟩,(R u57 Z2067 57),(R u57 Z3106 57),(R Z4588 u36 36)⟩,⟨⟨(R u30 Z1109 30),(R (R Z6941 u16 16) u80 80),(R u30 Z1109 30),(R u30 Z1109 30)⟩,Z2376,Z3291,(R (R Z4835 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4869 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1183,Z7025,Z1183,Z1183⟩,Z2437,Z3315⟩,⟨⟨Z247,(R Z5150 u36 36),Z247,Z247⟩,⟨(R (R (R Z1494 u85 85) u89 89) u94 94),(R (R (R (R Z7420 u16 16) u21 21) u80 80) u85 85),(R (R (R Z1494 u85 85) u89 89) u94 94),(R (R (R Z1494 u85 85) u89 89) u94 94)⟩,(R Z2748 u85 85),Z3694⟩,⟨⟨(R u108 Z607 108),Z5452,(R u108 Z607 108),(R u108 Z607 108)⟩,(R u37 Z1880 37),Z2895,Z4116⟩,⟨⟨Z920,Z5865,Z920,Z920⟩,(R u108 Z2258 108),Z3195,Z4722⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4898 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1234,(R (R Z7173 u16 16) u80 80),Z1234,Z1234⟩,(R u108 Z2478 108),Z3378⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5178,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u30 Z1513 30),(R (R Z7487 u16 16) u80 80),(R u30 Z1513 30),(R u30 Z1513 30)⟩,Z2792,Z3810⟩,⟨⟨Z671,Z5496,Z671,Z671⟩,(R u101 Z1935 101),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4328⟩,⟨⟨(R u91 Z967 91),(R (R (R (R Z6780 u16 16) u21 21) u80 80) u85 85),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2276,Z3251,(R (R Z4780 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5078 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1355 u89 89) u94 94),Z7212,(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,(R (R Z2590 u98 98) u116 116),Z3463⟩,⟨⟨Z495,Z5322,Z495,Z495⟩,⟨(R u91 Z1590 91),(R (R Z7607 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2836,Z3864⟩,⟨⟨(R (R Z720 u80 80) u94 94),Z5693,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,(R (R Z2032 u36 36) u38 38),(R u121 Z2979 121),Z4544⟩,⟨⟨Z1027,Z6911,Z1027,Z1027⟩,Z2342,Z3273,(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,Z5099,Z176,Z176⟩,⟨(R u27 Z1400 27),(R (R Z7306 u16 16) u80 80),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u52 Z2656 52),Z3633⟩,⟨⟨(R u91 Z554 91),(R Z5381 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1655 u80 80) u94 94),Z7806,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R u52 Z2865 52),(R (R Z4004 u8 8) u72 72)⟩,⟨⟨(R Z773 u80 80),(R Z5776 u36 36),(R Z773 u80 80),(R Z773 u80 80)⟩,Z2117,(R u121 Z3137 121),Z4624⟩,⟨⟨(R u30 Z1113 30),(R (R Z6946 u21 21) u85 85),(R u30 Z1113 30),(R u30 Z1113 30)⟩,Z2380,Z3295,(R (R Z4845 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4883 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1201,Z7034,Z1201,Z1201⟩,(R Z2456 u44 44),Z3327⟩,⟨⟨(R Z272 u38 38),(R Z5154 u36 36),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u30 Z1501 30),(R (R Z7429 u16 16) u80 80),(R u30 Z1501 30),(R u30 Z1501 30)⟩,(R Z2774 u38 38),Z3718⟩,⟨⟨Z640,Z5462,Z640,Z640⟩,(R u101 Z1890 101),Z2905,(R Z4152 u36 36)⟩,⟨⟨Z924,Z5872,Z924,Z924⟩,(R u108 Z2263 108),Z3205,(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z4902 u8 8) u72 72),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1242,Z7186,Z1242,Z1242⟩,(R u121 Z2529 121),Z3385⟩,⟨⟨(R u1 Z417 1),Z5184,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u30 Z1520 30),(R (R Z7500 u21 21) u85 85),(R u30 Z1520 30),(R u30 Z1520 30)⟩,Z2801,Z3816⟩,⟨⟨(R u30 Z679 30),Z5508,(R u30 Z679 30),(R u30 Z679 30)⟩,(R Z1957 u98 98),(R u57 Z2949 57),Z4444⟩,⟨⟨(R u91 Z977 91),Z6800,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 Z2304 101),(R Z3260 u123 123),(R (R Z4786 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5082,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z1365 27),(R (R Z7225 u21 21) u85 85),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2594,Z3546⟩,⟨⟨Z504,Z5361,Z504,Z504⟩,⟨(R u91 Z1597 91),(R (R Z7620 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2847,Z3880⟩,⟨⟨Z724,(R Z5714 u36 36),Z724,Z724⟩,Z2048,Z2998,(R Z4560 u36 36)⟩,⟨⟨(R Z1038 u116 116),Z6927,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R Z2351 u38 38),Z3277,(R (R Z4809 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5116,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u27 Z1404 27),(R (R (R (R Z7398 u16 16) u21 21) u80 80) u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u52 Z2665 52),Z3641⟩,⟨⟨Z560,Z5404,Z560,Z560⟩,(R u101 (R u65 Z1703 65) 101),(R u52 Z2871 52),(R (R Z4020 u8 8) u72 72)⟩,⟨⟨(R u65 Z859 65),(R Z5781 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u108 Z2155 108),(R u121 Z3144 121),Z4668⟩,⟨⟨Z1137,Z6958,Z1137,Z1137⟩,Z2389,Z3301,(R (R Z4852 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4889 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1222 u8 8),(R (R Z7068 u16 16) u80 80),(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2463,Z3351⟩,⟨⟨(R Z296 u72 72),Z5165,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u30 Z1505 30),(R (R Z7474 u16 16) u80 80),(R u30 Z1505 30),(R u30 Z1505 30)⟩,(R Z2779 u38 38),Z3746⟩,⟨⟨Z648,(R Z5470 u36 36),Z648,Z648⟩,(R u101 Z1898 101),(R Z2910 u116 116),Z4188⟩,⟨⟨Z931,Z6725,Z931,Z931⟩,(R u108 Z2267 108),(R Z3209 u94 94),(R (R Z4764 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5057,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1252 u72 72),(R (R Z7194 u16 16) u80 80),(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R u52 (R u34 Z2553 34) 52),Z3432⟩,⟨⟨(R Z455 u89 89),Z5214,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u27 Z1566 27),Z7555,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2805,Z3824⟩,⟨⟨Z689,Z5601,Z689,Z689⟩,(R u37 Z1962 37),(R u57 Z2954 57),Z4468⟩,⟨⟨Z985,Z6823,Z985,Z985⟩,(R u101 Z2313 101),Z3265,(R (R Z4793 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5086,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1380 91),Z7282,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R (R (R Z2644 u99 99) u116 116) u123 123),Z3572⟩,⟨⟨Z509,Z5366,Z509,Z509⟩,⟨(R u30 Z1608 30),(R (R Z7626 u21 21) u85 85),(R u30 Z1608 30),(R u30 Z1608 30)⟩,(R Z2857 u103 103),(R (R Z3976 u8 8) u72 72)⟩,⟨⟨(R Z747 u16 16),Z5747,(R Z747 u16 16),(R Z747 u16 16)⟩,(R (R Z2059 u72 72) u103 103),(R u108 Z3094 108),(R Z4572 u36 36)⟩,⟨⟨Z1095,(R (R (R (R Z6933 u16 16) u21 21) u80 80) u85 85),Z1095,Z1095⟩,Z2362,Z3281,(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z5128 u36 36),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u91 Z1424 91),(R (R Z7406 u16 16) u80 80),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2700,Z3649⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5410,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R u52 Z2877 52),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨Z898,Z5804,Z898,Z898⟩,Z2170,Z3158,Z4684⟩,⟨⟨(R (R Z1145 u85 85) u94 94),(R (R Z6966 u21 21) u85 85),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,Z2412,Z3305,(R (R Z4857 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1180,Z6979,Z1180,Z1180⟩,(R Z2432 u103 103),Z3310⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z5144,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1429 91),(R (R (R (R Z7415 u16 16) u21 21) u80 80) u85 85),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u101 Z2734 101),Z3689⟩,⟨⟨(R u108 Z600 108),Z5441,(R u108 Z600 108),(R u108 Z600 108)⟩,(R u108 Z1862 108),Z2889,(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z911,Z5858,Z911,Z911⟩,(R u108 Z2254 108),Z3186,Z4714⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4894 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1229,(R (R Z7079 u16 16) u80 80),Z1229,Z1229⟩,(R u108 Z2472 108),Z3372⟩,⟨⟨(R Z322 u8 8),Z5174,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u30 Z1510 30),(R (R Z7481 u16 16) u80 80),(R u30 Z1510 30),(R u30 Z1510 30)⟩,Z2788,Z3763⟩,⟨⟨Z668,Z5492,Z668,Z668⟩,(R (R u101 Z1904 101) u103 103),(R u121 Z2939 121),Z4292⟩,⟨⟨(R u27 Z941 27),(R (R Z6764 u16 16) u80 80),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u108 Z2273 108),(R Z3234 u59 59),(R (R Z4776 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5072,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1347,(R (R Z7201 u16 16) u80 80),Z1347,Z1347⟩,Z2585,Z3443⟩,⟨⟨Z484,(R Z5317 u36 36),Z484,Z484⟩,⟨(R u91 Z1584 91),(R (R Z7576 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2827,Z3859⟩,⟨⟨Z706,Z5656,Z706,Z706⟩,(R u37 Z1973 37),(R u121 Z2976 121),Z4532⟩,⟨⟨Z1016,Z6901,Z1016,Z1016⟩,Z2325,Z3270,(R (R Z4798 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5095,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7301 u16 16) u80 80),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R u52 Z2651 52),Z3619⟩,⟨⟨(R u91 Z544 91),(R Z5378 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1650,Z7675,Z1650,Z1650⟩,Z2862,(R (R Z3992 u8 8) u72 72)⟩,⟨⟨Z770,Z5752,Z770,Z770⟩,(R u121 Z2093 121),(R u57 Z3118 57),Z4596⟩,⟨⟨(R u30 Z1110 30),(R (R Z6943 u16 16) u80 80),(R u30 Z1110 30),(R u30 Z1110 30)⟩,Z2377,Z3292,(R (R Z4836 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4874 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1184,Z7026,Z1184,Z1184⟩,Z2438,Z3316⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z5151 u36 36),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R (R (R Z1495 u85 85) u89 89) u94 94),(R (R (R (R Z7421 u16 16) u21 21) u80 80) u85 85),(R (R (R Z1495 u85 85) u89 89) u94 94),(R (R (R Z1495 u85 85) u89 89) u94 94)⟩,Z2753,Z3696⟩,⟨⟨(R u108 Z611 108),Z5457,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u37 Z1881 37),Z2899,Z4120⟩,⟨⟨Z921,Z5869,Z921,Z921⟩,(R u108 Z2259 108),Z3196,Z4728⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R Z4899 u8 8) u72 72),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1236,Z7174,Z1236,Z1236⟩,(R u121 Z2516 121),Z3380⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5180,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u30 Z1515 30),(R (R Z7488 u16 16) u80 80),(R u30 Z1515 30),(R u30 Z1515 30)⟩,Z2794,Z3811⟩,⟨⟨Z676,Z5497,Z676,Z676⟩,(R u101 Z1939 101),Z2946,Z4348⟩,⟨⟨(R u91 Z970 91),(R (R Z6787 u16 16) u80 80),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u37 Z2278 37),Z3257,(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5079,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1356 u89 89) u94 94),(R (R Z7215 u21 21) u85 85),(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,(R (R Z2591 u98 98) u116 116),Z3483⟩,⟨⟨Z497,Z5341,Z497,Z497⟩,⟨(R u91 Z1591 91),(R (R Z7609 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2837,Z3866⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z5695,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),(R u121 Z2980 121),Z4546⟩,⟨⟨Z1029,Z6916,Z1029,Z1029⟩,Z2345,Z3274,(R (R (R Z4803 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z181,Z5101,Z181,Z181⟩,⟨(R u27 Z1401 27),Z7317,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u52 Z2658 52),Z3635⟩,⟨⟨(R u91 Z555 91),Z5401,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1656 u80 80) u94 94),Z7834,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,(R u52 Z2866 52),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R Z774 u80 80),(R Z5777 u36 36),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u34 Z2135 34),(R u121 Z3138 121),Z4644⟩,⟨⟨(R u30 Z1115 30),Z6951,(R u30 Z1115 30),(R u30 Z1115 30)⟩,Z2381,Z3297,(R (R Z4846 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4886 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1202,Z7035,Z1202,Z1202⟩,(R (R Z2458 u16 16) u44 44),Z3337⟩,⟨⟨Z293,(R Z5155 u36 36),Z293,Z293⟩,⟨(R u30 Z1502 30),(R (R Z7431 u16 16) u80 80),(R u30 Z1502 30),(R u30 Z1502 30)⟩,(R Z2776 u38 38),Z3722⟩,⟨⟨Z643,Z5463,Z643,Z643⟩,(R u101 Z1891 101),(R Z2906 u116 116),Z4170⟩,⟨⟨Z927,Z6715,Z927,Z927⟩,(R u108 Z2264 108),(R Z3206 u94 94),(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4903 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1245,(R (R Z7188 u16 16) u80 80),Z1245,Z1245⟩,Z2537,Z3388⟩,⟨⟨(R u65 Z434 65),Z5187,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1526 30),Z7506,(R u30 Z1526 30),(R u30 Z1526 30)⟩,Z2802,Z3820⟩,⟨⟨Z680,Z5587,Z680,Z680⟩,(R u37 (R u35 Z1959 35) 37),(R u57 Z2950 57),Z4448⟩,⟨⟨(R u91 Z979 91),(R (R Z6806 u21 21) u85 85),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u101 Z2307 101),(R Z3262 u123 123),(R (R Z4787 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5083,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1372 27),Z7233,(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u52 (R u35 Z2600 35) 52),Z3550⟩,⟨⟨Z506,(R Z5363 u36 36),Z506,Z506⟩,⟨(R u91 Z1598 91),(R (R Z7621 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2853 u103 103),Z3881⟩,⟨⟨Z735,(R Z5715 u36 36),Z735,Z735⟩,Z2049,Z3052,(R Z4564 u36 36)⟩,⟨⟨(R Z1039 u116 116),Z6930,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R Z2353 u38 38),Z3278,(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5123,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z1421 91),(R (R Z7399 u16 16) u80 80),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u52 (R Z2670 u36 36) 52),Z3642⟩,⟨⟨Z567,Z5405,Z567,Z567⟩,(R u101 (R u65 Z1704 65) 101),(R u52 Z2872 52),(R (R Z4022 u8 8) u72 72)⟩,⟨⟨(R u65 Z866 65),(R Z5783 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u108 Z2156 108),(R u121 Z3149 121),Z4672⟩,⟨⟨Z1140,(R (R Z6959 u21 21) u85 85),Z1140,Z1140⟩,Z2392,Z3302,(R (R Z4853 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4890 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1223,(R (R (R (R Z7069 u16 16) u21 21) u80 80) u85 85),Z1223,Z1223⟩,Z2464,Z3352⟩,⟨⟨(R Z297 u72 72),Z5166,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u30 Z1506 30),(R (R Z7476 u16 16) u80 80),(R u30 Z1506 30),(R u30 Z1506 30)⟩,Z2780,Z3747⟩,⟨⟨Z656,Z5481,Z656,Z656⟩,(R u101 Z1899 101),(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4228⟩,⟨⟨Z932,Z6729,Z932,Z932⟩,(R u108 Z2268 108),(R Z3210 u94 94),(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5065,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1253 u72 72),(R (R Z7196 u16 16) u80 80),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u52 Z2554 52),Z3434⟩,⟨⟨Z459,Z5215,Z459,Z459⟩,⟨(R u27 Z1570 27),(R (R Z7570 u21 21) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2806,Z3830⟩,⟨⟨(R u30 Z690 30),Z5602,(R u30 Z690 30),(R u30 Z690 30)⟩,(R u37 (R u35 Z1969 35) 37),(R u57 Z2956 57),Z4484⟩,⟨⟨Z989,Z6827,Z989,Z989⟩,(R u101 Z2316 101),Z3266,(R (R Z4794 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z5089,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u91 Z1381 91),Z7290,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R (R Z2645 u99 99) u116 116) u123 123),Z3575⟩,⟨⟨Z511,Z5371,Z511,Z511⟩,⟨(R u30 Z1617 30),(R (R Z7630 u21 21) u85 85),(R u30 Z1617 30),(R u30 Z1617 30)⟩,(R Z2858 u103 103),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z761,Z5748,Z761,Z761⟩,(R (R Z2060 u72 72) u103 103),(R u108 Z3097 108),(R Z4576 u36 36)⟩,⟨⟨(R u30 Z1106 30),(R (R Z6934 u16 16) u80 80),(R u30 Z1106 30),(R u30 Z1106 30)⟩,Z2365,Z3282,(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5132,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z1425 91),(R (R Z7408 u16 16) u80 80),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u37 Z2703 37),Z3651⟩,⟨⟨(R Z589 u44 44),Z5412,(R Z589 u44 44),(R Z589 u44 44)⟩,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R u52 Z2878 52),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨Z901,Z5853,Z901,Z901⟩,(R (R Z2193 u44 44) u59 59),Z3172,Z4692⟩,⟨⟨(R (R Z1146 u85 85) u94 94),(R (R Z6968 u21 21) u85 85),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,Z2418,Z3306,(R (R Z4858 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18726 ok18726)
