import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s37196 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 8191345269503022563398) (lf 57349)) (node (lf 7046766601) (lf 131956429316192) (lf 7046766601) (lf 7046766601)) (node (lf 6375989263) (lf 806222407751811080) (lf 6375989263) (lf 6375989263)) (node (lf 909419) (lf 8117206980551277395980) (lf 909419) (lf 909419))) (node (node (lf 1188972292462395396) (lf 3211625) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 134702859460773) (lf 6862999529118679597084) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120967253) (lf 882783596854009870) (lf 8120967253) (lf 8120967253)) (node (lf 1085498367919587536) (lf 90169483231246) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1253401) (lf 954848892238331932) (lf 1253401) (lf 1253401)) (node (lf 68723839311901) (lf 9150422822457658785832) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918371161194702) (lf 1112503470323793988) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8523833403) (lf 114359544709146) (lf 8523833403) (lf 8523833403))) (node (node (lf 1302681) (lf 954858787842981934) (lf 1302681) (lf 1302681)) (node (lf 125907571875973) (lf 131956429127776) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074085041039229092) (lf 90169080578056) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 16980582593) (lf 8117504225823265783834) (lf 16980582593) (lf 16980582593)))) (node (node (node (lf 1138823) (lf 3375425) (lf 8781650092559614853200) (lf 1138823)) (node (lf 163834346553390) (lf 139654084452478) (lf 163834346553390) (lf 163834346553390)) (node (lf 184724396580942) (lf 936823497270362120) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507057873069) (lf 7231817308207136849932) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1155085) (lf 3473779) (lf 1155085) (lf 1155085)) (node (lf 1564851) (lf 1135017067730141212) (lf 1564851) (lf 1564851)) (node (lf 14832853203) (lf 12013830180) (lf 14832853203) (lf 14832853203)) (node (lf 2056371) (lf 8559982882616152113166) (lf 2056371) (lf 2056371))) (node (node (lf 102815008792731) (lf 963877533244899358) (lf 102815008792731) (lf 102815008792731)) (node (lf 9298023808194401697964) (lf 7896161319033439420456) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1843423) (lf 1062958375723958342) (lf 1843423) (lf 1843423)) (node (lf 68726792364093) (lf 114361826410556) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 11208532131) (lf 1116999922052169780) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044231) (lf 1144024268595511348) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108608413863) (lf 8559982879317617229832) (lf 128108608413863) (lf 128108608413863)) (node (lf 3318163) (lf 7674737337554715590692) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 4630618117) (lf 4630618117)) (node (lf 3154436111) (lf 8265096191712208519192) (lf 3154436111) (lf 3154436111)) (node (lf 14698569875) (lf 806229005090111500) (lf 14698569875) (lf 14698569875)) (node (lf 13503584176538450182222) (lf 7305757406889440149516) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 11745353871) (lf 3359103) (lf 11745353871) (lf 11745353871)) (node (lf 8120639529) (lf 1144024267119116318) (lf 8120639529) (lf 8120639529)) (node (lf 68725718556701) (lf 15839158380) (lf 68725718556701) (lf 68725718556701)) (node (lf 16712114405) (lf 7305793436785970806798) (lf 16712114405) (lf 16712114405))) (node (node (lf 1279072875734867980) (lf 1008898684836642856) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 17114341567) (lf 1117024660258488360) (lf 17114341567) (lf 17114341567)) (node (lf 57731139264549) (lf 1071977669606621276) (lf 57731139264549) (lf 57731139264549)) (node (lf 16980484285) (lf 127556637229126) (lf 16980484285) (lf 16980484285))) (node (node (lf 125905692598437) (lf 1144021520621748288) (lf 125905692598437) (lf 125905692598437)) (node (lf 1044949476249747652) (lf 1117010368754810966) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1621361843598295080) (lf 7674728314962298044424) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3162383) (lf 7305793462074738245692) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764852231) (lf 3195229) (lf 4764852231) (lf 4764852231)) (node (lf 20401618990) (lf 900812294920142876) (lf 20401618990) (lf 20401618990)) (node (lf 6376054855) (lf 999876091076919308) (lf 6376054855) (lf 6376054855)) (node (lf 9372026984762366017742) (lf 8117504218126684389388) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 945853788618670227) (lf 1008889888743620632) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 105016045559963) (lf 8412499016312405999656) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826911) (lf 990890335318802468) (lf 1826911) (lf 1826911)) (node (lf 2023639) (lf 8707800029585975410702) (lf 2023639) (lf 2023639))) (node (node (lf 10551960982613777367054) (lf 105564660129856) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1597507) (lf 1008908582655885370) (lf 1597507) (lf 1597507)) (node (lf 128108474425541) (lf 8117197971152999383048) (lf 128108474425541) (lf 128108474425541)) (node (lf 17114587327) (lf 130857453863016) (lf 17114587327) (lf 17114587327))) (node (node (lf 11745435815) (lf 1026937276360065108) (lf 11745435815) (lf 11745435815)) (node (lf 1695883) (lf 1144052857240010876) (lf 1695883) (lf 1695883)) (node (lf 136905372803273) (lf 8781587002582412951560) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490079) (lf 8560226106682844512324) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155655) (lf 3359031) (lf 8560289158177139441734) (lf 155655)) (node (lf 101716168319113) (lf 1135030264486920288) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040730831) (lf 16577003528) (lf 16040730831) (lf 16040730831)) (node (lf 15906726115) (lf 8781289767206029213708) (lf 15906726115) (lf 15906726115))) (node (node (lf 13490004103) (lf 3244397) (lf 13490004103) (lf 13490004103)) (node (lf 1098979476296319140) (lf 9297969746852769595420) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1549304248956272724) (lf 891811142040076302) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 111830139851395718072385586) (lf 114358739402766) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893321) (lf 1008892087766876188) (lf 10268893321) (lf 10268893321)) (node (lf 103916399665325) (lf 1080969474959999016) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918370892693662) (lf 999906877402497092) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16980599003) (lf 129752707727386) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286297) (lf 1035935128356700206) (lf 1286297) (lf 1286297)) (node (lf 1026930679425286276) (lf 138554572636284) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041038983332) (lf 114358336749576) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 16712081633) (lf 8781587012478017601562) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 1204363) (lf 3547567) (lf 8560289170271767347292) (lf 1204363)) (node (lf 130303739076749) (lf 774711505085333528) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353737) (lf 1044933528968298504) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104396091621) (lf 8559982881516640485388) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 147336437276676) (lf 3408249) (lf 147336437276676) (lf 147336437276676)) (node (lf 1564823) (lf 9371909845535072895004) (lf 1564823) (lf 1564823)) (node (lf 16846151899) (lf 13154803780) (lf 16846151899) (lf 16846151899)) (node (lf 9224480056518695862450) (lf 7305649321597894688782) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8043492070650799079562) (lf 94569275416616) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9298023808193998979228) (lf 9298113868637915480104) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1843409) (lf 1112511167710609488) (lf 1843409) (lf 1843409)) (node (lf 14020088513050138345532) (lf 129754989428796) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1351717) (lf 1035935129162006586) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 1144024268998164538) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394310) (lf 7231862342004387381256) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3383707) (lf 8781541981979301953572) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221568645) (lf 3293515) (lf 13221568645) (lf 13221568645)) (node (lf 7449468943) (lf 1080987066072563736) (lf 7449468943) (lf 7449468943)) (node (lf 6241820741) (lf 882803942651101196) (lf 6241820741) (lf 6241820741)) (node (lf 132507192090855) (lf 7674728317161321299980) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1171597) (lf 3473791) (lf 1171597) (lf 1171597)) (node (lf 16711622837) (lf 864785697729937448) (lf 16711622837) (lf 16711622837)) (node (lf 12839492372788973043740) (lf 15972884590) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980549845) (lf 8560172033800502018062) (lf 16980549845) (lf 16980549845))) (node (node (lf 121506572230797) (lf 131954482937896) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819226783) (lf 9372080988917983051816) (lf 12819226783) (lf 12819226783)) (node (lf 64328745951333) (lf 1071978769118249054) (lf 64328745951333) (lf 64328745951333)) (node (lf 139104664395965) (lf 122059750096976) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 125906229502117) (lf 123158725681248) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044949476249747592) (lf 1144037464077221984) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 128108608659625) (lf 8707745983091911983112) (lf 128108608659625) (lf 128108608659625)) (node (lf 3326223) (lf 8117459208518689669180) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10134560903) (lf 3211615) (lf 10134560903) (lf 10134560903)) (node (lf 434227) (lf 1080956280014962716) (lf 434227) (lf 434227)) (node (lf 122609976533143) (lf 1044912087350706188) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372026984762097385646) (lf 8781587004781436207116) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2080563219) (lf 131954482806808) (lf 2080563219) (lf 2080563219)) (node (lf 9224227824150620029082) (lf 7084360464600666636328) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701855) (lf 882808893070671932) (lf 69825498701855) (lf 69825498701855)) (node (lf 13872496543863466164280) (lf 8707854072781503954958) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14966579355) (lf 117660831809622) (lf 14966579355) (lf 14966579355)) (node (lf 811075) (lf 1008911881190768704) (lf 811075) (lf 811075)) (node (lf 125909316706469) (lf 8781280757807751200776) (lf 125909316706469) (lf 125909316706469)) (node (lf 17114833145) (lf 7674584209669826576410) (lf 17114833145) (lf 17114833145))) (node (node (lf 11745419399) (lf 1117009268907638868) (lf 11745419399) (lf 11745419399)) (node (lf 1794187) (lf 8412724221582542372950) (lf 1794187) (lf 1794187)) (node (lf 9150666052579048063176) (lf 8781641045777941495816) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326245) (lf 8560280149878373056580) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548883) (lf 3522871) (lf 8781695123058330501190) (lf 548883)) (node (lf 828755251310133384) (lf 1135032463510175844) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16040845519) (lf 846775145363636232) (lf 16040845519) (lf 16040845519)) (node (lf 1126030764565946594) (lf 107761535320076) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 11342651529) (lf 3162479) (lf 11342651529) (lf 11342651529)) (node (lf 516135) (lf 9297996768450533867548) (lf 516135) (lf 516135)) (node (lf 6376104027) (lf 1112503466699915278) (lf 6376104027) (lf 6376104027)) (node (lf 2007251) (lf 129751902421006) (lf 2007251) (lf 2007251))) (node (node (lf 32437673631771) (lf 131954482839580) (lf 32437673631771) (lf 32437673631771)) (node (lf 139100906021021) (lf 954873083440300072) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332690051153) (lf 1112516664463523908) (lf 53332690051153) (lf 53332690051153)) (node (lf 17114816699) (lf 114360215797796) (lf 17114816699) (lf 17114816699))) (node (node (lf 1581209) (lf 837768496066019380) (lf 1581209) (lf 1581209)) (node (lf 12027736550504854511682) (lf 1144024268192858158) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 61029808136231) (lf 129751499767816) (lf 61029808136231) (lf 61029808136231)) (node (lf 1144052860462170336) (lf 7305757420083579682852) (lf 1144052860462170336) (lf 1144052860462170336)))) (node (node (node (lf 1597587) (lf 3293509) (lf 8781695135152958406748) (lf 1597587)) (node (lf 129753983254668) (lf 131952939302936) (lf 129753983254668) (lf 129753983254668)) (node (lf 1080987069898670280) (lf 639588116323221516) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1135039063399416036) (lf 7231862344203410636812) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 95118293049477) (lf 3539321) (lf 95118293049477) (lf 95118293049477)) (node (lf 2023575) (lf 1080990364875931676) (lf 2023575) (lf 2023575)) (node (lf 9224371956933029675162) (lf 13960110160) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121131061) (lf 8560027918612425900046) (lf 8121131061) (lf 8121131061))) (node (node (lf 1286173) (lf 837761894164414504) (lf 1286173) (lf 1286173)) (node (lf 8523358271) (lf 8412724196293774934056) (lf 8523358271) (lf 8523358271)) (node (lf 15369789603) (lf 1062963873282097232) (lf 15369789603) (lf 15369789603)) (node (lf 16980598973) (lf 120959433146436) (lf 16980598973) (lf 16980598973))) (node (node (lf 10773348921001831055364) (lf 109964250579008) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 110514274869385) (lf 1144024269400817728) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870067985174806694) (lf 8191093033839028895752) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293449) (lf 8707800041680603316260) (lf 3293449) (lf 3293449)))) (node (node (node (lf 882795696314450053) (lf 3244369) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 130854635823270) (lf 8264852999531353325596) (lf 130854635823270) (lf 130854635823270)) (node (lf 1098999269653364932) (lf 1112497969007476748) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507192058031) (lf 8707745985290935238668) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1155209) (lf 878287699444989976) (lf 1155209) (lf 1155209)) (node (lf 16711622825) (lf 1026915284315570216) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218709) (lf 846775147242684452) (lf 139103322218709) (lf 139103322218709)) (node (lf 16443416757) (lf 8117459183229922230286) (lf 16443416757) (lf 16443416757))) (node (node (lf 121508719730829) (lf 1134999473396146216) (lf 121508719730829) (lf 121508719730829)) (node (lf 1581121) (lf 1035923583350390830) (lf 1581121) (lf 1581121)) (node (lf 57731139018789) (lf 1112519965682810988) (lf 57731139018789) (lf 57731139018789)) (node (lf 69827243663455) (lf 122060555403356) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 8412526040113757855906) (lf 16107765827) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 876623) (lf 1144039663100477540) (lf 876623) (lf 876623)) (node (lf 136904835915977) (lf 8191246156226359771144) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195163) (lf 7674737355146901635140) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11208351879) (lf 3375461) (lf 11208351879) (lf 11208351879)) (node (lf 1482931) (lf 837764099160358940) (lf 1482931) (lf 1482931)) (node (lf 1108007568553853078) (lf 12013649934) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 132507192107217) (lf 8781641047976964751372) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268893319) (lf 878288799225069596) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026805) (lf 9150395800859894513704) (lf 35738222026805) (lf 35738222026805)) (node (lf 105784551419033653416149022) (lf 1071960077420576828) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16712016057) (lf 8781650056275731136526) (lf 16712016057) (lf 16712016057))) (node (node (lf 14966579343) (lf 16107724972) (lf 14966579343) (lf 14966579343)) (node (lf 1859779) (lf 123158725492832) (lf 1859779) (lf 1859779)) (node (lf 134705812644037) (lf 6936615357632695353352) (lf 134705812644037) (lf 134705812644037)) (node (lf 17114800369) (lf 8117450182627737239578) (lf 17114800369) (lf 17114800369))) (node (node (lf 1384489) (lf 1008923977362178134) (lf 1384489) (lf 1384489)) (node (lf 5436465223) (lf 1080990369707769956) (lf 5436465223) (lf 5436465223)) (node (lf 9150666052578913616040) (lf 8707908112678497615880) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3309867) (lf 8781650085962545086532) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 8707854109065387671632) (lf 1138821)) (node (lf 1044936279962468488) (lf 1135033563021803622) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1712209) (lf 891811141637423112) (lf 1712209) (lf 1712209)) (node (lf 200118431989860) (lf 122055186694156) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 7379454317793297612932) (lf 3342703) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1564857) (lf 963880281889751068) (lf 1564857) (lf 1564857)) (node (lf 8255168603) (lf 1062947927880466446) (lf 8255168603) (lf 8255168603)) (node (lf 2023635) (lf 7305604285601620901902) (lf 2023635) (lf 2023635))) (node (node (lf 10404368998033204142098) (lf 1134992876326379548) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139100905971885) (lf 131954818482216) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101321437) (lf 990900775847247923) (lf 15101321437) (lf 15101321437)) (node (lf 2072701) (lf 129753378816036) (lf 2072701) (lf 2072701))) (node (node (lf 1335331) (lf 963877534721294388) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 1135039059170656302) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777123) (lf 7305604282303086018568) (lf 131407277777123) (lf 131407277777123)) (node (lf 1144050660901912768) (lf 8117450188125295378468) (lf 1144050660901912768) (lf 1144050660901912768)))) (node (node (node (lf 872488965) (lf 3227975) (lf 8781713150650979549278) (lf 872488965)) (node (lf 385063) (lf 131954818351128) (lf 385063) (lf 385063)) (node (lf 14698586323) (lf 9395658764) (lf 14698586323) (lf 14698586323)) (node (lf 1135039063399366828) (lf 8191093036038052151308) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1216014782356905990) (lf 3391869) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 8120639541) (lf 1080956280149180446) (lf 8120639541) (lf 8120639541)) (node (lf 68725718605853) (lf 16577691740) (lf 68725718605853) (lf 68725718605853)) (node (lf 7852564565) (lf 7305757407988951777294) (lf 7852564565) (lf 7852564565))) (node (node (lf 51131384569869) (lf 954855489308098600) (lf 51131384569869) (lf 51131384569869)) (node (lf 8523341855) (lf 9371954888128416448552) (lf 8523341855) (lf 8523341855)) (node (lf 8634112179769926238370) (lf 1112519963803762768) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 16980549869) (lf 130855037943876) (lf 16980549869) (lf 16980549869))) (node (node (lf 125905692565667) (lf 131954281373760) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107132035269) (lf 1144030867007455316) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500754985) (lf 8117414143935113560072) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244301) (lf 8781641061171104284708) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3162451) (lf 2617319431) (lf 2617319431)) (node (lf 4362461225) (lf 6420223628153316507676) (lf 4362461225) (lf 4362461225)) (node (lf 1098999269653364932) (lf 1112503466565697548) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140203773485231) (lf 8191246158425383026700) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 114358739894408) (lf 109964250251288) (lf 114358739894408) (lf 114358739894408)) (node (lf 4094124059) (lf 6862972514117985091624) (lf 4094124059) (lf 4094124059)) (node (lf 1008927827197329564) (lf 891811143516471332) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 974935) (lf 8781541969884674048014) (lf 974935) (lf 974935))) (node (node (lf 52228882915343) (lf 107214062059566) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575613) (lf 131953476337716) (lf 12953575613) (lf 12953575613)) (node (lf 64328208785445) (lf 6051162634893771505672) (lf 64328208785445) (lf 64328208785445)) (node (lf 17114816751) (lf 127558247841886) (lf 17114816751) (lf 17114816751))) (node (node (lf 8412526040113757855876) (lf 139651400097918) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1486246157188972610) (lf 136355549610104) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 132506789388457) (lf 8117504215927661133832) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391773) (lf 8707755023276515573828) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7305658333200028598407) (lf 3359079) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1482805) (lf 1008900885000749084) (lf 1482805) (lf 1482805)) (node (lf 5839167513) (lf 738668412200583182) (lf 5839167513) (lf 5839167513)) (node (lf 16175177961) (lf 8707908114877520871436) (lf 16175177961) (lf 16175177961))) (node (node (lf 10671546503) (lf 878304192388087836) (lf 10671546503) (lf 10671546503)) (node (lf 68723570860085) (lf 900822191330246696) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612375) (lf 1112497972765573188) (lf 140202699612375) (lf 140202699612375)) (node (lf 8389615723) (lf 90170288537626) (lf 8389615723) (lf 8389615723))) (node (node (lf 122608365592719) (lf 810743599766863918) (lf 122608365592719) (lf 122608365592719)) (node (lf 1459221259480481796) (lf 1008922876307046484) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 134706081079461) (lf 8190993954647226564616) (lf 134706081079461) (lf 134706081079461)) (node (lf 17114734785) (lf 7674737332057157451802) (lf 17114734785) (lf 17114734785))) (node (node (lf 2751766537) (lf 1117010368419266646) (lf 2751766537) (lf 2751766537)) (node (lf 6375989319) (lf 630578718045208584) (lf 6375989319) (lf 6375989319)) (node (lf 8255283307) (lf 6051171644292049518604) (lf 8255283307) (lf 8255283307)) (node (lf 3244337) (lf 8191291226307494019142) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 8560280150977884684358) (lf 155653)) (node (lf 92919941079177) (lf 1117015862219309152) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731087) (lf 9127223304) (lf 7449731087) (lf 7449731087)) (node (lf 876643) (lf 8190993956846249820172) (lf 876643) (lf 876643))) (node (node (lf 1188972293469052934) (lf 3309929) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 846777897163571364) (lf 7084360458003596869660) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6510256153) (lf 882803942785318926) (lf 6510256153) (lf 6510256153)) (node (lf 1007733) (lf 103363622961166) (lf 1007733) (lf 1007733))) (node (node (lf 1677910025) (lf 954870333855924252) (lf 1677910025) (lf 1677910025)) (node (lf 68723570810909) (lf 9297996775047603634216) (lf 68723570810909) (lf 68723570810909)) (node (lf 8265145767599913156766) (lf 1112510067393658948) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8255135803) (lf 120956614574106) (lf 8255135803) (lf 8255135803))) (node (node (lf 15100797081) (lf 954870335063883822) (lf 15100797081) (lf 15100797081)) (node (lf 125908377182341) (lf 1117015864433901664) (lf 125908377182341) (lf 125908377182341)) (node (lf 8707908163813707907236) (lf 103363220307976) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 16980517089) (lf 8191291202118238208026) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 1204359) (lf 3408193) (lf 8707908152260916215888) (lf 1204359)) (node (lf 163834346553378) (lf 1135043458626453624) (lf 163834346553378) (lf 163834346553378)) (node (lf 184724396580942) (lf 1112503466297262088) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104127639781) (lf 7305604284502109274124) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 147336437276676) (lf 3539315) (lf 147336437276676) (lf 147336437276676)) (node (lf 1466535) (lf 1144024266984898588) (lf 1466535) (lf 1466535)) (node (lf 16846135515) (lf 11006828580) (lf 16846135515) (lf 16846135515)) (node (lf 1859795) (lf 8707556835206096961550) (lf 1859795) (lf 1859795))) (node (node (lf 120407060603027) (lf 1008913529518686238) (lf 120407060603027) (lf 120407060603027)) (node (lf 9298023808194401697948) (lf 8265096200508301541416) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101305041) (lf 999913472794427443) (lf 15101305041) (lf 15101305041)) (node (lf 14020088513050675347548) (lf 120958896275516) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15235063971) (lf 1144021519816441908) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489772093634) (lf 1135039059573309492) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 131407143526599) (lf 8707556831907562078216) (lf 131407143526599) (lf 131407143526599)) (node (lf 3416479) (lf 8117459195324550135844) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 4630814725) (lf 4630814725)) (node (lf 7449468967) (lf 9150539907251877609496) (lf 7449468967) (lf 7449468967)) (node (lf 8043744303020015894674) (lf 1112473779751305228) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13503516619794991923246) (lf 8560136003903971360780) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 13892968591) (lf 3383707) (lf 13892968591) (lf 13892968591)) (node (lf 12953526453) (lf 783720904437121064) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441861204) (lf 16577822828) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16712114389) (lf 7674728318260832927758) (lf 16712114389) (lf 16712114389))) (node (node (lf 10537361549) (lf 1026927928699289640) (lf 10537361549) (lf 10537361549)) (node (lf 12819325103) (lf 1135039058768003112) (lf 12819325103) (lf 12819325103)) (node (lf 59930162520133) (lf 1044957171353976926) (lf 59930162520133) (lf 59930162520133)) (node (lf 16980353213) (lf 129755660517446) (lf 16980353213) (lf 16980353213))) (node (node (lf 125906229469349) (lf 116561655914580) (lf 125906229469349) (lf 125906229469349)) (node (lf 936859236700815496) (lf 1144031966519083094) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132506789404901) (lf 8117450172732132589576) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211535) (lf 8117450201319434911804) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764917767) (lf 3277149) (lf 4764917767) (lf 4764917767)) (node (lf 167130062766120) (lf 7822176177757792567324) (lf 167130062766120) (lf 167130062766120)) (node (lf 52232641372183) (lf 1112511163147206668) (lf 52232641372183) (lf 52232641372183)) (node (lf 9372026984762366017710) (lf 8191291194421656813580) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1237015) (lf 1008913529116033048) (lf 1237015) (lf 1237015)) (node (lf 138001528610971) (lf 8486285992607378423848) (lf 138001528610971) (lf 138001528610971)) (node (lf 69825498701915) (lf 1112511164757819428) (lf 69825498701915) (lf 69825498701915)) (node (lf 2039929) (lf 8781587005880947834894) (lf 2039929) (lf 2039929))) (node (node (lf 10671579287) (lf 107215270019136) (lf 10671579287) (lf 10671579287)) (node (lf 565315) (lf 131953878990906) (lf 565315) (lf 565315)) (node (lf 128108474425509) (lf 8190984947447971807240) (lf 128108474425509) (lf 128108474425509)) (node (lf 140204578824415) (lf 130857722298476) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 15503532199) (lf 1035944475614822484) (lf 15503532199) (lf 15503532199)) (node (lf 1794243) (lf 8265105231896812109908) (lf 1794243) (lf 1794243)) (node (lf 136905372803241) (lf 8191345235418162102280) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195173) (lf 8707800059272789360708) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286727) (lf 3408183) (lf 8707863110767084290118) (lf 286727)) (node (lf 128105521160357) (lf 1035953271707844708) (lf 128105521160357) (lf 128105521160357)) (node (lf 14966972615) (lf 1112473779482869768) (lf 14966972615) (lf 14966972615)) (node (lf 16846266603) (lf 84671790792716) (lf 16846266603) (lf 16846266603))) (node (node (lf 92919001325703) (lf 3260781) (lf 92919001325703) (lf 92919001325703)) (node (lf 1098981675319574692) (lf 7084387479601361141788) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1549304248285167640) (lf 891790799531458574) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2023669) (lf 120955809267726) (lf 2023669) (lf 2023669))) (node (node (lf 12416393353) (lf 1008913529384468508) (lf 12416393353) (lf 12416393353)) (node (lf 139100906021045) (lf 9150449844055423057960) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371950412022486253726) (lf 1112511166905303108) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16980598971) (lf 103365099356196) (lf 16980598971) (lf 16980598971))) (node (node (lf 15100780697) (lf 131954482987054) (lf 15100780697) (lf 15100780697)) (node (lf 8412670170696942895236) (lf 1080966176827719726) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 120955406614536) (lf 1892455) (lf 1892455)) (node (lf 16712081601) (lf 8560280126788628873242) (lf 16712081601) (lf 16712081601)))) (node (node (node (lf 1335435) (lf 3178821) (lf 8707863122861712195676) (lf 1335435)) (node (lf 130304812884109) (lf 1080956279746527256) (lf 130304812884109) (lf 130304812884109)) (node (lf 15101206729) (lf 1112516660436992008) (lf 15101206729) (lf 15101206729)) (node (lf 132507057823917) (lf 8707556834106585333772) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10537246853) (lf 3424633) (lf 10537246853) (lf 10537246853)) (node (lf 2023615) (lf 1080987066340999196) (lf 2023615) (lf 2023615)) (node (lf 14967070875) (lf 16577495108) (lf 14967070875) (lf 14967070875)) (node (lf 2007157) (lf 7674584203072756809742) (lf 2007157) (lf 2007157))) (node (node (lf 8043618172539944263818) (lf 107213927809064) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362592315) (lf 8265105207707556298792) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 1044949474772582480) (lf 6913040483) (lf 6913040483)) (node (lf 14020088509751603462204) (lf 130854501072956) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 55528894308389) (lf 131954483085370) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 1080987068354265146) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394278) (lf 7305649318299359805448) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178761) (lf 8117504231320823922724) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3342667) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 9150593950447406153752) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433477) (lf 1112496869495832588) (lf 7852433477) (lf 7852433477)) (node (lf 140203907735787) (lf 8117450174931155845132) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1171593) (lf 3506559) (lf 1171593) (lf 1171593)) (node (lf 12953526441) (lf 109962706878504) (lf 12953526441) (lf 12953526441)) (node (lf 123709890978005) (lf 16577839214) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980549813) (lf 8707745986390446866446) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684861581) (lf 1116985075893731368) (lf 12684861581) (lf 12684861581)) (node (lf 17114325167) (lf 837765199745728558) (lf 17114325167) (lf 17114325167)) (node (lf 59930430971973) (lf 1062977067421630568) (lf 59930430971973) (lf 59930430971973)) (node (lf 139104127525053) (lf 127557308317776) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 125905692565637) (lf 125357748936804) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044949476249731208) (lf 1035953272043389028) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136905372803303) (lf 8781532959386884407304) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408153) (lf 8560181066288524214332) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208302727) (lf 3277151) (lf 11208302727) (lf 11208302727)) (node (lf 483379) (lf 9150341751067296202780) (lf 483379) (lf 483379)) (node (lf 1108007568553951430) (lf 1062926485121556492) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372022478413690945710) (lf 8191345237617185357836) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5838725143) (lf 1116976279800709144) (lf 5838725143) (lf 5838725143)) (node (lf 1126003273486450842) (lf 8264952085320225423400) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825364451359) (lf 990895284127760444) (lf 69825364451359) (lf 69825364451359)) (node (lf 16712114409) (lf 8781641049076476379150) (lf 16712114409) (lf 16712114409))) (node (node (lf 10671546511) (lf 125357413204068) (lf 10671546511) (lf 10671546511)) (node (lf 1614019) (lf 1135012670757371968) (lf 1614019) (lf 1614019)) (node (lf 134706081112293) (lf 78074452492296) (lf 134706081112293) (lf 134706081112293)) (node (lf 17114833137) (lf 8707601877799440515098) (lf 17114833137) (lf 17114833137))) (node (node (lf 15503581351) (lf 1135023663659057236) (lf 15503581351) (lf 15503581351)) (node (lf 1925259) (lf 1080987070233313366) (lf 1925259) (lf 1925259)) (node (lf 9150666052579048063144) (lf 8560289124092278980616) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3162411) (lf 8781641078763290329156) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548899) (lf 3359035) (lf 8781713137456840015942) (lf 548899)) (node (lf 1044936279962468516) (lf 1144039662764933220) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14966972559) (lf 882780298319126536) (lf 14966972559) (lf 14966972559)) (node (lf 1941613) (lf 108861046964236) (lf 1941613) (lf 1941613))) (node (node (lf 13490135177) (lf 3211631) (lf 13490135177) (lf 13490135177)) (node (lf 516119) (lf 900825489059872796) (lf 516119) (lf 516119)) (node (lf 6241869907) (lf 999897533097164814) (lf 6241869907) (lf 6241869907)) (node (lf 2007219) (lf 130851414065166) (lf 2007219) (lf 2007219))) (node (node (lf 50029859676187) (lf 1116978478823964700) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115557138605) (lf 1008916278968844328) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510338129) (lf 1071964475467087940) (lf 6510338129) (lf 6510338129)) (node (lf 16846250171) (lf 120957285662756) (lf 16846250171) (lf 16846250171))) (node (node (lf 1843353) (lf 878304193998700596) (lf 1843353) (lf 1843353)) (node (lf 12027664488512300269574) (lf 8265096203806836424750) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 108203214782563847118798886) (lf 130851011411976) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 1144052860462170304) (lf 8117414159328276348964) (lf 1144052860462170304) (lf 1144052860462170304)))) (node (node (node (lf 1597603) (lf 3342661) (lf 8781713149551467921500) (lf 1597603)) (node (lf 129754989961356) (lf 1116987275789402136) (lf 129754989961356) (lf 129754989961356)) (node (lf 6107603027) (lf 806222408020246540) (lf 6107603027) (lf 6107603027)) (node (lf 1080994218402152620) (lf 7305649320498383061004) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 774704907278172292) (lf 3187075) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9076653869361316282518) (lf 1117024659453181980) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1810525) (lf 13959618640) (lf 1810525) (lf 1810525)) (node (lf 8389566565) (lf 8707601871202370748430) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537051025421) (lf 864783491928686632) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341791) (lf 1080987067146305576) (lf 4228341791) (lf 4228341791)) (node (lf 15772475619) (lf 1062963869255565392) (lf 15772475619) (lf 15772475619)) (node (lf 139105067180253) (lf 122058944790596) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 95119098552483) (lf 954870336271843392) (lf 95119098552483) (lf 95119098552483)) (node (lf 128107132035271) (lf 1080987068756918336) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 8707601867903835865096) (lf 1908841) (lf 1908841)) (node (lf 3326217) (lf 8781587017975575740452) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3260753) (lf 1105927) (lf 1105927)) (node (lf 130853629116558) (lf 1080950782456741916) (lf 130853629116558) (lf 130853629116558)) (node (lf 120960574963908) (lf 936825693676134412) (lf 120960574963908) (lf 120960574963908)) (node (lf 140203907735759) (lf 8781532961585907662860) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14026907785) (lf 756688309610414104) (lf 14026907785) (lf 14026907785)) (node (lf 16711622809) (lf 131952939434024) (lf 16711622809) (lf 16711622809)) (node (lf 123709890928797) (lf 882795691481915428) (lf 123709890928797) (lf 123709890928797)) (node (lf 991351) (lf 8191246159524894654478) (lf 991351) (lf 991351))) (node (node (lf 990895282651873420) (lf 1135014319756378152) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592317) (lf 837768498280611892) (lf 4362592317) (lf 4362592317)) (node (lf 64328745918533) (lf 5239505895649074839560) (lf 64328745918533) (lf 64328745918533)) (node (lf 14093884496544902529086) (lf 127558113624156) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8412490009117514285188) (lf 16107765955) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 745539) (lf 131956832010342) (lf 745539) (lf 745539)) (node (lf 128108608430249) (lf 8560181037701221892104) (lf 128108608430249) (lf 128108608430249)) (node (lf 3277083) (lf 8117459212916736180292) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13355835527) (lf 3391845) (lf 13355835527) (lf 13355835527)) (node (lf 1532083) (lf 864785696924631068) (lf 1532083) (lf 1532083)) (node (lf 9076798001593970114710) (lf 16577052686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16175194345) (lf 8560289126291302236172) (lf 16175194345) (lf 16175194345))) (node (node (lf 14429659287) (lf 810733704162213916) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026781) (lf 9297969753449839362088) (lf 35738222026781) (lf 35738222026781)) (node (lf 105785658228184424664121374) (lf 891820483057057843) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1121531563521933496) (lf 8707908115977032499214) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14966841503) (lf 136352529481848) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 16107765932) (lf 1613893) (lf 1613893)) (node (lf 134705812644005) (lf 7305550239107557474312) (lf 134705812644005) (lf 134705812644005)) (node (lf 17114800353) (lf 8191237158922709663770) (lf 17114800353) (lf 17114800353))) (node (node (lf 2751782921) (lf 1026938375871692886) (lf 2751782921) (lf 2751782921)) (node (lf 6376005711) (lf 1117024664285020260) (lf 6376005711) (lf 6376005711)) (node (lf 1925227) (lf 8781695088973470040072) (lf 1925227) (lf 1925227)) (node (lf 3326251) (lf 8707908145663846449220) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204357) (lf 3277117) (lf 8781641085360360095824) (lf 1204357)) (node (lf 1044936279962452104) (lf 1144040762276560998) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 184724396580942) (lf 1112497968739041288) (lf 184724396580942) (lf 184724396580942)) (node (lf 200119438647402) (lf 127552744914956) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 1155211) (lf 3482023) (lf 1155211) (lf 1155211)) (node (lf 1515687) (lf 1008916278163537948) (lf 1515687) (lf 1515687)) (node (lf 6376087579) (lf 1071955127135223822) (lf 6376087579) (lf 6376087579)) (node (lf 2023603) (lf 7674539167076483022862) (lf 2023603) (lf 2023603))) (node (node (lf 10404369013426501156891) (lf 1135014318951071772) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139100905971869) (lf 1117002670025932840) (lf 139100905971869) (lf 139100905971869)) (node (lf 15101321437) (lf 990900777659367494) (lf 15101321437) (lf 15101321437)) (node (lf 68727732019293) (lf 130852890460196) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 303139) (lf 1035935128759353396) (lf 303139) (lf 303139)) (node (lf 127008023060679) (lf 1080966177230372916) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608643271) (lf 7674539163777948139528) (lf 128108608643271) (lf 128108608643271)) (node (lf 1135043461647171776) (lf 8191237164420267802660) (lf 1135043461647171776) (lf 1135043461647171776)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 8781713156148537688168) (lf 2483101701)) (node (lf 516143) (lf 1117002668952191000) (lf 516143) (lf 516143)) (node (lf 14295916691) (lf 12013633548) (lf 14295916691) (lf 14295916691)) (node (lf 1957999) (lf 8707601870102859120652) (lf 1957999) (lf 1957999))) (node (node (lf 1216014783430647814) (lf 3416479) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 4362543145) (lf 9297915704756752678942) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057749) (lf 14899634270) (lf 68725987057749) (lf 68725987057749)) (node (lf 7852564533) (lf 8117414147233648443406) (lf 7852564533) (lf 7852564533))) (node (node (lf 1279055281468424204) (lf 954870334661230632) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12953575611) (lf 1080989266169593896) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 999920069864292403) (lf 1876069) (lf 1876069)) (node (lf 16980549853) (lf 114362497499206) (lf 16980549853) (lf 16980549853))) (node (node (lf 125906229436579) (lf 131954280783936) (lf 125906229436579) (lf 125906229436579)) (node (lf 114912455598217) (lf 1008923977697722454) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500738601) (lf 8560136001704948105224) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260685) (lf 8707863092075386617892) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4764803079) (lf 3342675) (lf 4764803079) (lf 4764803079)) (node (lf 167130062766120) (lf 6641584557038233780252) (lf 167130062766120) (lf 167130062766120)) (node (lf 134155184283844) (lf 1112510063635562508) (lf 134155184283844) (lf 134155184283844)) (node (lf 140203773452495) (lf 8560181039900245147660) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403111059) (lf 954846693215076376) (lf 10403111059) (lf 10403111059)) (node (lf 4228341787) (lf 7084333443002902364200) (lf 4228341787) (lf 4228341787)) (node (lf 1135030266232520860) (lf 891802894159364132) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2040055) (lf 8117504219226196017166) (lf 2040055) (lf 2040055))) (node (node (lf 52228882882575) (lf 107214464712756) (lf 52228882882575) (lf 52228882882575)) (node (lf 1581247) (lf 1135006073687605300) (lf 1581247) (lf 1581247)) (node (lf 107598678076773038304280612) (lf 7231754255613330292744) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 17114816735) (lf 129757271130206) (lf 17114816735) (lf 17114816735))) (node (node (lf 1368103) (lf 963886881576763476) (lf 1368103) (lf 1368103)) (node (lf 1695939) (lf 138554572865660) (lf 1695939) (lf 1695939)) (node (lf 136904835899593) (lf 8191291192222633558024) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490077) (lf 8781541999571487998020) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3408231) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593337380) (lf 131952939335708) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120967255) (lf 846754799298174990) (lf 8120967255) (lf 8120967255)) (node (lf 132507057856721) (lf 8781695091172493295628) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14429708439) (lf 878307490923020316) (lf 14429708439) (lf 14429708439)) (node (lf 68723570860061) (lf 8264979106917989695528) (lf 68723570860061) (lf 68723570860061)) (node (lf 122610245099679) (lf 936856480001851443) (lf 122610245099679) (lf 122610245099679)) (node (lf 8389615707) (lf 103364428267546) (lf 8389615707) (lf 8389615707))) (node (node (lf 8191210140077751713934) (lf 837765197531136046) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940565910645915652) (lf 1117009267364134996) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 130307497435301) (lf 8559928836122088685576) (lf 130307497435301) (lf 130307497435301)) (node (lf 17114603713) (lf 8117459189826991996954) (lf 17114603713) (lf 17114603713))) (node (node (lf 7046766629) (lf 1026943873429831776) (lf 7046766629) (lf 7046766629)) (node (lf 7449731143) (lf 806221308240166920) (lf 7449731143) (lf 7449731143)) (node (lf 893035) (lf 7231763265011608305676) (lf 893035) (lf 893035)) (node (lf 3309873) (lf 8560226107782356140102) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 286725) (lf 3506485) (lf 8707854103567829532742) (lf 286725)) (node (lf 128104447402149) (lf 1117015865977405536) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027448519) (lf 12013600776) (lf 14027448519) (lf 14027448519)) (node (lf 1007723) (lf 8559928838321111941132) (lf 1007723) (lf 1007723))) (node (node (lf 1188972293469052932) (lf 3178861) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 9002857885867424759972) (lf 900818891990007836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120868889) (lf 882783600276701198) (lf 8120868889) (lf 8120868889)) (node (lf 1007715) (lf 107761669537806) (lf 1007715) (lf 1007715))) (node (node (lf 3825410057) (lf 963856091493089308) (lf 3825410057) (lf 3825410057)) (node (lf 11658900736126696718364) (lf 9371783751342576058408) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 9371954918371161194654) (lf 999906875724562483) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 17114833147) (lf 122056126218266) (lf 17114833147) (lf 17114833147))) (node (node (lf 1581215) (lf 963865987097739310) (lf 1581215) (lf 1581215)) (node (lf 1026937276696404162) (lf 1135030262943416416) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9003056068993060733092) (lf 107761266884616) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 16980517057) (lf 8560226083593100328986) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 1335431) (lf 3440961) (lf 8781695128555888640080) (lf 1335431)) (node (lf 103915460010125) (lf 1144050657881211000) (lf 103915460010125) (lf 103915460010125)) (node (lf 22549364817) (lf 990890333439754248) (lf 22549364817) (lf 22549364817)) (node (lf 130307900350637) (lf 7674539165976971395084) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 17985282052) (lf 3252619) (lf 17985282052) (lf 17985282052)) (node (lf 1466519) (lf 1080980469271134236) (lf 1466519) (lf 1466519)) (node (lf 14832853147) (lf 12617932860) (lf 14832853147) (lf 14832853147)) (node (lf 1859763) (lf 6936714440123032567822) (lf 1859763) (lf 1859763))) (node (node (lf 120409073901723) (lf 131951999082526) (lf 120409073901723) (lf 120409073901723)) (node (lf 9298023808194401632412) (lf 1080980470076440616) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15101305041) (lf 999913478498795600) (lf 15101305041) (lf 15101305041)) (node (lf 14020088513050675347516) (lf 122058407919676) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15235080355) (lf 864793392365174842) (lf 15235080355) (lf 15235080355)) (node (lf 7896134315035445444742) (lf 1080969476167958586) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 127008828350631) (lf 8781343808202534502408) (lf 127008828350631) (lf 127008828350631)) (node (lf 3514795) (lf 8191246171619522560036) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3244363) (lf 9463472261) (lf 9463472261)) (node (lf 4228243471) (lf 8265105198911463276568) (lf 4228243471) (lf 4228243471)) (node (lf 1744981) (lf 806234502648332300) (lf 1744981) (lf 1744981)) (node (lf 13503584176538449985582) (lf 8781496932788888633356) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7600842271574514024582) (lf 3408255) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416622761) (lf 810742502201393192) (lf 12416622761) (lf 12416622761)) (node (lf 12839366271999406669852) (lf 15972810803) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16712114357) (lf 8117450176030667472910) (lf 16712114357) (lf 16712114357))) (node (node (lf 12684861595) (lf 1035935127954047016) (lf 12684861595) (lf 12684861595)) (node (lf 12819325087) (lf 9298275998224501112872) (lf 12819325087) (lf 12819325087)) (node (lf 59930162520101) (lf 1112516666208354398) (lf 59930162520101) (lf 59930162520101)) (node (lf 139104664527069) (lf 130855172161606) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 125905424130181) (lf 117661167083606) (lf 125905424130181) (lf 125905424130181)) (node (lf 8560226109437932765320) (lf 131956429357152) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835916005) (lf 8191237149027105013768) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244303) (lf 8560172059089269456956) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4765048839) (lf 3342685) (lf 4765048839) (lf 4765048839)) (node (lf 20401618984) (lf 8264898035527627112476) (lf 20401618984) (lf 20401618984)) (node (lf 122609976631495) (lf 1044912086343639052) (lf 122609976631495) (lf 122609976631495)) (node (lf 8855513644349823500462) (lf 8560226075896518934540) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2080579607) (lf 1035935126880305176) (lf 2080579607) (lf 2080579607)) (node (lf 855787295844221082) (lf 9297942731852075089960) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701911) (lf 1071955128611618852) (lf 69825498701911) (lf 69825498701911)) (node (lf 8121131113) (lf 8191345238716696985614) (lf 8121131113) (lf 8121131113))) (node (node (lf 10671579279) (lf 13423370412) (lf 10671579279) (lf 10671579279)) (node (lf 581699) (lf 1135009372222488634) (lf 581699) (lf 581699)) (node (lf 130307497681093) (lf 8559919828922833928200) (lf 130307497681093) (lf 130307497681093)) (node (lf 140203773386943) (lf 7231862351899992031258) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11745419427) (lf 131955624009812) (lf 11745419427) (lf 11745419427)) (node (lf 1925315) (lf 9150548947436481200212) (lf 1925315) (lf 1925315)) (node (lf 132506789159081) (lf 8560280116893024223240) (lf 132506789159081) (lf 132506789159081)) (node (lf 3227941) (lf 8781587035567761784900) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548871) (lf 3424567) (lf 8781650087062056714310) (lf 548871)) (node (lf 128104447385737) (lf 131956697751652) (lf 128104447385737) (lf 128104447385737)) (node (lf 16040714439) (lf 806234502379896840) (lf 16040714439) (lf 16040714439)) (node (lf 16040943843) (lf 90169349013516) (lf 16040943843) (lf 16040943843))) (node (node (lf 13490004101) (lf 3309933) (lf 13490004101) (lf 13490004101)) (node (lf 516153) (lf 900822190524940316) (lf 516153) (lf 516153)) (node (lf 1549304248956256280) (lf 1112497969141694478) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2056437) (lf 122055320911886) (lf 2056437) (lf 2056437))) (node (node (lf 101165338640520) (lf 1035935127148740636) (lf 101165338640520) (lf 101165338640520)) (node (lf 103916399599773) (lf 9298023796645367906344) (lf 103916399599773) (lf 103916399599773)) (node (lf 1843297) (lf 1044942872669356083) (lf 1843297) (lf 1843297)) (node (lf 17114816747) (lf 107763145932836) (lf 17114816747) (lf 17114816747))) (node (node (lf 1581213) (lf 1116988374428614702) (lf 1581213) (lf 1581213)) (node (lf 1026937276495052932) (lf 1008916279371497518) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029942616135) (lf 122054918258696) (lf 61029942616135) (lf 61029942616135)) (node (lf 16711950529) (lf 8560289133987883630618) (lf 16711950529) (lf 16711950529)))) (node (node (node (lf 1597579) (lf 3195205) (lf 8781650099156684619868) (lf 1597579)) (node (lf 103365704188044) (lf 954857689203769368) (lf 103365704188044) (lf 103365704188044)) (node (lf 16174948553) (lf 1062947927477813256) (lf 16174948553) (lf 16174948553)) (node (lf 139104396091565) (lf 8781343810401557757964) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11610988677) (lf 3449251) (lf 11610988677) (lf 11610988677)) (node (lf 1368215) (lf 9371954881531346681884) (lf 1368215) (lf 1368215)) (node (lf 14698569883) (lf 13289021510) (lf 14698569883) (lf 14698569883)) (node (lf 8389599349) (lf 8117306060842591354894) (lf 8389599349) (lf 8389599349))) (node (node (lf 8043618171440365453450) (lf 783718703467708456) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362592303) (lf 8412679160297501147176) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 1112516665268830288) (lf 15504023779) (lf 15504023779)) (node (lf 16980599021) (lf 108864805060676) (lf 16980599021) (lf 16980599021))) (node (node (lf 55528088969221) (lf 1116999922454822970) (lf 55528088969221) (lf 55528088969221)) (node (lf 114912455614661) (lf 1135039059975962682) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076843046387410583718) (lf 7674584199774221926408) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211529) (lf 8191291207615796346916) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3178833) (lf 13221601413) (lf 13221601413)) (node (lf 131404458745999) (lf 900806797361922076) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510330785989) (lf 891789696731340812) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192090799) (lf 8191237151226128269324) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14026924169) (lf 3539327) (lf 14026924169) (lf 14026924169)) (node (lf 16711688377) (lf 963864889532268584) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766869) (lf 846775146571595802) (lf 139103053766869) (lf 139103053766869)) (node (lf 16443547861) (lf 8781532962685419290638) (lf 16443547861) (lf 16443547861))) (node (node (lf 14832345229) (lf 1116985074618228776) (lf 14832345229) (lf 14832345229)) (node (lf 17114325151) (lf 109962841129006) (lf 17114325151) (lf 17114325151)) (node (lf 59930430971941) (lf 1071984266676387944) (lf 59930430971941) (lf 59930430971941)) (node (lf 9335178535360133824700) (lf 129756331606096) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125906229436549) (lf 126457260564582) (lf 125906229436549) (lf 125906229436549)) (node (lf 647235) (lf 131956697792612) (lf 647235) (lf 647235)) (node (lf 132506789404873) (lf 7674737322161552801800) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490073) (lf 8781541995173441486908) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 13355786375) (lf 13355786375)) (node (lf 417827) (lf 9297915703657241051164) (lf 417827) (lf 417827)) (node (lf 1108007568553951382) (lf 1062926485860220940) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 132507192107241) (lf 8560280119092047478796) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268893331) (lf 1116999920173121560) (lf 10268893331) (lf 10268893331)) (node (lf 1126004372998078618) (lf 8412526037910170271784) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364418591) (lf 1112510066856788028) (lf 69825364418591) (lf 69825364418591)) (node (lf 16712114361) (lf 8560289127390813863950) (lf 16712114361) (lf 16712114361))) (node (node (lf 14966579351) (lf 126456924831846) (lf 14966579351) (lf 14966579351)) (node (lf 1630403) (lf 116561655726164) (lf 1630403) (lf 1630403)) (node (lf 130307766132933) (lf 5682236760618164142088) (lf 130307766132933) (lf 130307766132933)) (node (lf 17114833121) (lf 7305793443383040573466) (lf 17114833121) (lf 17114833121))) (node (node (lf 15503515783) (lf 1135023667417153620) (lf 15503515783) (lf 15503515783)) (node (lf 1053962173398139018) (lf 9150593984532266614870) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 8855486620552901755048) (lf 8707863076682223829000) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3195179) (lf 8560289157077627813956) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 9518817198302440767492) (lf 3440955) (lf 8191345275000580702288) (lf 9518817198302440767492)) (node (lf 1044928033423917192) (lf 131956831969382) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040714383) (lf 882803942382665736) (lf 16040714383) (lf 16040714383)) (node (lf 68726792478821) (lf 114358605185036) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 13490266249) (lf 3285391) (lf 13490266249) (lf 13490266249)) (node (lf 93696104730989123072213014) (lf 1080969474154692636) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6241869851) (lf 1112511163281424398) (lf 6241869851) (lf 6241869851)) (node (lf 2056439) (lf 6051225688587089690638) (lf 2056439) (lf 2056439))) (node (node (lf 50031738724379) (lf 1116999920441557020) (lf 50031738724379) (lf 50031738724379)) (node (lf 139101174472885) (lf 1026930677478359080) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510321745) (lf 1112519962998456388) (lf 6510321745) (lf 6510321745)) (node (lf 16846119099) (lf 122056797306916) (lf 16846119099) (lf 16846119099))) (node (node (lf 1843393) (lf 109964250480692) (lf 1843393) (lf 1843393)) (node (lf 12027736546106338197510) (lf 1080981569990737966) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108203214755541699262988326) (lf 6051225685288554807304) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 1144052860462039232) (lf 7305793448880598712356) (lf 1144052860462039232) (lf 1144052860462039232)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 8707908159957497610334) (lf 7158066364012550996100)) (node (lf 1062952877763625100) (lf 963880281621315608) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102157552558725185994768402) (lf 639588120886624268) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135039063399415980) (lf 7674584201973245181964) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 4362543157) (lf 1135039057962696732) (lf 4362543157) (lf 4362543157)) (node (lf 53332555816989) (lf 16577593424) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389566549) (lf 8781388847497343172622) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129237069837) (lf 878307491728326696) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341883) (lf 9150593959243499175976) (lf 8523341883) (lf 8523341883)) (node (lf 15504007331) (lf 1112518864292118608) (lf 15504007331) (lf 15504007331)) (node (lf 139105067180221) (lf 127556503011396) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 125905424130211) (lf 1026927930309902400) (lf 125905424130211) (lf 125905424130211)) (node (lf 114912455614601) (lf 1135039060378615872) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500755045) (lf 8781388844198808289288) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178765) (lf 8191345250811324891172) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1006706695) (lf 3293521) (lf 1006706695) (lf 1006706695)) (node (lf 130854635823246) (lf 9371657643955939688476) (lf 130854635823246) (lf 130854635823246)) (node (lf 134155184283858) (lf 936847138179645452) (lf 134155184283858) (lf 134155184283858)) (node (lf 140203907735727) (lf 7674737324360576057356) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1712269) (lf 783709907374686232) (lf 1712269) (lf 1712269)) (node (lf 9150449853405299277976) (lf 1144008874627416104) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103053717661) (lf 882803944261713956) (lf 139103053717661) (lf 139103053717661)) (node (lf 1040503) (lf 8560181040999756775438) (lf 1040503) (lf 1040503))) (node (node (lf 1302559) (lf 1144021519011135528) (lf 1302559) (lf 1302559)) (node (lf 4362575929) (lf 864790096044884020) (lf 4362575929) (lf 4362575929)) (node (lf 64328745918501) (lf 76974940848136) (lf 64328745918501) (lf 64328745918501)) (node (lf 14093884496544902398014) (lf 129757136912476) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8412526037914533249156) (lf 136352865214584) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 876611) (lf 1117019164847833190) (lf 876611) (lf 876611)) (node (lf 136905372803301) (lf 8707754990291166740488) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293467) (lf 8191246189211708604484) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13355901063) (lf 3424613) (lf 13355901063) (lf 13355901063)) (node (lf 1466531) (lf 109962706780188) (lf 1466531) (lf 1466531)) (node (lf 6510272597) (lf 738668407637180430) (lf 6510272597) (lf 6510272597)) (node (lf 132507192074449) (lf 8707863078881247084556) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671546515) (lf 878300893853155356) (lf 10671546515) (lf 10671546515)) (node (lf 68723839311931) (lf 9371756729744811786280) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862871) (lf 891820490371940420) (lf 140202833862871) (lf 140202833862871)) (node (lf 2056315) (lf 8781695092272004923406) (lf 2056315) (lf 2056315))) (node (node (lf 122606218076303) (lf 138550008840259) (lf 122606218076303) (lf 122606218076303)) (node (lf 1459221260487139394) (lf 136352865026168) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 128108474179749) (lf 7674485120582419595272) (lf 128108474179749) (lf 128108474179749)) (node (lf 17114800321) (lf 8560172040397571784730) (lf 17114800321) (lf 17114800321))) (node (node (lf 7046766631) (lf 1035945575126450262) (lf 7046766631) (lf 7046766631)) (node (lf 7449747535) (lf 1117024664419237990) (lf 7449747535) (lf 7449747535)) (node (lf 7449976939) (lf 78074720927756) (lf 7449976939) (lf 7449976939)) (node (lf 3178801) (lf 8781695121958818873412) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335429) (lf 3309885) (lf 8560289163674697580624) (lf 1335429)) (node (lf 163831125229602) (lf 136355549569144) (lf 163831125229602) (lf 163831125229602)) (node (lf 184724396580942) (lf 936823494652878856) (lf 184724396580942) (lf 184724396580942)) (node (lf 200119438647396) (lf 129751768203276) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 1171595) (lf 3359091) (lf 1171595) (lf 1171595)) (node (lf 1515671) (lf 131954818383900) (lf 1515671) (lf 1515671)) (node (lf 8255135771) (lf 12013748250) (lf 8255135771) (lf 8255135771)) (node (lf 2056419) (lf 8117261024846317568014) (lf 2056419) (lf 2056419))) (node (node (lf 10404369013426366930962) (lf 783713205909569566) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139100905906333) (lf 1135017068535447592) (lf 139100905906333) (lf 139100905906333)) (node (lf 15101321425) (lf 1044943977214443590) (lf 15101321425) (lf 15101321425)) (node (lf 68727732019261) (lf 107764756545596) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 319523) (lf 131953476067380) (lf 319523) (lf 319523)) (node (lf 118210990497927) (lf 1080969475765305396) (lf 118210990497927) (lf 118210990497927)) (node (lf 131407277777095) (lf 8117261021547782684680) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162371) (lf 8707745998485074772004) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 4630585349) (lf 4630585349)) (node (lf 385039) (lf 1144024266716463128) (lf 385039) (lf 385039)) (node (lf 14698602707) (lf 9396215820) (lf 14698602707) (lf 14698602707)) (node (lf 69826438324327) (lf 8781388846397831544844) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1216014783430770703) (lf 3473789) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4362543129) (lf 1080959578684112926) (lf 4362543129) (lf 4362543129)) (node (lf 53332555767837) (lf 15570722920) (lf 53332555767837) (lf 53332555767837)) (node (lf 7852433461) (lf 8560136005003482988558) (lf 7852433461) (lf 7852433461))) (node (node (lf 1279072875734867994) (lf 963862688562855976) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 12953575599) (lf 9150611973642008690728) (lf 12953575599) (lf 12953575599)) (node (lf 59930430972003) (lf 999920075568562268) (lf 59930430972003) (lf 59930430972003)) (node (lf 16980549821) (lf 120959567364166) (lf 16980549821) (lf 16980549821))) (node (node (lf 99517413531813) (lf 131954483134528) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595131529) (lf 1035945575461994582) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621353597059760168) (lf 8781496930589865377800) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3293453) (lf 8781650068370359042084) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1543626759) (lf 3227993) (lf 1543626759) (lf 1543626759)) (node (lf 167130062766120) (lf 6862945485923151052828) (lf 167130062766120) (lf 167130062766120)) (node (lf 1761367) (lf 999876089398845452) (lf 1761367) (lf 1761367)) (node (lf 140203773452463) (lf 8707754992490189996044) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161207443) (lf 954870333587488792) (lf 14161207443) (lf 14161207443)) (node (lf 8254873627) (lf 900815594260381736) (lf 8254873627) (lf 8254873627)) (node (lf 1135028616763703452) (lf 1112497970618089508) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2089207) (lf 8191291195521168441358) (lf 2089207) (lf 2089207))) (node (node (lf 52231030431759) (lf 102266125246522) (lf 52231030431759) (lf 52231030431759)) (node (lf 1581245) (lf 864793394579767354) (lf 1581245) (lf 1581245)) (node (lf 107598678058756990325784612) (lf 7305541231908302716936) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 17114718431) (lf 130856782774366) (lf 17114718431) (lf 17114718431))) (node (node (lf 6912548903) (lf 1008922874092453972) (lf 6912548903) (lf 6912548903)) (node (lf 1794255) (lf 139654084493438) (lf 1794255) (lf 1794255)) (node (lf 136904835899561) (lf 8560226073697495678984) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359007) (lf 8117504248913009967172) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740061028098481635332) (lf 3457383) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11363716799950966136882) (lf 1135001674567352348) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6510272537) (lf 846775145766289422) (lf 6510272537) (lf 6510272537)) (node (lf 16175177937) (lf 8781713105571002810380) (lf 16175177937) (lf 16175177937))) (node (node (lf 14429642887) (lf 109961632899100) (lf 14429642887) (lf 14429642887)) (node (lf 35738221977629) (lf 8412553059507934543912) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699612319) (lf 936856486645727300) (lf 140202699612319) (lf 140202699612319)) (node (lf 8389615675) (lf 107762474844186) (lf 8389615675) (lf 8389615675))) (node (node (lf 1302685) (lf 109962840858670) (lf 1302685) (lf 1302685)) (node (lf 125908377215173) (lf 1135023665873649748) (lf 125908377215173) (lf 125908377215173)) (node (lf 134705543946405) (lf 8707502788712033533960) (lf 134705543946405) (lf 134705543946405)) (node (lf 16980582641) (lf 8560181047596826542106) (lf 16980582641) (lf 16980582641))) (node (node (lf 57727112224777) (lf 1035951072684589152) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302181903) (lf 630578722608611336) (lf 5302181903) (lf 5302181903)) (node (lf 7449960547) (lf 7305550241306580729868) (lf 7449960547) (lf 7449960547)) (node (lf 3326257) (lf 8707800060372300988486) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 548869) (lf 3522869) (lf 8781641079862801956934) (lf 548869)) (node (lf 128104447402121) (lf 1135030260728823904) (lf 128104447402121) (lf 128104447402121)) (node (lf 14966989007) (lf 9127780360) (lf 14966989007) (lf 14966989007)) (node (lf 16040960235) (lf 8707502790911056789516) (lf 16040960235) (lf 16040960235))) (node (node (lf 11342520455) (lf 3195245) (lf 11342520455) (lf 11342520455)) (node (lf 1098981675520925874) (lf 1080962877084827676) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8120967193) (lf 891790796242968590) (lf 8120967193) (lf 8120967193)) (node (lf 1007667) (lf 108861181181966) (lf 1007667) (lf 1007667))) (node (node (lf 1261038683667218440) (lf 963877533110681628) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 139101174472891) (lf 8265006128515753967656) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918371161129118) (lf 999906881429028932) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16980599019) (lf 127553684439066) (lf 16980599019) (lf 16980599019))) (node (node (lf 1843359) (lf 1008901983371526190) (lf 1843359) (lf 1843359)) (node (lf 954873085387358340) (lf 136355549380728) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9003074083391570215076) (lf 108860778528776) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 16980385985) (lf 8707800036183045177370) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 1597575) (lf 3522881) (lf 8781713142954398154832) (lf 1597575)) (node (lf 130304812884133) (lf 1080949682676662296) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448521) (lf 1112511162878771208) (lf 14027448521) (lf 14027448521)) (node (lf 139104127639725) (lf 8191048000041778364428) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 17985404941) (lf 3375481) (lf 17985404941) (lf 17985404941)) (node (lf 1564839) (lf 8265105201110486532124) (lf 1564839) (lf 1564839)) (node (lf 14967070931) (lf 16577429564) (lf 14967070931) (lf 14967070931)) (node (lf 1728691) (lf 7231862345302922264590) (lf 1728691) (lf 1728691))) (node (node (lf 6862900449933387776138) (lf 131954482855966) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9298010295745849426076) (lf 9150539916047970631720) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1843421) (lf 999913474472263760) (lf 1843421) (lf 1843421)) (node (lf 14020088513050675216444) (lf 127555966140476) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1017911383462019235) (lf 954870335869190202) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8486430125394151096454) (lf 131954818629690) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 6936714436824497684488) (lf 131407143297191) (lf 131407143297191)) (node (lf 3547567) (lf 8707755005684329529380) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3260747) (lf 11074084997) (lf 11074084997)) (node (lf 7449468943) (lf 9150548914451132366872) (lf 7449468943) (lf 7449468943)) (node (lf 5704933445) (lf 846775145632071692) (lf 5704933445) (lf 5704933445)) (node (lf 13503584176538181550126) (lf 7305793435686459179020) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9597722761) (lf 3441023) (lf 9597722761) (lf 9597722761)) (node (lf 12416622745) (lf 837764099965665320) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441861148) (lf 15973376110) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980549861) (lf 8191237152325639897102) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832345243) (lf 131952670171176) (lf 14832345243) (lf 14832345243)) (node (lf 17114325179) (lf 9372062974519473537064) (lf 17114325179) (lf 17114325179)) (node (lf 55531981545509) (lf 1112518865231642718) (lf 55531981545509) (lf 55531981545509)) (node (lf 139104664527037) (lf 120960238452816) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 99517413499013) (lf 117661167542358) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044945627757707400) (lf 1117015866312949856) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108608659657) (lf 8560172030501967134728) (lf 128108608659657) (lf 128108608659657)) (node (lf 3293455) (lf 8781532987974186729532) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9597689991) (lf 3162463) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 8412471988117571960860) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 1044933529236733964) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372026984762365821102) (lf 8707800028486463782924) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5838675991) (lf 131951596429336) (lf 5838675991) (lf 5838675991)) (node (lf 1126004373065261234) (lf 6862999535715749363752) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690001951) (lf 882808885621522483) (lf 53332690001951) (lf 53332690001951)) (node (lf 8121032761) (lf 8560280120191559106574) (lf 8121032761) (lf 8121032761))) (node (node (lf 12819095707) (lf 116561320181844) (lf 12819095707) (lf 12819095707)) (node (lf 680003) (lf 109964049088576) (lf 680003) (lf 680003)) (node (lf 130307497681061) (lf 8707493781512778776584) (lf 130307497681061) (lf 130307497681061)) (node (lf 9408965512754617893054) (lf 7305649328194964455450) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15503515811) (lf 1117009265149542484) (lf 15503515811) (lf 15503515811)) (node (lf 1925339) (lf 9150593983432754987092) (lf 1925339) (lf 1925339)) (node (lf 136904835670185) (lf 8707854069482969071624) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309861) (lf 8191345268403510935620) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286739) (lf 3473719) (lf 8707908146763358076998) (lf 286739)) (node (lf 128105521160329) (lf 1117018065000661092) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893165199) (lf 1112479277041090568) (lf 13893165199) (lf 13893165199)) (node (lf 16846282987) (lf 103363488743436) (lf 16846282987) (lf 16846282987))) (node (node (lf 92919001325701) (lf 3342701) (lf 92919001325701) (lf 92919001325701)) (node (lf 466967) (lf 1080966175619760156) (lf 466967) (lf 466967)) (node (lf 1794139) (lf 936847138313863182) (lf 1794139) (lf 1794139)) (node (lf 2007267) (lf 127552879132686) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 131951865454620) (lf 1269787) (lf 1269787)) (node (lf 139100906021037) (lf 9371810772940340330536) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510338141) (lf 1044942877702815812) (lf 6510338141) (lf 6510338141)) (node (lf 17114816731) (lf 108862657576996) (lf 17114816731) (lf 17114816731))) (node (node (lf 1843357) (lf 1135002772938129454) (lf 1843357) (lf 1843357)) (node (lf 1630279) (lf 131954818531374) (lf 1630279) (lf 1630279)) (node (lf 61029808365639) (lf 127552476479496) (lf 61029808365639) (lf 61029808365639)) (node (lf 16175079617) (lf 7231970443788607258660) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 1335443) (lf 3227973) (lf 8707908158857985982556) (lf 1335443)) (node (lf 129754989961380) (lf 1008900884732313624) (lf 129754989961380) (lf 129754989961380)) (node (lf 16175079633) (lf 1071955126732570632) (lf 16175079633) (lf 16175079633)) (node (lf 139104127590573) (lf 6936714439023520940044) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11611119757) (lf 3473785) (lf 11611119757) (lf 11611119757)) (node (lf 2023591) (lf 1080989265364287516) (lf 2023591) (lf 2023591)) (node (lf 16846119067) (lf 13959299123) (lf 16846119067) (lf 16846119067)) (node (lf 8121131109) (lf 8191093037137563779086) (lf 8121131109) (lf 8121131109))) (node (node (lf 8043618172539877081226) (lf 878297596123529256) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362592287) (lf 9150548923247225389096) (lf 4362592287) (lf 4362592287)) (node (lf 15772459235) (lf 1062963868517138483) (lf 15772459235) (lf 15772459235)) (node (lf 16980599005) (lf 114362363281476) (lf 16980599005) (lf 16980599005))) (node (node (lf 10773132748219717271556) (lf 1135009370007896122) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128106595147973) (lf 131954818678848) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 8117306057544056471560) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227913) (lf 8560226089090658467876) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221798021) (lf 3211601) (lf 13221798021) (lf 13221798021)) (node (lf 104465350049934) (lf 7895918118056491204636) (lf 104465350049934) (lf 104465350049934)) (node (lf 134705007206597) (lf 891811141905858572) (lf 134705007206597) (lf 134705007206597)) (node (lf 140203907735783) (lf 8560172032700990390284) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1712271) (lf 702645114081869848) (lf 1712271) (lf 1712271)) (node (lf 12416524441) (lf 1008900885806055464) (lf 12416524441) (lf 12416524441)) (node (lf 121510733455517) (lf 936847139119169562) (lf 121510733455517) (lf 121510733455517)) (node (lf 16443547829) (lf 7674737325460087685134) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832607389) (lf 1116999921246863400) (lf 14832607389) (lf 14832607389)) (node (lf 9371810785588751483038) (lf 1008901985586118702) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 64328477483077) (lf 1071986465699643500) (lf 64328477483077) (lf 64328477483077)) (node (lf 2089087) (lf 130855843250256) (lf 2089087) (lf 2089087))) (node (node (lf 6641602578041397330052) (lf 16107765899) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 745551) (lf 1117018065336205412) (lf 745551) (lf 745551)) (node (lf 132506789404841) (lf 8117459179931387346952) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162395) (lf 8560280145480326545468) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (node (lf 417811) (lf 810742501396086812) (lf 417811) (lf 417811)) (node (lf 1108003719927611542) (lf 1071955127001006092) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16175194349) (lf 8707854071681992327180) (lf 16175194349) (lf 16175194349))) (node (node (lf 10671562903) (lf 1135014318682636312) (lf 10671562903) (lf 10671562903)) (node (lf 1548349) (lf 1080962877890134056) (lf 1548349) (lf 1548349)) (node (lf 105785658228184424664186958) (lf 1044938479656304700) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 136905641238713) (lf 8707863079980758712334) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12819095695) (lf 16107536523) (lf 12819095695) (lf 12819095695)) (node (lf 1728707) (lf 117661167353942) (lf 1728707) (lf 1728707)) (node (lf 130307766132901) (lf 6051171642093026263048) (lf 130307766132901) (lf 130307766132901)) (node (lf 17114833089) (lf 7674728324857902694426) (lf 17114833089) (lf 17114833089))) (node (node (lf 8486285992611741450374) (lf 1144030866671910996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 1080989269927690336) (lf 1695823) (lf 1695823)) (node (lf 9150666052579047833768) (lf 8781650052977196253192) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3244331) (lf 8707863109667572662340) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 8560280156475442823248) (lf 1106053)) (node (lf 8560118005452542083208) (lf 1117019164512288870) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8781650092566125265038) (lf 882780301741817864) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1639378441399517284) (lf 120955675049996) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 110512261243017) (lf 3309935) (lf 110512261243017) (lf 110512261243017)) (node (lf 1515699) (lf 9298023790048298139676) (lf 1515699) (lf 1515699)) (node (lf 6376087635) (lf 1044933529370951694) (lf 6376087635) (lf 6376087635)) (node (lf 2023651) (lf 7231817309306648477710) (lf 2023651) (lf 2023651))) (node (node (lf 10404224882845128286226) (lf 1134992877333479452) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103915996946589) (lf 1035937876733116456) (lf 103915996946589) (lf 103915996946589)) (node (lf 123710025212113) (lf 936857586157355078) (lf 123710025212113) (lf 123710025212113)) (node (lf 9372081034554964132026) (lf 127554355527716) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1008911880251736216) (lf 954870335466537012) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 12027736550504384708614) (lf 1080987067548958766) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 108203214782563297027211302) (lf 6936669400828223897608) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 1144052859925168320) (lf 7674728330355460833316) (lf 1144052859925168320) (lf 1144052859925168320)))) (node (node (node (lf 1089541) (lf 3211591) (lf 8781695136252470034526) (lf 1089541)) (node (lf 1433647) (lf 1008916277895102488) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 1112467182681440268) (lf 14430150867) (lf 14430150867)) (node (lf 1135037413930598572) (lf 8117306059743079727116) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1215997190170861574) (lf 3375485) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 3825639449) (lf 1144046257217454108) (lf 3825639449) (lf 3825639449)) (node (lf 68725718605909) (lf 14765416540) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389566517) (lf 7231970431693979353102) (lf 8389566517) (lf 8389566517))) (node (node (lf 51131384569883) (lf 109964250382376) (lf 51131384569883) (lf 51131384569883)) (node (lf 8523341871) (lf 9298167911833444024360) (lf 8523341871) (lf 8523341871)) (node (lf 15772442787) (lf 1071971072536854608) (lf 15772442787) (lf 15772442787)) (node (lf 139105067049149) (lf 129755526299716) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 99517413499043) (lf 1035935129564659776) (lf 99517413499043) (lf 99517413499043)) (node (lf 128106595147913) (lf 131955624050772) (lf 128106595147913) (lf 128106595147913)) (node (lf 57731273498665) (lf 7305757404690416893960) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195149) (lf 8707854084876131860516) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1543577607) (lf 3342673) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664227982) (lf 774711505353768988) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134154714497220) (lf 936825696293617676) (lf 134154714497220) (lf 134154714497220)) (node (lf 131407411994799) (lf 8117459182130410602508) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1712265) (lf 878307490654584856) (lf 1712265) (lf 1712265)) (node (lf 1531963) (lf 6641611585233067819048) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520916) (lf 891802890870874148) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 974951) (lf 8707754993589701623822) (lf 974951) (lf 974951))) (node (node (lf 34636696870927) (lf 95669055479854) (lf 34636696870927) (lf 34636696870927)) (node (lf 1441187619047702584) (lf 109963243782196) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 59930162274341) (lf 5682227753418909384712) (lf 59930162274341) (lf 59930162274341)) (node (lf 14093884494345342271550) (lf 130856648556636) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 8412526040113556504708) (lf 138551888470140) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 876635) (lf 1144040762612105318) (lf 876635) (lf 876635)) (node (lf 132506789388489) (lf 8781541966586139164680) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375389) (lf 8560181070686570725444) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3457381) (lf 13356032135) (lf 13356032135)) (node (lf 1466515) (lf 954857689472204828) (lf 1466515) (lf 1466515)) (node (lf 8120885333) (lf 806234502782550030) (lf 8120885333) (lf 8120885333)) (node (lf 16175194321) (lf 8781650055176219508748) (lf 16175194321) (lf 16175194321))) (node (node (lf 14429642899) (lf 837755301926486044) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504349) (lf 7084387486198430908456) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025162911) (lf 891820486345408580) (lf 123710025162911) (lf 123710025162911)) (node (lf 8523849851) (lf 8781713106670514438158) (lf 8523849851) (lf 8523849851))) (node (node (lf 122606218043535) (lf 139651064365182) (lf 122606218043535) (lf 122606218043535)) (node (lf 1459212463387459588) (lf 139651399909502) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 134706081079493) (lf 8117206978352254140424) (lf 134706081079493) (lf 134706081079493)) (node (lf 17114734817) (lf 8781532969282489057306) (lf 17114734817) (lf 17114734817))) (node (node (lf 3825541157) (lf 131955758227542) (lf 3825541157) (lf 3825541157)) (node (lf 5436465167) (lf 98417297514532) (lf 5436465167) (lf 5436465167)) (node (lf 7315742819) (lf 5682236762817187397644) (lf 7315742819) (lf 7315742819)) (node (lf 3211569) (lf 8117504250012521594950) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 8707863116264642429008) (lf 1597573)) (node (lf 163834346455074) (lf 138554572824700) (lf 163834346455074) (lf 163834346455074)) (node (lf 22549241934) (lf 936847137911209992) (lf 22549241934) (lf 22549241934)) (node (lf 139104396091627) (lf 130851279847436) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1269899) (lf 3391859) (lf 1269899) (lf 1269899)) (node (lf 2023609) (lf 1117002669220626460) (lf 2023609) (lf 2023609)) (node (lf 14967087323) (lf 11006271524) (lf 14967087323) (lf 14967087323)) (node (lf 2056403) (lf 8191048001141289992206) (lf 2056403) (lf 2056403))) (node (node (lf 10404369013426501148690) (lf 109964250300446) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 7084401006900703232156) (lf 1144024267790204968) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101321425) (lf 1112516664597741638) (lf 15101321425) (lf 15101321425)) (node (lf 68727329366109) (lf 108864268189756) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 811043) (lf 131954483036212) (lf 811043) (lf 811043)) (node (lf 127007083520135) (lf 131954818580532) (lf 127007083520135) (lf 127007083520135)) (node (lf 131407277777063) (lf 8191047997842755108872) (lf 131407277777063) (lf 131407277777063)) (node (lf 3252619) (lf 8781532974780047196196) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 2483134469) (lf 2483134469)) (node (lf 909359) (lf 7896161310237346398232) (lf 909359) (lf 909359)) (node (lf 14430134419) (lf 16577036300) (lf 14430134419) (lf 14430134419)) (node (lf 69826438291503) (lf 7231970430594467725324) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11745222791) (lf 3539325) (lf 11745222791) (lf 11745222791)) (node (lf 8120705081) (lf 131954818400286) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057693) (lf 15570231400) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980582645) (lf 8781496933888400261134) (lf 16980582645) (lf 16980582645))) (node (node (lf 10478164998020038606860) (lf 963877533915988008) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575583) (lf 1080990365681238056) (lf 12953575583) (lf 12953575583)) (node (lf 57731139264581) (lf 999920071542030428) (lf 57731139264581) (lf 57731139264581)) (node (lf 16980484317) (lf 122059079008326) (lf 16980484317) (lf 16980484317))) (node (node (lf 95119098552453) (lf 1116999922857476160) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107132035209) (lf 131955758268502) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621361843598311464) (lf 7305793433487435923464) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3326221) (lf 8781713118765142343716) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617368583) (lf 3178845) (lf 2617368583) (lf 2617368583)) (node (lf 20401471528) (lf 7084306414808068325404) (lf 20401471528) (lf 20401471528)) (node (lf 6376054867) (lf 999897532962947084) (lf 6376054867) (lf 6376054867)) (node (lf 140203773255855) (lf 8781541968785162420236) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14161240211) (lf 963877532842246168) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 8264925063722461151272) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232471708) (lf 936847139790258212) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2023655) (lf 8560226076996030562318) (lf 2023655) (lf 2023655))) (node (node (lf 10551816850382935736334) (lf 107214867365946) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581241) (lf 109963646435386) (lf 1581241) (lf 1581241)) (node (lf 130307766132963) (lf 7674476113383164837896) (lf 130307766132963) (lf 130307766132963)) (node (lf 17114718399) (lf 129757942218856) (lf 17114718399) (lf 17114718399))) (node (node (lf 6912598055) (lf 1008922877850550356) (lf 6912598055) (lf 6912598055)) (node (lf 1925327) (lf 1144050658216755320) (lf 1925327) (lf 1925327)) (node (lf 128108474212521) (lf 8707800026287440527368) (lf 128108474212521) (lf 128108474212521)) (node (lf 3440927) (lf 8191291225207982391364) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1188963496369373188) (lf 3539303) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 103916265447589) (lf 1080959578549895196) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120885273) (lf 846754803257671694) (lf 8120885273) (lf 8120885273)) (node (lf 16175145169) (lf 84671925010446) (lf 16175145169) (lf 16175145169))) (node (node (lf 7895918115861830975622) (lf 109964250284060) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723839311925) (lf 1080966176425066536) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699579551) (lf 936856482619195460) (lf 140202699579551) (lf 140202699579551)) (node (lf 8523833435) (lf 108861986488346) (lf 8523833435) (lf 8523833435))) (node (node (lf 12953313437) (lf 109964250431534) (lf 12953313437) (lf 12953313437)) (node (lf 117111478853765) (lf 131955758039126) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074085041039229124) (lf 84671522357256) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 16980582625) (lf 8707755000186771390490) (lf 16980582625) (lf 16980582625))) (node (node (lf 3825541129) (lf 131956428505155) (lf 3825541129) (lf 3825541129)) (node (lf 7449862223) (lf 1112466082901360648) (lf 7449862223) (lf 7449862223)) (node (lf 8255299691) (lf 7674485122781442850828) (lf 8255299691) (lf 8255299691)) (node (lf 3375413) (lf 8781587036667273412678) (lf 3375413) (lf 3375413)))))))
set_option maxRecDepth 524288 in
private def p37196 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfd41f983ef07a20f3c8b78ed91dae3b4c75c91750eba186c768888b112a218c290850709563a6409b8515098d45e629d838ca2df3c7c1fa83f307de0f44065916f1baa45e46e7914b019235728b7c3f322de402c8b880c91cb145be1fa83f323021484064916ea313129c8c2c6e108dd45be04e83f507de45bc8bf88b50eba1eb4283850507c60f9c25586e1230a39747bf8039014a1ef443687f1230f460c062866700a619cc0408201201d461604e83ef07a20f3c30d9171110a22244458e571c4622cc4528895026e1fac4178863099211148c180c50cce19ac00b80710ce6396c867909b071a391a8c1c3d1046e45f28c0c3ef019245fc8ba900b22e239628bfd01322e2397a8bec2d9044145ee24f8506a2f337446eb9175893e1d748ba5177893e45d628c8506a2e70dac0268575071145c601c9162860b0c1413c8233039d45be065916aa2db1efc40f8857084945ae3db888707a2186c6ea8e5d22d300e40525167884a09948b2d13510a9458e1e8914ca2c31b8436e850aa2bf1b8436e8500a2bb0a8c35285aa9107220c1bc40a381461ed43db88b3116a1f3c3d6811900120202377c6ef0d511f4e01c808088b722543e940e982360474074845b02c1456e3ae8506a2b3012404c47318e621cf4354515780da0ec41d35155849e19aa8a9c1fb2149454651e848717bd453e8868356a29b450c052514b8e4204e430d9149a0ae029a8a3c35b06be0aca8a2c27704ea00d28a1d0570c352236436888d0c354506898904aa27f14547355137807244da89ec59d22770ebc1d351398f3619543ca51378402428a89ac86d0ff544ce0b88502a26305ac0b782b2a25f077481f512d90da2232284c04f0715141628483dd0a09194e1ef83e70a05192e329864b07d944ae07b846ca2530b4410c512784e20b1c1435125813e0b9613982e48f831f0445987aaa2470a7414c817aa243146c26d511f814a1edc45a87ad00fd212e42583d8a23b20b4427511b808244660528813883a1f5e3df881f10ad0b961a282e4827b204c46187d70279445e0409115914a1eba86fc44509ad230686f88c0a2271f0c888c8b5110d4336866827c85bf09ac08882dea21f09ac16f510d9042442e46188c0a213075411851078936056408c51058f8620b645a882ca2072c9c1bc51018d86430287fd05d0f6943de1b1804121ee028a87ec0fb21f710dc23750f986c6029487bc37721eb1efc40f8832a1e720e445287c4a1e3219c459884c904f209c41488be900722b440150ef9186204a876c349049d43ae09a8efca1d3173c871c1e30b59200619e90e28f471e8c400827ca1cf157c35450e5a1aa09f2871c1e1049d1f7e1a5866488b70a5422d87de900f04e479347a78f4e201a13ec26904f94386138831505861b2c14350df9186229a86ec825115722b4455428b84e20a2a86dc65504a5227604f82731139436613882c3050d435e31581d4a1ab432c45450d39df604d479150d18f4e209a44ec33b05c921f644d887c8f531ea444e8688a19f14b42d650cd9046432e45d880090131ea4404829490f3230c43c50c98d420aca863c6cf05111f3607f82b28f4b1e943e6504f84e6413a862c2730dba1c44354428584e20a12144c2710511413e388904e84ab17ec30d425384a60a9c12a4a3381da0432516ca33090228b2861c0f3021907be0d081eea18310dc22b50bf894a04a2141c2710505297e52f8ae905ee2bda85ec2730e160baa85dc6e101e610dc23650b98db61b0452150b784e60b92857c6db215d2506364874c927325044a58481127141ae14a906b10412c8636d8b20a16b1b7c0f385350b551626346869f08a9160e2c1868f0b1142ce2248e8aa1631cfc3cd84d7215f0b4436186f2a15b1b342bf50ab859e0862441c8310b7a1e863d08882965f426484d8b279112292e452882e948f01341c4445b915a20321d3c36d074d114e229869108b5086e3ae851d0cce0f9c2804215842a0a6c10d4a4385a21bca520ca411486291c23a8a4a96430b4c3794a45948a2cbc59a8475164d29165228b2b08ee2c8a522c47b09022c82520ca3f148a11dc5204a3f88f6120451f50a98a3e1422853c1eb0a5a16aa852c03f21470294850c25f213f1edc45a87f6a13b22cc3f5509b86c6152c01e83788f3f02943dc879f105e0de284cc54b0c31425e3dd9095912a218a849c3630aae010c1bc509188721aa2847c03b03fa0202846c7a10fe1422e019802b0812422630383eca10f20c43f3c86d0fcd421625386a88fdb22d43f6508380c2420612380baa0ff02ec82cd0590fd941f625583eca0ab00fc82a80a4a0f7010c83cc1f920ef016c04050758c0208fc10f5073808607ec2a881b0a0e322ec44f4835916620d2837c7e3116a1eb2836c5fb0c3141ae4618808a0d31fac45987b4a0cf018405d506581760f4410f50638f6a418645987c0a0bf0424159505d91661f3a82dc7d120b322d43e15057911a21b43de505583621ee43f2c8a50fc90a4e2a68618851f0a3c14983568d6b12ec35a8726a0a7104433450518dbe078c159504f868e0bb2826c3470e220ba2825c415018941260da81c50069025e16780f308de4104086840b00da025c1d350478dba19745fac1eb0b612d065fa85b7168141160f185aaa08702bc11a504181e611b281fc52b0b2540f60d981bf0069) (ReplayFast.packedGroup 6 0x202a0ecc20b056507460ec801d03a1427e21c84b0a09b1284354501580821e7a69ad16f07f20fec810420f841e0aca408c295105220423e8c8b50fa134be023820d03b11ebe11981d8870f0dac1c341618f5e0ff40b08d2f1d0534ce100808299db1eb43dbc8b50f6d2ade6758ced0565294e0e08214910f0dbc1f647fd86d6013c1c4446f8072471a0b0c7af07fa0fe46978e8d023603540b043cd84e641320b0c3ef0f5e0ff408d8d2f02c20fec7498a5301ae147c3ae867708de0d440c2915b21520f9c255845d2356198411b858b079a381c0998ea2879b0ff41e883cd04c21fdc3fe88b5103e221c41f861b072e1c8402d8d7694a704c428f849f22ea46bc26c4161823603540b04a27893e13620b0c7af07fa0fec08d8d2f1d260fe41f7867702c205f48d247e1890613220b0c6770eba147c8d1818d03222adc5298a270daa0ce407287570fc20582697c0cf023534a6390861a919700e410080a5213e0992051c0390145218e14c810c905f0a64128481d8a76075240dc75f049a199a174c273068a0ba23e7c92b12c609644ac446f8cee1d7423786db0f3111be33b875d23461e5c3cc86bf0e9a1a7c254846f0a010c1613982e882371ebc8e287af07fa0fc474480c90f5e0fe41f8830502aa05c40b28f831cc604cc1e780a70f6a22cc3e782d902350c163d791bf07f20fc418291cf0ff7385409c8f468fe3207c3fe430581961ebc1f891bf07f20f441828d5f1bb6377c8e6914b1bb10c1641787af07e20fe44318305202a398c80f872122e10c163d7882f10c60fc48df809d07de1fc46988d351cce029c3de886d0ff620741308265046e07c40fc80c51f62005c012807100de0c148a391d28fe31ebc417886307e246fc04e83ef07a2206c1f883ef07a20f3c3908e61014e46b43de87b5095621b44598f8123861fc43e78881823a003c111486387e246fc04e83f907de218c7318d251a52407c8b880a70e321ef443685270ff6098413282370402031480e807100de19cc8a387970ebe464a431d1cd237d206e8b8861b110e222c45a88950fee206c1308265046e07c40fc80c5230238d2417c0cb0f5e0fc48df83d123a220bc6af8dd92296377a417c7af237e0fc48e883f907a2232c3d791bf07e20fbc8e8835306aa0d441fe83f9079e474c4178d2f1a66399c01c91ad014e12ac3da87b71f0e22cc45a82d90f9e1eb407481f320ed20be3d783f107de0f441e7861b110e222444588b5114a22543d68881105e218c8b88e6109921114290875d235a0f8c25491790e9a1b1c35f87990ce63994100909b20ee392401b838ca2f31e5c3ca86730dc63994100909b20ee1704724803722f1474e1f8871923aa1c8473380390a421d7405387970f6e19cc45a91d3204547561f88e61007214843ae80a70f2e1edc33988b5202e474e3d691c6a3a30fe41f891cf9e9247361f79174a39710dc35451c98a7617028e3c20120ed47161f88f20913f227c34451c385b23e028e0c02503a5232e80a8e632296407a3f0c8cb10de1f828dfc3fb07e23d3a8dec0410a961e7a8ddc4c52373218442747af8f5e3c7a8dbc887116a213a8c3c797232e199a6b9c041171345b405247af971235cc8c38f42810b22943d78083810a000404151b580a602028d9c3b91dad45fe22490f6a20742642a591029ae735cc8bf8f3f08023a1a8cac36b232a135a8d8c44f089a3dea8cac44f089a43ea6b9cd73171245fc38c8517093e135c1f7919522ea46be3ae850121fb1b8487e51a78cea10c2237c0fb08dd465674384031e8946360f08250a2ff033c6b942e784e60b9a76bc67f086135ce79d8d7317120fdc8bf80c91dad461e3908f3ca2ff0fcc1fb8d7317121c640a6912101923b4a890c49f224143ee7bd83eca0271b8487d4f7b8c1e18343544d7397120fbc1e8918d232a469c1fb83f507e63b5c809809d1ae605c43ae91ad01960f9c255917f007202943de87b710da22d43f887ad1ef6452c8c38f7e9ef702741f78f7b2306031433380530ce645ac8014d7387a235ca8d6c17122b5469e7fe87211fed3b5e76b87211da1465672e87211cad46368ca918d1e75465679d83f71d0e0fd41f7817122ea3d128c9d14705661bc43cd516fa01a3ffc1ff8ff8a01b0fd41f9900c97133c7c8b780d5171145be8b78f3aa2d70804040515b8a42456a3b2c7650a0d35ce805914b20012e268b791951e76035c8b588b50fee2e246b98260a2ff0f446ae8dd52296373a6b9c23d1ae52e268b791951e76035c6b98b890802464c28f840322fe0fbc1a882f30cee468c0b98169046642dc5b14b89a2de3cec06b8b89234d46ae33b91a98eba199a8d3d16f232a3cec6b9840322fe19dc8d2c23314f52e268b78f3b01ae06340be8b88a34719dc3ae917523461e5a5c4d16f232a3cec6b984012326147c201917f07de08cc33b875d22ea2e248d1c5070f321c2435f874c9ae73b5c6fe91711ae5468636486a8a33f1c2c173519d86e21aa28cdcb0305e22bca8bec3d122f9466684e8884a32b03248b780cb019e46528cbc23706a209828cacffd1caa45c46e6501387a2404c72f914b200d464e8058e5922e237428bfd17f1bad464640f87bea2df45bc8c7c3f71d0d45be8b783f302e23cfa8c6c3f31e7d462e3fb82608fd71fac45987f490c322d44305181802e0094182516f87ee)) (q (ReplayFast.packedGroup 6 0x4b0694e80a8a25f103489752bf847a066c83252bd85b60b7483852bb8b3a17b295cc229009602ca95bd0730fce20c491552b58f820202959c60723854ac612392a8a55f15b48e2529ba536419a951c46125454ab623092ab8b1a2ef2954c40102b202f2953c52709b54a962c583aaa5470fec2c68390a54301042a8929f814a4a7687a8378a5371f0c3db80a4a533182c30486a8a52f078494852958da20a12949c63507da1c6424784c8a523073c0e98579050d4a3e1ca82370b161992946c461072547ee300819b23f54a2e3009169251346444255287a09a1aa430583eca50b1804420528386d60fb2940c73f0c6d473e20091cea4ff181c8ebc40d0cda475a92ec40124b949f60d1859b0a7149ee01781d2a4f315ec3fe527783f2497e92f90a8a4eb0b241435273872a43cc83352718c0a0882937c1f919db45a467687d2a4db002c82a526b82ca0312934c5650aee0df482684dd24cf188c1f65265895a1aa22adc87b10ba156a443c7450e66413444386a8a4c70d0c44d5261a4be11ba8d0c4392341497e6769168a4bb056405c525b8f6e02a292cc7390d51495e39f8630947f1ef43da908d20c228fa92ac3b10af64712929c03f033602a4834d06920e9494691e87c30f6e029a927c2c50da20a1a926c7670f2d468638491a0a4971ed4054524988f20e5a923c04f0af60e32922c79b0f32490e3828766a48305f40624347868e1c443b350e78ad6439a91fc52d0b55211e2ad8877108d48f611e9066a47721f414a5239846e097a91bc719099148d621b846ca403100c90052338c0e19b43195231840202048e38376a0bf1b44893410b8216417a917c46901fd485e2489216a45b4644054522b8aa20de2914c5770c6e1b241c65227906a1eaa05bc00b016d47fe33988ad0eba47fa912c75d0a010ba638a82e881f303d407c8034a447418405c5221891e136490fc44506ed48760cd821ea43716741d152198a9a16f290bc50f098941f6208907ca42b0e1c909c6cd0b0148460368034a41f0f9c456520d847a48343e180baa41b1fb42fd823d1082004c10f520b8f5620d41c95209847a41fc8d65207a406087a902c445070d480e3f9884aa403015484051ff87ce19828e8c1a323a147f6439887aa3f7092410f51f9857a47aa8fbc7b5014d0e6633585050b1611741cc51f5881e01cc11b80c4a3e711241bb51f1834200d28f7c5690afa1aa28f6c4ab115947ae8358356a3d31b042e2852d0b01479e8688688a3cb1d743cb51e3a0ba125408e8011101947862c68394a3bf00e405451dd80820dda8edc4612019476620691d78b3a19928eac0550171474e20683a4a3a3158c2cc8538a39f015405d51cd881e01cc06251bd814a000405d51ad8bf646ae11e8220a33f1c441a382e6a2eb091c833515b82b2441c00480b8a28317d41238644a27b146c24f84110a0d44be2ce83a6a07f01cc437500d80c20e4a69ac0550f6a418405d4a3f8176230e005821e91070d8c44148bb813a450204bc437012d22e61f8841e916b0d8c8de421b8822086a3cfc3630f3d206e20a881a916710448d548ad8822456a452c41523591d96208876491471b5c89748a18da2115a44fc487147d1ba636b903e8b2b1b5c2ca45978dae165a2c9c6d70b250dde1b1837686f70d8c1bd437586c60dd21bcc36306f11b4e36986e88eab1b543aa47578daa1d5a3a9c6d50ea50e661b2839887230d941c8439786ca0e5a1cac365072909ee2da8bd884d309a413d439386ca0e4a44dc273233d224669a887587e24032437c40d227920a62089174903320a440c480b915a202a40fc8ad10e91fce40f87f28fd3207c3f447c9903e1f22420c8b510811f8e45a87e28fb721bc3ed4877913621da439c8bb113d219e45d88b890bb22ec43947d991761f623eec8c30fb9216e452885c9073229441c484591662112406c8b310190056459801490b322cc44848499166219a344c8a30d11211e4508688886b216c21a484590b210d21ecc84707b1210e42283d89083210c1ec480f90920f62406c84107b10a5640782949017203414a479d90160a5200ac79d0029419e1fe9066a38b01241c450e38dbe438a874c6df21d144ae21f912a8a130dac28450cf8dbe433a85fc09f217d290e36d8a42a14f1b7c853412b813e04aa093c09f024d04b604f812c825f027c09743ab86da0eaa1d1c36d0745412e04e904a818b027406242ed84e60bb2175c27305d51d9e36e87668253027c094444386de110a059c09b01651bce36d86f281c309dc070428784e20a1a2d6c6df0b592fd636f8bf48b631b7c2d845a98dbe16a2822c6df208916ae36f85aa8b5f1b7c2d743a986da0ea21d2c36d074914e61b88538870b0dac1c2438d86d60e321c5c36b07150e261b58388834f09d40d350418dc24102235c6e108d511ce370847288db1b8423644718dc211c28aec36b23891a6e34d915ca173177485c4a4786d6291a44ac44509b121ae44a886aa38f20b43d651c5809e113c2be838ca38710341f6504d8946413244bc3dd09b121b64368896a37f15842b886a8a35f0dac1e48388a267104c24f851b22651e7e02085570f3d01ae034806b0565468e2fa8644a327104424f851b0a0546065938618a2f311e403f47b3903e1eca3dfc7bf103e215c20f516f8e42131a854c05b0fa541c614a868920e2) (q (ReplayFast.packedGroup 6 0x107aa13c02f03a95096024838ca8470ff48065421848e097aa0fc3f70839021604287b8a3ab05648ea4eb1a83e3a9c758854b1d65507ea0f85510aae3bcaa0fcecb0a9a3b22a0ec15101654cbe8c2932f08d9506e236889e96ab47bc5a9c04f071929ce5a98b5514de0bc45394b5596a60bcc17b8b54a4470154911808096b709c4a0d941d16b60bec5374b5d8b3a1994127807308da0eaa5a9ca7116a60bf45ae541da8360be417b8a7ca83709cc1388b6516a60c0c538540b84e609c4a054b6b829e0c92078c0f116d62d6c1788b6481e303c45ae82f916a903c617a82ff16a503b607880ed0069506601e807ea82f0104052541587ee02eaa09cc7700aa3032a08d39f1801503e01e803b19a950360a7874309bd502e0a7835d0e860c8aa04c1fb16754e8e64c8c8f18024e8c6415407909a107a8add05d20c210048ad54058a960de2a01c66f273950060fd81f91b1d496e2af904c94834aa452087c30006496a9ffc05500c23572960c04125814ff6030939e978f03dc01a4bc187ce0f7433985990cc92eee2d183aa94771b7c36e866a946f1b4414446878e761b3426f4337a2161b5419b93b10d0e202251aca35177628dc23d8a3a977711fc23e8bc6946b2eec51a848717814fee0568235008e03629fcc51308470fcc21153f787ee107a9fad11d083d4fce10081fb1b654fc61f393ef8cde18c2984c6b126111e9e3d388be956316e455850f9808243e29f6c3e707ba4fae36f86dd0cc14d1e01d923180aa0202883c133014d416e03a83a697db00f49184be784c2046c89a934697cb17443794be38a96153466a4a41a552416c883489f9482227c5f1847d08f22f9a5f1cbe509062fb244fc485113e11fc5f153e98b8e433a9f3c06b01314f9658c8bcd0b762f629f1c4090cee10c29f0c5f507ea20329efd35f08414f760aa8502a7b704d424a8118a7b3425c26253d7909e107a9eac49107e621029e9c7b90f6e292c4278377083a111428684dea7a301841ca53cf8a2a107205bc23d04c21fdc3fa87ed20c202dc9854217859e085a8a1d143015142fe0a390bea79b12ac0b48502a7970b6442587f304414f262fd8222a78f016c1c953c58a2a112420e93c3a23a0dda9e0c04101514efe3098230a77b179c52153bb8ca24ee60f585aaa76f12ac09553b5806a45140f282b2a7671c1c38483eca7630cdc3a953af847e08829d6c3b700da44ba9d5c14d09b14ea685c90af07154e9e3cc87970d7e290a9a2c03f0a9a4d1280ac36320292f56380910e979f1bdc3a94bcb86620d5a58dc32f06ad2c5e5e58b1b162e16d458a4bcb979e16ec2dc8bca979f2f542db8bcea74b0fcc20d90f109dd4e8e84d8b2f14964e861e88851083d4e7e1fb841f26c202ea9cec6070c694e6e33d8430a733127c20883eca35f013c8d75397807e02929cac3d10c314e4e1fa841ea723153482a50538eba414a2dec5bd0f4220f29c7c34d0ecd4e3638c84d6a7172034442861aa71306740ef821ea5934b24094534f893e4d3a9c3c3e70c654e160a39383894a13629c0c3e709b14dfe28c9224a6fb0ad4838522588224892911d2230f554dee3f687b70bf6210405380a5022a0014111537987b24dde84a84c2a6eb1b6c2f553738ada48ca97bd21709224bda9b8c73f0a4e136c1f38630a6df1a8c308536d809e15d41c653658f6e4d94427841ca6d7135c9b4c60b0c12113c9b3c44d0d514d9602d87b50f7220d488a807f08fa0e4a9b1d22310994d863e48856a6bf2034426535d8bf6153430c93530fd31fa4447535b909a106a962c03b258a22e49acc7b310ad4d5e3ae8504a6774cec1ca53558e7e135a8d7c57b235d4d4e0cd81b0a6a320e4428534f8826140a9a6c5fb0c3246dc45c534ba22218629a4d12d268f215420f53458c32415c052534380724d0645c933f8fae029299ec49510814cee2db9076a673097c05e9337a0c21fd299ac36d0a6214b401a83a9074e102c8955333847a418484e90812663002c985530f86da4c3a997c40b074d440e1b19102a65b418498b51f3807a47ca995c82d06ed4ca63038666a62b1b3c98a47e786f220c441987e70f6606c4993c00b01014c961d79172a6470f2452343058e160c12837d06f03614c8623084f0a56f010c95b5087a10e06c2942c3fb25094c7e3d98080a63b12a425392faa63717ec30c9319a25a203a1bdc0430aae0dea98bc06107fa02e2421c83910854c560e48284a62717ec42052af877a4aba988c75d0cc14c3e20690faa61b091c05e530b8bf6087a963c12d258e04a2840c40321014c2615c86d2a60f0ab4128530589b6136436487070d5141fe83f91faa607219c3925301886e115297fc5890c214bf625784ad25f715942bb86a8a5f31c6c43952f7a12a0f6297ad111041d4bce321886d0f8d4bc623a8392a5df15d40ea52ed83ce14d40d352eb8aae083a974c0fb08e1083e2fa8618840f081c10752e78d8e1602972c5fb21314b8e1ff880ca5c3066483a417782ee05e415952df887e461296ec259159d4b6e02d920b87f2118490552d9893e135a96bc7ad0f6e477a0ddc1bb00694b5688788190d114b4e300821ea5a301bc03882b2a3c30fec8f052cfa0b202f2959c36d25654b3603b82b2a0c702e483180a8a597181c83ec09f20f94b2626e812d258f0d1444d52c583fa41da961c0410a96) (ReplayFast.packedGroup 6 0x435498451f186da01dc8f8528d87f24a3232fc6590cbe0fb2392c6f70e4a2f2aa72c6fd0e4d538e35785bb29c30b0436954c5866a5312a6fc0fb02f5537636193bc904f1adc13e4725904e1c92a6dc09f216e0bac14c868d0de553663588268a9af0b0ca6ac6cb0509534e0a794caa9a31bf488754cf8dee1d524d7c34305d926961a18666932326444d2491d82b224724c8c99105fe26ba08ed09d20ba088410e83d7001e0472a66c72710ce22a2967c403259e47eaa46c403291951c628d8196a1ff1254a3890ff014d532e3a184daa9931c043aa52d78072015496b8080a98f1b4486054c58e0213a43aa512f876644baa61c6c52985202e02e805f1015530e16486f2940f0b24362828488b70ff422d49eb93d6281c26089dc80fb445403e54c18e9618d24f5d4c1097a12fc4f554c1920212ec48b54bf86da0dbca15439d81fa0e7480954bd8d862c82a5dc1eb04ad52e63b081730a0d52de87991e0a96b0aa423654b383c6084aa58d16504c14c862489320a95f097c15d8260a95b0544a4954ab8272029aa54c19b20e951ee1fb8055040251eaa53c2050b4207baa52c0a529471edc42793928e931d24354549d893e101ca4e54a183f2097aa19c0572865527e0398034a93b145c2835497a402091ca4b5407a8de4184a0351d588024752a4dc23d293351bca4bd33704bd524e0259492a92b08f412f5493844a02ca9d7c601275d51f69ac84248f47016ca3e88b885070b1c14146bb8d761e8aa48c1a70069521e300819b0c86521c10f548da91a02ea8f1c2d90c02478aa47d1b9098d470600b91c0a91b1f1c4368644a917009485a83a6a9130fec0ff54878fe62262a42c405076a520e03683a6a90314b42d4547f87ee015420f947da6b20202a3dc41f26b21f4aa3cc8b926b242a283bc05b20ee489c8f050a1848e1f5685080a687a70f4c00883d528ee0b643ea908d044551de16c81370239058e06d8163025151d61628282a8e7080c0d081cea8e304d408c5097a12e029aa37c23d017551b62bc85670d5151ae0c380c488471444211546987ea0fcc7f8546780920e2aa32c3cb080a0f1aa31c1dd28c11d5e19c8756a8c314ac2ca545f882a01cc2d183a6a67700f4427884d10a220b441a911526760de2a2ec3f50841516e0c792b89ebb0ff47ae544d8bf62cbaa02c5f50bfe211a463c8c70ea94f769fa9404a51f15bc114923288b701848308835251e02ea1ecc5fb05b20f64407845b211a047400793c8a6ab17ec21091b70c31450e01e8376a01b0ef48e24f5d906a4184030900d017211749ee4395a7121ba20ffc05b0729014602881ff1e9e033c06b80d5289a3a4c6c98e1f0f7201541fe91151e8a1f4c1d982011ec101469aa8f3900a207fc7a783ef289a1ee45259115019e3a4c2008f5d093e035c6c980d51c3e00e402a852507a20ddc3e984450402136426b8f6102621c649cd91431ec54d560ff8f4f289a1ee488a80cf1d26035c6c980d51c3e00e402a9355009e3c6ca2cc1f901014d560ff8f4f289a1ee488a80cf1d260ff47a280d71b26035470f803900aa4d54040544d83fe3d3c06b944d1b25515e2b2857728ab413426b489582622252028c1ff1e9e01447a283fd019e3a4aa22c0fb08d9014602894451eb9513e2b78638a88b100474981ff019e3d3aa21c3ad070d01467ab9443288a0144a278e1f28aa514c1c38f38a8ab07fc7a783ad1e72514e22490f880a307fc7a7851f00a15146263944ba45a2192028cf6303fe3d3c02884491e720eb4026804f1c3e512c78d40519ec60144a27c1ff01aa3d3a028ce1f00a23c6c02790f91e71014670f81ff1e9e06a4a2583b5075a0142a25c1ff1e9e0fbc1e88431268a512aa22d4431ec607fc7a783ef07a2114c1d69445074a119422a86cd0712291c0278e1f1e36513c9a291b31ec1513e0ff851f1e9d51160ff8f4f08a60eb41f7801700ee0e2436684550d4611941d185ab0b865112a25c67f1ec1510ea218f3903fe3d3c7ab844928960ed46c9803d06ee20cc8c8944d83fe3d3c06a91691c3d512e0ff8f4f07de511aa24c0df0885511e28e867d0861510e0ff8f4f07de0eb4a2194458a3e10c2a21c1ff0cfa3d3aa20c6c908a950fe09a917ea7b307e40415355840207e47b08f1b075e15d41c441ff83fe387c1fb80c91d253cae525837499971d0431c4cc9893e14649aa41ff83fe364c1fb8cc581963a4a38ed3d9014d07fe01c80a50f6e213c3dc8a4b222a1ef489a83f11e8a0fdc749807308320fcca1f83ef198a3324665837921f21114224844b088e3d5c0b8851b018a109411b8483010601fca06944104c207fc0f980571e563d8c1a9854322c61e7438e8872999700e405287bd226a44b41f88f4507ee3a4c039841907e650fc1f783d11e72332c7b18171018a186411b853b226e097c0fc8f611e360ebc3fe4ccb807202943db884f07ee3a4c04e83f11e8a10641f9943f07de331c6658171084a143428a8f57093e4d3c39f928308ca135c2279298a88343e422284491eae127c9aa543f9e920fd47ae52cd80ea4b32a1ec7d711714e0e0a49382a877456c3da54398302140aa1bc13322b550d6026838ca86701644044b83970612145bc5431815e08caa17c8530839470e1b691c2a85b01cc20783a4a437103490d542b81e6461288fc0550072447aa14c39526a2)))) (q (q (ReplayFast.packedGroup 6 0xd8c01e884d22221fb442a913510da450c1bc86b90a8638b411b8e1f23461b54ae24e2d881e138420f884f105a450c222884d06c651acb0395fb1c59574670995d12c09569620f95a52bc65832ad2c41509c2107c426807b06e60d8cae88e132bd244acb0185fb2b495746af1841e98c33874b02803d083e213c41683790a86450c35c885510da44d43f69111109a0d8caf1960d2c165744630840f02e2146c24f91cd0a0e08dc3a791a31c3d574672c8e5f082605c428d849f0bea5744062560d80e6384ab05d6091c311bbe15981d90dde17aab04c171105138b6427882d22861114b0383631c5a126c989560782ca051c44b80c498c33184ae28e76ac0b032c6aa55cf889214541b193f9109e573c9ea560382ca42fa45dc1ef1175580642893f8abff08c419455fda0be0a1c36584deabf717d4ad255f989da2f7262fcc6318be44c2afbc33d04a157d68f98f46abe717d41fd880ca64f17d41fd8840a12700f4849855703f220cc84387b3264d57c623089c6abdf11ac4e355ed8e424e2aaf5c45d278d1c4e38982eaabd30e941d5859d0795579e2d383aaaab3112428a9558abcb22e4af1c84f105a450c4289115109a20d41f895e2ab8b54dcae255e3a78e11e4a8a55e1905a47caaefc03d07e24f12aeed327035d576e0d18538aba3574428355d98a2a1092aebc831211a4872aeac7212ba717d430d55d18e9e08dc32255cf87ae20b4430837586ea185426155cd8ec61c5aae5c65d0755156e295855b0b255726a7195c790fa22baae2c5f5047e4ebc406861b04c252bc32286fd05ea10cc8f38bcaab87124498d55c1862e0752adfc49527c156f6238889ea60f0aa498355bb906256e6896861cab6f2214002909d261520be14d882eab6b0bfc86a40db81b600d28c0c0430aae4602ad9c27104ea0752ad8c5f30c3556be02193c4ab5b1634ac255ab883e45968b2825eaa8b09c413a86930d4a15fc0ea511da23a5512ad4c20904060acaad3c23904761e72ad2ce192ac2382a8f0c83523c1568e2fd921cab3f152c2fd959f000a46029d0d0930086155c52593a12301568624a813707b1567e9729199261556761a18250ab0b1804ac2559b805e073a126c24d23990cfeacd91cd067e0d343ca559b86960cf43ca5579881e55e2accd12b0069565e11f8644a71717d49c55593ab2618720bcc24d02f2412a2cfc5fb0b3d56569f0884c83b308140ec459fab2a56220f7c59f03dd562e11f958aab2b466490e559384ca564688887f6ab1f0524ac6c4a50255562e969919925d556262ab8618ab0f4c141f65585847e190aac1c15523995606826873b09bd55fe04e8067008e45120ddc1cd037549ee00d927aaafb125409a84c6aaf70f9c31a55798dbe1b8403983aaaaef05940955575826635fa87ac0a921ea0ddaab9c3f507e640b2ab8c3f507e2375aab7c449196d55b6020933fa67e107aab5c19b210d55a636f83aaa5a7066c96955678c620f9c26b556587f64f1aab1c3f32ac3126c40652e3892218049714f83892a12447c1555f84ee09cc096555d87ea0142279c6670e9e13ca932c4af24c9556e29d9014aab30ddc88e8424aaaf0f9c31b5555909e108aaa9c6cb050d215e3f98856aaa30f2c1d342858d9e0a12aa7c68d0d3a1612aa6c6e101f60aca9bac6df26e9549e2a89526aa971d2c0a79120aa93216442655478d8e161299ac379223a108a843c043210d478e09b91e28d2f1a5c99a51bd87ee46f2967c249259d43fe09a90fea3ff10448ff40978dc2025a86ac2b921a951de24a947693d704c44f554b98a4252e21e9c01307a5476e1fe91daaa8b010c915522f807648aa03ac075245d21161b38844886b0d9c21a421b8cee086aa39c04728e5550e19894cea7a30ff49e854c9866a5322a31c5b728c5511e2039446977710345dd4be58d862f92a06c52728192f5619a8bd4a3db05a48f648a38b6e228a8c0d18106f1535e20981790696031218ac31529ad55060268386946f0b1c51b553f81e6404a8e8c60d23a144ae370912aaa7b0f7c31a5533aa66107aa9dc28703a154e61b683ecaa6f1804a985535894a470aa99d11d06f154c6135826d044554be252814709b554b602094a4aa570104a94d33f27ed549e1bc911d272513c624884f0aa4b43c427947df8fbe19822e4c52d0b924112a91c49f0a361362a90c3f72789547e2ba8508912b477444a93c0aa3b0134059551b87624712a8cc3bb2389545e25192faaa2b016ca0c551387e207faa88c14505c2059c09354b782d212ac0a28128a10701841fe94b72105543e12390a491071634441550d909e5422a85c22d246554261fb93ceaa0f01049e25505880a0e92a81c84d20c2213c3f6823d26634cc4a375501a0e61f943f75433a86620841ab54ffa2f20e4aa7ec449242d53ee22290f8a63f0fb48cec36f2339469e20491a6a137080498f909aa9f300f49e254f7845218daa7ac007001a0202a76c03b29d953ce01d81f90f4543ee1b5844d099643eaa78c3b929df15d43fe54ed83fa4d72a75c05b251953a61dc939aa85f016c3da88352519131626283f3212a50ba174c04907620e1a092c12505d1421e8438378a9cf07e402a803b29b3020495fc7ab20c21eb43f692bea0cb08f4832531fa63e20ca931c43708d519a624892e2861f0c3c93146638cd20f7c33150d5a9b2) (ReplayFast.packedGroup 6 0x3c0a40ec19910392a6624f851915312a7e5db8a39090a2f6254dc12f025205141734a998e7e16523a4ca99153e11ec54d47378e6e1d2234ac695219159ae5ec8bd30b722c62abad5751b0559a636684510d461612b33c4491ea92256a7f85170f6a20ac44a430b83a249ec185550588923d4a1dac06d076a5412b32c3f10839598e06f8456acc311247a3565f8e7e149cab3565d827245faa9ccf2902723d52a32d4652a720f1ab2dc2ff150953fe203851729fd22061e783d111014d961f89364acb30fd477854198082506296cc60125b1289e28b8a26acaf0edc1d256558e5a1aa2b29c74b0c6d59466d781351b29593e1a086668bdf1b7c36d85eea5b3010496c564d84e209d40e7564b82aa4c5ab24c12d01be1aa2b23c3b3086107be03881ee822f0b649e4800f022d591609c81331f01590e92293a714861a343b356418bea440ab1fc4b107d958f638c8594ac771c0c436963990aa4e4a944c5f5251158de200880cab7356e43de56338d9e449a1d4c06d075156eeadd8378985730ac61482b2ac5f4b3423483aaac5b17d430b4807900e3d4ab13c5570a963c5ab12c6dd0cc5586624884c2ab2b56549c9430b861604b2afac3d709854aee1d992baabd3112479e54ff893e3d72a0cc0a507ee01843da911b21f220d497853d98d3e115a94fc53b253d4f0e36d86dd0f314eee7589014a6631c643cd532b906a476a90fd21f28194b662018249147f28fc052524ba4ca04ba8ffc0a50f7a1ed48469061266145e637f91fca29f111487ad3c3083d3ebe3e2883923b53c1644d919f0f2d3b5e222932a823b0b64099811d249535ce3db882d1129318614d810c9187148c9f1475780e60e922cac04109ae136c222813121e915ce36a86d70c810b7602d94fe85b7148c76b41618a2e4b62074c7571e9a032c3ab80e92c1a3622074c757019603a420a8c6100820dcc0b0857300e657a48958d8922d243e480a87bd0f72112c22484470a8644b48469115195e32cc7a396031e02165411b85fb26160884005819d05ba0b6c03f8689020a040c4084595888a1054920946b09be1c6412a45739b1245a43da8f3b106a53ac7a4416182e21d5c06580e9082a318402080a5116a1ee45258d892bea3d2c6588cb50a361bbc899845d02c24734125857282c3010405287b9149657d43da883521f2111479d93c702c2458c38c940481d3318480a8c6101961d5c2a585531e9e0d8c0748d8922d243e446187bd0f6a111c1c7886d211a3d246578cb307fe1652074c5f5008202d4270841302e2230c8e68237014a43e43de87b5088a11246c4912d226a21b482e8caf19663d1c30d825f295e098428d849f0e3207cc28384df280a1d3c09881471e42191478082f506a60f3c07448c38082029487c87b50f72362479d8835222a230a042c1f9010a4e5a461d56500b645e245dcfaf275a3e823abd3bb18c21d5c45d804106e6105446180a52742556487c9623267e4d046b987bd088a458c286908d0e32586403993ad0b3a57a469e8fb522563c1269ec17123fd230e630875711760104aac80a521f2588c99f93411ae61ef43dc83d10906423488a88c31f76402c9d693d91bd9230e06581712c5a58bc8e69419046e230a45dcc610eae453c0208373082a58940529015267e43e49a087bd0f721edc29d83f322c611148469115109e1c64212850d0976120c06596272c6601ccabc859d2bd244ac7828d3d1bc619cca0c8083001607c42f586f1261608dc45d4f05882a501426f960324823c14b1ad1831e4958ce0b094052001589e0b8962702c258c6339875d06ba1e5ab17d609200958b6b048de6ac570b6408e5625ac4a010499f962987e63d6ab12c1712c4a589e2ce91fe8eaf1d5c9ddcc61229f0104aae933e8eaf3184020914f116a4cfc1f98f5918c2453c45a80412ab24cfc9a090f9088a4eec03983f3082a18ec1b980cb02e20f2c3ab53bb82c25034801514f98c2453c20a8373277601cc06583cb074e162c02080a5267e43e46b987bd07e612043d090351bda08042df53bb8082586c052900b0f6e213c9fc514f98c20dcc06583cb02e2138420a863b2c4a01cc3abd45f239a0e9c11b865d27762afc5ee8339008202840528b730f7a08cc89a875705de52bc8a78260ac4b0104aac961b10524012b11c3f30a26446a84cc5f5213156360a3958cac430d740a28196860f0cec183889aa0ef080483b561f814a415c972561d86e2068c01a427f84fe0aca2ffc5ff09322032557c5bb155d58162fa80a50f7a1ed43db886d27c2213c32084e308414e2636385868e070fd4b0245958c0241d4ac293af271220340cf85950e0647f2b0dc3f12ad958660b094051f45585e17a8260a80b053c26f45fd8bfa5012b0ac2011ebd584e2e7868098c30324630561187fe55823b1c23316e51bbe28d849f0ec915ce2ce91d10a36127c23484650a0e1d8c32a86a90ae61bba630cc611c29583e16c93aeac1b424c788560b882605c406256078caa19742f556058bea190a630c0c918c157ee22e815509e14d6e1fa935aa6bf126c300935f27f157469fc93512519571637086dd0a095696390861caad708fc300819b240d38b62a8956a98c3581401e8c612ab2385a630cc6107ea387c63083f32c1531866309605007a4f1470b4c619c3a581463095a52ba201cc20f884f105a)) (q (ReplayFast.packedGroup 6 0x43ae8758f30ae1711c451a5709acda3842b83c34904ad5c1615286a708d95c0e1fe9498a66f08f499b946e8a67195c0f58532ae03546c1d8806d0d2e5b82b7fc513083a4d448ed56fd8e7e4a9ab7dc53b28695be6a1a951d0c5e13728ffc23d23fd5bde07480d8adeb08aca0e56f3a0c24202b78d36925055bbe89a8260addb005c03b923f07115bae0b490beadd31b0c379417582ea141a8f2c52123c946c68d896d0adcf08acb72c74128055b8e28e93e2adc3546c90982e8ab9713e4ae556df87ea4f3ab6ec0af14d914d60f385350b595b6e3619300adb31a9c3498450adaf04cc73f56d58c1214e2630c2ad18c14cee02d83f12676107ab69d2fb2a3543f624f922521fa20a2b68c36b27315b3e84096c5a6c21092b61c57b2d63013c0e952038e7e500a054c1350151044e21f80f701c102e61fb937b0f8617ec05280a7000a000400380b90222044c90193c8a6f71edc052800726f5475e01f934507a24cfa660c073081e0e9a4a5c1f9198102ae151829723ae02ac2b782188113252c0448ca8ad574e4c427933f0fda53660029074a93f12ac13982772d89506620891a8815709d41388229257202ac0eb4cc388ae135a660c05529b131063a594049297252c6608c4105460a5c2d982191986475ca4f80c9283238b60fd8e2ca833303463b935f840251fa8ebc27504e2012c11481ce998730ec60291d728f6330c63891cd02e2588c65d51d7846e44dc6024c41a3ae252c6208c052bca32b2620cc41019230149af893d19354d7e9c9884d20c248046384d49891e4eaa620cc411a9231bc5fd8c3326834e4c9b092009a93527ca5295291935317ea3f8c709883527c15182a100e609448e6960b188202943db884f083e4e4c1f98d48988305941b182a3052e31bc8698c5f26be31028ebc94b19824d04a0c96ab1876181c15182a10192093c8eb893d192d501e02a9406ad57181c15182a1052e0a946158bfb0cda4764064824ea93f00f46025419995a252caf28c04a683330c9a0866d19794d0665e840d0c0e5ac24c0c1f9214925f604e827504ee0db4a4f494b9982252c01b80cb18e20fdc4c0897ca56f051ca484981a78a588c65b8a99197525f60688c3a92b3181c9cc494b9296032c638494b816a330406882a30542256412789812a5631140cd894b256e319a4a5c23d12960edc4be921099b3213c9fb498187ee034413a8271044e075c29d8c3b008254ca4acc089198203444ac89811295330e02093411959260615180b50542093c1fb80d1047a4844349829704ea1a9c138897d012a115c94881d5130214ec317956f27a630ea4a5c94b1959256615180b50542093c068822d047a25644ab96aa9297506461d40898112330238ec5150e3902266618089180a24f602a83f7280d234e151829704325b32044d6c3011233646504089a55e32f4b6782a3052e4abc0d4821307621a9c15291850d261bcc1b581fb0112024c4a5893d08fe234ab67d1c503524abc1518297042607ec58c862b15955b2e01f95289987330c6384cd9a4f20254b664cc3ad86330c66c96cb06d609d413b809d006a014c54b8ced18093366b65836b04ea09dc04e803500e62a5c0f896cd19b24d0c60256cd84ea09c42bd81d4ad97032461d56c98ada0ebc1c456c3ad86012402696c788320362b62c169025d5b0eb61804918095b0e0268c3b006e02943db884f009e32840fc804d1876005c85282372c164fe465d56c187a256aab5fd075047e5af63f5825e952f027454b56bb909e21343db906123795ae69cf80012a515ad611f96b4811f1d9c3c8408b811e022c01a53d380824b04052813127a55ac615182a10d4e0a94b5856b78ada18c299bd33704b55ad611e8c9aad670154a3756b18b3a4c445ae4d2f844e15bc69756af8af608b2b56c99f05e226aa978d2f108395aae0448b4c8b3f08f42cf56a985fa2b9ab53c1f919415a966009411847a5042b51c0e919515a8682c95a28f4708043d14cd9983207e466c53fd847a4ff2b4fc2ff05ea2e6ab4cc04d04525a62b4ec3d70991011604d8044ad37026c1b5804d2289330e15182a1052e0a946614045808a4842996d32d0f695a6613a82710af6075a977c27504e24bbaa44c3af2911484613a827706da4842b4bc14929212a5e0339676951712ac097408d952e0be45454089811202348a256958d6e5392b49c22b01655246252955e8eaf01cc207836d013a1d5c1d3912b0b425242accc56b250d415e82b820ea91701cc207836d013a1d5ca459598ad2300349f0568f8a7611141c5568d8ad21842b45c3c9070d5a261d794eead0f48d426e45338a6616aa922c29924895a168968855279d5a0e01f9340ac8300e4a5251e1ac82426400091e11109496e2b5925aad0314ec991567f90aa108aaaad3d52aa957f616395fca71b4574027838d0a7615a430b904d27191ea63d488710ab959f639f9566aa2f1284a8b5601ac0253aaa44c56d0709210e1b28491108653aa2dec58d03fa15342de9488acf70014985481d903a4c2ab3cc7e90c3159de1b580492289580641c9600aceb256c0d5896a81e703cc238567383564352b38ce112cdf00fc78651b7a36e083a661ccc319820acaa93c0432a4d551e1b883e50c6a551c31948838aa2220ab36c4491c2d434e1fa83f31ced35466a78d510565432686981330272) (q (ReplayFast.packedGroup 6 0x34ac11e827322a6337c0239211013e255c4bd8ccf05b23c841138d312f6614ec2a5951b19f95eae62a8c332f4602229cac677152e4e5462a8bfb127a30ca9cac677152e19cc9ca80892f5634acbcc9136a72b19dc54b8673272a34acbcc9137183d4e563398a97272a30a464b80392f394e563398a97052e0a8c10c939518023054bd95395a2d200e4a3d87bd267e5ec48969394af6f186429d9518af6b02949cb804119a95ece8368885111e418484e91912f5f4194052534ba932097c1e8934b0fed564611e906d2b22097a60ac53b05460a8414b82a5185615342a58c0d2f5e3052bd8c53b192e15342a58c7719065ebe02795b2af5b0fcc99f4a97952e5e6e33890d78c2632f60448cb098331fdc5fbc7ed243909d6309808904ea09c40f881fb19be011c86b81ce952f19ccbd680cf01d22fdc54b8ca897ef02743528693197a2fdc29d857f0b020dac027897d228a014c60c8c55269a313a60cd79b18324d3460f579b840233b25fbccbd052e0a8c10c80e917ee56cc01b804f19fa3124bcd8c15267e44dc1f982372e92341a5fbc29705460864133827304e25ea41188ac715a22b142a68c0d188a2fdc89b88cb047633b415a82f128655eb60678d30af57022460f867118595ea6b9f82a305420a5c1528c2b03f63032bd3c04b2b655e968309414af470fdca81841eaf430fdca4c579fae0a0eaa902c3af24095e761fb91fe8faf1f5c8b4579b982a312467e934319e95e6611e8c8ead4308f4b50923caf0b21bc00b83af2436183c1c38389086e46fabbfc37d08a52e161b7836b09b611625bec71723392ad659284c116852a965528aab09762ad234cc69908a92de6023977e965357741324a7794ee2ca45be8b849653130425f8b7894c72ca4bc284bf0976298a594cb29166e12f45365785af0a29925bec4bd16f95e5e1f483e300695e5619e93b4af27129425080e0ad0f10f4b43577f84065dfa199c0412ab10b7e19982deaf2313a419c94ceaf1f0beca72578d837a173c109578b8b6616b458b57899182532213dc27b17995e1e79081371e015e1659184c1166d5e0ebc18912abcf01dc20695e6af0724042408908af032404489847712095dfe0d081d2aa770f8c26c50c98d8a54ec5034aada1922ab47074bf387520e9420690b497a71b6c36e8790968315bc2f84b3fa3e216aa558cab3156229a213dc27b17a52aa65548a1c955b432470581371c2d2aa62dd8948954f2cfc5a08bf294ab130425f89de94a30cec1734a4f949e294455384ed1559294627484e71551293e5288a4f09ca2952bbec2870d1a0b9a53bca7914fa12ec53b570783c20304b83577b8e02442c11f93b0aef3195412857778c1e0fb2bbac03f22315dce0219520aafb14748d947e1892a1f84abe51b7a36e4e4a912c3fd28465cec22e83e72449225624f8894a53b00f494e9168a4e701841fe9272aee30fdca8184208e5306f4394576f89a2114abb6d2e9225611ac21e812eaed70d8c97157698ce210c2844c09d082a4222bb3c5270e7e137abb2c6b126124c0e98188a8abbb00ec3fb87f90fc64454aee5655acaa4a6439c856b0c71595631986350ad6157cb2a571baec65c6c6d7576383f607e46f2563f89ee4ba234ec6a30d3a12c25f8c2cd0de5210e1fc8842834f00cc0d386a30d3a14dcb1f4b3f97e22cec2da8b3e97e316ec2dc8bf0874344ac01a83a101fa11c2b6ec2a705320842911c1592445426e01e909aa6a71c84b6e47e9a6a61fa48365761826e0b6452e5665a63a1894941531fa62e4d84b32461f8e66187c3a2931eaebf181c2089282a6b74f849ad575d8f8a20e4a75575b846e1c0abacd1b728b95d5e7bd96d088b73d741f3845aaeab145cba9c40708615d4636490c0a45f48c43d6882d245d1cae2dd81ab2b691ca616294d48d071ca4341872aa4870d2c921574f8a4a10c2872c6b121ca4c2286ed0dd26115d36196832b15b15c060249700ae97053495c574980e6582a83cc03b20f15d1e02483b100da02626ddcdbb2e7f07e4b8dc2011e2d36ee6dd81fb1b4d234e02788d2ad2b0be4b4a5547857a2c6a102c36b2a8d07be10281eea57719d495d5535813e54d2942c365250945062019140adab146cb9f56cd8ace5b52977c04f25dd59be02796cca5bf0104b3746ef82e61bba95ec0fb2e3503de07b92de9a6302246984b5d881a2d725f3c61317cd0e66208839884d709ac95e526986d649a2858d3c321614c161f3930480fb07e401c939720aa1ee4005807cae8b1fd412f57438d9a1152ba0d19f0a095cfe24f93aaae7b144c792573b80c21d7420892738cce198411b858b24e55bfe1fb96feae7317d41ff8642abe70d94af957378f6e213caec550d8f6e5432832c001000a41928ddc421088a46eab9ac5752a35447688e841ea8b300eca2c55998abe5662b99c04d2d915b560d185a32da94d1e0fc9346a73f091c9cf573180724cfa837c03b20de48c2b97c86f002e5b2298cc5f52632083ab96c2290c655cae3ef824eabc34804af087c2ae5314a49f15727848e454a1efc3df0c615c96351868f08a95c8e1dc91a6ae430ecc8d3530d88064c32b8fc3a32e3b416c91a571b89ee48d2b8cc3f727ba00049cf57178532093ab8ac47f14715c4e8799422ae2304d477f570f8e9e13ba1fdc58d0bea0fec321570d906a508aae0d5c103a5) (ReplayFast.packedGroup 6 0x30bc6008247073a5d122b9c03d18bd099e044820d198e184c80696a301a2022413385731866312462280bd25d515ce04482672f6a1ef43da912d226a21b4ae987eb0d4102f61fa85f5110a21642b9888f0fe241841239141210202f413094af06625a44275880b0dfe231a3f5c3f50bea15cc83082472282420405e8261295e1bdc198969109d61ade40588c68d4331dc9758c82896b011cad9439da6660222146d46304bb14ac08ac87b10ba1572058ccb1015a022430986810162502c95b8115029a331c6528c9d1876528c8834115815a022430981150d0202c4a0580890c26331c65285f504ba186c30c87190a762d6c11980d12f4e5a9c602425da56e3274442888f20c246448838c3b01a2301490080c918e102c60448cc72aba32dc2fa80b1051a30ec8a58ca504ba1c64ae9914d110a223c8968007232221549f080a7096a5172146c08904e609c41468ca506ba097418f8719044a574c6508335910a4274a54428d811217d465b86130d421a4c17787211a521d34442912d10aa0a3409b8c9d293e108c65d428d81122464adf93e1193a123caaf40b1811217d465b86130d421a4c098828d1876050c0a58c9d0e9a329424a87211a524e2c445836306ca25d484a8ca9195a02c490284c8851b04c405387b7109e5b7a12ec27304e20d74191417fa25a58e208ac0ad0d421a4c65880890c261a042d98115051a0bbc12e81a9066a08d40a6874d02fe1c8465b417f92962a5c0bf8b0c866b09cc1388ac7158a0bc417c8ac9152e05fa12ec2ef0262022430986a10d26097467292ef1a2603a419a8c6f029a012c3a68d4126a6593219ad6b50fa9097617781310112184c15182a107ea17d41ce823f04ba31149778c49066a03a4a4c825700a62b0c497892d27f6451212ec2ef0c261a84349814d0e9a252c12e87f7222234a430c8ce10a765e9a1cec089014e1ef489691350c360e741324335986603a4624428d851a08fc663432184620c82146c1310112184c15182a1051a0cd46788cd125de33a4074825718fa2b0c85080af188d0cd614682a305420d74128827304e22b6c561974d15ae0ad418e835715ca209435b880304d10a36044861305460a840d48ca5029609441188ac2822b16cc044828d0bf60452146c27304e22bb452f878b02fe0a3417c82fb14b50a36139827115ce0c0c52e41158b6609cc1388115051a2bdc5738a5d0ef21e2c3c2878f160a2c045818afb0dee1ac498484bf29990a3608a85b3011202b449888191266209c3f5828d066a43945858779168d24ce38c87850ed61df430d8933161e2c2c4428bd52612558cbc447eb822a02b449888190b660224309827304e2209c4a682b92612435445388a921961fac5648b0d06462bf23f5c0ad06ba1de467887eb16922bf456a47ebaef652a43f5825c929b02b4585894d12a22d141ae8779116e1bf46788b4722165dec88794cf04ba58443fa48278f161dc43c48b0f160e29ac41388b6903316cc40a8819115622fc9848a6b12a32c2c3c2895094d71e2c3c48a97160e1454b4a4951961629ac5a2878f2d2a12fc59a493184e22ba41ae8950822b02b4139827106a2045457389310646254667882a3054209c411f825115ad24c619587830ed61df45758af515e20afc1ab8821104f442c28994c8822b0d442d98089056a24c41958357104a20844118803115643bc88588672612045438c876b0efa186c4a68b47110a2f54ab194c8822b022405682a305420a5c152827304e20c8c67883f5104e2adcb4a949112a229b466681152715209e413895114da2d149c58789096a2cda57ec6b704d22bce0d4822e92630d442d980ad05460a8414b82a504e609c452e8af316060c8c57e8cf1156e0fd44984afd86a209cc2d98af316060ad42938afb15fa1dc45828513165b550c8868bca95fb149c35082a10f2a44843b3493184e624c425f84b927bd2bce15a876b0efa2c1458090dd17952bb6139827115da0bccb544aed84e609c452d82f114b92b4603083fd048e526255dc2b921c92a5e3c5877d161905fe13982710ef21e143c78b4916062bcc5a28b3705ee4c2453688a702fe442ca628aba94cf0c0caee494b84e609c48cd839d84e609c417a82ff15cd02b6bcd80ac84eb00ec4a58c8e815b02b433b8d30815b2a5c13a867305460a5c10c97ab015a30a469580c9192e01541fb839d2f52526a1ced7a70a7641b4889946e815b5eac54b867304ea0a5c1518219015a012cbd395450a765a6c029839d183e03248368c01110a08f4bd2439d84020324ac88c70815b0a5c15182190d4a1a4c13982712f521604bdd80ad2d36014c5f1839d19be15348478ad115da2bf43d687b1015e444489a8a670c3a099417b871906a20c8c790439dad3650d41ce80532f521a4c14b80c90de624f4bd88c77165a2cf4847847b28f92f8e60f80c92d4902b614b82a304325ea434986a50b025eec04d83c517c60db456880ad228a25f402993a3281e504460f540fa81e426ca3f8cfcaf77291c5f18b14af730eb452357ab81aa09d254bc0d104eb2a5c13a8c70a72b4dec9eb42758ce62a5c33b93952f5608f4bdd8d2b2f72345c03083fd247a52643e182750f6e1fb4698967bacf60292bdcc673152e19dc9ca97ab2f760a8c150824f2f715eee11e808907ee17ec8ff80050002087c82c9414af73))))) (q (q (q (ReplayFast.packedGroup 6 0x614527413d827a53423edc7db102d492e96683aaa45f3d4c70b8d8b24c23cf2904d2d10189481626d8588a3ff120c46851e19d863cdc7e896a11f2d0ade15b827ca3531b7c0f582b2885310a48cdc5d70781444e33081eb0ccd44362bd8632a2072ebc5ed82f5174d43ee29a85ad06e200d2872c6070cda198286ec67d0c65436e900824708064bca864c6790e5a18c2850c0430bf6440a82cc23d23fe17ec0028001043e4164a374a6f85f229ba84dc049070d4266303841527d646748269088a0af1ef49cb4d518a9656ea6a7c171032d35368b693969a970fdc88c4d418ce6479269ad08d10aa1092690c2d704f20c8a68ec5132ee933c629394ca998f5bf433c8cc699df065c37980cb2245339628991188d2f0ba4226844f2a3601b41d8804907ba0fa42518c9724221a5c3544ce18c9e1e52666c35d23c91cde02483bd201a0e1c2b08571089a413439b84da998f496c9b84cbba0c217d4406800d21012ef6a408bbc910707ec4414cadaaae136a652c23d2149328682684d89937113464cd04d2b0d325e37086df07453226a8b955698fb1c64ae94c778cf631be2029646804b128425191bf070a113c1ee83e7209a166c29c8025074d317e2d195da988f013c622d15d0aea47441c68c2fa09a11347bd9282985b0df48604c2b89420fa41ee959898334c74baf4c15893e146487e84d6982312b4a364c01807a54ca5f1c30104a91d1e396873923391cd639a874723392f5660c825e8fcf00f43f34bc7854e0a6410c4b5b80821d2c94f863089f713eca224b5183be18fc3744b4989220ffc9bc4b4785da0c8a5a2c49f29a52cf60009362966b123c2614b2f895604a2262c51109221312587c74f0ccd2c3603683b701312c2e11f825e960f0f2ca2f4b0590ae4e4a581c3f727e92c0621e84f909612bf602491c5217e0e1c21d91be95f71bf416f4af78182436a57ac58928692bc635480df24952bb623283aa95d7101c25383ec95d310f4a364ae7875a49e2571c201292d2b8602a909a95bb08f4acf4adb96e6294c58c4ad580ee169c1d34ad18ce2199a564c23f290d134e20a84d2958b124490b830109852b0e9c9855b2a252ade3648a9788721152535c53b24ad297eb5e94a894b7015491887c12101222e9bb888a92eb0ef4a7749518bf634a24a6d3492ba5134e26984cf09aa46524a5c1fd245d24ce22790fa92635364052492dac3a1aa248cc4110cde46a2463c08308fe16fa3e5c2bf16351b1616490c8851f0af43e58823051e041a172c6c524e9048609082e490f71b14164828881fb03f45e34311886e4cba182c3110609216695c857b248e4da426a94f690a71114b7d463d88c20f5c1e8851310a621ac277863d27f24d441c8485390a64fe2425c3f707ea3822413c4910a1e131a268c4d108a1202e2fa84031095011662a80451a2d1a9e2c587028d371a9c34984548b7b1bcc553457380e6103caa843fb8826146c0b8917a873b103c039942d0b9a0eaa0bfc17f2ba5099e8fd9059240102c669a9168815b00e483b4087810e033c058408785460a8405680b1052e0a94043880b010e02c42b9839d0b7a521434d90830cfa3482043c0ad0162021c2b9839d0b7a521434d96b5104e034c30985b30d4a1a4c1fd909910b215fc67a84b50b1a099a42cc5f52f6d0fee442888f10b25bcc8c883fb00020294627482785460a8412b8827096a14ec06997b318dd209e30985b30d4a1a4c2c08ce503f61534570469b816215cc2de9485073a021c15182a1015a095c64496b5015a326c2c68ae316a207ec63b84b50a7618ac64c83fb25ea224a2dec0b10b7a1a6c33e8c988d3716f41ce82a3054202b40588297054a1a6c10080550d42202e33e8d508d3716f4058867d185916f61ce85b3010e02b42de869b101630bc60a8bfb103317d430c8885111e41848c8908100020292405c20100aa1a8463796b5226d1a6e64d8c012f6230cc33fd05722d116f61ce85b3015a184c04382a30542095c05886a50d260a942de97a7009614ec2bf96b52c9a5a6c112805300f20eb433f8c0104022b7233fc67f185e30442019333241222143fa96170c3919fe100934a8b7b16cc05697a90b7a19fc2a68ce528261a8233fc0ad0c2616cc34986a50b025ea4b5a8ae08b7b184c2d986930d4a160464d8c0118ee17d42de8b2f19125ee46414267815a19fc6378ce51a26155c133467f848e100c2fa864311261edc88897b5188a4bac6244573816202b433f869a873b021c05880ad05460a8414b82a5073a19fc33e8d4d192e30ac6a582470806480402a94990f861f1cbd487b7222244d4130916918ce5e9c025853b2c9a1874904822505ea33ba1cec0d70161099e05697b31a9e4b6479b4087816219f440580ad052e0a8c10c82130542095c352869304ce15fc1b581c1015a09dcb5a8957010e4122133c0ad016207c44058297054608641339485103254644138573073a42648f0888f19121fc4a104827aa320a8c1508297054a3544689854b202a034c63748199a9a325c5688d1c901719fc05846a1848e100ca4c457399062b4467a439d99322b4469042678b9e1a6a058ccb1016207c405682a3052e022430986812c2617642f2826704220e7466086a10ae63012350c6132d4515ce8b98cad28f230ea1cec39d0ae653bc6898c8307ea091c02a9498873b) (ReplayFast.packedGroup 6 0xf8c18648139026029a5bbc6cb03a9258e368828a92b7258c178895a96eb1b7c15582af0dba45525b8d5c911452dbe29d9532962f0db41b583c08f97271ca5f88d88e93277c4f485af86de0db4243847b11ba50ac4ed41c7882602742549776836f06dc0e38034820f0394083421780da595a077c049094e4714ba18386811b023417882ff152100760c982770212012410b840b082247141c380ef01ee14ec227843b01c2051c0b4958d224257142828711218a1c643b487cb23de4bec296876b012259ac78b80d10196035c00e8c651cca381473d84f71cf1007600e95b9272d007606b801d2045085e13b8029021201241b591c5070e03bc227843b093e4a0c070915f0a5e051c64c40ef809247141c386cd0876115200ec01d2a7e146c87e853b089a52f489980ef042e04c48908e8f1e0e3d8438c813319b23c9c888874b2c5a3d7a10bd4bd0a3606243a440ef8142146c95b814702d2563489095c50a0a1c443a191ef25f608d45b88b6f08f62dd200ec44d089e52f4a9f91330ffa0e248e28019006e318410b8b171e2e2ddc352801d021a0a7cbab8d8f1e8203bc81282671dbd03be9b29396803b4714352844f089a0e2400c8c610b5e54fc00e851b056203bc28286530a721d6c35446a5854a0a5c08645af8dbe16bc35285ac962f0e2400c8b172f161b7c2d786a58d4a5d5a5bbca471c352bf604f84a525650c360188129061a04ba568c145147b05a49db4a2d8eb21c5a45bc60708122b42311c03d2669109e8ba93612725073614d828728e507165bb804b187e07343c0853b0c4615ec0e28a2d0032007c51e842707da22dc215872d28da10e4574c191113d073629d86290c5e188c2bd873f038a2ddc5168019003e28f421383ed08561d040e6804b27862bf40a990bd14e62ba471f4bb980aa2fb25bbc56f0af6011c0e28b77019e0f2a5d8c23f226d2dde5e18bb917622ddc3a0857b1e3a04e410092d71d092f0e5dc80470af636125dcc53b258214ec2bd873f145a2ec43a0804b003604c409c8aad194e2bf49634bb18e5a1d0439f804b003615ec29d8cb9196e3cc4a368ba925812bf63848c10947b0714023857b0ade0f2a0e2c629038a2ddc5758a3d0e7e011c025801b0af614ec3a0872d0a522bf4a368ba9031e2a725d4c131155a12b49634ba1a226433c3304b778e7e012c2bd856f1ea6386ca298f34947b011c025857b0ade14ec51e8d8f1c364a7479a4aeb8dbe1b6cb354a3d8e7e15ec2b786230c5e1b1c3148453147a1b6c379829d052e1cb4a368b7715d62db45cdd6611e5d2bae00f8019003610c457583dd080a11c42214b778c521d042bd873f08a6011c02580370c5e14ec5bb83791066292c8c8885116f6362c70b8b710a26477c9c98f51155a47b47ab4b7b88922eda5bbcf310a2a2dc251ec57b0e7e114c0e2856f0c5259ac2c586df16ee2dec5db8a3d1e622e4628a8bc4947b011c30980890e7e00dc00c853b06f220ac525883510a211246c593932a264fe47ab8f3d1ea228f495984a928d92dee2298f2f2cc22eda5bbc431080a1024a404b1f847a3b3257ec613158128b60238a2d18092bee0c4889e95d32ab49608e0e9583022462a8cfd253a307a551caad153928f600c8017081a0e9421e92b2945b01ec0558c3b253a32a245bc6e10e122ba2401c401092248323e5c3bd15f91e9e35082470002428a358c3af243509a640188ab0da615341344683844a547227bc0bd2ba50d0e385874c858f0bcc17e8b9a81b728b4241848716f501a604f806901b505d6255841302e90a161de83b10b59062e3668c2c8307120c87c41218d061e9c13440ed8bf62f5204bc12101da025c5ef8bb106862f8427b8ba117ba1ab455182bf03061b4c0c58a3d090a11fc5dc8bc3257a2b043e5882121de2bec5d48309050a0a742909234850b1ac498a8bd0831716cc35682c70d622f4436781c90c562ddc1428581146e22dc18486a3177243bc5d4818b25de2b02358d4e30b6a2c7c5eb81e32f19060e15f88b121a22c6c5608183057e22c48688b1b0d622b025bbc1c9058e28dc1428bb906121304bc78ba889ef13dc5608bdf012e060451e86b1890a11fc98e8bb889ef2f7c076834317c22ec435682bf219a1f2a1a1cbdd0f06025a0c1c1831479062e2428477147a2f0c27b904081db025c5d88bdf02422a8c0768be105e62ea41878b9105fa2e843948259163d04860c7809681db0bbc18082ff05ea2a8c5d08ba9031628f407692d1163d03b617780ed17a21b3c0e4828a81db0bbca7188a70fba03b414d829904b22e440908ac1216e0cbc072810f02be02d412740eda53e0bbc1a1977c812f2ddc04b8ba10d622f7c5e487950632417c0764121861e04845f0830115451ac68a88bc8812f2f7c5e4809701db12045dc409797be2ec45e48487147a4d2423d8bc3261203b435882bf012e432c4119332812f16cc4ec8269035207ec58f82cf2966025a999cbb1090e28f407682bf26654d265ef8bb11792121c51e80ed057e22c486893339636060456040ed85fa0bfc55180ed17c14b3626a894081db12045dc847b09aa1b24966408b859e03b4045810ca63b4af45e1472986321ca2979c6af0da54bbe177831706322a8c57d8be082430c3409052d1837a51d2966c455086e2f0a94fc259172149d624f84da949f1efc0534817831a)) (q (ReplayFast.packedGroup 6 0xdbc1b6893b055e4674398873b07861e0c4eb80d1219924ee3c1895f032a16e41b8836b06de0db42d885210a4e11ac1e1935113be025406586c7233a0aac12b893a93b3275c4ec49df86d60db41e083c3012a17aa4ecc27306e20dbc17682eb05561cc24ebc3e30062061c094495f8db61afc8ce495b92b6257a4e6c01f2dee052c05946b58d6a1dac4b849a786e20dac9c44997863a50c235ac6b5134e02bcb7b89a70d6a273438292cd0ed21db44cb85b8934f27343b4876d0b720dac1b689d70d920f0c4cbc0930b5d264e47c88f505e6264a47cc2fd05e223e23e5c99713d2269c3e589b293af1db435a870507c60dac1b7874d13ab115c26c49cd8ed21db436e85b906e20dac1b7836d0e621d0c1e180932db255bc46e89e9090e277a163c2c713791ad62dc836b06da1ad404a83c293970db41b583c293630dac1b693a28d6b184c4d88cbd0d6926c64d886dd0e0a247c9bb862d138f301450649c38dba0f8c018831d015e054c0be812f04e61d1a4d8c6dd0e0a247c4d18f1d0c261d1c0448cde93472c5c2dc499587c60f6c3ad8500930715bc864497f8f1e526249dd4d1127626cc12c898292cb091c491c041253524865128a13134659cc4aa44e989d2248c272892089d313a427689f0926f0f8c1ed94790a01247e1b8836f2b911c8e1f18722919b1ab415f93030da51c8e3668b8486f70dec5939588862f0c5ca18430d8e22467c4d78af706191ad63638f268b73274c39185b905761dc42dc86b513910aee4d889c913b20aec35ac9d5179227241b68481138654fc5e845e39792272215dc77d13ae0aec17782ff05ca265215dc77d13ae247c46690d1118a219c37b86b513862f2c15d82bd126e23642f194bc923f550cbc884e109ca247ca3a89c68f970bc47948f2127424352391c7230ef2274a391c5b9139251e45eb878b13a516e64e985b9126e43a43c489d50f1e1e0c3bb89b113ae276437b89cb0bb21c8c979896512fd1c8e356837106d60dbc46288670f96270c3668451215a12cc309872292cb0cc437b836f06da550c4b2875293970cc437b82bf0dc60dbc1b689cb196e56e4453887922162d44aa1875312fe2596270863b08d65c1c4e384ed123d16e63c489d50b7225943c189d692cb1e244ea89cb06de0db43c7877729c626c44ec88a704b221e4885897f2a862fd427089cd08d657c4a3145b98f06275c356878f0eee26c44ec82590dee0cc44bf896517ea18ac4e693490b722654a7082ff2eca56d44539181221617d43a947cb88ee12143e546298c52175c2bf54a786e20db4a5355c984e256ee36586a8a97f51e49a893b092d30c3c4d5496792e6259c23b8968a3bf16bc3a494bf0902477aadcc6af0b6a1b4aacfcaad120513461b5836f09a126864d081ab141d561e1b8836d299a16a2abeca210c7e2852aa8c2af05461d1aaa2ca0f0b72282a2e6c37106d60db42e685a90cee0f02a8bc9fd08f627d2a6cc36b06da19e433e83c0a9a7253c2da8942a9a3287423b89f6a69307249a4531587ca18c498a8634a99f287c4cf82ff137953361f2801f005a009c1ed803106da444c87d8660a9670dc41b6899f143a43542d990e329654d261b8836b2691532e36d86dd0f2553269c589f6a98b2874a59ca150b6a2832a53c1e30ba616b2a51c9d508fe271a471c29d055a08622d7c7490b5e12142418a048b5f238c2d788eca763528c46f93b111b9528ea5193b108fa277aa51c9f10906276aa4cc78b0ef25246a3c9487a90e51144f8848713f1521e47188ed08f6237aa3cc3e306de0f6c1b6846b230a03ec283547586de0db407d8472a88b11fc23e8a04a76311e423a88e2a5e718fc9d84a1194464bcc50846ab86e20dac35586b30d5a161c50753e1854a4f82a10c34b2ef116be24085aea193182c8644cf1829e33c2a09c6bd04f92d1628c8b4490b35a6442c4bf380da2fcaa08c4072af949f602083788ac7158c93e50c385a6430aa07c4092ed107be12581eea7f701dca53509b8776426a27dc43d09f52b562068ad497cf10645f353f587fa5cea9f0c29d2c5d43f628c90fca7bf00fca5245ff87fe17fa993c365264d4e8e04983c2a71711fc4745377acea24aa9b2cf3d26ca385a485c195031a242a9b8c1c10b0523be24288eea1d30dc41b689cd21d224da9b2d61b1e8d4d8e79b8f2f2ee23a129b0c36b06de115a9a9c13107c60dac1b790eb114213729a8c6c906d60dbc228534b924e04444d544f586de0db427a53498d9e161a99ac5fb11194cce23c8906a63b065426d4b778066007c3638b76a5df0cf4b274f5186e20db47a84aa995522832875d0eb1c214b463648456a57b08fc4c5529f91d212144f24bf586e20db43288bf48e6b1cd41b58caaa3bf11dc4f84f1d8066007c2b781d48e6b0dac39a8f1c89a31b242685155818a2c7e11f8b1ea2a308f4762473599521cd2866caad122133f60448cfca1470dac79a505f830a03127a8c64f0b5113d627a846a987730ec50e4f278dba1c148ce44bb8976242a66cc36b06da02541e24cb986d60db467c858d1a2932de4e585b513a9329e50e8a15187716e44a44c2d8d8218c2608c97312da16e44954c05929206ac4cf4be187e244625efc041047a4a6a5eec3fd20b12f5e4ea8bd188f6271a5e4c8d9090e275247fc8ff12152f0e12385f5291923fe21588fe861b) (q (ReplayFast.packedGroup 6 0x2f5c3c5877105751d261b6836f2bdd1c2e0658ecc8d6b0f8c26d85012a7516e646089bc8a030dac1b786c908b21cbc8ce431da7162872083c6b5020e02542dc41078e161ad418e81070a0216e43cd85e70e91237e288931e88a3149c22848dd8eb64614152919c8d6b1ad43a488df0dd64d8235ac8dd063a1ad44f285b91396041c1f185b9100a135c080836b0312033c06a84bd21665c2488f8d8a91bb1ad404985b88d6b0c74083836f06da1d2428088df0d6a461437594cb054a4674235875b0a421e5a35ac6b5063a14044de46b58d6a0c744a446b5863a1ad447481070e92237c1f2863107b623744fb847d0b7228042e8842b0ee61984074825291bf0c74083850111ea1e4a46ec31d118309644c54749934600b41f283e306d616e4314c0d728c90ad621682b4863b0c7431485e10b710c7618e89a28c530dac1b685b9085a0f042dc842d06de0db431488c111e211ac2dc8805031e149c3a488dd11da11dc46f47498e924ccc4814749820e1d241b585b906da0f0c06888f913d211fc4ed48f989824d92478c6290afd2306314857f09c218a42dc842d0cf203a433985b30a1a1ddc28c88f108921ad4083850113da26cc4f089e913de1acc15f86d31182550a478cf4706da109442690611e7a3d5c8ba8e8a91df107c59e90f48c530dac22985b9020e140431485270f2918a61b5842d088a041c33c82b507c60dbc3bb84db026243dc22b86d10d6a14040a78147029a0f3431446b591de1ad42eb85b88d6b23bc47886b511eb041c28085b90f36287440284f5299123c647781070a021ad43c948ef8b72268c47781070a020f941f1836b06de00b41b6842b085a51943cd80930d821bcc14e9185276123be1b786cd06d6115a280c107032a14041f1836b031a136c22948d186de0db427f846a900b10ac4d847498e92288a3e5c093078d1e360f08664897b12ec4f6891b097a282225dca550976240a280c5010b7210ac4d8878f0f1a4a7c50e474991de27b2385c5b90856272a280c5b90a0226c408383e309ae14044e586bd87c600c4068835d031a06140948aad2b3e47fc4854501820e0f8c26b83e3006203540c8835d031a06140948aad2b3e234424188fe84af0dc41b694c521c62aa2083c10704ae16e421585010d9215fe1b7836d23be1d242d78a0508ea50ac4fc4501820e095c2dc842b085a0dbc1b685010f323c9c15291850afe0efc35294868aff0dbc1b682a5230a0f941f1836b005a519404994868a03041c12b85b908561dbca3c8191290d095e3c0876904ad0c7621685b884af140435f86db063a041c1f28371003e0dbc1ed877f0efa1cc4218829705420a8c2bf93bd0de656cc2e8866101aa033c12b82310f9d14063bf83db0efa1da41f194790a021af43858f251402288427289f68e171c2c48889bd05e626aa362c9b705e626a235ec6bf020e1dfc1ed877d08624ef435e83e3063a1da4a3c85010afe1c2c3e583170d891f2e18e871906c200cc00f836d03aa265c9bb895b1e523e447928f930bf60fe422484910a1e4de235ec6bf063a041c3bf83db0efa10c42bf870b0db6007c397895f123e0a5c37985e72b661af44cb937712b6334235ec6bf0efe0f8c1b5836f13a91ad62ed85b88c5300cc00f81d504664ddc4ad8e2e863b041c18e842b0b710c7618e87050dba247c1b8836f0ede1cfc39c8747218a4d44314895b2ade270c4c989b28c531cfc18e86dd0ed21d043a3935119d611243a4431d8e5a1ce418e895f052e1bcc396831d0db6247c08383db0cfa10c43a083e50bce176c78e90dd0b630354116431d820e0f6c33e87410e7e0f8c1b7879928f24d44280831d0e8e0ac40c8941a863b4d4408380d5031a16c4ab7959e856f025410c4107820e1ad42dc89cb01260adc39f94be856f16e435a81070d7a1f2c3cc89cb012a0c7400f86bf0afe56cc4af872f056d15fe1b8836b0bb615fa18ec1070d6a1f2c35e87990e1616e44e58095063a18a44d38a0720864ddc402904312b51c2e139870b12bd20167948f2101d25e8c752431d8f96041c35e93c30c5216e41b8836f063a1d0439882a1054603a44e6824f012a1f3a35ec5b906d60db435e83c28fff55142dd85b7142d09f6363827c8d7b16e408380930efa1af23e5c18d0c511e9624a920c8c53041c1b5836f0c524b44a9d46bd8d6a5242314c5b906d60db49d181070d6a52fa2d8c3e30062557c09681290e1606144af8798856f024ca5f41078d6a16e41f1837106d600c41b6810704e21b2c268877f056e0c643c1818f050e0a2c14f829b03921d1c48f870b0e5e04b407483c313be03442d889f12b3d0b1e790911b1c1d0ade2dc8107031e00c44d8801f09a202cc36583e3056e0a1c14f891f0e161cbc096959f155a23442428914856f041c268827106e20dbc39886e112cd0ad62f28cd884fb0dc41b58628820f063c2dc89b106d60db40ca87cb04fa1c2cbb7890311ea23ec46886bd11f20ad415b88050f4a272c03d810708f223c4b1f890684fb0dacbb787cb0e161bd40ca87831356267c4de82c713ca1af415a827d0ffe43bc16f8187124d1f2e4eb89d90f96021c49d8c9d030e4d2a49dc08712211f2e4af89d9032a1ad41f2837106de0f6c3c1893b27d653348ce87470e6216cc364873b0f9603a44f8c3e507b60db485992732bd124ee2dc837106d6) (ReplayFast.packedGroup 6 0x6b40bf8a1f12e2018c46c86130b16041c1f1836b035208d405781db0bd63f14140872109b63fa20edc17f035a25c40318613035208d40578911143e162c15d810707c60dac0f8809505021e6c50084db06a212fc7e18dc314ce09920bfc36b057610b41b683c30576024c0ed81070ce610b40d680630c260dac1b6811b03be17d44bf8291057e12ec322874f0f2a0c240bf831501a2452c72444bb820e0dac1b6889910da1f2442a939310e23f42184c72106da184c15d842d0236024c065830906020c54527810706d603442938e4a862b041c1b585271fb90c26083836b06da26fc46b8be704c211fc7e88ec32e1a1fd215fc10703b619cc15d81df00c610b41b58ce71e4216440bf8855109a44d443687eb01963ada148c2bb056a06b431f86f50eee08dc083836b004e0f6c3ca948711a245520efc2bb0126076c0838673056a10b41b58fe50b222134830829112fe077a148c36b06da041c7ed90670e15076e15d82b5085a018c46c86130b16041c1b5836d1fae163c7f083c50d02046c31d841f03be2134830906701963b220d6c06311b2162c08383e506d60f6c0d6829119d23f147e386730cc21d743b68f271e4a076c500873b1e4214447e14291835a018c46c86130b160aec08383e506d60f6c148842d0856283415f876f0cc2344c0ed42bf8a562874357830912e2041c4de8799057e1c14adc891f115e267c43b82fd0aba24440d49042852306b438c806311b2184c2c582bb06da0a4418a82b50ed61e140ef811b17ce107c1aa8353109e215488891350c36187412f85f9114621e443e88a7119256e43a98a24862b162c4ef82ba8523041c1f2836b07b63f846808fe50ce619843ac876f233e247cb5689bc835b1c6403186130576041c1b585f5052210b415a817f1e420c547cb822f12d624ac0d681f9229a37040688e48862b0db4083836b057610b47e88d01056a021c2fa8b77233a1cbc7ee8d2922962214724906122ea0324761429180c62364309858b020e0dac50e8a0d12e214ac35782910bd62524687828129c622bc43b855d0352271c18a86cb1e4e1e62148c6af020e1ca44cf9309115e21dc579855c83b70aec184842b0a0215fa031c8d900c6076c1484361adb215fa184c10707ca0dac1ed93eb1a290a461778a1d12e20c6455d899e83b7041c3a182bb07c60dc41b5836106de0f6c043842d0f061cc46888d0122be340c3398d0b1a2a1444248935a80c7162c15d806309760ad433586f703be0c243aa88d905760ad40d48613057e1aac453887922161dc44a18953125e1ba40ed829128422f3c4aa477183ba228c2c985f70c32221484e95a28613162c03184bb0dee19ac15d82b505de283c4a789bf12e6228c0fb89a110fe0c2486889ad06560d5a0efc8d903be1dc44a741df83be1d564da8b711269077e0ef8259057e250cadc95c70dd11bde33582bb0b16018c25d82b50dee08dc3e7863b057610b40d4810706d60db49df8b1f018e0f0a369c6450eaa224a355ca110d561b4a37bc58b00c612ec30986f7117a0db4083836b057610b47e881a923c24b4c06387ef1b8223b688a9078917b0db4083836b057610b47e88e49272e42943da81f920c23704438d17501963b0a37bc63b0b221d54427466b8576162c46c806309760ad421687790b1e19cc37b8351020e0dac4388fe50b22213c42a87b7226a4e5c130826503f219aa438c3510c7e09843fb87558fda4b4a37bc2ef12ee0c4c490466b820e0dac7298dcb018e2c7a2c8c10706d60db49c9841f07e23f6a2c7c1070ef20d4415d842d0c260f941b583db06da3f5c3408fe10cd60fc411b94b1083d12ee140846386ba1e6a140c2bb0856277a031c2ef11b2162c15d810707ca0dac1ed806305023c5c2f5809529660b1410881e10cca4af47cf428180c625c417788d90b160a042f581bd29650a064b882250576041c1b5836d1fae393c14081f1012a497c6e34281844a041c1f18033003e00c40ea95c1061204b49a9891080c72364083836b05023c5c0318673047e3e7a140c03305760ad42c586f705de236408383e3003e00c40e981d52b8208941898281061204b43aa859108c6163c31f9393109e444410795d30a561acc2ae8877117a12ec36e86f592aa09644e044bb810e0f941f1836b06de467437a87170e4e1ddc22b84ba8eab021c08383e506d60f6c339866b0eb234448ce46f785760ad404388d9020e0f941f1836b0066007c018823700c6074c0ea95c1044a0a04184812d08c6164433986551a222df22c8c10706d63ce2231c58f07ea118c9c9458f857610b4460446386d6021c08383e507c6213c42a87b710da468c3a7871726a646740538c4a80c70aec21686d7020e0dac1b68f171f2a334c7cb867307e23e7c20f858f0b22213c42a884d222244d44368835041e574c13094af23461acc37b83310aba21c488588090eaa018c231839291b3162c15d94c50ffe0ad4a694735820e1cd2102c5b3020e0f941b8836b06de0f6c61d8635040a1b1c3a081c311b24faca6687470ede43144ad8ce891b3041caa885b3057632e43a38297056d2306083836b1e5d1e2e9718e4a8ee309644df47498bea02f430c45e3aa921c0a15dc2bb0a42274c1f1836f07b60db449b87710bc650aca1c42bb93a61d2422e82bb0f12064ca5188d885771d2422e89d31392)))) (q (q (ReplayFast.packedGroup 6 0x4672066c0270db60dbc1b6846b11ba51e2016c2bb07ca0f8c1b5802d06da18a41e04063804e0aec1b5836d012a179c1e34033804e1b6c15d810706d600cc00f836d0bb61bac0ea919d132a018c7ca8f9b08c227da031c0270dd60aec2ed836b06de031c22b8062818f26644f981ab127d018e60289fb08ea2782018c0270576041c1b58033003e09c414b8693010e1bcc9de85db03aa271c66a402785760f941b5836d019a00c403180270856031c31885c70781031e03180cd06e20db433786790b51009e0318031004e03343cd87950cf23d42031c031004e033415d806329b21e6a031c0cd0576536403182bb100a239450b802700621e4c27a847f13e900c601380cd00c61cd401889b7018e09c4139899b05e226a2063c0630062031c4fe80cd020e1ce41f1836b07b61d1c79386e122be286c4fa84e51a15031e0318031142e0334083861305760dac21584d119fa278c3a386e108ee27d2018c0cd020e1cfc30982bb06d61b7c3a38cfd0856031a013c0cd004e1e1c39f80310dbe034a018c0270ede018c50d80cd0e7e1e1c01880d3818e1d1a018c10707c60dac1ed86e122be342c0c284e8804f033415d83e501a61de431a8631035a076c0ef802702fe329a013c0d307ca033408387790c6206b40ed877b0dba0f8c1b8836b003e00b4013803106da16a487d87590546467414884d7031a12f479841df81a60f9406681070ef218c40d681db0ef61b741f1837106d60db468781df0b521d648ce829109ae3fa40c684bc83bf018c06987791429076e066861300c60aec1b8836f0b6615ac2e390c5142e28644cd89a90dfa0be4bb240d3819a0aec1b5836d03be034c40280930f2219e41e241ad85860f9431a83132629034e066836b06de034c0d68679057d06b60ef81ac81a7033403182bb020e0f941b8836b06da034c31882b50cde19e42d48f350ffe2512069c1df00c60aec10281db0b8e034c50b4205819a018c15d810706d60db41e28d850ade177c2e38f0d03f225120efc2bb085a10ac3c841db820e0dac79a82bb012a076c3c79587194d076e1f184d70d79033615d80cd0b9a03340ed878f032252620edc063142e076c50c86ad019a25b415d82b5128a10b44db82591312077c3bb830d0caa27f44d4868105ea1bf42d985d729c2282c454872b10ce266c39384bf062e24320efc063136e286450b82bb056a2514160836b06da286c3ca833103be0c041ab8825085222aca718a0a83bf063c48641db819a018c4b68a1705760ad44a282c104fa1dac3c28a0b1436538c45890d103b6265c48641db936e2f2c3628259061e2622069c8e5090a278a066c97105760dc41b582050856077c1df8093019a42b42d740cd840a077c06682bb01a60efc04a810706d60db455481db1fae393c5ee8ec883bf081403181df142e0aec21589fd06de0db4a8b8487285623920efc1df040a0aec21586df0afe0aec102842b020e0dac06a8c490466140423141df80c6081415d842b020e0f941b5836f07b60db412b8dbf0502077c50b86610eba11aca8b41df820e0db41b58cf519f2028415d820508560dc41b781df0f361cc411941df8142041c1b5836d06a2077c4658fd683bf0aeca538205085600cc00f85c703be4422140d1690f6a4184083836b06da3f6c90080cf1d81095e102825706d6041c6c24257857610ac031805b22d200e43da87b9106a44541cb944500fd081615d836b06da0f0c10282bb012a018c1b5836d078228542e38033003e0754083836b138e3c32102c8c105760dac1b683c3040a041c1b5836d1e5908161f882bb0126018c0ef850d083a213441a831d0721077e1b5836f114215fa0edc10706d6095c7f940c786d60d82031c06303be031c33c81da818f018c0ef80c70576041c1f2836b06de0db46548f3519563cb43a396550c6202bc2b78e112ce20814286842b17c23cba102c18d0f35018e083836b00c63cda063c063020e0dac0638f3703bf23642c582bb03be0ad43158c1083bf23642d982bb040a30ec0bfc09514a5031e031858b020e0f941b5836f03be32a46558f370e8e19e4140863102fe15ac79780c706121162063c36d020e0dac79683f107ca19e46548cab0e8e18c42b78f0d07c6137479884bd0a1a10744269061062a3614063967122323842063c36d020e0dac79680c7247a3a1218ac36d020e0dac79683f107c632a4655874709ba3cc425e850d083a23b4428430985760dac1b786b50856115c36689de857f115c148c3e50d921b3431842818cf20aec402809305021cb439c86a503224f0c8ce42818576201433c81910f35077e15d836b06da1f2c031836b020e3fcc6878d110e8e0aec1f281ad085a05fc31841ad86d60db41e082ba80c70aec1b5836d00c606b4216919a83b7041c85141ad80c6184c1b8836b143a25c49a4899f057206b461d93091152432c0ed89a70b0e1b344f29413143e267c1778303208624420edc61300c628744b89349035a30ec4a481dd133e4c24453910b10f214ec0d490d503b61c6430e888f0fe2077c4de85b905e225a20efc58b06a21dbc1308a212afa4bcc342859283b7267c50f94cf0606063448841ad85760dac2ef937082ff0aec21587230b5d018e03188d90b160aec083817f12e2287450686af0a5606b42ae885d1152538c9848949133e277c0de85b0835b) (q (ReplayFast.packedGroup 6 0x18941cb8f0a91574ff46b5485d9146053406888ab03524ae40648d9110ba3cda455c0c905230224451814d052231cc7488cc71d1d0a4606888af115622c478682911b0122c6a7383171b2522be6c894e71e3122ae45180d10136178491e87c5222a20e48ed887691533dec1f648a7a5723d52269c3f109a5228e1ba93fd01923a2a450d68120d91a0e0a58682910b052cb4946cf8d9e50d2438c0cb1d210dd69fe88a127fa22141ba88a31172213c430849506ca0fc499e85f3114e12541f88365262621c2453d2b9248e15ec0988445246e53da451c0c91d0922860648e7e911f07ec6c0488587c6220e06888b910a2445406488799d0241e46b548779b1a41e478a487181923a421edc3db08450efe78d94f31b250dd61ba83bf0c2610640748755af463a2a1bac3bf06ea184c20c80e92f4639fa1bac3bf06ca12541f888b9109e2184416837526791b1607493a11d010efe36283bf10e23d5499d80c91ea61d549478f5690e30efc0688d8a877f577c1df485d85223a421dfc3bf01a236421dfc0c901a235fc6b583bf084e36341e98d928d8b21c4362805b07e221747894871abbe1b1606886c51b15219e879928c85234cec01e8b03247a450c1bc87c520c21ae488a8839109a0a44918485da0f61eb43d59115105a20d442892f12285215e78b94e71d91203e39f8bd3198d201630980891816331a362c3f10d891ffe1e48b188feb0f2456d42c188220b023f8d2bf20f51f6e20886b70b324c423e7c5150f950dd628a844906e91f2e39095f51a51183e208860e8f1f12a41f64789af463baa08ac11511711e0eab08d6c8ef7418491e4777882a0274303866d248e5adc94184450e322cd225bd28323425ada08ac36507e2213c98985fb222241b412a871f096e213441a884f105a1fb4a89914302291dc601e947e8c1f12a430783ec8ed73a14aef8d6a8eab109c7454395872a0e4232fc4150c0e19b431493eb0cbd0ad620a80e90c0e19b49f586310e960ad23a3c09d0bc1197e15a925b0cbd1c2e385923c8e6b181c92b473188321cae0748e908c4b3c642f08f148613181c3368309082a4faa18bc3f1062d10b61f8842c84231894991821128690a7ea548ef4842315b43109369053e0abc10893748e5351f4a2c47278fda583a279c15509e51c8e34284248e2b3e6c0748eae8e1708f45fb87c28e0b093c33146fb9d6603a47ce4493909e1fb4888819b0bf641b412a95a326264f2499e85450aaa1c6c11d849325a91bde20893ed22bd0e561f883652626125c3f6911107e20d949aa82550bf64c4c1ca85450aaa1bec8fe46f5847e4c2a365c60510811b16ad78d808d7b3adc8f18e968d6f10442d786aa8d6b3c3483c8d848d0b1a1442746ab88224fac84283ec8d0b1fb4a54466ba2da029a32fc74b0c610e660aa8237073106de28a9774803f007c0db4069803e01a20e3c01f038d195600f92668c97007c64c408b803e022a07cc01f01f103f600f80fc8c7f007cbca4629803e42221d0c01f074117e600f92ca8bc3007c4ac45df803e56620ddc01f0375175e00f957e8b9b007c94345b9803e197a2d8c01f228916be00f93b28b23007c9cc458f803e4ed22c3c01f252515fe00f907c8a03007c32544f5803e41221f6c01f07d913a600f903c806b007c01a42938bf6568c8cc829289cb444420a809d262641b412a848f0a761c641c689332329134e030949a89a31fb4888825526f64c4c98593c9097204f611d813c897f1284251946d2aad12f6113944e897708b431942b5803e19b48448c2b0569127606385ac88ef08f41cb44598292037c9644451889e15c4a1a443f9f5e48f21cbc2d90936056495487c30fa21fb41cb811e82af1804123960f211a42743f687c7101e1fd4449930d21024aa424e94af0c8a055c35b442d808654ca215d725071910a628a977087ab004c1ea967903610f8e1f1923c87cb213c42687ed20c241d4005908087c74184426950887b7456c42643d38c0e19bc9fa43bf82b2237a1d1cb73015e2a721cbc00f04390dc6b42895086df4c4c9eb436d8e2a0baa1b5c4910a22131a1b0c1fb24310c761e995a08633010c4414317a952215c20f4315960a52a2189c67924ad0c3e220946c861b007c8ae8415013a0e241c3856909a624cc64d4309803e181c844866d1856495a16fc6df2c490b063ae8ba082ef05dc90442bf893e4dfa15dc2f527910456295811507290ad61169386852307cc5614281a6b2108a13ec13922dd09be02c823b23d509b615e943284af4dcc1e44205847e07e452f41ed83a607440d186d10d51079e32e924283bf467c3cc401584da09bc00a41db863253520d6c73f0b2a4f4c1f38a6a835748548e2417f887a10fc9598b3e827f1b348e54111876a5214a8c909b0b9242ecba341078bea436a069c111027e1f6c16f40cd889a1362063c01f03ce07b401a406387e250a2019d3e5219e59aa018cdf303f636d2016cce10f35009e20283ad074a5bb41d1401f804e007c15d836b06da10ac1e086eb06de11440168027003e1e2415d880511d211e44f2402d803e0db41b7802d0a4211aa016c027003e1e244fb401f80c6009c15d802d0bb6178437580cd0062007c01989f714020dac1b784751142279200fc063020e0dac00f836d04e233d4ad98d0719aa11840634031819a009c36d89950062) (ReplayFast.packedGroup 6 0xafc0aa845d2e264c5a031c01500c600e43d14393aa96051c4024063a7fa018c45c884f0f6e1fb41c9968307e202944988a4f000204d4ae887150f6217e427247b19d5e032c6d847159b6a032c75a4625826a293a272ce95019636521c9d3fd00c65a0c1f883651172213c3db80a5149e001409c84d11b66032c7594063a7fa018cb4183f111724cfc427800500021fb483a95d11e26184c78d8e81013a1892031d68307e222e499f8a4f109e001488887ed00c63edc12a93c926f64c2c09ec2fb0279018e1f880632d0655b474083930f6236ca1c9d68307e24cfc74088b9109a20d4000839308ba574401b884f00c610641b282bf013a019c2d88fbb0e2a338c2724063842208c400a85b308321a04b4180150b660fc420c838f11724cfc5b9884f000a00041e480950fda41d40318ad31f7e16dc9a647b18f6236a2485c73f0a4e55ec5e9936b0c69241e22692fb0eb21e445f88796920714ec93e48d18cde332a3e6d1ed1bed1ba625183ec8b27084470c442d82161f321aac2111be90c5e2528cf0802b1ba400a88c8856b5e8c71d41f7a78a39aa032c2111c39005600a80650dd2240a00ac0651172213441a906110aa44d41f8804321ea111421685470a760c5c9d086e904220d9415a806120ce4c5c9e89423002a090412286d70b2603ac43f881103ee09941aa88d12cbe50343378e4491a3503479442b580ca0c5c37482111c36106410893a1085a14ec04488d1056a387a468c42d0a76106410893a111da3824303866d24662344318490380860fc487a82112cd923fe33c965e91db03a470346e9ac36019225dc607097517de2c986e90bee1862032c8ed2d0623b40328f1b11f74e4c47cc84f11eb1edc3f6893091e31c84b4e914a91db2324032831511d3084470f48e59aa64abc70348d98da211521cac4912ad507fe913956480cb01940ff968307291ec61f8836526864cfc45c8c0d181e00dc272884e872b032c9a18d8083ff01949fe81fe86eb00fc99f41ffad063a02032d3fd042201946fd837501cb032c6ad4065842201947028f17072a39b40ff8e732266032c22e80e51ac907fe108846101ca07fa1cac21107e2145420e8851222a41e40ffc0cb1ac901961088065019607fc3d888d9072a582410894f31ac5236630980890cbd0e5631d821107e223945fe8bf91ace11842898421109e213441a83948f630fc46ac88b92c02213471c8835092757ac89941ff80ca032c20a82111192124c303866d1aaa0fc40fc90790f621eac89a883503fe162c91c8664892708441f8836509262362472c46101c9124ea798d6117fa2fe42494065842201947008df9071e19cc29388e51c06127c87e882902fa1362472c21108c2144c0728d53077a2f12072c3f120f2489c9e34065842230c461a8df907e2145420e8851222a41e46a992af077a19cc5e28b730a42064c0c38195046a380c51c8abf175e0bbcae880e5057a2c6c197806520d5237e22e970e91bb00e488c48d9842253cc6b34493883e0dc424948d7894a051cb7e48d18e9608b2464c2111c1923069cb88bd8ef61ed2458c607123122bea8693969157483ca0c48a784622dca451c35d04590e660309061106a02ec1cc93168ca702d406c441787e2293a1dfc2111aa90dd610894f31c610a4620a88a7061908460688211077e0324455421181920dd4148865308320e3c10880d106ea0a440a48653077e129404d83f108320e3c45194ad100a105c1f68e910be6129420f884f2222186c38c92a691573a14af28d6a8ca7034432948a7988a0f22329c3bf06ea0a4404d838f0192194c74680c92c0235aa451c3bf1ad653cc740421181a212940a4804d2dea547495c9697013608441f68805082d0efe1df83750522223e0a48877894a5bf2433c7c7047a5bba1dfc0d1077d2176b3192c6877f0dd41488149071e0efca5688052f46018491e88671eb52016b75851b02d24edc07b97408ed71cbc26d4755a41641e21dfc75500c24e7c1df475586ea0a4404d838f0eaa194eb7585910a3605a407b86528eab0fc420f8851222a5bfc43b43758eaa228c1ba88050286229a3aac0c90eaa0dd6068880506ea050c95c876b10ba3cdcaef8d908ed7217406497a30ed5220e06f812e90f31244288948f08452176402829102864ae4064868307c63a441f883711d0520169fe88828feb46c4b6a46b58402223a269c0e91ad50a46064829109a639fa148c8a301920fc4148841f109e4444426814d06ca134c2fd82552ac61c648908e8c89a75e8c148c85d1e12228c0a682912a3a032442e80d108320e3c95c86b50b664c8c31584d304021fd2269cd951ada07ec26946b591460324068814d2572217435a8e7f29ce3be235ac8051b410a4642e8f090d6a0324451814d25720a4242ec8a310ba21e406488ab115e08042698e90915f032406893fd1af922ae2d980d1029a547420c838f2646294c064862b115608043ff487990ba03441f888790192364402d933b0402526c765487990ba1ad645180d1029a4ae41f8887900b64cec78686b501924afc74248799b0a44746c0485d9146053442e80c910f24ae49fe8e9090f303240688879115e3a4243cc41901120e3c0a6951d01a2084406488ab10f222c474082051d2522c6a7384271e3521e602696f501365b44458887925b63a32458d4e7047a))) (q (ReplayFast.packedGroup 6 0x16c01c94531e5e5adc94180a50f7244544ad94591e211aae30786aa80c7018c20b895f12aa1b624b3d4e71b352556947801512aa3c424afc0d10db1018e00a80631d11257694196b712b72adc92349599f5e49724a9d19f2651253e303866f0c65105e20b80151e8d24fe2878ac4882f253c49f8417002a03444a98955a9ce36224a9c0151e21253e20b893f0db201841fe801528de1f0c3db8949a72e3c4249fc93f0c0e2524114866f2219252620b80150db22514790813924a1251611396e4927f00547a58417127e1b645ef8943802a3cba49fc93f071e0f0400a8f2f04520054229966116d924fe00a8f2f1c5a3c423c7c6070f1e18a23e6d4531e5d105e3e680151d12105c065801524c2362249dca75031a2d9a49bcec325423aaa49ad54f1269069e25881a7088200d249ac69d09621a442c24933ae7e07ec6ac49318d3a0fb2497c83f12571f2491e486790ce51ba493d72b0cc92446458875d22262442490c4ad11da50d448dd4410c61246600a8e88922b15440fe87e6922343b412785050552404a476c09f25fa0fb2468d73f11a23772474ce2d1cc923960ea8535154d1dde3bb943491a35cfc0fd8dac9173433c05f86648f9b00547a547b1888203823c7c57b248e1dde55b86308e6b386c7088e2d1c191b6600a8e148c6f0a5c15182192c99105e00a84171d1203546fa4417819e0054031c0c91c29005603193430029095e1139232802b50f400a8257082d185e09a8d7e84af018c1f883650c6e22e200ac6171b220e3c00a80630c2e1b6412b80a7011204c420c8c091b0604e46c58cc7235d095e30b8d91002a089c36c801524f2185c03183f108320e3cb5582571b251b662da806307e25cc46c28617882e22e4031861707e20d9431bc84f09a31edc05280050fda444412a93c905f613421ccc3e707310d660a78359032d185e30b806307e25aaa30bd3fd0c2e21c49fe80150c6e15ec0328cc48c6f331431b80cb0db1105e20b80628db3018c1f88a4f11724cfc4268001106a4a34741813902663b942fc8e9c8c6f032c00a92790c0e089c45c884f10c2491c023922908aa10e404a86070af6089c31b8719248e1114b61802b2ebe3a2c48f8e8c8c2f4ff430b46cb8f6e505a30bc5b501963a122dad61b00c513966aa94eb1c310a4604e804f0521130e11396528933181c337866089271c7c2a4861687c71b5436c93a487a712643654391844e2342072ce0b02b23862031d3fd0986018c07288b9109a20d447494eb09250196337873480c7018cbd1806484234574027838d2bb64d9a031c0e500ca0184031821101120e44ae884e51ce90e4603280e500c2018c10895d107220f4c6314391802a49e403181158cde1ec2032c2111bea019402d95d101ca1e3c45c4065802a08441f18d5312ea019410883e31aa6039400a804f00c60e3c70288b9109a214441a885b269a14ec1c6811521fa0e421f1c01504220f8c2eb8bfa87c7018c072838f002a084420c80cb07c512de24d836e87c702740278bff05210196072801522ba018c1c782110832022425b807b00ca0d548d791d107c512de0728063071e0054108841911ca109c3e6857b248e43f41c8851301963814212884d10a220d442d811487c7181c33696b70e661aa484c8c368723032c7014115888a0fc41c784e108c2144c9318391091216d42938be881cb0f8c25b8211083223b430980e51c0203a472540e5842212dc476801500c603943bb85b30c760452072c613083203946fa48ed842212dc03180150832022447686070eee47442b7866d0986016cae889111c0239ac04e88a527e21ce435b49118422577c70847778986084425b891a898708444888d54896f12dc1f1c21107c6385a25bc4c3122a084425b8e170b66018c31d8015022b06a408a44b780c600548e8821101121ddc62d8e01096e39ba3bbc01500c608441f88515279e213c4308e1d0eee37d225bc6070cda491c04e8415096d23968e8808911ca109c04e84150196181c336924717fe12da48ac211071e130c03d922f071e005420c807b079249e403280630c7606a408a83f1071e005420c807b079222e44268835278e214488a88550f42013c100808308fe170429d838889874ff426147cd879249e46b344c384222464261821100c624641f88365083e213c48a80cb0bf6555499e87cd1c05245620f884f122a354a261c211002a018c21388b92372130a213c4271c0d130e303857b248e1114261871927dd130e48f85150986123c24a86291bee17e4701491f8a225862476c8ed1ca1039607480e4922b17ec1b78915091e229248dce1b2676384248cce0101963582474c21111d124566b093d51ac523a6af18dfa884f032c6b34355889a491a031c8e900c6109c1aa48c9a10637d2249c21107e22134af18835092639323c7c21107e2213441a93c708ba44cc70c45938036509a031c2111c3e018c46483f11172213c42a884d10da20d49e3845d0b26104c0b889148c17182c3c749158c0208fc9428645091e1d3c28548c9ac02018a1dfc6012b2d018e06583be802b005403188c8921b10f42354015802a4b1448646e58dce1b94838490da7fa243403182111223032c6fa490d80c60efa279c41504be08dc279904a8f631cfc39a85270aee15941be94548f470b644ae4715909e444483644e59052) (q (ReplayFast.packedGroup 6 0x15062068de50b3a1d74872418387e6549420e4085810a266c0fb408583ee021402a926e810b07dc279857f00b618ec0c1808501b207dc46f8988810b07f469d8d3f272e454c6a6808524de1ef4465800b00ae01643d082bd065a4154408854110fe121c2cb85be830715fc4c481f709e6060c4d689b32e9208dc8b487bd226a353428689a8936740a481f8fe6935b3b9cb978ec4830707dc0c18d4c935300fc206866f0eba12640ba859d1f165d8c08e825b1f9e0d443a087968307060c04248c782aa231a4cbd4531b89237e4d3974889e7145427948c7826a125405144f39a9a07de70b81f7092214441f984f3131226ac039840d084621344248e1b0b3a231c87241f7931213cc4d48989135613cc4d0803b00e6103446f927f0b3a08dc87283ab03ee13e431441f7807639340fb91f307a2575a46fd5591c9d231e46f83aa89e726844638423109a212442a9135092214441f98989135607f403986070cde13ca463c515135602743038989081a15fc4d081fd0b6608544cb89ad118e4a0a4d8d1650849231e0fe840d084a215442891350f42445491c8073239a51ac27d83ab1656162c46349ad9c9a5d2411b96c117a926ae2bf80d893535cbc70d49a18afe35524c4c98900b63cf24c4c9891341269e11b915293470fdc9e79359268d0a0614093469343016c709457f819615fa4a4ceab12923eb24cbc0432ab1264ea1d93c091d3002483147a3847a4ce22fcc5f91d8115fe068857e834f069c258843d2bcd17e67e08f6d08ee3f522bfc7a30afe17e49d688e91e224eb49508f4a91d323a471a45f98bf23cbc3d1c57f275a01b42fc87a3132e264a4cdc3f306e9265e3a5814f2a962bf4032866f0a4e0d7434387970f361614590875f1776537c0cb499392aa1e8a03ac16d00e925de36086f28f4715fc2fc87a312ee4eb44cb899328a6265e76289891d4d25de3d1952b0f4617e41fb89772a12265611e96ba93273ab49508ee692ef0dd47cc47a38bf215fc9d68e111bea383402189072a4239b22bfc9771326265c02d85f90f4615fc336860716b6505c3dc8a4b045a240c919457f8f463b047ca803f272e1edc427857f27f23f522bfc6070afe3db411e811d2a963f023d1cdfd1c8e38cc02183f70cda181c3d1874b16de18c23d1c6071c82265472c85e10dde15fc711822d216e1e8a4cace330086144ca0f884f105a0de429d950a9327016c2fc899500b617e44c989990082016c4cd899faa523aa24cdd39700821ee4525922b2d963b524cccec11fae18947ca499780b617e44cb89991fa118e611686389333016c72a94531fed265e02d85f9132e2664020805b28a654a476849999d823e544578fd2932f37f47238e572ee638ca4cacfa11caa3fec9508fd0932737f47238e5b1c66241e1fb911c8bf34abc2fc8907076201b420682e922ae1a5c8e98ad5192e2bf422692b30426552c11689932da6021c4b749938e66181c116939d0c9e1c5c89290b7227a52d2483c5f9255e016c4838fa11d9e39543128ffa920f384c4838cdd2d963232483c049255e184c044811580ca19bc08a85270e7e15dc483838692ff433c33145f98bf20ec403682e92a36474c2bb9300842742ecba38213053a11b22fcc5f912ef016c79d45f980b64abc2fc8fa31da2395c801862583f632922fcc05b12fe25dc2fc89931d523d9c1fb8624932725dc4c4d737272d25de9578dfd1cb638cc0fd83f712ee4f3a4bfc97f00b626247548fa527f2262e42787b7109a41843f697ae9313016c4b681b692ff016c9578dfd1cb6396471981fb084625de42a8973a26a525248dc60727d64a0c60c891a92db0fcc1fb8ed292d7213c430891e92231044303866f0a4224424b3c2d9158d24ce4998d6480d701ac06e80349237129c48d838c904f0a2c368857728491fc6b6b8e828db310f42584417904e3762031c03f1e21016e02d806325724a3c0a68416826f04dc712455b8eb21e42031c55b0db1016e03180151e22259c2ad87f10db2181c04d8591019200546ba8edd00b61d524b3c7f10ab6034400a8dff18b238d462a86290cbe128425188e91c92257e97d80648fe3235c303855b12be25ac04d8591002a1fc46ed94e71f591fc62ad895f12d600544b38f21110a01344ac87f092cf00544a48477002a259a3f8c0150fe23dba4b5c0151c6a539c6af495f8ab6257a4a4c4771ed1246611594c08fe3018400a8d9b0fe23da22adc06311ae156c48c806312d6252400a860717be25b42bd84c31e4249444b8c1331e0125b600a8fdf12b23dba4a4c55b123225ac4a4495980c225624a4c0151e92005499587b5129125ae2ad8063014200541c786072a9615fc7909203045a2a644b590fd248d25ae7618f6f026649424b4c53b00c9156e065855a92b718a425180650cde159c2bc909892ab08b490148bd888a4e123f0c1350fc1156e00a8d8924ee00546c48015117a156c9308f4a928703f4238455b80b6184c31d85b30ab522f60318015071e250c45e91af1e2122f605080150c0e19b49b996b70e9608b4303866d2d6e1ccc3a2835523a21d9665a8cb10d5105ce0b987648ab7505c92f929d21f21ed43dc81f30d7220d488a855b24925452031c0151e8e018c20b895512b6005479792af1b1222f48b4495b80c62f7c4aac063082e19b430380151d12027420a80cb1b12) (ReplayFast.packedGroup 6 0x5cfc42a913504be08f40ed8ea48e8f08f4757465f807a5562140c36b00ee3c5c786803d26be3a0203bc07d2dce01dc140805b0afe361a140c07d0c2602241408607013610441f684a70c1e197c33693eb21ce18c439c87da8cbf539c03e805b00ee0dac140809b0c1e184c044865f0c0e10441f684a7191a4bec48894348cbf539c76089151da90a061b5807700b60a0432f456b92d6108a140c05b1d0e0a042b5465fa9ce3b42319c055293515aea738ed280ef01f403b836b034f184c044866f034d01de2bf807d06d618cc0f4821500ee026c959836d05f7197c2b581fb03b719bc5698aff015e29a417b82f305f62bbc5848b430586076a32fcd711e4a365c6dd83f702b21e8a0f4c09b25661034303927f0cda07a2319c36b00fa184c04485590b2e096e337825a8ab3026c95984ad095e1034303866d27d6439c2ac45978afe0f2c10a866f28022c622b5cd7b1bd611dc6d04547a33e269417344f38536168c493408581364acc25684af2af2181c33690e7270e18c404d92b3015e19bc303854680ef01f404d8077081a184c0448085009a19bc48d40858cde02141b5807d01364acc206857f0c0e13cc10a83cb0b0d069e206860727d6026c95984a70c1e22c43ae86612226168c12786a9067a1ce4616879280ef19bc03e808506d615ac026860701364acc20687770aee5ccc0d38077124e0e7c54b9540834f10340d3870f0b5e444c333824f05320cf437987928ad719bc1b5808500fa026c959840d0c0e13cc206860706d6021403e809b256615fc10a89350c6216bc258843d2bce249c2b581a7073e161eb9f8b188ad7005c29cc3cb23a513ce93f81e98b3a13040f48926834f10340d344c1881a167487283ab0e1e2c02042c66f010904560a1951c810b01f4309808904b6103430393eb01364acc25684af0afe0214279853b21ce085429c856b0d8e1b3408a973f0982539c76244c187962c742608b108ad714e403e809b2566103430393eb0c26022427992650a5a026c95984ab081a181c25689270abf0ab423695e68a7315fc03e809b256612bc206860727d6184c04484ad09e6439c10a853b04b6021429c86c70d9a0454b9f8ab51e6114e603e857f01364acc257840d0c0e4fac3098089095a13cc873825b160e4992279c07d0c260224206860727d6026c95986310a720dae064807c84b7103430393eb013624849594085881a181c9f5807d01364acc25684af0956184c044857f04b618ccabd853b21ce1b1c38c9265160e0454042425b80fa026c30980890afe0dac2798a53015e096a1b5c36b00fa103430393eb01364acc30980890ab318c429cc1a50e7249920d2c40d0b4614e40d2892686d701f404d92b30c26022430380af06d6151e3178739081a4fac932881b0b4614e444d8665005e0304093436b80fa026c05786070c2602242bf863109e6294c12dd73f14d10456b9f87e6810b181c9f58613011223b4256926521ce14b43328237010a0fdc02a80bb0f861f144309115211e3fb41b58fe8810b3b1443c8ec680fb01f40428f1080fb021402d8f3b010a15fc08a8d5f00fa539c6ff421da3e6471ca2c407d80fa5cbc04281151c92314c62b857f1abe10342ce927f046e01cc2af83ab1cc211740fc91f30892066c418882b1066421c89a908d0f6615642a3921d043a0f5c30281f928b2096c041800900ae016415e832b108a41c208ac57f01b201f4b978085022a157e2ce840d013a01cc32f85e12f3d13ce20686070cda4fac2b5855f024b499495941158f9a3d1a03ec0851c2a15fc06c803f014a15fc042807d022a234427987bd226a18a425084a300e61d2c042825f046e47340c384fb280a2eec2278764822b255403ec07d010a385203ec57f01b215fc10a808511a201f46ee8dd9022a366c09a8073081a19bc2cb9152822b15fc042807d0e8e377203ec07d010a3d1a03ec1150afe085404288d100fa19bc09244c7846e51aa092c03f014a1ee488a86070e8218c429d90550016516203ec03f014a18a4039840d010a3c8409c807d22a6232c11b91cd2482049452e8a5705ea18b4536407d810a3c8409c87bb212a18a4247809d081a181c116939d0c66161c38c853b098e120c03e487f80e649aa3a3c073081a269c935459794d208dc92044f389e6021479745418f72445491844f3810a15fc2798e65122a357a279d2a1022b3d2c042c05b022a3c3c08a8e0d022a15fc0428d8089770fcc1fb8db10e8e35ba042c115010a15fc25d80d9007219bc31484a1094602742f095790c2602242a092fb09e51506303854089e75eb47cd44bb810a19bc3038b5b2ab612ea08ac115134215fc06c80850afe045404e85e11336363208ac11500b613cc7094115810a184c044857f022a197c06c41158b2e0fcc0428afd09e600ec43f88df2e7e262408a8c372446310a08ac613011201942bb8565209a4acc00c8114931337ec9118e2091bf0214abc8613011218a425184a112be15fcb9f82150cde0f2c58c487f8b2e0fcc279911d1c35165e4d584f3010a02742f08e1889e715fc27980d88a8318c43a584ba89e7021430980890cbe5cfc4b4926d19d902162bf80851b02021478980851c1a07de01c8515171102162bf898903ee13cc04285411336378a2a0c541007e454ca9482372e9235da2a0c5411bc63794b9796231b85)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x184c29d857b158204940e581b901b202740398035022614e2092c09f024909d63fd8f20849b151c38882e322261a520bfc2c3174a2e7417c8bb4822b045403b96cd081a181c33793eb0322156439c872d224e0934023806d0122024cad981d52906474c354802b02fd09362ac872d0e721034303866f27d601dcb6680d921ae064c0c0809d00e647343548b210f32470c32e843d0755045608a8153013e063c0be818d0ab201dcb6686070cde4f0c39c872d23da0934023806d019612d404a921123a649948958274896b5b342068607096a49943548547110509360c7818d0cde4f0c0be815300ee5b3430380d9049a3c1486b8af0822b19bc08a46ab900e386a27fca95151e0bc45434273973e0bf45d74115822a156403b96cd04e6011c04a8aa304ef103404f92110ec909ce2ac840d0c0e045403b96cd01b22f1c4718073113609cc5568277221a054213bc09d09fe13a2139c76502ca09dc09341158cde01dc2ac8709096a1e34206811505ca554c870829b0532032c0f49123049e065c3b69328822b01dc38484b5081a181c9f585590e725b3439686a9008e1e3492a81d5005606848e186ab087a04543b486f30cce0a64065824e822b2ab4229811504e6227cb84850d014e032c3db8f4b1e6a213ca0f90b28f1b5b3420687658c0e4fac39c872d24ca151cb24470981b2156404e840d0b5e181c8e180772d9a4fac126889b0e122a8c39c83cb11a64244923470982ca55dc09384ad0e1209dcadd85928bbf3b94a958fe684eb10348f8812f233e151c33382e3049d04b62068129025a47c48768952849b103413a824c8b2f2a54534825914fd15fe8cf89a5216d0b1e7908f2507e6107442787b7014e0b1c71f45598cde131227fc7b10c511316303863089832a84b2d8a92811b02345408a8905ea2a0a25dc9dd14061214470442d881a119425383ab0c9e142a1edc4a92b990db6370956886d71034abc8b74869b28c45c3847f16fd0d264dc82f113390cee036840d27d6249c1cd842c864f5534a6f84ff22250bee889824f0ccd0b0eb4f8ba305e22eb2140c79b0eb24962139c11504e6399487b8fe084e709cc87b8fed098a3fa2139ce73098a39b209bc1371e4108664718273043109d61a683490ccd09ce828878c826f591409b8e6084b729f45378a7083fb3c947418f2307b63bea0f4c75d0a421e620a8c3cb153904565348aaf156502169608fe680fb0d44078407780ee016c79d807d010a026c95984a30c0e54d408a822b02a21d2cb2981e905da07a414c833b218e0ca20f4c327064a0b0c863411580ee15fc6c480771e4201f404286072a6a026c2f0836b12920dac03b811483b708f40d34115a9ce3a22042c07d2dce01f408a809b25660214260807303d10216336840d0c0e16743ef809b256612ac2568085054a0a8c5ae41158afe01dc6c480771e2201f40ed807706d62214026811483b701dc788807d0b2e0dac0ed80770afe234410a809b256610341b6825b0c1e129c3038b7500fa01dc79082750ab2539c0fe425b80fa026c95981db06da15fc2cb836b00ee234410a825b0a763c8414082731e42259c74d428183fa09ce0cd906e84b72bd484f943483fb02bc76d97611d35076e03b857f11a208541b581db00fa026c95984ab00ee3c840fe827104e60a8415197992d36323c692824f00a6100499b8ad905e22b5a0fec25b00f9076e03b836b0229069e02a840124621f0405d4115822a539c7614115822a38b476f41158076252c7a5407780fa026c02d86070c26022403b85e1034e04543368309123207f47d28ea91f22076c23b8f6683fb15fc0d3805b1b0e01dc08a81a700b6184c044830903fa15b403241fd83f2539c76089690fcd076e03b888f00f9045602d81a71e1e01f4b7381a70afe016c6c3857f00b601f403b81a7042a026c2f0836b022a0a040fe81db26460534a8e862b0ffd0a067e590091efa11dc76a411580b6069c03e80770afe085425281491e8207f40ed9323022a5be4315837d1631076e1e2866f1631069e03e809b00ee184c0448607081a4acc25081a70cda4fac2ef8064834f01f403b86072a6a026c2f0857f034e0a04115941d2ca600dc026853b05f60324b9f81db07e654cc7b292231d4d0bee25d95331b510a06303857f00fa01dc04d953506d6069c2f082811b6236546d384771add0a0603e809b2566181c03b95350afe0dac1b681a7042a1784140973f03b60fcc3b2841e83b73e6c3b88eae834f15fc03e8077034e076c115941d009a363c7168d8483b701f404d92b30c0e01dca9a857f034e03241b682150bc20bea0d3c07d2dce15fc10a836b034e07f403e809b2566181c03b953506da0a0448a81db29ce3ada140c07d01364acc30380770c2602242068b750942128c4af41a780fa026c959860700ee184c044836b081a2dd425084a3034e257c42b41a786e601f403b836b0afe0854303953501364acc1b6814d034e0f2c0fc8a6115f20bdc1798b28834f539c75e407780fa5b9c03b805b1e1e0dac03e81a705011dde01e935e8ab34bec4a74281850215fc03b8d80850301f4309808905020216042855903d1021604d92b300e60214260428180fa01dc2bf82812e363ed41f980c90c663ab2140c07d06d615fc10a828100ee026c95987a306da1dda3d1c6130112096a3bbd5d90ecb) (ReplayFast.packedGroup 6 0x1c12260cff904ef3f5413b8e588387184c02d8045054e019c3b4877f0c0e01dc33784732e5a1d0439f871901b2105440d91130cc24ca444d85350b5a08dc0e182e50b2607540278629078a13040ba8153155a0bc65468a8505e22a4a260c2371e821a74060812702623cec2608dcf226e395a260c8791e7d12d695c857b078a238ca2d81892e1511ce02280770af60f0402d80450c260a9c033866f0c5e2dca233cffb20123f5c72d900309220104288813928a100ce019829b08cd05460a893e488cf068494843db9c2643ac1b5d5e921f10d6e3eb84248693400c7fd856b2011044e08981ce80d701aca3642a78112345a033c06708220114303866f0eba2e8431841b587ee293a063c8d90b25019e303866f00ce18c2038c2a706820cf44bf406780ee500c038857b0382019c02283c10cde011402d80c715d6347a063c35f06b606d403b4067a80601dc0dc85790ace01c4023866f008a181ca6580c7013a1054033895b0c522e8401a870f24ca110425840c780ee15ec02283c1018d0496bcb8442818f016c0228077280608a433782270af6073c0e480c7024a1e5a063c1cf0a4e063c14084c080e3500c337860700e2294c31840718cde181c318807100ee0114a0182290cde016c303853b0ace15ec2bc81cb078a036404e841512b618a49f58ba101fa1c3c93284b108821dd4b3580c7006501c63378071098908269f28e5b2006514c7eb4125a33e440a038c077280608a406c841500ee500c114812500ee19bca6580450c0e2e843ac946d2806072c0dc822908820364bcb8071117106d6023819127cd01ae0238209036a01acad4433b88ee388a187cc51202a33e2163ce4702723f4a140cf2d04ea25b4ab68e1284ef25b4ab6427188821aa20e7cf211c823c94b118fc083873f2c72091371b6d04860a9819681fb3fec6e990032012188c7eb40ab81fa11ca022c0770c2601140558cbd0cda1034303859d0fbe43949f5856f24fe5b343b687690ede581c140820b03b2119c92540ab808a0216336860700ee15bc31840758b3a103403981ef075644ac27485eb0de21bac15984670d510116042873f010a070c2f0809d015601dc92a8afd096606a402d861300ea09c414b82a105461a4c044804519fa333cbcc824f0de634ac020898f131a25e408e86ad0dce048203ac08500ee070c2f0802b005202ac92a8afd2d9a181caa586ef216e0f6c24f851b09ae4484377840d00da0db4023818902fa01d48c995a9056e04fc0ea41c380ee02ac023808515fa184c0e182a505420a8c04485d7242234946678c8f2f3205ec127891c83871034055806d06da01dc04296cd0c0e070c13b87450e66221c82686a9005601b4023818d032a136421b90e1074a02540ea862f039d09de0e1840d015601b41b68077010a5b340328579209a09660c6931c8387021439f80850cde01dc03292030392181c20681c315fa09642bf83e901365bf409882771e423c941f98a4f1c1d0adea6384d684ef0d244c8425980ee02ac206806d06da021430391c309461284a36806483871034055806d06da01dc92a80852d9a181c11384c30e9653042bc904d25661034036814f065213740e190c1075619444b0892904b2255a126d2ef05f502ae05580650109049631480d8815701dc2bc80852d9a02ac15582a1209a0492055c0770af215ec29d80852d9a184c126812501564132126c40d0c0e0abcabc824f147502ae0558ac083fb2e0c5174099881a01b41b68ad502160262096c2011e95021603b89450109049630391c30c52026c06c411582ca04a2042c66f00ee181c042822901364acc95c80c9081a012c3098115197a15e41b586350b5e51b422091f1087210f40c4945b113e1da4333824f05321bca08ac08500ee08a44a7411396ce2d5c1788b5e810b19bc0428077022a15e45f88077022a044c0428607081a4bbc0c881950af243640658185024a2ab40c6835f025a080c15b90d711fa12d2096c57b00da011c303809903fa4844096947305860cea096c1b90c5e156c09641fd88a65e0a096c40d00da0db40239211006a0c3c9594125808e15e4b668124810b044c0368077008e04542bc96cd010a0b9414381c32c660a7404c977f024a054c556812d0377244c4808485119d04b60dd87b125650216337840d022601b41b68077022a15e40428b210126064c56a91d303d21e64b82875f0215021603b8113008e04542bc96cd010a04940a940858226032c0368077022a02140fe90d7025a025485c84f523a607a489541fd813e2ab4487412d80ee51cc2bd8453081a01b41b680470af25b3430380990586073c493802b073604b439686b704ee0bac5568a7303fa3c82096c40d0c0e55ec09684430afe0932042c11300ee011c08a85790af614ecb66840d0c0e18bc09291e5155a15fc0468f21010a0b1a25ac40d00da0db4023809923a606d407e95a8810b144c28a8085227d0b8eb9e8f20859729cc7904125881a01b41b6809f24220492089c66f022a103403b96cd0c0e4fac86b8579022604940a942c38036566a126ca2d28d905465e382cb0431044e03b81150226036486b824d155a15ec0a8424d813a103430393eb0af25b3493281652aee19540b18129233e093400d802f05860b9486c87928587073c16882cb0f25044e303840d00ee5b3408a857927d6)) (q (ReplayFast.packedGroup 6 0x64c1a4836b227e2f121b5c247103214ec2f6858b0e06224c44c87b70f9246f21a4ce771fe2541c816431b9dca380c187d4531d8d07be0659735275a0edc187812b87ee04ac71c8fb51f7a14540f7412b8636091c095913f272e20643d387bd0a7607c443686a70bd904ae1fb812b08423174167c855059e213218dce77115e40b2187cee51c063bc475783f5036d0c2e72680e91c050c267a480151cb2032c178c11320b23b4a16fd7a31da50b4620783af00e60e9c2cd9689009a1d5a167c4f7226a21b43f542c78f7a21b489a87b51a0a3b1c3f58ff083bb17d4123840310321e9c840914122ea4c34a57864303ba518c02e833924750b161298b9683471d0c8ae804f06ba33c4a06852709461284826879b23de068ca6190af03a90b0684691350bf60aac11e961723550ae63e4880a855f1d344a0857d07190aae2fd8255047a56dc8a642a78a9a07ec01f87e8850b515cab34281804a522420796f084e7397c1ba8fa884d315dc3184257847e23d48c542199f06126c7c0420b85b22eaa101d2d91fbd07f630086d283df10840ecc84d20c2213c3db8247237904ae01f8d4a81ff036c0fe40dd94f62d6417b8b62812b05140954085807201046e0405b9ffe016c7f2407787ce128c250946d0c6101c61f2939280b739a45ef8ee2808b01544334033af2e00d444e8716803f0114309805b054e021439680330cda181c04a841527d601dc8e887390d52007c0f7835f228e44c403780dd032203fc21e8628803f025406580450c26016c15380850e7200cc3368607012a10549f5807723a21cb4354856f0722206c04e830912ba4a3c00f876903b218a4220807083b31da40f7841523a2080c10581d9226201bc06283c3208e17a2101c769082a49ec8e0960724822ea453d401f808a184c02d82a7010a1ce4019866d0c0e025420a93eb00ee474439686a90ade0e442a3881b013a0c244ae928f09324ca410c8629088210f400f8071840602740ec806f09d1007e04e86f10ba201c48d4806f003e030407f818917520bc210cc03300ee0114309805b054e0254947856f072219b420a8607010a1cb42a3809d0612257410c8799078601c45b38b5f031e0bcc53a4219806619b404a8415093217445b9420980725eb2033c0671e790216042803284070f0c5a041cf8e2615fa0e1c4a108b100c6b9f803081df127c07740ab857202aa0dfc56f04ad04fe370813e82a3102c9f0411387e225b207ec3f32c0903e6043861e81571abc1344025875e0092035c2af00d50256019809500ee4a3c95780d8812b01dc019856f00ca025204bc96d1ff21004767409580b6011403b8033251e025404b805b008a01dc019928f06d6384a04bcfd11d82391c7e082c70369025601980770ade0254106866d00b601149478227097a34bc18d938706160f6c53d409580ee00cc94780d880e339047e094531f9101ae155824f05bd01a607c817a80cf5c4470940338c26016c02282a700ee019c337873f00661e3c03b80330c0e19bc2bd9247088a184c02d8045054e019c39f804f00d21dbc38c824d082201ac055834880d701dc0198095098500ce309805b008a0a9c03387410e7e19bc03b860700665cb40358fd720063f2cb2e8e5a80d701dc02d80450cde184c15380670e7e01a43c0878702260f0401986072e5a0364023876f01fa273c13d820310021b7c29a824d11620e840c6914707ba130440b816307b500ce02d804502260f0430982a700ce01a43b787810e5a1d0439f866f0e3201dc303862f038a0b040388ba107c2025c03580331ff63f5c8019009089215aa089c0cb008a184c02d82a700ce01a43b786070cde10545d08781078a05447a040fd80ee011c02d80450cde184c153806700d202ae3c090e111c901ae29d8613054e01ac068830e812f0714317853b01b20f1407e84b5006501a603480cb015501a603b81c3015601a404ac09524f101a6337811303d2016c0228613054e019c3a0860700ee19bc239972d022602ac023873f0e32073c23384c100d21db41e089cf04f62dcc0c3818f0a6a0e8404b8bbf09da0a04526406980b6011430982a700ce1cfc30380770cde11ccb9687410e32073c23381130156011c0e193c30f321d7cad483c1139e09ec29a90e30cb601a449841138386184c02d8045054e019c39c8a42815701dc337861300b6011415380670e7e130c3c781c30c26016c02282a70cde019c10481e9008a0f140e18607178e184c02d82a70cde130c20a8219059e0b14033874100ee11ccb96872d0a8e082439f8719039e044c0df81b308ce0f1404e827b21c61a8c05583c5146a073c0c7827309fd08265e388e30ed20b44894905103c2198a0e1c2850196016c0228613054e019c03b866f050a1cfc3c7805b008a184c15380670c0e01dc33784732e5a070c39f83c504110a160e180770cde11cc309805b008a0a9c03387410e7e1c642618539098a491c93c84450692011c55388e52e4a554c14d82848a7319bc0e181e8898b184c02d8045054e019c03b866f08e6181cb9681c30e821cfc38c81cf08ce0f049f244c38c0e01dc33784732e5a03620e1c4730c26016c02282a700ce1d0433780770c0e1da40e1804709861054330853505ca0752261c07708e6070c023861300b6011415380670ed219bc39c94c30de6075414d82990a6a) (q (ReplayFast.packedGroup 6 0x37621f2cdad272e1ed442487bd10da143c1f28459869235d21f2c3af285a330481f845d0b163784b9c83ff046e560c278438b99e23c821a6c06301c6362470a82df1e750c3e82c8eda85bf50bc8b4406381a20ef4a77806281230d24744406381220b7c0318e1485bf0ef413b974705d242ec1d485c5201909de85c900c80c702449d683bd04ee0ea4806853b0b925d1c0c9819100c60f94052427781224eb402483bd04ee42ec031838b0a7602943de912d041e3d3a13bc091275a032c02483bd01c62c340f889d1061e0b7c24882770693100482c42779d563b8c13b939685bf3eac76d950f2035024607180910692315472a84610de20b7c36d8049077a03cc931847107160aa42ee93e68693038c065834905be11847678097812e41621a4c3bd0691024670a83bd069a064c0c8809100c617c4052853b07cb1ef489693310c390f6e7fb91db1db50d361de834904620d321a4c04924c60e1a16fc23116fd09de1ff928881c7038c7a4827705be0d2481a8fef08ce37b21a4c2df04ee038c7a4834908b203241f2944d07b50d2613b80d91e92038c00a82df097a09dc1a480b501d201cc207830b1b8a00e48b4835b0402232c89b8ced267e458c3de850d06a208dc00487190f42473443f92410f3605540b58f7309d243fc26f8fe685bf3d6c7a482df01925e8c74642df84ee036416f8e1886d7097c041823b0472040c8fc42df9e92038c13b836b05be005402784c3098a3634027897d2af2080401c916906b6232c89b933f0f7a14341a8823707a245c489687a1239a1c649c6816b09d913162628201007245a41ad88cb226e4cfc3de850d06a208dc1e89171225a1e848e687190c3205ac29d8b5309db1e6c274c40f00e61b8c2df9235254913162078de30a2a109442787b70fda029cb3d8135046e21fc6cf44c39ba20f241008adb07110b7e1b58f4904ee038c7398deb22d21edc42787bd225a00e400a90091a86351402782df2bb24fdc99f8425081a40a477683d10a1a4574186938d013a0df4260c44d086b30bc7bd8c5e86d709dc07182151eb210d4184c23115a509de06882771e920c2473a836b1fdd0c2613b8f4901c60d2418488b50196069476344bda012396445a8fd484ef03447a480e304ee39d425ac0cb1dde26549fb4277896a09dc06597a300920054769806d07622dcc4e784bd225600d427481b92e8e4f94a5e9466897b005476991d31de24e4c1c4884f0a764bd225ac27708e60ec44e7970088e7005472c91d71f4909de73980cb04ed119e074803d26be3bba22ccfed01d25e8c7764441948e5504660852d242510d610081fb1b610e8e27a974686d703a402095291ddd0d267f68e7301d20104a948eec86135e8c18542dfa06e59046f542779dda06961fb9058822b07ec9c840e385be04547a4801501c634c46a3900b1fde149c0748eef04ee026c0a680d11bda00f4581934122860de481c84450a7610349d584df2702128439d81a50c9509de1fb956d1ce9038e7a482df022a038c064836b07ca09dcbd1836301a235e47788527007a0fd417bd0f506de11146a44277af464e84068814d192a324c6bc8eaf0a4e52b48e88f2504ee1114ac093aa84ef17ec01e914321ea20c4896908d0c361c6426d952f07ce3a7c8c191d881c73d2416f80e301b209dc9d683b71c320bdc02094a5060f54a477842f79d8e0d247f84277802a09da071cf4905be04540748e4d019637148b487bd211a44d48969191007200547ea8073081e149c6849641267e3fc41e783d122e2167430c87190d660eaca978f7301c6137ca0696352481038e22e8445086e11b4071816b239a08dc98594af0442003c0ce819f086a09aa16fcf5b1e92005408a830908a20b7c1d783a32d120ebc29384591e4a0a2c5cf830305ee0bf45ed8ba7060e2eba16fc0c905bd0c267a481150612110406c4459a81633c41ae93c3004911067a48115002a3cfc1d795792d1250b4b8283f1804a08d2184c015077a25d40658309061f1a5c11accf1046a2dca184ce591da65b2c7d241159eb60c3c18481151e9203441f897a31dc90fc61ed95d9109e20b48f983e5af463b1a1edd7a31af10f16a9083c380024e7a1b5c01505bd0c3e18480e91e650c2608a8f4906120c3c1d78a470a76550418d836b1a763b943a4902c86d7291c29d87152bb10c6e1d7859d081a5c74358430f802a044c8008ed32a065422184c1b7002a3cfa0dbc04d075e25f45239541285a1584095c589027d04567a4812b022a39d48158ded007206dc7f780e92a423bba0dbce75002a402c06c83af081e40fca16903907ea351c1e181b6822b3d24095811506120c3c7358e4d0cbe358a187c5df132e00e4a94830e861304547a4812b01d239347f381f71b8904561848f49025603641d7840f207e50b4abc912b07860c6c7358d631cee44fc71c95d90e5227445e2884d2d2256fc0c7848f022a389a18dc36b06350f0eb8285750a120f0621b83a188da0a74154816b07234c1c904436b87ea0dac28a93df1f690daebba9119007236c218dd02d03ee37ba184cf490256005472c900103ee3742095cf49025639d4815801520164eb481c83f503de541c7f741ef802a402c9d6903907ea5cd40dbc1b71f7504ae7a48309019607bc095831a86931e9c0f8836a82570fdc0f793ad076e04ac023820d161a) (ReplayFast.packedGroup 6 0x1534773427d811600bc07183f304fa0ebc523853b0747144c9aa427d837a09f401780e3042a144cbb885fb07e64d541d183f19af615346b743a3ae7e251caaa8e8a837b09f40459689005e038c1f9868307460534a8e85130842213c42691110bf65dc412a8719037a149c4ff952f0f0506f6bb88e83037a080474743a3811609f4b44802f01c6144c1f9842110a24454427911110c21a0c2fd977107460bfc74543a39d7a3aec6b8820129ea4f5217fd5a510a61f2a0ded16706020bfc53481bd150d09f6064808a8413005470941c1aeea3c3a055c1fb0a9a06c2045c0e3005e022c0558167002a144c06597711bf902ae05583b1114d02ae1d88513178a2dccb9a823305de0ec40248193030e0654ba38a39157e2ebc9d481bd0382551c5ec8b9f179a02ac412413b8a4e01241d88387089a47142b4915d2e6a032c03681a3046607344b7921104fa48fc1d4912b20820e8a045c02f01c604ec00a82090116139c5fd8bff1aba144c9fc83af10aa2134436850907e23582284c849002a357406c83af07e640fc66084bd1ad2162cbad44e7802a384c04583af0a264fe442a8bc5226a21b406c8187207e33048e6858b046e5ce4a508e3c897b50b4afd91cc8117085404580d916320f24207807307e6107c42a91350a262ccc91c946a84130fcc10485132eea360209dc13b005e038c00a9689097a384a268c25520da0dbc1b886b30e360da41b389bb11ce24948f39546827700bc071813b0792013c00a84bd1aba396c100851316322f140c988e3275228e42388bd9098711fc5df44bd802a0fccb988d86827700bc071813b0a4e068c10c44178a4e086628981e384662e0209dc02f01c60fcc0f1850d084204ec20b8d611cda080442a91352a06097c10c8e00882f0fcc2868421109e1244179c7ed2626004c98580d90433061c8fa413b87e6108442787b7014e04ec05241e3805e038c0b38e1707e6144424881b393fe0dba0b3c3f3083e213c527933f0277001c268412d8a262f1205bd3971e25022eb9f893280d31e6c0f3879880c701b421d843717e600d2022d175204d00be7a6813b02ce018c07181e30d063c8420b814d2a3a00bc991853b03920704261812d097900be0a6915d01921a0c790809b009e01146118c1f1aea149c11e83971b3612949c1952f02c61134397846d261e47bc129802f172e2e541a884e7016d01167a5814d2a3a1a0c79082010a120804027814d2a3a457406486831e42026ca1a844d00d20d447448401008901a6293802f00d2022c5348301161100be29393c3256e1294a9792c7261e00bc10c81d529864914143408b80d229a45a190bd15fe0bcc5844069978e238c0d9806901c2022c0cb453980f200d220bc167082e362229ac4910bf6200c0069636882f078c20b80e28a1314ec0e481c109872bbc53482fd0606564a20bc0c9063f3d1c2338e8884fb01ac354840d1ef61d642d7824d0f2d078e03181670276078c6c483c90ffa04b456d41a3a8160d7429393c30345078e70a81671b12059c0f180d884332f1cb2141e381c6018c09d81e304323d2c039840f1e4244dc11b887f248225c48d242198432315462c81a284330244027957912fa068a0f1c16700c6038c0f1831f1e4208646af8dd90e4204e405387bb212a105a10cce1501c6018c0b38f4b0402078c18f8f21226e08dc13e80d9081e473443f8155043204dc0518f8084fb45a43dd90950922143c13e426d84da020218fc31f01b10d366ff805509850c7e6c48f4b063e385219ac073081e51ac8e6818114910c7e039840f119645a489b83510f7a08dc896946b239a21fc920816f04aa1c643cd87970612530c1a3832286131e6c3cb94c30eb22d1a13dcedb08020c3a0f1c06302ce04ec7a5804f079236241008b1911c64ea42388bbf17b22c6456d827b03c642acb8a413b80c6059c468821501c60c24569813b01920d3411780c90a122c6418f83351d550c7e18f837d281914266d68d75047a03b21a6cddd1dbe0cd620086328277059c031821511a20c2456980e3066a08bc05088d1042a0bbc0a580c906ba29a458485090a6a143c1a68193030e28ac55c82bd1636208c3ec813b02b23aac01d935c8a6b3eaca738eda8a1336b46ba854d2b210cd66ee901701920cd402a8ede866b032419a430980c6059c46882150611118e09c846282cf03440b3431d9fee0c747bc44ff81963a22231d09704f90b86293874308c5059e07180cb07c902560b382e1012913de6ff8e5509db0184261c4c31cc11316118896e8987200c6ff430f861e39821f2c0911c290d3610a88d116650cd64018ede863f1534a0442cb863e0b2a031c0e300c60d3426183af148e550418d8335029a032422684c509da13dca4b8d391a6e0f9227bd689075e07c40fc85ef19be0f92276cc91191e0f92262cc23183e0f9629380250ed646fa19ac3af148e14ecb448335036e1314248846707c90cd66d68de10bea0cd430c43e59d560f9477144c59f56406c1338eda89870d3403180e3097a3cec06494eb107e24ac74444bd9b9a032421f8d7488cf015440143e587fe07e401d83d526310d361a696891c2a0d3403180e307ca03648b487bd10da44b41d78cc1207e162c7a78073081e0ffc2fa95d32e72190438c82370e9e417ca35879687cb0d341d7806301c6308c60f83e507e2)))) (q (q (ReplayFast.packedGroup 6 0x3e220d3c055007a0534200852723a201ac11e80bb034e1f0c0f8882d06ee0de4222853b2756137c39d97a720990cde23b8d9a866b053429384a5270654bc39d885c866358342cf8dac80f30a9415180790b610cbe2fa8239048e52342718b96863f0244b7b41b78122021407180e90a4e0c7c1988401036e0cba198cd75289a3b7a0dbc1b7007a015490696b3091e1f0c76b93aa865f357c5708e64863f0284b7b409181c609f4074809084fb034470a4085805e021413e8f3685e75b1490042c5848e0b1213ec08504fa3d5215cc001210109f6071827d07e603a404282b905e60fcc211884d20c25484000946e85e753e46be42b981a2038c13e808507e6541c70e427d810a3d320e1d2a12045021601781c3010a3cc2045c20104f90216071808b038600bc04280c90a224d8a13ec5f52d22156c040427985ae09e40a583228387070c074808b01c60fcc04280d1046a35dc01e827ba16643d2131d7a31da1070e0e1808b805e3cbc7a380e90116038c131831f1ae9098e0718363080212442fd823d240e002c401423986c60ae490041b795ba37720cac79b06821e42045c0d1010b0214045802f032a06da0f1c0151c8d06de00a8f2c832b0214071808b01d2588c1b180151cae144413e40858116038c04280e909ee0214074808b01c6505c3da883507b6514c042c085011600bc0718e491fa20fe406590591d85022e0db819501d2022c07181e31c0208d6289977083c7065404581c3ab9e038a0dbc1950116588c0714195832a022c071802f036e392c211884d019614d46fd41b78116038c017815b1e61065604580e3032a03a4b1195cf2f4638020cac08b01c600bc0ca8e4b0846213c248851107e64c4c17989fe832b038c045802f07e6056c6e1803919c9056e1f985110922108c073d119109e001c989408b810a00bc07180e7275a022c0748e15282e1ef43da886d20c23d3c74483ff0a1232ea073c02f01c63cbc0748363012239946ff8e610a961004ae1408b9c92032c0734085805e038c0458085069a357a042c15b010a02943dc8a4b04f647cc22c415b9c92039e1a48ec2811700bc0748f2e805f039c045802f027700547a140e781ce034401780e302b604ec1d785130a4e2f120aed5350c1a1034252809b295a45749878c2f0385056e073808b005e038c09d83af22e6550418d81b702b6144c211884f10a2218442d8445123e0ebc2d989d1178a55540c381950df22afc5d7893f119a2f6424487732bf1056e6f38ee91f6e099c819413b805e022c07180e70a260324212884d20c20fcc09d8df12d663bca09dc0c90a2610944269061109e1fb46c88e9120ca4d7a073c0e702b60ec434b813b12ea08d209dc0e702b604ec262970082b7022c70e815b005e022c071968907e6144cbba8f1882b700bc04580e701c6144c0ad82150afe151a0adc5270346078a073c0e702b64eb4b9a802f0116038c0ae8e6f1c7639f4288872282bb5cd49d683f302ba34747db415d87e614442119775109e23d47df415b81ce0ec4024802f0116038c1f980cb047231b46358e791cde381c28884910846213c4269061178a27440c981872aaa5d1c51c8abf275205740ad83d30c0651bc5ec800900be1214372847f108908e606583f304723ba4289898b084108e628883f301d5057e1238b8e81d710844269061109e1fb43db97af10e1039e073802f0116134407183f30842213c42a884d0f6e44d442480eb0b5a036479483af07e652ac25e8d67046e5a24a508e3a81d700bc071808b09a2039c06c83f301d639bcb4497751f6d03ae1d7942d08ba0bbc1f9842110a24454426884910aa44d424884bd09e213bc11b86d5067203ac6358d672d1238ec01d81f9010609b413140ebaeea2374b448db281cf00bc04580eb011600bc07384d101c60fcc210884f10aa1edc89a85ad00e6103c79494ab1ace39e4100823304be131c5c040e7805e022c07380eb9c3a3644748947b1ebd039e01780e307e61344210884f0f6e0bbc0458e1d2eea3c6402785ad09220fcc210884d109221544369135109e1fb43db8073081e02d42b583ab0b165614073823704c252bc11c84ef030603ac1978b1b10421f740af8331014e3872198c1351c3908e619885671795039e1f9842110aa21b4039840f0756162cac2833520be51ac8e68bb317d62e5c0aa832d057a0d5c073823903060cdc410456b892201cc04e845d225613c4277803502aa06648e69075046e15aa2d6ce6f22d2379a2bfd73f27e637c22b5c33904c252bc58d85679042442c3a9870124e11346017851301c50f8ebb88ea884fb00542fd97712aaa3b420dec68b0d31022e0de80d1011506f6045802f01c606f41f98513029a1084427911104aa1c64293827c837b038c017808b037a005428983e301925dc476843e387e60f8c29d935487c712441f98421109e1fb48889435088a0f8c2b38193030e06542fd953109a1159e4ff8bef0ad61854aaa455b800e55522acc20129e90fc68dd943484fb27fc26d848f06dd06f6045802f01c606f41d78a470a760fcc1d141bd811609f40de802f07e2038a284d14109d64c321f8c215029a547406484b301420fcc11782ef0a26108442a91350a125dc41f845478a4e2cca1f8c3f126a91426b9f8b3314d209940c9818714562ae415e8b1b10461f640a044e79d5a) (q (ReplayFast.packedGroup 6 0xaaa09bd1ed019604dc7708ffd1f0e04d49284137826e0bec5ee8f3a85f70d748f2871923da032c74d8135014e4cd43de4137896647b40658f21026e0bec7678f79014e1ef4846831d061f08f48be42fb896647b409b80cb1d1205063ae852107fa050405381550f6a0e64456428fa0323fdc76d83fd061d084e7bd82fa81a70344069412d893655aa069c02f025a082c109820901a5082e1058062842704b401780d30426082c00f88912d560a1600a8f448427034c017812d002a084c0318f3e8427005400f83f300c6144c210884f11ea3d12069cf49005e04b410980d304171a5c95785270e7e5bf412c818921625d1a069c02f0426034c79d820b07fe4a8c41e886d2b59034e096802f255e34ac69685270e7e034c485828526d25abc92b4213805e04b49578063003e3d3c06582039e96080c79d406380924abc1d882e92a3601b42bb8455086e018c1f083a48407420c74441ada90210ac2d44147855a084a096c28f035a00bc00f82030646384470c83630c26022470f93f9187e21346638527028e04b470583b72ac618f47094323835a080c14784532e122edc1db8208851f06b4017801f04060a3c7298e4d01960b262898dfb084a091cb67884d001a41849548e2111ae1e2a147c0cb035a080c017801f21a6184c044828f0a4e1cfc5e982c91cee39cc701939f120e000471c90f500ee437a164c73f0a4e54bc289841d109a418470f8df52562382a147c1ad040600bc00f90d3051e39dc73582191c050a3e01781ad0406007c70f8e1727f25dac426421987864f12101ce15035b032c10c8203005e007c0d68f39051e0a24763428f840600bc10c828f035b00bc00f9623057206b2147c01f28d2144c9fc9775109e21343db828f0262029a147c6130112149c39f96fd17a654bc03b828f1eca3a9ca1b8f8e85730fdcb2c41ad8a4e06b210cc203005e007c10c82b91d8e0a247f842b9808223ec81695211de10866101802f003e08642898f3911f2109210cd6230407032c101420b803e3d3a101c02f0432082c74485270e7e2f4c15c8203048e149c39f952f17a6184c96c8cfd1ede331c0988a408573149c39f952f003e40847f28d371f12331c09889928513091c201860111ea28fc3e182b88433007c10585270e7e2f4c14482c91d86323c76f8219126d0b2610182470a4e1cfca978bd30c260b2419192d919fa3dbc03b847707150c8e123840325b23e5c7b782d383f6056499c42c99f0a3f8495486cb0f850a267f290251a6e4a847d9821980ee1652105c01f1e9e082c76d8ec31dba11248ee976b1055082e00f8f4f25b23cba0d9c8a30f3505ee1918325044e0a22047c195011d050699680a681c708fc83f40d3a81a0b84361835d0e86532c0a785270e6e54bca5e8cee81230f746784075aa360ec4024970103560f842969156805f00bc04880751e6d02162fd83f327f2213c1b787ed0026088a03ac0750192021403a8091005e06cc07182ef029a0284259940b0a4e33c4a06874306ba0b8425184a117a61e5c36186a902822c7c129938f068e2e6453f8b8b157a1bf40694141a81a1b0c67884a306ba1d0c29394ad029a1d7c1768323146e0b240cb86f302f62f0415690ec81c706cc0a0802f0122038c042852704162c7c1298513172d082e00a85f90a4e10340e797a31d6e3a5c289820a836702142528cf1010a01d401783348283021403a837b012200bc07180c91d860cc40a08ec31b820cc47b791d50f8a445402a94ad28b23e5a0a0cf6f08ee3c8203ac14101c60dec0488085005e0f4c10c82d307e6149c03a8e210936144c0d940758e86149c1ae87970e9e053c1f9833900ea3ce477e937b11260efa03ac0150e86149c5e9940b00ea5cc46df42d382ca580c29382d28433021429381410432038a1e9c37b01b10c2689a886d20c2077203ac7430a4e0d743cb814f013a1d7c3ac82ed06122dac19191d1039201d2169c2e12c420b4c519437b819605040718091005e144c9b1434dab52026219bd0591d810a3e0a78527281a1d0c1ae8797068e0c8c51b8197271e128c6784141805e3cbc048c0e9051e3a44042814101c600bc048828f069a149c0a6837b1a620fcc19b83d307b600f43b88c0121ea07c429d844526ea4eac9c084df094612842b1873b0d510f6ea568f29047a0cd41cb8da287a70054a038dd4866f149c1f983d31b660cdc021914f28190f4e1f9803d0ee2107c87a81f9109a1114830938323aa3daa1bdd6f70a4e0deca568f2907e60f4c20f884f109a1fb48308777047a41941cb90f5117a368a1e9d4071be10dee1f9857f06f600f40ed437b9be244746d942f7802a397480792a11f4d0a3e0488085005e038c0a0834d06f60a3c1f983630a4e0f4c01e82f687a70fcca5680e906c60cd425b8d6c851f0a3c1bdc0e3046a024219bc527045e0cda1a6c0d102810a3e3628090828302440718085069a5bdc03d814f05de0fcc2598527281a0d7417084450dc6588c289841b15562ecc428814110b61f64147848c869b0244042841701c50d0600a8dfc867308c48278324866f144c5c0409181223d32198c4a519e20cd2197ca372bfd0c7e1068b0c83bf3d2c9d68f4e836f17d41bd41a794a2077a048c09101d23a22048c0850a4e06dc04880e9005e038c18f8331295a3c8419a833700aa069c129832f08ee) (ReplayFast.packedGroup 6 0x54a475a4207808202943dc8a4b0f7a4234a54922b2d963bd20f1c04503864eb400f8332808b032c0e180d303c6011433c8206841752a48469056840f081c75592d91f65081e0cd820725b252a4a808ede840f3b8c81281fb0415011606980450d01078e020838f003e4eb40f18fb12c3e22ea0f1c79f2046081c8a941c381a2070c0f181c301960b1c00a82d59d820fdc82c82891e6e007c7ed42c79d863f444608f968387032c16381c301a2034c16a8679002a37f4719859f1cb90b5616380d11bfe38d472a80610b3e0ff4733801f01c639a2163c0cb038609dc16384c707850b1e0e180d30ce619e40224207847a3b820e1c0d10386081c0f1c1e31c91081e0e180cb040e00544cc42079d860c647f041c381a21cd406880cb0082070c00a9417098a1ee4525922b1daa4b64bce82f7003e40420e1c207003e070a06dc3b700da03440439671014a352c163849f081652e41b68217290611a42e585cf0b420acc8a3810b05aa0a2c36880da858f1ed483087bd10da44b41fb84d11976574c8a0930d09d60b1a268c5131fe1131e33c80d2898b01044cf44b7808254ac9d094a51ded0f0e02080a50f72292c90f804102364cfa0bfccdb19ae3aa47d383091f510116a0b87bd225a01140bf8ee11dc64bac755417fa82e16cc0bf8f4c808b505c3dc8a4b24fa505c3da90610786155c7fe80451dc10f16206806d23a6520c880802c866754ac9dd427781a209da164c721111634a213bc0cb066609dc7258ec5096e0a247f5427781a609dc19983c51bf612dc2628e53048e0b2428a8e4d0a42114cb84825317251316729824707ee00547238e510d020edc2628e4d0816520c28a858b0bc61082262c3f70846124465d884c896f09dc19983c51bf6123600f97a31ca10f161998e85078a0ccc1448f38878b0ccc7428333003e3cdc0d2827686670ccc70b83331d160f14199848c873302943da90610f7a21b489a8d19073240121e2c3c5008209dc00a8333003e4eb4768979d20090f1613b8333078a123447d8eea891b4b647ab43c58666007c7aa88b51ea50cce13b8333091a007c6fa83c51c3d123619982771bea1226bd18e1c88ff0c2405241d9802a076472e4333866609de0688276882f579c89591f087cb007c11f823d1dc50c263de83090f6909de13b8f2e863318947cb42779c2a2e6c87c41c3a82e1ee452581c324f9082ea0b89730f79081e1038eab1f6609dc78b4207840e3b8c76783191dbd081e103972704150f0e7d08eab12ca3eca0e1d62703863ec21d2c015084a37f447c8ed8858b37f476c93df1d5109ee144828484ef420c7d0420b840e3f949508fb2840f3f847fd89652049077e6ff8e5509da398a0eec3f707e6380a09bc049026d076600a81cdaf4637f20bfc7b520c21ef44369135195e32cc0ee81de82bf0f947a44117802a3a1a069c0d102be073410580d3022e057c00f81cd002a4abc29080cb03b2081c28a8e572a96127c39f8e412a5e09640bf42079cbe0b146fe41d9822e057c00f88fb05090736069811702be007c06581cd1c22212c70f81d921ea0f0c6fa41d9888a3324b8441cd81a6057c08b801f0196081c0ec88fb039907669fb81d91e71081e0658041153254ac0e683f504f50736766804115325564775415f822e034c20b81cd1a6204ec20583b100da455c077836d019609dca5c94bb1d22057c7b141cd822e105c069848d0412102c1d8806d074a11a4077836d22ae032ca5c848908fe5e8c6198e01040e2d148e282e90d9a14b491f921304660732246c0d3022e105c0d2841d08fe0ec40658e8b168a1d8a244c06d08160db41d88277139e59da23fc3b10a422e4220ec01501963a1a103c5a1040e042cba343999a360e6220bc117082e387479b80cb2a563a4220bc117082e107222cd7a31bf5107606597a31be9105e08b80cb082e106e0d28e84882f032c45a8041082e54ac99f8e8f275a557220bc015231e55b219bcec107ee0cda1f0c1692c410f6e0d28ed0800704d487f800311d10f4ea7d940c877f04e48a583d1149d0e660ee900684073a6471181a51efd045e06881171c2905fe3cb879b079a530c0bf416d84063d3a08bc11701963a2400f816c87175c9c7d0437b85123f9200ec521296e05a4b10809300390c7638c8ccc84ef14841d8827715aa042c0778172822f045c70a4277a75a1d74036852107625d1c8e98ad5274e11a48a34117822e13fc0b6c2891e9d04de13b93a8822f3d3409b80d30eba148408b93ad02da0d740f491e5274e1c643a1873d202e2c8418e97471fb905b60698137022e4eb48f685210dee10440658f2106f6323c76d8e9b1dbe20a4377813302da4b0c76180490762455c04c85a32b5206aa1bdcf2101a647b41bd87bd12e2029a1bdc2c11e410cc61cd8660822f032c08b835d23ca1d0c147411781960c8c7448f21022e029a191cf2123da25c208bc7b520ba1ef484691ed02823fdc7bc882902aa045a17dc0a7039f0b043de413781a647b43ae8521019604dc9d681cf06ba07a48f293a70e321cf4590974705f63e1ca1f8fe285f70aac76f831d1d85073e06991ed08223c8417d8f870466073c16c8b6285f73c840698137275a01b43ae85210dee032c39082fb191e3b7c18e8ec30762474c56a8469228e07a48f293a70d7e2c84ba3431d8082354217dcf210e42))) (q (ReplayFast.packedGroup 6 0x3be9d68074808f003c02e80d11e4204cc0778dff1db604dc7718047255e495476f8eab047e454a023c00f01a237fc1d88049008d04de00780d11bfe3b6c1d88049003e011e7708139014e1ef43dd912d212a011a099c00f076201b40698697238a0ba4227844d00660474340852724aa1cfcb7e862b0aca209c12c818901e2456486281370f290476174844d0762471403681170b865d1c1d48109265d00ce00782e9089a113c34b806d0092034c04393ad081a455c1b685270c92168c327930f0d5200a4015872f0e2e00cca6d879481df003c02e806301dd045e2ec951a81df3c840688f4d022e385206dc3b100da474c206846901de52e406d411782660bea02ec00f023a01740ec8117077a4abc00a80d1238a14ec7a181e3002a397c626874883c720647a241d99d12047402e800f255e0ef48e280d11c2a3d3429d88191e9d057e33980d2823b017408e815f1d0e005408e415f81a209ec00a815e8387005476885150749057e0388e5e823b05b402ec05d03ea04720a0c23301fd04ce06887fa823b017413e410b8f92592a02ec01f00ba04ec00a81a51d0d017602e801f1e9a3c8400f80a10236042c191815e8217149c05387bd225a4164767836504aa1c64a978c151d363b7424d83d880bb007c050828f1e4204e405387b5106a01748a583d708c6143c7a48e8902823cea02ec01f1dc23ff40a091db203d011e09c95a52d1e23c2022c3bf29561ef43db9135109e108ca4a8eee801f032c007804504ee0344099805d002a011c16a8e46808f011c0698087275a0c7c1db81e304a604240c9818903224fec08e86df0b96042a099c27701a2003c02280d30a4e017400a81331c8e37ec0e18e530d02091c02d873f04a638fca978e21072e0b64726849f081652e485b8b4b12f618841f641c3801e0344246413380ba09dc0698527001e01140e1868100b61cfc58f952f2d723adc74b81332c5647da0e1c05d001e007c20d8f3682af441c09982d90f7a1ed4527908d20ba220202ec0d1001e3924761837b001e3b0c13b80d11c92007c79b805d20b210045a28fde80bb003c00f8f3701a2392479082c120b21ef420091071fbe47b47b7400f8196003c022804704ee034c043815700ba07640a781f5063e0edc08481930322047436f85cb0b42042e0e1810a83eb034410441d981a6078c068834101a2076406980151cbe034400a8c4d0cf23974167939283b303441a0801f01a216d4bd18e5c80bb055c007804504ee0344069807b0a4e01740a7940d06ba1d0c02d84450d0207641e2809302aa07d42138e050a96082c97241f587ee23ba049c093032d01760ab800f01a201744258df501a208f420f884f109a1fb48309415001641d470f405d81a2007c6fa80d107ee5e8c73c8c6b18da3ca411e841f109e215442687ed105a44d48309065295e097c130946f06f243d40fa83530016017429f854f043e204430284470d11082e795888882af003c13e405b803e0462007c0cb00820114023827701a6021c02d800f04a6055c1058217063e0edc9fd8109032606240c8811d0dbe172c08581c303c70edc1068047063e064c0848189023a170c06895fd03a208cc316912109be078c26d4217802a529476c420b801e016c13b80d30d02010454c94a5267e0fcc183420787e60ae20e7c23f1de9070e3a18091281a1e5410b876121750476036948307520c4444b41198e7e149c04382272a960d746788b6b068e128c25095570f2a1b6ca36400f84ee0f4c069867300b6010413b801f014a1ef48468157267e046408e83d107e6003c7948eef044647b416c8ea282af54ac02d41198082029499f87b5079e0fcc82e811d1e523bbc8f688291d4605540998118823b22d474740db80da10341b680470699016e74480db04a6011413b80d300b604749fd8679008e0c7c0c8818903260604106806d01a2034c0438157012250341b68217021642ec24f94b882af08ccafe81d105860b2c2ea90bf233e42f43ca411d80da034c04386810e7e0f9408e8f21044e0244678836d097d047606986810e7e149ca97804125b204747c4405b81b6034496c805a81b7007c06d93ad02ae3b8445a8ede82af09dc00f83d31e423d340e7941681b73a245ef8f3a808b011406d80d11c21036e06580450386055c10380db1d4e082c76640db808a034c0e18157040e2c7c06d867905123e7c8a98ff481b7034c0e1804504ee03440ab82070d023cdc11882c701b5081e00f93ad1e6e17ec0d28ec9268a3a9a0abcf2f008b070c13b80d10196011470680d301a2032c10382b502ae0bd4704958b0cf2381a17ac0d30196034410382b502ae19e406980cb01a2081c15a8157047a0edc12982311699055e34085270e7e54bc0ab8df900e238f20abc84b02ae38b4702415786c6241c73d8c6918ca38a4ab58157091e33c472142b5803e4eb417a82b51bf10bd617a8e052142381a17ac9070b3e39e2103ce351bfe066c2cf8e67003e39a48fd87ef0fca41cc33c8e64808b034c10386790089078e1ee90bb042d011610381e3008a01040e1827701a2034c11880a50f7a44b484682c7096e0bdc37d8eb51d4a574c12b82f5275d0bde02092d92f3a3efa163c527076e053c048940d06ba1d0c10b9483086e2dac19485cb0b361b448628794840f078c0228041014a1edc42782072726) (q (ReplayFast.packedGroup 6 0x43f20dac49b279506ae74683f30355060e0aa818283573a3c9ee8e90834b0fdc1fa8eea8327026c2c8860d029a146c9828465057d05feabc8073082a02742c897492eae195c57640f5aaf2103c039915d009e0274923835526d21734941961d2f260a7415480f5072105b6207809d093e4a0cabc93691991059e207887f239a05ac0c3817d022e13620afd749075e33042d0825106960fea0adc36906ce1ea20acc04d2d92026c205849f25060ebc52395410ac218440a6851b0e0e48120a3c14f2a45051600a8dd48277144c6f14047808e3b5209bc28b089e1b3a099c03b1e25047601d8f1a82332f642618a38822f01cc04e844d01c211b401a837f285904262898e7281df568c71c40eb8a7616ec5a984450915036eb6181ed216a2bb2069d6c929120064b7840b982d2563204cccad09b6137c1ee8c8906fa325a04bc513227d024e5e3918c812314841f04075881e01cc9358165028a4c1c03a93b9214e07acace8127003610aa03ac40f00e60eac895846d095a04a2036c86d10aa5172033d37b1afd018e20c801f1b25016e878805a80bb0ebca44856d2db617c202dc3f30a2213c2023d4ed1d5100ce1d78a470ac2550404d86b10636183c09f4011892a0fd430080330f861f44420801128ed00ce02a824928290076339802e8007034c043800f0066000c1de801d238a15c42b085d5008b0d743a18cf10a4e1e5436e904c803b011c0658003008a003c95780d1003a005472b8dfd0852397200ec047001e00cc0688003008a395402d80cb1bfe0ff40308e61255e399c00e87a51c49011e02d80cb0006011400783bd255e00cc0688047002a0174a8f844500c600741018067092a1c72031c01507b6401202ec047002a003c00192af0066034402d80cb008a017400e8067014e05fc01f806307323b42031c8af083901760af8002808f000c0228f3b001e000c95780cb008d016e0018045001e4abc06880cb00b6017400a8e591bfa08d472e405d8006032c022805b002a3a1c001804500b6005479e805b001e000c957805d034a07ba02ec05b001e000c02292af02ce04ea02dc003001e032c02292af01a2016c0ef8e6680b7003c00192af0196011404b804780ba3a22001c00f0066034406980030126018c3a185272a5e2d14023806d003e016c06590d3002a396472d8dfd1c4638cc139824705a501b603180d3001e00cc068868101220422031c0930006003c068820900c6034c00780d10006024c0368209010e1a0406d807480db024c001800f006603440698087017201b406583b100c601d4340809923a611740758e012f4639ba075c1dd1c321444211884d109213c46fa81592f4638aa05cc0d10126082400140959cee52a471c409381a600cc0498681001e000c0688015012a552c08c8047112209cc14480cb0589025606980930d02003c0318003002a024c007803301a20254065801d00ce06d40e140958006005406980930d02003c01980d1010e224405c809500ce293a05cc01501de144c1ba8fa48127034c0078033022e02e4048c35d010e053c3a18091281a33c45a283e70946032c22685272a5e2dd404940b98006045c00f80d3001e00cc043811d0196036c04c80b9096a0fcc28980ea817304cc05c81a51dc902e69fc884f0f6e3c0c05c8e8a8267056c0d28e8c81330ec403691d3225601240c98098823b032c001801501a204748f68067036a107208ec003003e00547a18003002a059c1784117801e00cc068801f021201d408b410986ba042208bc0cb0006005408b841d07ee145407741179f465b2c76840ef802a0702001c27d0196000a023c69719e1000e07780d3001e000c340804724aa3ffc1448ece808f00cc001800f008e33c434b816c808f034c0018681001e03bc0318fff1ff60e2c767400381de00cc007801f000633c45a28697012d000e023801f01de00cc069835d001e012404380030a4247b43ae80db1d9e3ff47fb8f79055604d411e8719014e1f543ca87bd03e2530c896908d103a41b2001cf49001e03bc00f80d30066011c04381171d12100482c901900063e1a08bc0491e7601b41d891d3032644ac04cd511013104260a787430a4e54bc0844047822e007c077800f008e104408e813322ae168cb7041339ffa0a9c7d0411d8822007c077800f00923fec1d891570b4606aa08bc01f01de003c2708075012f3b3c04b8ffc81df034470a80cb01de0e3c0b64093a3de1ff41088093005a448c5f24109867208c43ca887b0651025618b814506ba1d04923857b044e06f45bc9557065202540b1827e81df032c744801f00bb2f747a64047803e407c80e82a71f59000e0ac80028067032c0194045801e4abc9d681088067003c02e8033022e01740198133008e003c06880d3010e007c20691570c9e194474180ef01b608cc02281dd1c020dc470340459d1601140f881368067003c1d8806d01a61a5c8e28033023a0ba4084844d24aa5bf42b2818922b241148ab83a90622102c0a34133801e0174099811780c6042600780d30d02045cba3810903b2170ca8d41d9876201b41d4831105d104ce023800f00ba034c043801f01a203bc06d81330911064e1d8806d23a644ac04f84f52a3504de1d8806d23a60124ba38099032606440c48181217641041a78a770d220d0a099c3f7034a12d4a9c85131025) (ReplayFast.packedGroup 6 0x5cc20f5c04f22ba01cc2079579013a194432683ab250644acb0e904c823b08c4b9f821515a503e68ae817e812b0254ba4809d002203e41fd86592da103e601b801100e602544379749046e03e473c81f7205d03e689b8e1c812b1064ba48237002200dc039840f013a02540af849f07f6024c340811d2506535c38680f90a660944308829b0d1e14bc2de4095806e5d2411b8011012a5a2408e83f501f2070e10095aa823b39f489b903a81f3590473c409588325d2401b8231012a024c340973f15a5025601b82312e9200441d78cc10b4209445b983af285a119466085cb0b86148419f9441070900de06480370022022404a80998832007c0279689248e15ec07a8073081e55e4b92809907820eaa04cd0b5208a16ac0ea81d305361b441138286812b00dc00880890422025420c801f00e6103cabc809d01f20264ab997311ce103e620c8073081e55e404e811d013303e49b4844d2506132c26684cf013208b41ae81170756410427d8196822f0274207957926d24a0c252844f209a4bb40bd85a5022e473414e913081f30854b9f8073081e55e404e81c1075603e48e6924128d613ec26c40f98832007c983846d09424a0c29384d701f2189c56941c1881e1064039817b24825d9a0bdc01f0a664ee485381eb0d1e4a04128959d045a0a6419e874b029e05ea08ec3f52e62070c0cd8e36812b025420c801f023a1454212884f0f6e070204ac211006e0fd420c801f2726084c42786012d56001c3f695550129084e1fa973f2726213c42688510fda4454040800d2d564b8c04a4211806e004404480dba9120ebca1684370832007cabc840f074100de06480368097491c2bd840f013a182c039957901b500de0088419003e0224ba48237006e03d42bd92472d12024c02541c387ea5cc473682012d7d012e0258e1f226e3d82025c04f00e6103c04e83f52726213c42a87ed10da56142c583ab08ca031c9708034806f1064ba48237003e0044044816d009600dc73889811f7100de044801100965d2411b95d9109e21543db9135006e5cfc12f40378832007cb6480370383029470f405d875e3304a1681eb00ba5b74128404b82da0fd402582052d5638da025d6df109e081447a8e0c8023084402f81c103863cdc025809b00be106400f92b9045222140a68143042651a410b8f390022213483092010d79085e7628fe71f8611dc7b8401188463b1c79280111ee5084e02f8419003e2c7c129840b0c160bac10b82351f8e084c7bb423580be5b7c10cc84d20c2480474242179f863dc4109c2d91695084606481c38832036402f808903863cda105d731226e51a411b97488387106400f805f0416394c01c80a50f6e213c0e1946909a210820e1c419003e55e402f95d903863faa105c3f500be5aac70841c180be3cdc02f8f0d00be106400f82051e7106f610296ab1c6106d675393411f3d018e2ce840d2436416c236405f80c6017a0d5c19310520a8c04390ed20a504b620881c080c75e8c031405f80be04b2031c06300be1064269405f927a018c0da803d083203a40d5805f00c6106407481b5003a3a4a0dac1bd036a018c20c80e900be3a4c105851b093e026c0a696d50b22136c22285f30e32450c44688308417018c20c96f6837b018c20c80e90cbe3a2a0dac0630e61017e0da841900c603a402f8d6a836b5e8c02f812d80c6364202fc05f00c600f41fa90f5088a4e4c4279111083203a49a0872b025a06f424781b4837b053463e84dc836b0d8caca412d807a0fd487a93412165017e0968063083203a4a968d6717fa2fe46a982472e3200541fa836327264e7caca963b10aa000402f886d2a6643d48a085530a8651842199178825b0fd40318419268203a46fa803d267d018e20c801f037a364c031820b025a52b40de83151b0104b6031820b029a4ae41fa81bd06c608441098877036a369c0968d96836b08fc0da8d6d1b2a07f611f956b03fa13ac967421380c6082c0a692b90c26022410181bd184e36c4a938cc71bd5016e02d842284230324031420b80c603240de8d8b07ea08646b54063841606f403141b58c0206d2105c8fb037a35520f6d3411d0d078e00a8419003e3d120dec419003e07b4105820703c606f401e814d21ea1114bb3420dad663a4a105c1e3037a080e24f814d2df907d6aae841e83db03240f1c419003e078c0f68e1e83df081475641bd837a078e01e861306c60fd49c98c0121ea213c42a913510da1fb4a5486b90c02078c219884083c71fb411f95372b0a097c2db81e283db07b420c801f03de2244ab641ef953207b447d80150832007ca29900683db07bc01e952903da106400f8e9283df45a43db884f0f72445487c8445253a14ec0f6957903de184c0448419003e0dcc0e1956d084a0fcc2418d3311fe40da0f7c1bd03db00f4a5241bd837a106400f8f56837b00f420c801f0379078e0f185fd1082191432186ff0a56211a0f1c6d50dae191a0efc3f703bd04ee28a813a83bf0fcc6bc41c387f6070c89941dda6de115a0ecc2bf086e127c293841122be1d7441486ef03b21cec10941d9886e47b43ae841123ca1e441af86c31ef60c9a0e1c49f082602741f686090c16007cba4846506964a648c68251199207ac361813f0ae619e42f541c18eba19cc33041bdaaba4f120c9d6d50a36127c208915f0326))))) (q (q (q (ReplayFast.packedGroup 6 0x2ea01bc089002a004406d81cd01b6024402f8015002203f404d849f0822013403c851b22be00da06dc091011200540088419013a032403e8c51189e46c41488e33007607e407687e9046e14ecb058017071902460608089002a00440488dfd0852395a048c0c100be005400880db012203f6bd18ec081b7005413180108123030406d809081eb0044210884f10c2444417f40918a2a030400a801107c607e406080112ee20244427911122ce09541a887191a81036e00a80110c2610642ba8683286a046c222841f109e218488880110f9e0044bd18eb881830324044820881230054aec8ed0811302440088039014a1edc42780a10112184c20c802f0ce621d420f40b781820042048c0910142004401c80a50f6e213c0448613083e026421291630a1a1c64b184091814202240088039014a1edc427939322d21edc42780150c26576404c8b45200d022620c80d900fa40fcaae973080fb017c00a8011011206a403e8e47012202dc19b4091a2d21ef4436912d007200546798cf70b663f5406083f31fb617d433f80912ba6090c35980bb01fa19041b483670ea21ea205bc05f002a01f472396411fb645a43db884f002a5764b048fd280fb017c008807d08b2004402f807d016e017c8b487b7109e4fdcb9883f31d8d02deb2091690f6e213c9fb9731084a320c76691710a1a1c64aec8ec5093e19cc0ec84d6812319fc8b487bd225a574c359886d226a0054381825f03e602ea03ec0b700be01f472980110c26106400e805f00fa02dc06d8e5280fb004402f8091016e004402f974922d21ef489a823704c21edc42786132e6210948b8871900fa036e2ce8d3c80fb14340b885151fd6127c9a783fb168a54bc15b83cd1f8e08cc03e40bb84ba518205bc05f2c823842044c05f002a004420c8089016e391c7ca8fdb018202ec06c40c18c26106400e40bba2d21ee488a8981046e07e401c91b52c1502de20c80d90112017c05b8e311f3e45a42ce87b7109e4fe469e8f9a816f022402f80110c2610640fc80b71ca602ecba4801c817708dc07640b780be00444c082372e9202468b487b7109e184c20c841f003a51a2044c05f07ea06f202ec30922d100460088091028a005402f8419003e024400895711b7e017405b92b9183621646e781310af614541f884950286366202ec091002236ac00880910112374c0fd8419003e01746eb40898122004402f8dbf016e306c044856d286a02ec6e79369062502ee04880110832007c6eb95710d0a4f3a05bc419003e02440088dd72ae25aac6ae40998832046cb984091802a00447a1801103c6024400a8011019207b2048c01103c6004400a88fb1c2501d61028ea8809712ac1f640118022012c6c840718b3a5e14339812d005d012e20c801f009600446c980711ad5012e064804a80bb066cb5f404b811200446c880bb00ba026404e840f00e602ec02e8419003e5a2402792470af603d4abc97490c16024c0259725044e4ee41d584650d52510406386d123e25674afb80c115163554556815303de02341fa8dbc80bb02ec02e816d083201d43a59579013a0a04039840f029e02448e6946b09b6310427d81170755024600f8073081e4c1c0bd83ab2d0e11b203ac0bb2af2027402e828102da01cc207807510fe12949418533075644acb014075845a02ec02e9579013a0a040b68073081e106403a8cc1022e070203ac419003e027403a8237248251ac934928126d24e0203ac0310405017606d805d0176024409d8419003e01d46aa916d014e185c05b409181b6106400f805d2e9208dc018813308325d2400f8ad12b3a31840484133826635946ac81fb2b5504ce527933f007e594206dc05d0832007c207822d026604ec06d91cd10fe061c0be8aad14f1073e96e8b688267017420c801f2e92036e11b8031039e04cc0028de92e365afa02ec419003e02ec06d97490cf20172101c1ef1aca35646b181fb0a2626c20f7d575149d073e099933f1ac100c61fa8d691b6a00c48524133883e56ac4278dbb0f6e52ac49940bb8832007c02f8d5b11f6372a01bc09b0fe900460088037127a3a42008c01101760844b99974b2e7e04cc09bc055047a5e82099c0370832007c00882112e6602ec026974b110a0854b9f82530266080c2938419003e08fc7788ebf0a26084a099d74b2e66085420c804d110a1cfc101814d0a4e2b9452c813715be2b5c18182e2817700dc0088211009a221405d92b90452063c0a1893d0832007c09981cf047e3baa0e7d5d9109a3a4caae8e8323c639fa099ce8b0832007c1298515169d02ee01b8419003e004410897332e7e013444280bb039e08f40f785152bb2213c42a885110c21e8488a80830266459c10b8445090a4724a1a4217847e3bc449f8ebe84272ccc5679167015e18b45328301166d04ce11e801104225ccc01b840b0832007c0e782152e7e07bc28a95d910aa21443d09115010604142908b13020204cc29d837d0b82121459141339666026c5988acf22ce02bc310862d06a229949418b37032e1acc18084fd0e4a2ce205dc0370832007c00882112e665cfc05d8133040e56aa099c037042a094cb9f85210a2a2b7a05dc419003e06940f7805501761f1488a8133246107be0f78eea839f08f40e742118832036401bc0c9006d0256ae585b8806f00dc04a8e1d2c52) (ReplayFast.packedGroup 6 0x55481493db1f1900ee01b80471cda00ec05d8e7b00be0044aec884f222206a46328c6918ce17ec12a895120da1c6438f871b1c860d7405e8e7302b6555205ed57900e65d240b891e50eba14844529139085a141425496db16a902eeaec885510da213c3f691110a2a06a405d403b808e00dc6328c69081e01cc10a973f1e2e00ecaec8515109e215442891670fc644d488a825f28b2020c11b832d0016015c02c8105248251ac0d881af0f3a299417e86ba810b11b427d80cc80fb00e4a948e8e80eb011c01b80112f463812023c05f002a01d479680112f46004420c861300ea011c341811b083e213c88880371141011e03a8037002a0044064804680eb01d4bd1801080eb017c0648e8500225e8c0648c71002201f40648075017a52b4741803722ba03046398e8d02ba39fc16c80848183064c4148297010e061437981e8817b032401b973f026e02f400894ed1d0102f601b8e8e80eb0044bd180c91d16032406080750022576428a884f10c2444417f8c7b18fe02f2060c0750192004417786832f460044a768c791d5a31d405ec2010a2a57648b3885510a244d488a836a80eb00dc064807501820044bd180db017a3b9a03ac0c9006e0044341973f1e2e00eca3f8ee70296066c28a95d922ce213c1a891110fc61fb403a40db80225e8c4a88ee681830044bd18ebc817b44b442a95d8810b126c042408984021eb43fb916b04be09bc132407d80be005403e80c901da01f401b801108324c8c29d91b7011102de00a80371e810226142807d88320044309803700be1a0403e80c9016e02241fa80c1295a05341298b1f14fe070c02f801107ea00dc7648d0d1f8a015405e8be310cd030601b80110c260854b9f858316764d047584089816e032404440b780fa10640088613006e1a0404d80b72726213c888814d018200ba05bc07d0192004404d814d016e0304103841f109a418410640c18816127c89092830e3256c205bd12d10aa07d203ec0c900fa022402f82192725022602f80112f463b3203ec0c9006e01f40d2841f10aa213489a9061011248047738201161502263c4801080fb032403e80890d060fd428a82f301ea3a0a044c0c900fa1a0c00885152bb2213c430911105fe5e8c75f407d806e004403e81172726213c426911120c24804273820e80fb106401b80110c261a04b9f821500fa00444a385152bb25654599884f031e444453484b92ba501f601b80112bb2213c3f680db018215344d1829e808b08542c34037806e02dc02296c70112011400a8e13008a01f4b44804500fa044c1d78cc125da16842c5942d2af200dc044970502b200940b341138022022401b8045083201f41d78613046233042d0858b285a55e420780732e0a05648e6905f28d605ac898846d0d3e4e3c37887992c26025c0e78b4e80eb09549e481af0e323482022c0370022184c20c801d00ea011406480370b66004410381132f4606a402f801500223b349fc8091909e215488887ed10da0242089c05f1d8e4d047f84075808a032401b80110c26106400e820702da00ec0fc807528fe017c0fc803b002232146408ecd0a264fe48db91672b561ca4427884d0a8a155419682430016003402b96910fc606bc2ff849726f901d602f8ec704ce3fc2022c037016e032401b8045022616cc02f8015002201d40d4841f109e215488887ed10da5e8c0488ed880eb032401b804502260054099841f109a41849008e86808b00dc008861308320ebc9928a470ac215c403a814d2a3a00bc04385d5008a08ba03ac3af2a8200dc18d803701920ebc9928075148e14ec0ce85132eb200420cec0db022d01d61038a470a76004420f884f10a2444488a820f1de24d1c7de403780ea106406c803700ea01f41d78cc10b165d2411b903f01120044b1d8e1e82f74594aec4159846e0044309823104a25b740088acb2c7607e471e4075819201d401b81590b3a06aa0acc159013601d424f803708160fb400886130a365b540a692750d9216bc0ee415980ea026c01b840b009a0ebc1c384510712325c2b080c902b216746178ad50542021c127905282b300dc0ac807580225e8c0648075006e4c9402f80111d8a5764427911112a23adc0a2c14b292501d6064803700ea05140bd81f9007651fc02f81f90076004476285fb03361454aec9167109e0d4488887e30fda34a412a81af27923adc38c827882f7017c00897a31d4d05160268033075e1a6c1c34075819201d40a2820502db017c0da414580be3b347f589a31f3d045e7dc81171dd5036e00880c1007607e43f440c1802210a475a4075806e0044309804d075e0e242b88561070e026c205858908aa184421c83ec806f022400a8037018201d46fe93411cbd01d603a80c1006e004406d813307ea053489087191299036e03a803701b501d6060803700be005403a80ed9d824d047ed4075818200dc0768145002a01d476882671f4501d600a80750a2a0bca0a2c0ed0267005476c8fa9022f01541fb80fd83f2526a076c0150022184c20c857516a61114341811b083e213c42688612222418407692011da2575475c40ed8022401c3e78fcc81b716cc02f80150022184c20c81a9295a046c20f884f10aa44443f6886d050a024683682550d661bd4048958481770fd400a801100be4d5411f82552616561438f8091833a)) (q (ReplayFast.packedGroup 6 0xc40048067008f105443f82372cf500c620c802d014200c406c403b949e00b2018c03b005a028400480110c26027402383ef07ea0fccab88def2e92145411b8de907f6127c5a2815f0ec21d6c941823304a24634308803103ca14bcb584047808e23ec0164047807614340168015001200446eb840f0a2614546f78de902e245ec5a2919f01724e546d2403b807600b40048425109e21343db9061014a00046c990811ad500eeaae802d002a004400497750842213c42a9111226a21b401d83d70c32186c3598d8700ae08dc0238d9280af103cba48d8d10fe126c6bf404780be0054008825f0e0616dc146403b802200b40738420805b00b400a80091b0d00b6016800900225e8c6b54037801214546bb402d801200443098419005a16cc01b80c917f6358c03e803b1ac2011c6ac915d0125011e1f980110a9a0e8a01dc02d0b6600dc064807d0c7600246b18bf917fa0044211884f0fda4444248851107e617ec836825506de124c29e871b00260d9c9858873046e08ec46291cd179e060a01bc02d001200440648bfb2e9208dc01b82931ab203e401680c900125d2411b8011006e0a4c6ac8bfb1ac21454212884f10aa444489a825504c21c641a880bc806f00b400480c91ad200449c9885510da213c88883f520da08fcac285b72b5500b601683af0012363a016d57900120044309942d005a40fca2f8c291aca11040268a472a820c3429d813f1bca41b40e3912d2cfe37aa016ccc10b16002401680371aca35a486996891592356201bc04d05a2522a016ccc10b16002400880c91aca35a4ba4815f046e3584381851500d9002602f8015006e011c01680091c8e3f5c100973128f644dc67683f31d8208dc029960b1fa90026016805f002200ec01c91690f7a1ee484691150012016c10088cb2e6251ec89b916b01060af48b18c8519020cb4005805700b2202441082bb06ad016e02f803b001200b401b8ec9007254a2004c01100be00ec8b487b9222a1ed482e87bd225a00e4016840f00b608044659731226e45ac04182bd079e0f441f99163046e0cb4004805700b218648e6974910fe15240aa8d051a123dcc051811f10224f6c18088bf29c9016e02f803b22d21edc427802d006e016c9fc8fec80b7016c2078011007645a43db884f0f7a44d401c802d006e1064ba485730ca2195c32e933f084a458c2868719230d016e02f803b005a00dc02d820b1fe9016eb20803b805a011c02f803b127a37ea01dc047005a00dc02f8e4f04020044207805b0076022472683f3083e214488a95ab046e21fc710849b0ab20dba044c02d006e1064ba485730cba0fea01dc047005a00dc02f80110c2610643408e53005e00b401b8011083200ea02dc047005a00dc02f8e4f04021064725805b1c9a0fcc2118511109a2124ad58237079612f202dc02d008e017c725805b1ca600dc727820100221064ba48573046e194412f85fb0fee44446948255063a38fa02dc0b5008e00b401b805f1c9e0044309841901160c2c01dd7490ae608dc2c5963a805b00540088613005a016c01d803922d21ee43db911501220804465947b22d602640418c8b190e015c17782bd01110246008803b0072016c0168037002a5e7476a408b892200441f9841f10a24454045884c80b700b40238037002210641e480b7040200ec8b49731226e33b43de83d107de0fcc11b8053225a1864062853b02e20e240278472807700b40238208805b106402380d9005a0044309841900b6024401d804f22ba25f4049c09303d600ba049d579081e01cc04e91cd030e05ac0be80851776413461784d88077011c02d803b040200440498237226e097cad587f707e61fb407740938022184c023802d006e08c410a803b0402149c567805b081e01cc8e6924102d606040428a2908fa2b32048c05b006e01f60088613083201d6340802e80b700b42078073013a00ec023803700221064ba4805b012a0fea02dc40f00e65d2404e849f250614cc1d584652af2184c340805b009e45744be809307f60d2c386825123de0a6c2de405b8c2602ea016c40f00e6027401d8201006e0044309841900b600e489b916911965cc48eb835b046e1ef43db835107a20fcc8b1850d239a5d2489687a1109e186438c816b0a7600bc340807516a613a40168795075613ec2804075abb23ed202dc04700ea025c212884f10aa21448889135222a385c01d82010106097c13282bd046e47340aa803b0402020c02380110206386461c8c3d00b617ec83682552b4e117c249853d25f101d60238e172e9208dc01d820102f500ee01b803b00fa01d401dc011013a103cabc803b012200e48b4933f0f7a0f4489686190a760334027915d16a625f422684352ab9033601c933f07e600dcb9f8f17214a08dcba48f588123011c01b8c67007655e4207809d002203348ae809102fe39cc08483f326aa14ec2608b52812303340d48047006e017c00a80111cf60fd40489392819b011c01b803b0022184c10a973f019a08c4b04852702122b3a066c047006e0044309841901771a0408e403b807602ec027897d002245a43db884f00724cfc8b187190f7a44d41f994a5006e033406d90292e92465c05e40db83ee00ea066d5d9206102ee8b487b9222a1ed482e8039267e0fcc20780372e7e3c5c85287d3046e00248e6974910fe) (q (ReplayFast.packedGroup 6 0x284036800f09c20004095811724021f0c3e39111226a21b4aea803e8003034400784e103ca059c0a59493000248043e187c722221fb489a886d007e52a409e403f848e17d48a0861b295e2cb41304001880604fc04985f500022b24385803f017a162c0518053081644ea0f2c0d1016a0284036816b03c748043e1911103bf575409d416b801e016a068c0b5051205aa04cc041048e100c0588098801f02d4068800e83bb021c0f5415dad2e05720ecc04f055d075e00f801c83a70fe499041ab8a4e06aa00bc3ad002d066e0cd8498839f066c87241cd895a51220e1c8b7003d0706a07801e837b422c00f41b78ce2007a0dac44f185d06ae33c880e82ef104c0bb41a5809e0c32063c43b018d05ae013806d033a3844af08d5482af022caf08156801f009c06b800e81c7074c92781d6804f0a24013402d8006016a013c02d006253c403684b30c76038c013818f1c25009e31d8e1329e2009a071c8c91c3500fe20180e2805b05fc016803f0512100c03681a501ae05ac1b195e1072a358a0d2ce312bc2035c6ac4043966259a4591403f805a05fc28f81a501ae010c96c824708063c3401f939701621ed40d5906118ee45d46df404380da06d422495e11ab2010c0db8d6718ee4ffc1bb9105210106d60b58e30834b00b40bf81a501ae0a2410a806d008e05ac1338449036e35946b381fb0aa219f459296691675011e7188449008d05ae1338d5a808f38c478b8bb91ab100b60bf802d0512011c0b580d700da06d42878247077218ec2948253171906d61338d62836314a48d9416b808e01b406b821504ce358c6b284910a1e07ec0b58d670a5219f4599416b83f6100c2a69319000e0f52023c06d1c72143c06b8d5924021f1441c94eb1c6610141d6816b008e14a49cd4047875a011c2c5801682d70854b9f8b13085e0112016c17f282205fc144816b005a099c06b81b1035e35720d8d0831ac900b601681af875a511a0b5ce0d04ce035c6b380011ac9026604c816b08fe04fa03fc7210fc201fa0d5cc13182e11fc6e441a580ce06940ce817f035606bc13392d91e1906be96f8c071b0a300c292847f048e3644491867b18de361a0d5c17f033a069403381af04ce00e41dc81ab2402149433d94e90f8a5d5420288391e2a53ac78741af9b02301c601803f0a4a11fc6c8867b0ada53a439f83de82ff06740bf805a83573c646518c9f08fd06960ce81a51e2e099c6c741a5833a019c0d297271b01069601c973f14b5067606b80028337102400f4027809e009c1d6944308ca5d0c3fe4017880a0e9cb8f80172885063e20283ad0ffa013c01394430ad210dc23682ad0b56416a0a8c151056502e64c2898708fa2352016cf17210638ca000c1fb005a0004350402d83f6091c016407d8a2e49d2036c06700da035401d406d9c2e019e033806d00fa035405c8088830f4ae40bf40b980b602e40bf94ad02ce063c19a817f264a02ac0c380f4817305340bf94ad02ce063c40280b902d2102c8cf9176831f48043e187ed0307583c066417f84ce024203ec067006201b46fa8d5500fa060c20283b305b501f6203852500fa552c9cd83b3072648043e18e0f0e4e382a03ec52504ce3874706817f29e21d3c708949d02fa01f20c3cfaf22e9060e70984e521e648020bfc05517863872004c009059505ee004827482eb0024468416d80125e1a0b5c0091839059e0048f2082bf0024693415b8012348a0acc0091961055e0048d5e829300247a5413f8012377a09ec0091f6104ee0048f4c826f002480b41338012376a095c0091b81047e0048cfa8237002467f411780123f8a089c0091fbd04260048fe0820f002479740f9801232ca07ac0091e9103be0048f4e81db002465a40e7801232ba06dc0091f0903660048f6e819b002478040bd8012377205dc009203902de0048ff88157002479d40a38012373204cc0091841025e0048f96812b00247d64093801236b2048c0091e21022e0048e4881130024744408380123b6a036c0d7001209f2033c06701aa01b203ec03d24021f0c4169221047101b60368e1b1bea2b8c6aa406d81ae019e00480311e9600247448ae300bf00240688d8880b700246c4402d8d42097c005802d0fed0166205849f07d9015eb92812a808f38ec6fc81071ab100ee0048f46806f426c1dd951924c62ef2018c0091c2900562528014805b1f8c05540158292136a008c73f0a4e135a004c4190006004402f80091b09004600480151b0e00ec1f980091b1a004401d83f70062002402d8d6a802300ec1fb83ef07a200c401680090022011c286813b006e071c04e80732af240fc0b89749012a05d428384a700b230946f28d9d268a055c6d78db906ba015a02cc515008d015e5aa94410179011e01d83f3006200b4004801100b2077c6f18425109e015c3db87ed008e185a02cc03b07ee00b4004801100b235dcba48237084a213c3db87ed2cf5016601d83f7001235acba4823700760f44016800900ae04c430b8a3d05ae34d411040578cd600b201dc03b0022002401690591ad500ee00a80091b0e015c01d87bf096600b400880a5000a107c42787ed222217ec9bd805880b702740b8849f227a16e4ba4405780ae00c40168009002204ec02d939523da367202dc51500ad0166b3d8223027a095202bc011005a108442787b70fda) (ReplayFast.packedGroup 6 0x18c05a806100e203942d9806b01fa015405b94f122d21ed43dc9061222a040c83394590e8d040ea2c8fa4816f000405b815f02b60ff48b4911f01621ef43da810502060914120912d106a0a549e8887d0bed03f607e80d717ba374207ec003026502662048525013101c6031840d01ca005c1d786b1192e5c1403840e580c201ac07281871eb103960ce8d8c80d7100482c806180c600c420481b100c1005e2ce801680c300c40358e7301fa39641fe806101ae0392035c0fd02164ffc401806a8217035c01840fd80c6036c018406b80c600c4204806b0cea0ee4a78974f1c6e035c7358d610802015407e406b80d63862072cd6301a30804a4d406b80c600c420080d701a2036c0358e5729d620fc3e496b280d700c429284090cee047405a806b00c6013c0d182330c6e02640f689591c15036e1d6972881a310246b08bff17f6149404c8d57014625646ae40a3875a230a04cc09f270a05fc30681b480c7018c79b80630132078c01680a30cea036a051c063013200b405180d101ca2f7479640e58a3e5c82068c0d100c602640f180a301ca45a43dd90950f72445401c805523da447c0c38f750fc201fc38c8ccd1f8903968f68617014e1ef48969135047a0954130871906a24792068c0a3005a147c031809901ca042cb9080d08217026403181e3005a028c28f9721021645a43da94ff1e59042e5ee8dbe81cb018c04c81e301b501f641482bf02fa01f2051c09900c6028c08580e51fdd051e2f98b0e82170d2421f8fd881b7036c79a40e597ba3f52051c09900c600b405180e5225e014c79b93ad1b0a042c4018f32821702d47f3840122a202c2072c0d701ca371c7f98fed08ce3fa2072c0d701b7061c6c240a38132018c016852501ae5c840518dc91fde3fcc05ec2010072076a051c02d0a4a5c8406b809900c6028c0c383491fd9028e1a48dc481333844031c02d01b6018c05180e5013207bc44a8f42813300b406d80630146039401e80a521f2447c3de87b5088a11e48468835284602f428f9385028e3bfc04c830f1e3d039607281ef0a3e00f424f97211ae61eb4b0a923081cb00f457080a521f24a7488f87b9088a111c225853b0a8604140818483222a48c40f881f32576541428f86ef2a4605849c28147060a32fc783823304d62d82051c0db00c600b4051810b1e863d6cbae80e4821700f405290f9223e11e43da88352846418422280bd0a4a4e1479f91d51dfd028e06d8063005a028c08581efacce43e2085c0a3007a015429297211ebe039410092b481cb042c7ad40a3807a2b8405290f9253a1ed43dc84450a76418488a923103e24aeca828525270a3d648ea8f0680c7036c01680630146147c02a840901ca07bc72e8e6f089247cc5f6882b1cf219d422d41ef81ca147c2048ae11c26386c33a845b105647cc70b40e5807a384c1fe94ff0f5620ac1bb892f05b9028e03180db01ca385c05191f281cb00b429280db00c600f470983fd01460ddc22293850ef61eac16e883f0f92039498b41ed9cb20cec72040a39056028c830810b88025aca031ce1d005a042c33a83b300c6046e28f975280c70ecc90d84090cea5d3c031843716f6385a085c0db15c2386a06dc1e31b22078c0f2802d0216046c0f6945301b507b644a8d86823722d428f97211b1d042e08d8bdf0215046e45a81ed0cea10241d9912f2e9e014c08d41ed869237aa0f5caad0b2d07966aa81e381ae00b6016807b0ca5076633b808a830f00e48b482010a81022e204808a804f027c0138654820304042228483097505fe04f84a507d905ae27c833082af0a6c9f48926825710e4095414b8d8e14b42c2413f803e102430381b70cc218c43cb87910b8e0b344bb413d803e019439f852309b6137c343843908ad04aea20826908a9036e6b08bdd1b9d036606c8add01b5047e100823d2e05046e6c588031b19045e5ee8d8682173cfc200809881a32f747e9407d944e5d4403e40bda8a62f7479e40a3905620cc8309191282e48f472c40999e86416470940958002364a049c5af03b1022e3ae851d27ea48941f3883f0216141a036c0011c3d0176b9292fe80af0004077404b880e012a01fc3ad2886015c1c44027895a12bca36938680030a24000400da896485a000c00d01aa000470c803f0a1e12cc05a802708a65c24006863b04a6091c2948b92801b00340bf803128b608a401f8001016a18ec129823f01ea143c5a7403f816a0a24036400d81a2035405a803f014201b402e8003001a022caf0813e811702d4050806d0002022c287849108920d8c2fa880b0cd22d243f9885f0e321c84a7e816702620d74112832505ae46b2006c0030019022eaf0813280bb02d401f80a100da0004001805d0226045c233812a80bb000c05a803f014201b4000800d0d06059c0f1863b026604fc248850f00ba01d2006c001016a00fc050806d001a015435081f9012a200c09e400d816a00fc050806d0002100c099813f0126200c00681fc80bb17d420182c92bda11141b29541075e028a01fc0b5004e000c01f809902ae01b201fc1170116046c08f805d0255000606880d5007e000406880bd029608aca8e8106817b05ac00080d1017a03340a18186817b48043e187ed2c1e059a000c0d101aa000401fc0b501a2028403695e102d5003e24a80cc8003034406a80b501a2)))) (q (q (ReplayFast.packedGroup 6 0x12cc294801718ee00d401386310ede1d043ac81a7003a4ba4079976d0241007600b8015003e5ca405a81b70812181c00884b308a614a406b8c77003a009c49385d323a218c439c8741006a1d649f5889f0d4a449c3548593005a110a013c0110966114c00a801f0a52035c00b8c77003a02d430381b708125ca42e38926803b0ab463095bc802f00540db8607016a0074318804d002a06dc00f8607003a18c439c87412e52035c1e38011096602d400b8453003e5ca406b83c7004e06dc30386310e721cb43a0852908124facb6680290cca249c14d81a103c2579c2af828703aa10f400c92b280531dbc1e384530b4e0e6c0f3889f03121a9485586a9039a07aa013c01f2e5214a40db819b0f320e6c574401d802a007cb9480d7078e14a400884b308a606dc05a853b00aa1d6401394c30ed21b049de87750de64e7414e82970536007401985850d4611b45dd919f00a600a4098804328a63614b9f92d68087011c0218d65043a393a021c4b32e1207ec70c850f008500a6259845314c636ec034808c803b06dc303801f08124facb6681b9039651b400e8927005200841cd8124804f02d400a801f0a525ca406b8055078e0044259845300c6500cb728739004e005a034c1390d5607ec0234027adca500c0db8607003e10249f581c50c6e009c0a98aad00d21994493829b03424a5a034c76f0b4e0e6c0f3889f2156165a031c759003e14a420481b70c0e18bc3cd835d030a06440c6889f2256467c0938aad03761b641f64055836e181c00f8409027e013401ac24d0f31008e0a9809f07da048c01a4011804600442298015003e14a4b9480d700aa018c3a0805f00d208b44a7402d8ede174c2cc81e7005a054c0f54069802a007c0db8607081202d431785c7124e318407f4063803e14a4b9481b70c0e4e7431885db036501560118015003e035cb9480b5078e01543a08739002d015600a8023036e02d49ce822d006706dc00f86070c625ca406b83c70a5210241ae879b0d82161427986f28047004400a80b508a6007c20481b70c0e14a4b9480d7004647444c1856f037e18c439c805f006601541f64033a7d600b40a9803280bf1da42e881ce80674fac0168aad096210f444f8c610322249c03485d30b2d008e00f80d72e5214a422983c72d9a008c39c872d0e82007c06b8529081206dc303804d00664acc02ac09f02a62ab4bc14033a7d600b40a98032809b1ce400f8409036e181c3b486f30386444cb8b4033a7d600b455684b1087a579c44f8927032242ac0348596805b499425682a50d4a506a011d6cd003e10240db8607273a18c409f82270af2072c0e481b9233e1d6400e809f02a62ab448b88f711e60be4791401da7d60fb420b8927073e00d42d88270802f007c20481b70c0e08b44a7814b0b0a249c351855e8023005400f81b708125d3c06b86070a4a4fac05a813d00ca1cfc901814f031a062409f822d0f361d643af856f0af21bcc1e38297053601dca36824f00224acc21b823d0171005600b80d50276005c06a8071002e026c00a801d005a01ec20880b50d060134049803b00661a0c04d860f05d6059c0b680cd0e420b6401140338d06026c3078411028605a4a4f84ab147a4584597919f05ce037c28591ef16aa03dc0638033178d0136026809b0326457403c93250181008e5b280af1521007600e802d00c6041a00ec107005a005c00a8159032600ec00e816723e620c484691ed235a0b64066401d828a005a00ac0f5005a005402a805f003a008a02fc40100aa0342011c803026d005602f8017002a01ac03f8166802b03d400b805f256e00b402a8401002a00cc01187c528dd008e41c94eb0155005600b802d00be022c03d804d029a02cc11784a502c6149c0179383002a1134963877d0f0a11b40118097030228d41e4840d06da057204bc015029a12940b1958f032e218c44d408b80be005c03fc68300e300b4a73809080d7033423b80f480bf075c02f4063a126024202fc05f005a015401d80631006044a031cadd0291017e016807b0796005c02f8063295a059c035811315c202ea035c47701b1017e03d83cb00be018e2c1821502ea2c54b1381090a9a025a02fd4ad066900b602f801780c6005c016851f2e4601fc035807103b2403a038c08b017a01c401c805500c600b400b851f2e4601fc035803f04021f4c3d687b724c23dfc0549004811701c405e8063005a005c28f972300fe01ac7af805504021f4c3d594ff1e8501c6031802d002e147cb91807080ff018c00b802d007e02640358071017a00e402a8677011645a40c3911f0f721eec8018f7d222a425403f87e1063a3f2a05ec02d002e01ac06b81d91b0d02de23a80ea8133005c016851f0822127c0358071013245a40c387b51eba3d0204cc0d7022d01c6016806b01ae4ffc0f28e13023e386a035c02d00c6005c030c3ad2dc500fe28f8411013e05a4a4f84ab279a183c8b081731536026400d803f01ed005e0308f5b00c601ac204807100aa018405b80170cea0ee4a7891a72e9e143405e840100aa039423094eb107620fc43587b30f92473c11b8103092213bc0a38842820751647db40e5a4de3e9a05ece5d0eaa38ea05bc07100c202dc07280bd05be403a07ed4eb107e1ecc23740e580c2387205bc06301b601aa038c061033a3642035c13b00c3) (q (ReplayFast.packedGroup 6 0x53740c5910124ae18e4b379368808f002402380b100be013405990f8808f0354023405f8012011ca08806d01ae020c04491372dc608fc02f4089808e0ee41d6806d24c20222037c009003101660048020805358f48a6400f98fa1652004c0cf00b2059c209800f001a14840b8917b019200a4116919f001206440c6835f0eea1de407f929501b90026209800f019e00340b880c900b2059c290917b233e00a4116800912c601640148a07019208b4290828301fd002600480f103121da426a80fe80b305c400780cf001a0324014814f0e860d74a06954b065e51c2019c1ff215100a60678029016a032c03790c0805302d4065803302e21484ae2800f0d2600a4809403380de02d4065800f001a430488086cd0d921b440198413093e52e40b891cd0a42003c04e918d00b209640e886210f3501be06580b5086e05c429095c50826027402780d1093e03245a2917b22ba4a0c3ad806f12fa1aa406f91ef0a6e02e2037c437013a03dc80982a500de24b2068c00f001902d60b88521001e02d4027924708260274006849f22f60e34941875b2d1902d60078107016a03a2065c52102e24d3c00780cf001900d69b6968a801f003c037807302e222b48c4852126ad003e0b8809d2c16003c24f85b92279003e0678171019600d400f841301d622b4290875d07ce1414b6d800f0efa19840688385070e013c8f440d187ce17440b583c8801f03ac0b88413019200d40e380cf019647b406885210eba1414b6d90c3115a129c36d800f003e03cc0a9818d23ca021c3398b5529860c82079c5211a9e0d740b3823305ca096a075c0eb019e03248f6800f038e00d40b8801f019622b429084a72b8a510407981e9010e19cc5aa821502ea08c452b818901fd03ce1ae8191028103ae06780c923da003c0b8801f2c16092c0bc80cb0a421d7489c95c50f220d441af835d010e1944339815104660f2449d400f8062003c01d4035819e00d2072c0cf00a9038ea0b85950f720f9c52589030c61037e20795792de1036606480c081a326bc17683450189031e03c92fa8137026c04e80b08183035401040bd840a015205dc46b08e21a4414e86f2817308cc07140b599920032000c0010fe102ce00090b2816300046fa40af80023a32054c0011cfd02960008e828133000476c4097800235b204ac0011d31024e0008e94811b0004750408b80023a1a044c0011da1020e0008d7680ff00046b7407180023a02036c0011dcd01ae0008e8480d30004747406380023a4a02fc0011dd5015e0008ed480ab00046b54053800235ea028c0011d5101360008ec4808f000404140438066008201ac01f006703a4083400d80020032016c57d115100ae8a4861c80530ab4154829d260e05da013c73f28ad008e116953c80430004044401d8002007c006401980023a4200bc0011d1500560169722802719ec1dc811a801b0034044400f826a0332006c03b002a0064006800300b603bc00b81a9007203a4177800f021e04ec2fa9169229a1ef438f871b225a4234107823f2616095c9d79137033e0cac887855d103e2052007c13b22d21ed400980ab001e57ca009c01700260074ba48237226e5a240a4401d802203d200bc01701dd006600a80ef001a0064001801d00b6089c01c8601047e029447a87bd0f5a423410f800b03321f4c0f896c2803b000c02d80138072004c300823f002202943de87b9211a292c11091f305ae2b4408940138026033200cc00300b6005e8b487bd211a52a40484013826a005a006c00d0076005407781670006016c8b487bd225a077a006c0130192003401840058402006400296be801b003401d4019847e080412f96bf0ff2002c88b400d81de059c001805b003215ec9238445007204e48b4800d0f7a1ee48469115275e41d416b800b0102060c07a81f102ca12ac063812e803304e400bd17f020d004e0778013002b03240184013812202840bd9252802300e41ff84912516029400990688003005400c80110002014411e80b0802b005406a80168033006406b80148033004404a4017802201b200ac0570023005400f80d5002a005c00f8409002202d401694e9009a181c00f840929d207041d681b70c6215dc0ab86f2802f005400f8409036e181c05a8017003a005439f8741003e004401981c1075a10240db8607004e062401481bd2506008400c802280532434095889e804f007400a873f0e82007c008803303820eb42048607006a027c0149263155a009c4844029805203cc0154035803a005439f801f002210240db8607250604ac00a80110066007c20480d703820eb43039283121a53a49238215148a5cfc35a8d8e803b004400a81b70c0e007c20493eb016a4e7431896b70af600cc0e080d7075a0e041be8a53006a0fa4014893909ae062400e971a806b4a0c03c9665121a2ba43cd4033802a00b6294801e8057027c01580190042008c55697808023005400f80d5002100a625d802913ce121c46d4029820212044754027922611ec482401d93d62a92008c015003e06dc30380b50022147cba9801d004e17440964027836e007cba9875d009a04fa00ec015002202d400f81b70c0e102400bc75d049a07a2008c015003e06dc3039729002e00442ed805f0c61004600a81b70c0e009c4a786310e8208b405a80150c0e06dc00f84090022) (ReplayFast.packedGroup 6 0x18e4023936880bb138400f802706fa0e0c02e948124c602ac95680ee804f2f4c26b9567004e128c2bb82970de6023a034c4e1003e1cfc034806b0d1a15e4047967d0dda5ba2035c01f00d601b45f8808e80db1a7c2518cc280d72f4c00f879b0f2e1bcc14b829900ee1d9c9ec84d680d3036400f86392a9e023c36086f305320b34926402380160522008c00b003e036439f80230a4e065400887908047146439f8791032a036400f80050023023c00889830045010e005804280cf14cc02f406580f60f22015c07b0219004e07d80848007000c00940078056001a02dc02b00b50096025802480c700841ac4047808e234a030c0171775017e00b801b0755009600d802501a500f601e916921f21ed43dc8835222a0b72000c1dd00010176a458000800f001c0da405b800e311a02cc1a50001015e003863e80ab0e74000405392fa0002028d42d000101360748000809755e40004049ac060002023c5d700010116a3580008083001c2d8403f800e163a01bc007250500d6920800080670314000402d817e0002015c415000100a600383ec804305bc000401b881e000200cc0c30001005e0398000802b001407a4013809e00d2008c0070ece1c34374400b819e0002003c09d00030014015800728a6000400b40078002005c03580070026004400580210182005403480b1036e498404583ad15ce0112009c011001602bc00c84910026022c1b283f929d64c4c41b401381b60082008c0210002426ca8c83bb0d9a14ec22a843708720ed40108409015e022c248836507f211844e283ed0c0e4c6c00c4007815e01ac01080110222426c93180490776000400380630116006423092af035a4aac034400780c6143c24880210022426c00095190d9a115421d8439022203540588007026204d404580a9264e04a4434815503a5001e01080d5016217d41ff80112136111490b92f710ca001c91640018036008400980010a4a5c8a000c001001f06740054001801e000404d8005015e03f4034400f8052022a000c021002601a40009519001600a4010800f008d000601085250002008433b801a800300cc01480050026006c010840908620eec1be838100f200041f3860d2702135c0c492e7006e00b415886db283500de00d80010c1a00cc0108013081210c41be83e709ae4b9c0029381031200a401b80210026006c204843107020df4002889f128606e407f4037a5ce42e4a6180bb0e86110ca1882c280030084009801b081210c41dd8029070201e41be803327d605fc94184a109462d5410a80010d8216043798531053a0a6c070853880030014009801b00522434010840908620df457d80210026006c204843106fa137c97387430a5a2ac40008046806700a4010801b0812004c30381b727d64a0c25084a311860eec0198381018d00ce032801a8053008400d80a30025006e031801b011600cc01485b30042004c002818f00e100a6019801b00260084014805129e2015a014c02100260014014818f1e2d00ce0ce80bc8037018c00d858d0b660e3c00980050042019c0578461015a00dc005401b800a02bc031806700260084230801b001600cc03481f9005353c4038401380d600a40158019007e006c002800b00c602bc0108525008217d48b487b506c60ffc406848f002500fe014802b0032008401f80690a964a7406b800a807f00842928005015e035cb90800b05be022a015c0c1016100a601080d7018202c4005802121f24a74222853b0cfa597a00dc0d70041004e2fa80288023004c0058063018200440584013800a02ba005c0e500b5002608c9263153d0016002800900d6002400580c128a602c2002c0590012011c02c80d701ca006c930800900b200140098068803701640028009002601a402c80d701ca006c004802b17620262015c059035e001200dc059000a147c0e083ad01ae0394004801300d2003e930808a800b016428f80052e46035c0058009007e006c09a8617001e023200dc05901ae002400d803900a9006e05387bd226a0164002851f2e4619dc3ae801b0faa099411b835111564e9c0be85968037016428f80050012006c06b800b007e01bc9f183ad0cee025c24a972300a6029c3dd90950f72216c3de913503f601fc027804b046e09841a891e50e321324a2887e1016e00aa025c75d0cee22cc10d866307d6183407b849c80370164002851f2e460024034800f80b2001401f800b001208049309137046e003c04a8677118e22aa007c05900c20016037800900c6003c00580090bea00148a580a500b2027c02584070a3e4f3400584b3296e017400d944301ed001602c8005075a00248b487bd225a083c29d87fd009a024ca08854d011901360028059001645a43de912d041e14ec1d687fd282204d4b9f823f0fa9001602c8009009a50440028056809b002c01c91690f6a016400490772be61254a08808c80170164004800b008f0354058400b8016003e02c800901ae0152005c04d00de002c02c8009001e5044034400fa2d21ef4896804700b2127c290800900be01ac007806280bf01f4023400b80720134004820100de45a493088b50f7a1ee489691150102002c08a806b00b200240458071075a1ff4b71853b041e018a026c0a100120084023849f2dfa1cfcaa58cc90a42101ca23867d22be06340be879b0a06))) (q (ReplayFast.packedGroup 4 0x5c007800b000203b40038015009e20bc983802b0046038401f80570042065a011c01902fd005e01680068003002c00a8001002e05640114001802a013c00580410002008e0768022800300540058007000a0044000802e8027413401b4007802a45740278025002e006c0258053006a004c022802700c2001c6504027804a0054b44800b000a004403a402581b2002c00780050062011c07a40238016003c02d806500b100560088015004e002c002802301b2003c01880f5012245a40fc90a50f7a1ed411b87a1106a53ac05580170036004c028805f075e162c1b08148802700140198045006a004a011c011001604ea00ac00b0099004600780d9002a00440438005004619ec01e810701ea0094023c2df015500f606c801506c600440db80230cf6003c00280ef01ea0ffc01e805522560124066849b251500f600881b701de0ffc06c8015007a02aa011c00b001e052400580230021009e0058106804706dc06c8015176203ba00ac00b00610046005801f00221d2c00a800505c2053ca068cf12816149c0d594bd09461e5c0318766802b0d74008c00b002a149c39f802300221b6c06c80272d6e15b431c956724f2013c9b485e72b65009e00580d900621cfc00580e3020d008e00580d9003e008c270873f00d22f4c013805d0c62) (q (ReplayFast.packedGroup 3 0x2400388cb02910026000802f0ce60032001c00b0006001e06c803080070004002800303ae0032001c003001e001407a8007003e45a43dc9115092200e409d80e7029203e410091370a1e34cc196846304d9001e000800c800700ec000c01100860054002800f0022002c06c804f22ba001c000800307ce004c226882f260e11b40158017001215d4a7780190bca33c414387ae8033004401740098022003c03286812dd2002200bd68900cd004e00a800b00020014008936d00e9000e00a804f002e010400580ed22ba0064001838d003615a40094019800e008426780188043001c01084cb003300640144021889a) (ReplayFast.packedGroup 0 0xb000a000400e8003001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37196 : (runProg 6 (evenMask 217) (s37196,get4 s37196 0) p37196).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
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
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h21 h22 h24 h36 h38 h44 h56 h72 h74 h80 h85 h102 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s37196 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,Z7782,(R u1 Z3 1)⟩,⟨(R u24 Z1008 24),(R Z4660 u56 56),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u37 Z1973 37),Z5958,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6895,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3794,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1351,Z5115,Z1351,Z1351⟩,⟨(R u44 Z2235 44),Z6129,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R Z2908 u88 88),(R (R Z7039 u10 10) u74 74),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z565,Z4154,Z565,Z565⟩,⟨Z1516,Z5360,Z1516,Z1516⟩,⟨Z2429,Z6540,Z2429,Z2429⟩,⟨(R u57 Z3118 57),(R (R Z7180 u10 10) u74 74),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4386,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1754,(R (R Z5490 u22 22) u56 56),Z1754,Z1754⟩,⟨Z2589,(R (R Z6750 u10 10) u74 74),Z2589,Z2589⟩,⟨(R u128 Z3303 128),Z7371,(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3614,Z7810,(R u65 Z24 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z4720 u56 56),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5999,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2783,Z6922,Z2783,Z2783⟩⟩,⟨⟨Z247,Z3839,Z247,Z247⟩,⟨(R u91 Z1383 91),(R Z5155 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2307 101),(R (R Z6178 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2941 121),Z7064,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z647,Z4224,Z647,Z647⟩,⟨Z1548,Z5382,Z1548,Z1548⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6590,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3178,(R (R Z7240 u10 10) u74 74),Z3178,Z3178⟩⟩,⟨⟨(R u65 Z859 65),Z4460,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1811,(R Z5616 u36 36),Z1811,Z1811⟩,⟨Z2630,Z6775,Z2630,Z2630⟩,⟨Z3326,Z7531,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1154 24),Z5022,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u121 Z2109 121),Z6038,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2827 u56 56),Z6983,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u72 Z334 72),Z3880,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1403 27),(R Z5276 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2348,(R (R Z6222 u10 10) u74 74),Z2348,Z2348⟩,⟨(R u121 Z2974 121),Z7128,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z4286,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨(R u91 Z1586 91),(R Z5412 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2545,Z6666,Z2545,Z2545⟩,⟨(R u128 Z3199 128),(R (R Z7261 u10 10) u74 74),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z922,Z4552,Z922,Z922⟩,⟨(R Z1865 u108 108),(R Z5765 u36 36),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6840,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3382,Z7688,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3743,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R Z5078 u36 36),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R u44 Z2175 44),Z6083,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2853,Z7010,Z2853,Z2853⟩⟩,⟨⟨(R Z455 u74 74),Z4094,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1476,Z5334,Z1476,Z1476⟩,⟨Z2382,Z6378,Z2382,Z2382⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7149,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4326 u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1659,(R Z5447 u22 22),Z1659,Z1659⟩,⟨Z2570,Z6725,Z2570,Z2570⟩,⟨(R u128 Z3247 128),(R (R Z7288 u10 10) u74 74),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u91 Z967 91),Z4600,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1897 101),(R Z5788 u36 36),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2690,Z6861,Z2690,Z2690⟩,⟨Z3465,Z7744,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3572,Z7787,(R u1 Z9 1)⟩,⟨Z1029,Z4668,Z1029,Z1029⟩,⟨(R u101 Z1987 101),(R (R Z5964 u10 10) u74 74),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u101 Z2732 101),Z6899,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u72 Z174 72),Z3813,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1357 u74 74),Z5125,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6134,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z2929 57),(R (R Z7045 u10 10) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u80 Z596 80),Z4162,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1531,(R Z5369 u56 56),Z1531,Z1531⟩,⟨Z2433,Z6551,Z2433,Z2433⟩,⟨(R u121 Z3137 121),(R (R Z7185 u10 10) u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4404,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R Z1761 u102 102),(R (R Z5504 u22 22) u56 56),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2593,(R (R Z6756 u10 10) u74 74),Z2593,Z2593⟩,⟨(R u128 Z3307 128),Z7375,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,Z7833,(R u65 Z28 65)⟩,⟨Z1140,(R Z4937 u22 22),Z1140,Z1140⟩,⟨Z2054,Z6014,Z2054,Z2054⟩,⟨Z2790,Z6928,Z2790,Z2790⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3859,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u91 Z1388 91),Z5171,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2316 101),(R (R Z6194 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2945 121),Z7086,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z666,(R Z4254 u22 22),Z666,Z666⟩,⟨Z1552,Z5388,Z1552,Z1552⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6612,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R Z3182 u64 64),(R (R Z7245 u10 10) u74 74),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z883,Z4496,Z883,Z883⟩,⟨Z1815,(R Z5671 u36 36),Z1815,Z1815⟩,⟨Z2641,Z6796,Z2641,Z2641⟩,⟨Z3341,Z7537,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1164 21),(R Z5038 u56 56),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u44 Z2128 44),Z6062,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2833,Z6993,Z2833,Z2833⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3884,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1424 91),(R Z5316 u22 22),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2354 u38 38),(R (R Z6227 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2978 121),Z7133,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z706,(R Z4300 u56 56),Z706,Z706⟩,⟨(R u91 Z1596 91),Z5417,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2552,Z6682,Z2552,Z2552⟩,⟨Z3203,(R (R Z7267 u10 10) u74 74),Z3203,Z3203⟩⟩,⟨⟨Z927,(R Z4564 u36 36),Z927,Z927⟩,⟨(R Z1869 u108 108),(R Z5773 u36 36),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2677,Z6845,Z2677,Z2677⟩,⟨Z3390,Z7699,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3752,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5084 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2214,Z6087,Z2214,Z2214⟩,⟨Z2857,Z7014,Z2857,Z2857⟩⟩,⟨⟨(R u27 Z524 27),(R Z4108 u56 56),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1496,Z5341,Z1496,Z1496⟩,⟨Z2392,Z6494,Z2392,Z2392⟩,⟨(R Z3074 u64 64),Z7160,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u80 Z754 80),(R Z4340 u22 22),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5457 u22 22),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2577,Z6729,Z2577,Z2577⟩,⟨(R u128 Z3291 128),Z7312,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R u91 Z979 91),Z4612,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1902 101),Z5817,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2694,Z6872,Z2694,Z2694⟩,⟨Z3496,Z7755,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3579,Z7792,(R u1 Z16 1)⟩,⟨(R Z1036 u88 88),Z4688,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1998 101),Z5986,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2748 u85 85),(R (R Z6907 u10 10) u74 74),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u72 Z184 72),Z3818,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u27 Z1371 27),Z5136,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u37 Z2278 37),Z6140,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2933 121),(R (R Z7050 u10 10) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z621,(R Z4176 u56 56),Z621,Z621⟩,⟨Z1536,(R Z5373 u36 36),Z1536,Z1536⟩,⟨Z2437,Z6556,Z2437,Z2437⟩,⟨(R u121 Z3144 121),(R (R Z7207 u10 10) u74 74),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4422,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R Z1786 u36 36),(R Z5550 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2613,(R (R Z6761 u10 10) u74 74),Z2613,Z2613⟩,⟨(R u128 Z3311 128),Z7513,(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,Z7838,(R u65 Z32 65)⟩,⟨(R (R Z1144 u85 85) u88 88),(R (R Z4962 u22 22) u56 56),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R Z2058 u102 102),Z6029,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨(R Z2800 u102 102),Z6949,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z290,Z3864,Z290,Z290⟩,⟨(R u91 Z1392 91),(R Z5183 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2325,(R (R Z6202 u10 10) u74 74),Z2325,Z2325⟩,⟨(R u57 Z2950 57),Z7091,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z671,Z4267,Z671,Z671⟩,⟨(R u27 Z1560 27),Z5397,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2523 121),Z6618,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u128 Z3188 128),(R (R Z7251 u10 10) u74 74),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R Z906 u22 22),(R Z4516 u36 36),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1848,(R Z5716 u36 36),Z1848,Z1848⟩,⟨Z2646,Z6801,Z2646,Z2646⟩,⟨Z3357,Z7543,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3691,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5066,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R Z2164 u108 108),Z6068,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2839,Z6998,Z2839,Z2839⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4052,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1429 91),(R Z5321 u22 22),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2367,Z6358,Z2367,Z2367⟩,⟨(R u121 Z2982 121),Z7139,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z717,Z4307,Z717,Z717⟩,⟨Z1606,(R Z5426 u22 22),Z1606,Z1606⟩,⟨Z2557,Z6704,Z2557,Z2557⟩,⟨Z3225,(R (R Z7278 u10 10) u74 74),Z3225,Z3225⟩⟩,⟨⟨Z931,(R (R Z4575 u36 36) u56 56),Z931,Z931⟩,⟨(R u37 Z1880 37),(R Z5778 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2681,Z6851,Z2681,Z2681⟩,⟨Z3443,Z7733,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3775,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5090 u22 22),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2221 u108 108),(R (R Z6102 u10 10) u74 74),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2888,Z7025,Z2888,Z2888⟩⟩,⟨⟨(R u91 Z546 91),Z4124,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1501,Z5349,Z1501,Z1501⟩,⟨Z2404,Z6526,Z2404,Z2404⟩,⟨(R u128 Z3096 128),Z7165,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4356 u22 22) u56 56),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5466 u22 22) u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2581,Z6737,Z2581,Z2581⟩,⟨(R u128 Z3295 128),Z7356,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨Z989,Z4624,Z989,Z989⟩,⟨(R u37 Z1959 37),(R Z5853 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2699,Z6878,Z2699,Z2699⟩,⟨Z3524,Z7761,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,Z7805,(R u65 Z20 65)⟩,⟨(R Z1040 u88 88),Z4704,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2011,Z5994,Z2011,Z2011⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R Z6912 u10 10) u74 74),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z191,Z3825,Z191,Z191⟩,⟨(R u91 Z1379 91),(R Z5149 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2290 37),Z6158,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2937 121),Z7059,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4183,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1544,(R (R Z5378 u36 36) u56 56),Z1544,Z1544⟩,⟨(R u128 Z2464 128),Z6577,(R u128 Z2464 128),(R u128 Z2464 128)⟩,⟨Z3158,(R (R Z7212 u10 10) u74 74),Z3158,Z3158⟩⟩,⟨⟨Z830,Z4440,Z830,Z830⟩,⟨Z1791,(R Z5582 u56 56),Z1791,Z1791⟩,⟨Z2621,Z6770,Z2621,Z2621⟩,⟨(R u128 Z3315 128),Z7525,(R u128 Z3315 128),(R u128 Z3315 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,Z7846,(R u1 Z36 1)⟩,⟨(R u24 (R u21 Z1149 21) 24),(R (R Z5017 u36 36) u56 56),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u121 Z2096 121),(R (R Z6033 u10 10) u74 74),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2805 u102 102),Z6954,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3874,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1398 27),(R Z5204 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2339,(R (R Z6212 u10 10) u74 74),Z2339,Z2339⟩,⟨(R u57 Z2954 57),Z7119,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z691,Z4278,Z691,Z691⟩,⟨(R u27 Z1572 27),Z5402,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2537,Z6624,Z2537,Z2537⟩,⟨(R u128 Z3195 128),(R (R Z7255 u10 10) u74 74),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z916,(R Z4538 u56 56),Z916,Z916⟩,⟨Z1856,(R Z5760 u36 36),Z1856,Z1856⟩,⟨Z2656,Z6833,Z2656,Z2656⟩,⟨Z3375,Z7555,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3697,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1206 24),Z5074,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2168 u74 74),Z6072,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨Z2847,Z7004,Z2847,Z2847⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4084 u36 36),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u21 Z1455 21),Z5328,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2377 u102 102),Z6366,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7143,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z739,(R Z4316 u22 22),Z739,Z739⟩,⟨(R u80 Z1635 80),(R (R Z5439 u22 22) u56 56),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2561,Z6717,Z2561,Z2561⟩,⟨(R u128 Z3239 128),(R (R Z7283 u10 10) u74 74),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z935,(R Z4588 u36 36),Z935,Z935⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z5783 u36 36) u56 56),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2686,Z6857,Z2686,Z2686⟩,⟨Z3452,Z7738,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z139,Z3784,Z139,Z139⟩,⟨Z1307,(R Z5095 u22 22),Z1307,Z1307⟩,⟨(R u44 Z2227 44),Z6115,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u128 Z2896 128),Z7031,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u91 Z555 91),Z4144,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1507,(R Z5353 u36 36),Z1507,Z1507⟩,⟨Z2420,Z6536,Z2420,Z2420⟩,⟨(R u57 Z3110 57),(R (R Z7174 u10 10) u74 74),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z770,Z4370,Z770,Z770⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5474 u22 22),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2585,Z6743,Z2585,Z2585⟩,⟨(R u128 Z3299 128),Z7362,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨(R u24 Z1001 24),Z4640,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1969 37),Z5953,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u37 Z2708 37),Z6887,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3547,Z7771,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,Z7783,(R u1 Z5 1)⟩,⟨Z1018,Z4662,Z1018,Z1018⟩,⟨(R u37 Z1974 37),(R (R Z5961 u10 10) u74 74),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6896,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3799,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1354 u74 74),Z5116,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u44 Z2236 44),Z6130,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2915 57),(R (R Z7042 u10 10) u74 74),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u44 Z574 44),Z4156,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1519,Z5361,Z1519,Z1519⟩,⟨Z2430,Z6548,Z2430,Z2430⟩,⟨(R u57 Z3124 57),(R (R Z7182 u10 10) u74 74),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u80 Z810 80),Z4388,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1758,(R Z5491 u22 22),Z1758,Z1758⟩,⟨Z2590,(R (R Z6753 u10 10) u74 74),Z2590,Z2590⟩,⟨(R u128 Z3304 128),Z7372,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3615,Z7812,(R u65 Z25 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4724,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6000,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2784,Z6923,Z2784,Z2784⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3841,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1384 91),(R Z5156 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2310 101),(R (R Z6179 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2942 121),Z7065,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z651,Z4228,Z651,Z651⟩,⟨Z1549,Z5383,Z1549,Z1549⟩,⟨(R u128 Z2475 128),Z6609,(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨(R Z3179 u64 64),(R (R Z7242 u10 10) u74 74),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z866 65),Z4468,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1812,(R Z5648 u56 56),Z1812,Z1812⟩,⟨Z2632,Z6776,Z2632,Z2632⟩,⟨Z3331,Z7533,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1155 24),Z5026,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2112,Z6040,Z2112,Z2112⟩,⟨(R Z2829 u56 56),Z6988,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u72 Z336 72),Z3881,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u91 Z1421 91),(R Z5313 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2350 u38 38),(R (R Z6224 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2975 121),Z7129,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 Z699 80),Z4292,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u91 Z1590 91),(R Z5413 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2547,Z6674,Z2547,Z2547⟩,⟨(R u128 Z3200 128),(R (R Z7262 u10 10) u74 74),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z924,(R Z4556 u36 36),Z924,Z924⟩,⟨(R Z1866 u108 108),(R Z5767 u36 36),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2674,Z6842,Z2674,Z2674⟩,⟨Z3384,Z7691,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3746,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z5079,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨Z2188,Z6084,Z2188,Z2188⟩,⟨Z2854,Z7011,Z2854,Z2854⟩⟩,⟨⟨Z512,Z4096,Z512,Z512⟩,⟨Z1489,Z5335,Z1489,Z1489⟩,⟨Z2385,Z6384,Z2385,Z2385⟩,⟨Z3052,Z7150,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z751 80),(R Z4328 u22 22),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5450 u22 22) u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2571,Z6726,Z2571,Z2571⟩,⟨Z3251,(R (R Z7290 u10 10) u74 74),Z3251,Z3251⟩⟩,⟨⟨(R u91 Z971 91),Z4604,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1898 101),Z5789,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2691,Z6869,Z2691,Z2691⟩,⟨Z3489,Z7745,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3574,Z7788,(R u1 Z10 1)⟩,⟨Z1030,Z4676,Z1030,Z1030⟩,⟨(R u101 Z1995 101),Z5968,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u101 Z2734 101),(R (R Z6901 u10 10) u74 74),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z175,Z3814,Z175,Z175⟩,⟨(R Z1358 u74 74),Z5127,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 (R Z2247 u36 36) 44),Z6135,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u121 Z2930 121),(R (R Z7047 u10 10) u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u80 Z608 80),Z4164,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1533,Z5370,Z1533,Z1533⟩,⟨Z2434,Z6552,Z2434,Z2434⟩,⟨(R u121 Z3138 121),(R (R Z7204 u10 10) u74 74),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z816 80),(R Z4408 u56 56),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1762,(R Z5528 u56 56),Z1762,Z1762⟩,⟨Z2594,(R (R Z6758 u10 10) u74 74),Z2594,Z2594⟩,⟨(R u128 Z3308 128),Z7384,(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,Z7834,(R u65 Z29 65)⟩,⟨Z1141,(R Z4948 u56 56),Z1141,Z1141⟩,⟨(R u72 Z2055 72),Z6016,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2792,Z6929,Z2792,Z2792⟩⟩,⟨⟨(R u72 Z284 72),Z3860,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u91 Z1389 91),(R Z5174 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2317 101),(R (R Z6196 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2946,Z7087,Z2946,Z2946⟩⟩,⟨⟨Z668,(R Z4256 u22 22),Z668,Z668⟩,⟨(R u27 Z1554 27),Z5390,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),Z6614,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3184 u64 64),(R (R Z7246 u10 10) u74 74),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z898,(R Z4500 u56 56),Z898,Z898⟩,⟨Z1817,(R Z5689 u56 56),Z1817,Z1817⟩,⟨Z2642,Z6797,Z2642,Z2642⟩,⟨Z3351,Z7540,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3670,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,Z5039,Z1193,Z1193⟩,⟨(R u44 Z2131 44),Z6064,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2834,Z6995,Z2834,Z2834⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3885,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1425 91),(R (R Z5317 u22 22) u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2356,(R (R Z6228 u10 10) u74 74),Z2356,Z2356⟩,⟨(R u121 Z2979 121),Z7134,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z711 80),Z4302,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u91 Z1597 91),(R Z5419 u22 22),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2553,Z6690,Z2553,Z2553⟩,⟨Z3204,(R (R Z7268 u10 10) u74 74),Z3204,Z3204⟩⟩,⟨⟨Z928,(R Z4568 u36 36),Z928,Z928⟩,⟨(R Z1870 u108 108),(R Z5774 u36 36),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2678,Z6846,Z2678,Z2678⟩,⟨Z3433,Z7701,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3754,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5085,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2217 u108 108),Z6089,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2858,Z7022,Z2858,Z2858⟩⟩,⟨⟨(R u27 Z531 27),Z4110,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1498 u85 85),Z5345,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2398,Z6510,Z2398,Z2398⟩,⟨(R u128 Z3089 128),Z7161,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4348 u22 22),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5462 u22 22),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2578,(R (R Z6731 u10 10) u74 74),Z2578,Z2578⟩,⟨(R u128 Z3292 128),Z7317,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u91 Z980 91),Z4614,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1903 101),(R Z5819 u56 56),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2695,Z6874,Z2695,Z2695⟩,⟨Z3517,Z7757,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3589,Z7794,(R u1 Z17 1)⟩,⟨(R Z1037 u88 88),Z4692,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1999 101),Z5989,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2753,(R (R Z6908 u10 10) u74 74),Z2753,Z2753⟩⟩,⟨⟨(R u72 Z185 72),Z3820,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u27 Z1372 27),(R Z5138 u36 36),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2281 37),Z6150,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2934 121),(R (R Z7051 u10 10) u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z622,Z4178,Z622,Z622⟩,⟨Z1537,(R Z5375 u36 36),Z1537,Z1537⟩,⟨(R u44 Z2440 44),Z6562,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u121 Z3149 121),(R (R Z7209 u10 10) u74 74),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4424,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R Z1787 u36 36),Z5552,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2616,(R (R Z6762 u10 10) u74 74),Z2616,Z2616⟩,⟨(R u128 Z3312 128),Z7516,(R u128 Z3312 128),(R u128 Z3312 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3641,Z7840,(R u65 Z33 65)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z4963 u22 22),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u57 Z2070 57),Z6030,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2802 u102 102),Z6950,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R Z298 u102 102),Z3866,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u91 Z1393 91),(R Z5187 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2329,(R (R Z6203 u10 10) u74 74),Z2329,Z2329⟩,⟨(R u57 Z2951 57),Z7092,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z679,Z4271,Z679,Z679⟩,⟨(R u27 Z1565 27),(R Z5399 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2525 121),Z6619,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3192,(R (R Z7252 u10 10) u74 74),Z3192,Z3192⟩⟩,⟨⟨Z910,Z4520,Z910,Z910⟩,⟨Z1850,(R Z5734 u56 56),Z1850,Z1850⟩,⟨Z2647,Z6803,Z2647,Z2647⟩,⟨Z3359,Z7544,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3692,Z88,Z88⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5069 u56 56),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R (R Z2165 u74 74) u108 108),Z6069,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨Z2840,Z6999,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z392 72),Z4058,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u91 Z1430 91),(R (R Z5323 u22 22) u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2368,Z6361,Z2368,Z2368⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7140,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z722 u74 74),Z4308,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u24 Z1608 24),(R Z5431 u22 22),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2558,Z6713,Z2558,Z2558⟩,⟨(R Z3233 u64 64),(R (R Z7279 u10 10) u74 74),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z932,(R (R Z4576 u36 36) u56 56),Z932,Z932⟩,⟨(R u37 Z1882 37),(R (R Z5779 u36 36) u56 56),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2683,Z6852,Z2683,Z2683⟩,⟨Z3446,Z7735,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3776,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5091 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2222,(R (R Z6104 u10 10) u74 74),Z2222,Z2222⟩,⟨(R u128 Z2890 128),Z7027,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u91 Z548 91),Z4138,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1503,Z5350,Z1503,Z1503⟩,⟨Z2406,Z6533,Z2406,Z2406⟩,⟨(R Z3102 u108 108),Z7167,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 Z760 80),(R Z4360 u22 22),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1712,(R (R (R Z5469 u22 22) u36 36) u56 56),Z1712,Z1712⟩,⟨Z2582,Z6739,Z2582,Z2582⟩,⟨(R u128 Z3296 128),Z7357,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨(R u24 Z995 24),Z4628,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u37 Z1960 37),(R Z5857 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2700,Z6879,Z2700,Z2700⟩,⟨Z3525,Z7763,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3602,Z7806,(R u65 Z21 65)⟩,⟨(R Z1041 u88 88),Z4708,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5996,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R Z6913 u10 10) u74 74),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3830,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1380 91),(R Z5150 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2291 37),Z6162,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2938 121),Z7060,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4184,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1545,(R Z5379 u36 36),Z1545,Z1545⟩,⟨(R u80 Z2465 80),Z6579,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3166,(R (R Z7213 u10 10) u74 74),Z3166,Z3166⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4452,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1799,(R Z5594 u56 56),Z1799,Z1799⟩,⟨Z2623,Z6771,Z2623,Z2623⟩,⟨(R u128 Z3316 128),Z7526,(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,Z7849,(R u1 Z38 1)⟩,⟨(R u24 (R u21 Z1150 21) 24),(R Z5018 u36 36),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u121 Z2100 121),(R (R Z6034 u10 10) u74 74),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2806,Z6956,Z2806,Z2806⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3875,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1399 27),Z5206,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2341,(R (R Z6214 u10 10) u74 74),Z2341,Z2341⟩,⟨(R u57 Z2955 57),Z7122,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z692 u10 10) u16 16),Z4280,(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,⟨(R u91 Z1580 91),(R Z5404 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2541,Z6653,Z2541,Z2541⟩,⟨(R u128 Z3196 128),(R (R Z7257 u10 10) u74 74),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z918,(R Z4539 u56 56),Z918,Z918⟩,⟨Z1857,(R Z5761 u36 36),Z1857,Z1857⟩,⟨Z2662,Z6835,Z2662,Z2662⟩,⟨Z3376,Z7558,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3706,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),Z5075,(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R (R Z2169 u74 74) u108 108),Z6080,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨Z2849,Z7005,Z2849,Z2849⟩⟩,⟨⟨(R u65 Z443 65),Z4086,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1461 21),Z5329,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2379 u102 102),Z6367,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7146,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z742,(R Z4320 u22 22),Z742,Z742⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5441 u22 22),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨Z2563,Z6721,Z2563,Z2563⟩,⟨(R u128 Z3240 128),(R (R Z7284 u10 10) u74 74),(R u128 Z3240 128),(R u128 Z3240 128)⟩⟩,⟨⟨Z936,Z4592,Z936,Z936⟩,⟨(R u101 Z1894 101),(R (R Z5784 u36 36) u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2687,Z6858,Z2687,Z2687⟩,⟨Z3456,Z7739,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3786,Z141,Z141⟩,⟨Z1329,(R (R Z5098 u22 22) u56 56),Z1329,Z1329⟩,⟨(R u44 Z2229 44),Z6125,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2897,Z7032,Z2897,Z2897⟩⟩,⟨⟨(R u91 Z557 91),Z4148,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1510,Z5356,Z1510,Z1510⟩,⟨Z2421,Z6537,Z2421,Z2421⟩,⟨(R u57 Z3111 57),(R (R Z7177 u10 10) u74 74),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z776,Z4374,Z776,Z776⟩,⟨(R Z1737 u38 38),(R Z5478 u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2586,Z6744,Z2586,Z2586⟩,⟨(R u128 Z3300 128),Z7364,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R u24 Z1002 24),Z4652,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u37 Z1970 37),Z5954,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6891,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3550,Z7772,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3569,Z7784,(R u1 Z6 1)⟩,⟨Z1019,Z4664,Z1019,Z1019⟩,⟨(R u101 Z1985 101),(R (R Z5962 u10 10) u74 74),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6897,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3810,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1355,(R Z5117 u36 36),Z1355,Z1355⟩,⟨(R u44 Z2239 44),Z6131,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2923 57),(R (R Z7043 u10 10) u74 74),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u44 Z585 44),Z4158,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1526 u22 22),Z5362,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2431,Z6549,Z2431,Z2431⟩,⟨(R u121 Z3132 121),(R (R Z7183 u10 10) u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4390,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1759 u102 102),(R Z5492 u22 22),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2591,(R (R Z6754 u10 10) u74 74),Z2591,Z2591⟩,⟨(R u128 Z3305 128),Z7373,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3616,Z7813,(R u65 Z26 65)⟩,⟨Z1138,Z4728,Z1138,Z1138⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6006,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2786,Z6924,Z2786,Z2786⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3854,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1385 91),(R Z5161 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2311 101),(R (R Z6190 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2943 121),Z7084,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z660,(R Z4239 u56 56),Z660,Z660⟩,⟨Z1550,(R Z5386 u56 56),Z1550,Z1550⟩,⟨(R u80 Z2476 80),Z6610,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3180 u64 64),(R (R Z7243 u10 10) u74 74),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z872 65),Z4470,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1813,(R Z5659 u56 56),Z1813,Z1813⟩,⟨Z2636,Z6777,Z2636,Z2636⟩,⟨Z3337,Z7534,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1156 24),Z5029,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2117,Z6046,Z2117,Z2117⟩,⟨(R Z2830 u56 56),Z6990,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z352,Z3882,Z352,Z352⟩,⟨(R u91 Z1422 91),(R Z5314 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2351 u38 38),(R (R Z6225 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2976 121),Z7131,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 Z700 80),Z4296,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u91 Z1591 91),Z5415,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2548,Z6676,Z2548,Z2548⟩,⟨Z3201,(R (R Z7263 u10 10) u74 74),Z3201,Z3201⟩⟩,⟨⟨Z925,(R Z4558 u36 36),Z925,Z925⟩,⟨Z1867,(R (R Z5770 u36 36) u56 56),Z1867,Z1867⟩,⟨Z2675,Z6843,Z2675,Z2675⟩,⟨Z3385,Z7693,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3749,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),Z5081,(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨Z2207,Z6085,Z2207,Z2207⟩,⟨Z2855,Z7012,Z2855,Z2855⟩⟩,⟨⟨(R u27 Z518 27),Z4104,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1494 u85 85),Z5338,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2388,Z6394,Z2388,Z2388⟩,⟨(R u44 Z3066 44),Z7158,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 Z752 80),(R (R Z4332 u22 22) u36 36),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5452 u22 22),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2573,Z6727,Z2573,Z2573⟩,⟨Z3257,Z7310,Z3257,Z3257⟩⟩,⟨⟨(R u91 Z973 91),(R Z4608 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1899 101),Z5793,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2692,Z6870,Z2692,Z2692⟩,⟨Z3491,Z7746,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3575,Z7789,(R u1 Z11 1)⟩,⟨Z1031,(R Z4680 u56 56),Z1031,Z1031⟩,⟨(R u101 Z1996 101),Z5974,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u101 Z2738 101),(R (R Z6903 u10 10) u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u72 Z180 72),Z3816,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u27 Z1363 27),(R Z5128 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6136,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2931 121),(R (R Z7048 u10 10) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4172,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1534,Z5371,Z1534,Z1534⟩,⟨Z2435,Z6553,Z2435,Z2435⟩,⟨(R u121 Z3142 121),(R (R Z7205 u10 10) u74 74),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4410,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1763 u102 102),(R Z5544 u36 36),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2600,(R (R Z6759 u10 10) u74 74),Z2600,Z2600⟩,⟨(R u128 Z3309 128),Z7388,(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,Z7835,(R u65 Z30 65)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z4957 u22 22),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u72 Z2056 72),Z6018,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2794,Z6930,Z2794,Z2794⟩⟩,⟨⟨(R u72 Z285 72),Z3861,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u91 Z1390 91),Z5177,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2320 101),(R (R Z6198 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2947 57),Z7089,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z669,Z4258,Z669,Z669⟩,⟨(R u27 Z1558 27),Z5391,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2516 121),Z6616,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u128 Z3186 128),(R (R Z7248 u10 10) u74 74),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z899,Z4504,Z899,Z899⟩,⟨Z1845,(R Z5703 u56 56),Z1845,Z1845⟩,⟨Z2644,Z6798,Z2644,Z2644⟩,⟨Z3352,Z7541,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1194,(R Z5063 u36 36),Z1194,Z1194⟩,⟨Z2148,Z6065,Z2148,Z2148⟩,⟨Z2836,Z6996,Z2836,Z2836⟩⟩,⟨⟨(R u72 Z386 72),Z3886,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1427 91),(R Z5319 u22 22),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2361,Z6250,Z2361,Z2361⟩,⟨(R u121 Z2980 121),Z7135,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 Z712 80),Z4303,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u91 Z1598 91),(R (R Z5421 u22 22) u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2554,Z6694,Z2554,Z2554⟩,⟨Z3209,(R (R Z7269 u10 10) u74 74),Z3209,Z3209⟩⟩,⟨⟨Z929,(R Z4572 u36 36),Z929,Z929⟩,⟨(R u37 Z1878 37),(R (R Z5775 u36 36) u56 56),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2679,Z6848,Z2679,Z2679⟩,⟨Z3437,Z7703,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5086,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2219 u108 108),Z6091,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2886,Z7023,Z2886,Z2886⟩⟩,⟨⟨(R u91 Z541 91),Z4112,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1499 u85 85),Z5346,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2401,Z6512,Z2401,Z2401⟩,⟨(R u128 Z3091 128),Z7163,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4352 u22 22),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5464 u22 22) u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2579,Z6732,Z2579,Z2579⟩,⟨(R u128 Z3293 128),Z7353,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u91 Z982 91),Z4616,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u101 Z1904 101) u102 102),Z5820,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2696,Z6875,Z2696,Z2696⟩,⟨Z3519,Z7759,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3593,Z7803,(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1038 u88 88),(R Z4696 u56 56),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u101 Z2000 101),Z5990,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2758,(R (R Z6909 u10 10) u74 74),Z2758,Z2758⟩⟩,⟨⟨(R u72 Z186 72),Z3823,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u27 Z1377 27),(R Z5144 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2285 37),Z6152,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2935 121),Z7054,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z628,Z4180,Z628,Z628⟩,⟨Z1539,(R Z5376 u36 36),Z1539,Z1539⟩,⟨(R u44 Z2446 44),Z6564,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u121 Z3150 121),(R (R Z7210 u10 10) u74 74),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4432 u36 36),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1788 u36 36),(R Z5562 u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2618,Z6765,Z2618,Z2618⟩,⟨(R u128 Z3313 128),Z7522,(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,Z7843,(R u65 Z34 65)⟩,⟨(R Z1147 u88 88),(R Z5013 u36 36),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2086,Z6031,Z2086,Z2086⟩,⟨(R Z2803 u102 102),Z6951,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨(R u27 Z1395 27),(R Z5188 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2333,(R (R Z6204 u10 10) u74 74),Z2333,Z2333⟩,⟨(R u57 Z2952 57),Z7093,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z680,Z4272,Z680,Z680⟩,⟨(R u27 Z1566 27),Z5400,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2529 121),Z6620,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3193,(R (R Z7253 u10 10) u74 74),Z3193,Z3193⟩⟩,⟨⟨Z913,Z4532,Z913,Z913⟩,⟨Z1851,(R Z5748 u56 56),Z1851,Z1851⟩,⟨Z2649,Z6804,Z2649,Z2649⟩,⟨Z3372,Z7552,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3694,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5072,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6070,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2841,Z7001,Z2841,Z2841⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4066,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1446,(R Z5326 u22 22),Z1446,Z1446⟩,⟨Z2374,Z6362,Z2374,Z2374⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7141,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z724,Z4312,Z724,Z724⟩,⟨(R u24 Z1617 24),(R Z5432 u22 22),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2559,(R (R Z6714 u10 10) u74 74),Z2559,Z2559⟩,⟨(R Z3234 u64 64),(R (R Z7280 u10 10) u74 74),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z933,(R Z4580 u36 36),Z933,Z933⟩,⟨(R u37 Z1883 37),(R Z5780 u36 36),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2684,Z6853,Z2684,Z2684⟩,⟨Z3447,Z7736,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3778,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5092 u22 22) u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2224 44),Z6113,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2891,Z7028,Z2891,Z2891⟩⟩,⟨⟨(R u91 Z550 91),Z4140,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1504,Z5351,Z1504,Z1504⟩,⟨Z2414,Z6534,Z2414,Z2414⟩,⟨Z3105,Z7168,Z3105,Z3105⟩⟩,⟨⟨Z765,(R Z4363 u22 22),Z765,Z765⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5470 u22 22) u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2583,Z6740,Z2583,Z2583⟩,⟨(R u128 Z3297 128),Z7358,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨(R u24 Z996 24),Z4632,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u37 Z1961 37),(R Z5863 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u37 Z2703 37),(R (R Z6884 u10 10) u74 74),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3545,Z7764,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3603,Z7808,(R u65 Z22 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z4712 u56 56),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5997,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R Z6914 u10 10) u74 74),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3833,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1381 91),(R (R Z5153 u36 36) u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2296 37),(R (R Z6170 u10 10) u74 74),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2939 121),Z7062,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4198,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1546,(R Z5380 u36 36),Z1546,Z1546⟩,⟨(R u128 Z2469 128),Z6586,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3167,(R (R Z7238 u10 10) u74 74),Z3167,Z3167⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4454 u56 56),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1800,(R Z5604 u56 56),Z1800,Z1800⟩,⟨Z2626,Z6773,Z2626,Z2626⟩,⟨Z3317,Z7528,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R Z5020 u36 36),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u121 Z2102 121),(R (R Z6035 u10 10) u74 74),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2817,Z6957,Z2817,Z2817⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3877,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1400 27),(R Z5231 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2342,(R (R Z6218 u10 10) u74 74),Z2342,Z2342⟩,⟨(R u57 Z2956 57),Z7124,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4282,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R u91 Z1584 91),Z5405,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2542,Z6654,Z2542,Z2542⟩,⟨(R u128 Z3197 128),(R (R Z7259 u10 10) u74 74),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z920,(R Z4540 u56 56),Z920,Z920⟩,⟨Z1860,(R Z5763 u36 36),Z1860,Z1860⟩,⟨(R (R Z2670 u36 36) u56 56),Z6837,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3378,Z7559,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3727,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u24 (R Z1223 u22 22) 24) u56 56),Z5076,(R (R u24 (R Z1223 u22 22) 24) u56 56),(R (R u24 (R Z1223 u22 22) 24) u56 56)⟩,⟨Z2170,Z6081,Z2170,Z2170⟩,⟨Z2850,Z7006,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z447 65),Z4088,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u21 Z1467 21),(R Z5330 u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R Z2380 u102 102),Z6368,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7147,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z744,(R Z4322 u22 22),Z744,Z744⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5443 u22 22),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨Z2565,Z6722,Z2565,Z2565⟩,⟨(R u128 Z3245 128),(R (R Z7285 u10 10) u74 74),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u27 Z945 27),Z4594,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1895 101),(R (R Z5785 u36 36) u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2688,Z6859,Z2688,Z2688⟩,⟨Z3460,Z7742,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3789,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1330 u10 10),(R Z5100 u22 22),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2230 44),Z6126,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u128 Z2899 128),Z7034,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4150 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1512,Z5357,Z1512,Z1512⟩,⟨Z2424,Z6538,Z2424,Z2424⟩,⟨(R u57 Z3112 57),(R (R Z7178 u10 10) u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4382 u36 36),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1752,(R Z5479 u22 22),Z1752,Z1752⟩,⟨Z2587,Z6745,Z2587,Z2587⟩,⟨(R u128 Z3301 128),Z7366,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨Z1005,Z4656,Z1005,Z1005⟩,⟨(R u37 Z1971 37),Z5955,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u37 Z2712 37),Z6892,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3551,Z7773,Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3570,Z7785,(R u1 Z7 1)⟩,⟨Z1025,Z4666,Z1025,Z1025⟩,⟨(R u101 Z1986 101),(R (R Z5963 u10 10) u74 74),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u101 Z2729 101),Z6898,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u72 Z173 72),Z3811,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1356 u74 74),(R Z5123 u56 56),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 Z2242 44),Z6133,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2925 57),(R (R Z7044 u10 10) u74 74),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z4160,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1530,Z5366,Z1530,Z1530⟩,⟨Z2432,Z6550,Z2432,Z2432⟩,⟨(R u121 Z3136 121),(R (R Z7184 u10 10) u74 74),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4394,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1760 u102 102),(R (R Z5503 u22 22) u56 56),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2592,(R (R Z6755 u10 10) u74 74),Z2592,Z2592⟩,⟨(R u128 Z3306 128),Z7374,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3619,Z7815,(R u65 Z27 65)⟩,⟨Z1139,(R Z4917 u56 56),Z1139,Z1139⟩,⟨(R u72 Z2044 72),Z6012,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨Z2788,Z6927,Z2788,Z2788⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3858,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1387 91),Z5165,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2313 101),(R (R Z6192 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2944 121),Z7085,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z665,(R Z4240 u56 56),Z665,Z665⟩,⟨Z1551,Z5387,Z1551,Z1551⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6611,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R Z3181 u64 64),(R (R Z7244 u10 10) u74 74),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z878 u85 85),Z4480,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1814,(R (R Z5668 u36 36) u56 56),Z1814,Z1814⟩,⟨Z2639,Z6795,Z2639,Z2639⟩,⟨Z3339,Z7536,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1158 24),Z5033,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u44 Z2119 44),Z6058,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R Z2831 u56 56),Z6992,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u72 Z380 72),Z3883,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 Z1423 91),(R Z5315 u22 22),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2353 u38 38),(R (R Z6226 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2977 121),Z7132,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 Z701 80),(R Z4299 u56 56),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u91 Z1592 91),Z5416,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2551,Z6680,Z2551,Z2551⟩,⟨Z3202,(R (R Z7266 u10 10) u74 74),Z3202,Z3202⟩⟩,⟨⟨Z926,(R Z4560 u36 36),Z926,Z926⟩,⟨(R Z1868 u108 108),(R Z5771 u36 36),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2676,Z6844,Z2676,Z2676⟩,⟨Z3388,Z7695,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3750,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1254,Z5082,Z1254,Z1254⟩,⟨Z2211,Z6086,Z2211,Z2211⟩,⟨Z2856,Z7013,Z2856,Z2856⟩⟩,⟨⟨(R u27 Z522 27),(R Z4107 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1495 u85 85),Z5340,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2389,Z6493,Z2389,Z2389⟩,⟨(R u44 Z3072 44),Z7159,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u80 Z753 80),(R Z4336 u22 22),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z5454 u22 22) u36 36),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2574,Z6728,Z2574,Z2574⟩,⟨Z3263,Z7311,Z3263,Z3263⟩⟩,⟨⟨(R u91 Z977 91),Z4610,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1901 101),Z5799,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2693,Z6871,Z2693,Z2693⟩,⟨Z3495,Z7754,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3577,Z7791,(R u1 Z15 1)⟩,⟨Z1035,Z4684,Z1035,Z1035⟩,⟨(R u101 Z1997 101),Z5976,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u101 Z2740 101),(R (R Z6906 u10 10) u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z181,Z3817,Z181,Z181⟩,⟨(R u27 Z1365 27),(R Z5134 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2276,Z6138,Z2276,Z2276⟩,⟨(R u121 Z2932 121),(R (R Z7049 u10 10) u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z618,(R Z4174 u56 56),Z618,Z618⟩,⟨Z1535,Z5372,Z1535,Z1535⟩,⟨(R u44 Z2436 44),Z6554,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u121 Z3143 121),(R (R Z7206 u10 10) u74 74),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4414,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1765,(R (R Z5547 u36 36) u56 56),Z1765,Z1765⟩,⟨Z2606,(R (R Z6760 u10 10) u74 74),Z2606,Z2606⟩,⟨(R u128 Z3310 128),Z7512,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,Z7837,(R u65 Z31 65)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z4959 u22 22),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u72 Z2057 72),Z6022,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2797,Z6948,Z2797,Z2797⟩⟩,⟨⟨(R u72 Z287 72),Z3862,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1391 91),(R Z5179 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2322 101),(R (R Z6201 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2948 57),Z7090,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z670,Z4260,Z670,Z670⟩,⟨(R u27 Z1559 27),Z5394,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2519 121),Z6617,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u128 Z3187 128),(R (R Z7249 u10 10) u74 74),(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩,⟨⟨(R Z904 u22 22),Z4506,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1847,(R (R Z5713 u36 36) u56 56),Z1847,Z1847⟩,⟨Z2645,Z6800,Z2645,Z2645⟩,⟨Z3353,Z7542,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5065,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2160,Z6066,Z2160,Z2160⟩,⟨Z2837,Z6997,Z2837,Z2837⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4050,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1428 91),(R Z5320 u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2362,Z6262,Z2362,Z2362⟩,⟨(R u121 Z2981 121),Z7137,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 Z713 80),Z4304,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1603,(R Z5424 u22 22),Z1603,Z1603⟩,⟨Z2555,Z6702,Z2555,Z2555⟩,⟨Z3211,(R (R Z7270 u10 10) u74 74),Z3211,Z3211⟩⟩,⟨⟨Z930,(R (R Z4574 u36 36) u56 56),Z930,Z930⟩,⟨(R u37 Z1879 37),(R Z5776 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2680,Z6850,Z2680,Z2680⟩,⟨Z3441,Z7719,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5089 u22 22),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2220 u108 108),Z6094,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u128 Z2887 128),Z7024,(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨(R u91 Z544 91),Z4116,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1500,(R Z5348 u56 56),Z1500,Z1500⟩,⟨Z2403,Z6518,Z2403,Z2403⟩,⟨Z3093,Z7164,Z3093,Z3093⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4354 u22 22) u56 56),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5465 u22 22) u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2580,Z6734,Z2580,Z2580⟩,⟨(R u128 Z3294 128),Z7354,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z985,Z4620,Z985,Z985⟩,⟨Z1958,(R Z5839 u56 56),Z1958,Z1958⟩,⟨Z2698,Z6876,Z2698,Z2698⟩,⟨Z3521,Z7760,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,Z7804,(R u65 Z19 65)⟩,⟨Z1039,Z4700,Z1039,Z1039⟩,⟨Z2009,Z5991,Z2009,Z2009⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6911 u10 10) u74 74),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z187,Z3824,Z187,Z187⟩,⟨(R u91 Z1378 91),Z5146,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2287 37),Z6154,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2936 121),Z7058,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4182,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1543,(R Z5377 u36 36),Z1543,Z1543⟩,⟨Z2463,Z6570,Z2463,Z2463⟩,⟨Z3155,(R (R Z7211 u10 10) u74 74),Z3155,Z3155⟩⟩,⟨⟨(R u80 Z826 80),Z4436,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R Z1789 u36 36),(R Z5568 u56 56),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2620,Z6768,Z2620,Z2620⟩,⟨(R u128 Z3314 128),Z7523,(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩,⟨⟨⟨Z35,Z3644,Z7844,Z35⟩,⟨Z1148,(R Z5014 u36 36),Z1148,Z1148⟩,⟨(R u121 Z2093 121),Z6032,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2804 u102 102),Z6953,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3873,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u27 Z1397 27),(R Z5189 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2335,(R (R Z6210 u10 10) u74 74),Z2335,Z2335⟩,⟨(R u57 Z2953 57),Z7118,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z681,(R Z4276 u36 36),Z681,Z681⟩,⟨(R u27 Z1571 27),Z5401,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2532 121),Z6622,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3194,(R (R Z7254 u10 10) u74 74),Z3194,Z3194⟩⟩,⟨⟨Z914,Z4536,Z914,Z914⟩,⟨Z1854,(R (R Z5757 u36 36) u56 56),Z1854,Z1854⟩,⟨Z2651,Z6830,Z2651,Z2651⟩,⟨Z3373,Z7554,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3696,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1199 u88 88),(R Z5073 u22 22),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2167 u74 74) u108 108),Z6071,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨Z2845,Z7003,Z2845,Z2845⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4080,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1447,Z5327,Z1447,Z1447⟩,⟨(R Z2376 u102 102),Z6365,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7142,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z738,(R Z4314 u22 22),Z738,Z738⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5433 u22 22) u36 36),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2560,Z6715,Z2560,Z2560⟩,⟨(R Z3236 u64 64),(R (R Z7281 u10 10) u74 74),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z934,(R Z4584 u36 36),Z934,Z934⟩,⟨(R u37 Z1885 37),(R Z5782 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2685,Z6854,Z2685,Z2685⟩,⟨Z3451,Z7737,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3780,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5093 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2226 44),Z6114,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u128 Z2893 128),Z7029,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u91 Z554 91),Z4142,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1506,Z5352,Z1506,Z1506⟩,⟨Z2415,Z6535,Z2415,Z2415⟩,⟨(R u57 Z3106 57),Z7170,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z768,(R Z4368 u22 22),Z768,Z768⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5472 u22 22) u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2584,Z6742,Z2584,Z2584⟩,⟨(R u128 Z3298 128),Z7360,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u24 Z1000 24),(R Z4636 u56 56),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u37 Z1962 37),Z5899,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u37 Z2706 37),Z6885,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3546,Z7770,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,Z7809,(R u65 Z23 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z4716 u56 56),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5998,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2781,(R (R Z6915 u10 10) u74 74),Z2781,Z2781⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3835,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1382 91),(R Z5154 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2304 101),(R (R Z6177 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2940 121),Z7063,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4216 u36 36),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1547,(R Z5381 u36 36),Z1547,Z1547⟩,⟨(R u80 Z2470 80),Z6588,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3175,(R (R Z7239 u10 10) u74 74),Z3175,Z3175⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4456 u56 56),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1801,(R (R Z5613 u36 36) u56 56),Z1801,Z1801⟩,⟨Z2627,Z6774,Z2627,Z2627⟩,⟨Z3322,Z7529,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z5021,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u121 Z2106 121),(R (R Z6036 u10 10) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2824,Z6982,Z2824,Z2824⟩⟩,⟨⟨(R u72 Z332 72),Z3879,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u27 Z1401 27),(R (R Z5273 u36 36) u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2345,(R (R Z6219 u10 10) u74 74),Z2345,Z2345⟩,⟨(R u121 Z2973 121),Z7126,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z695 u16 16),Z4284,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u91 Z1585 91),(R Z5408 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2544,Z6655,Z2544,Z2544⟩,⟨(R u128 Z3198 128),(R (R Z7260 u10 10) u74 74),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z921,Z4544,Z921,Z921⟩,⟨Z1863,(R (R Z5764 u36 36) u56 56),Z1863,Z1863⟩,⟨(R (R Z2672 u36 36) u56 56),Z6839,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3380,Z7564,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3742,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),Z5077,(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨(R u44 Z2171 44),Z6082,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z2852,Z7007,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z450 65),Z4092,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1470,Z5333,Z1470,Z1470⟩,⟨(R Z2381 u102 102),Z6370,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7148,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4324 u22 22),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z5444 u22 22) u36 36),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨Z2568,Z6723,Z2568,Z2568⟩,⟨(R u128 Z3246 128),(R (R Z7287 u10 10) u74 74),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u27 Z954 27),Z4596,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1896 101),(R Z5787 u36 36),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2689,Z6860,Z2689,Z2689⟩,⟨Z3463,Z7743,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3792,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1344,(R Z5111 u56 56),Z1344,Z1344⟩,⟨(R u44 Z2233 44),Z6127,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u128 Z2902 128),(R (R Z7037 u10 10) u74 74),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z560,(R Z4152 u36 36),Z560,Z560⟩,⟨Z1513,(R Z5359 u56 56),Z1513,Z1513⟩,⟨Z2427,Z6539,Z2427,Z2427⟩,⟨(R u57 Z3117 57),(R (R Z7179 u10 10) u74 74),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4384 u36 36),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1753,(R (R Z5484 u22 22) u56 56),Z1753,Z1753⟩,⟨Z2588,(R (R Z6748 u10 10) u74 74),Z2588,Z2588⟩,⟨(R u128 Z3302 128),Z7367,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨(R u24 Z1006 24),(R Z4659 u56 56),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u37 Z1972 37),Z5956,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u37 Z2714 37),Z6893,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3563,Z7774,Z3563,Z3563⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37196 ok37196)
