import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s19046 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8264843990133075312664) (lf 57349) (lf 57349)) (lf 11142328850567594819598) (lf 16711950489) (lf 3522851)) (node (node (lf 918828892453732493) (lf 9150593976835685220424) (lf 918828892453732493) (lf 918828892453732493)) (lf 3825541145) (lf 1612349146650951718) (lf 3506535)) (node (node (lf 120409073901723) (lf 108861046964236) (lf 120409073901723) (lf 120409073901723)) (lf 106115624272032) (lf 13503584176538450182222) (lf 954870333855924252)) (node (node (lf 123708011454623) (lf 1310752) (lf 123708011454623) (lf 123708011454623)) (lf 15906480325) (lf 1024109) (lf 1144021520621748288))) (node (node (node (lf 73733) (lf 7084360458003596869660) (lf 73733) (lf 73733)) (lf 35737416622125) (lf 1126020867820241050) (lf 3522871)) (node (node (lf 88520417992841) (lf 6493893499862860808200) (lf 88520417992841) (lf 88520417992841)) (lf 137451705688218) (lf 16175112393) (lf 3408249)) (node (node (lf 2214830093) (lf 8707854071681992327180) (lf 2214830093) (lf 2214830093)) (lf 11953940565910645915652) (lf 16175194289) (lf 954870334661230632)) (node (node (lf 1368227) (lf 1441840) (lf 1368227) (lf 1368227)) (lf 184724396556360) (lf 8523849849) (lf 1135023667417153620))) (node (node (node (lf 13355786375) (lf 1080987066340999196) (lf 13355786375) (lf 13355786375)) (lf 97318390276241) (lf 8265136760400524181660) (lf 3195211)) (node (node (lf 5704491033) (lf 1114120) (lf 5704491033) (lf 5704491033)) (lf 11658900736126495391788) (lf 8255283307) (lf 107213659177000)) (node (node (lf 120956816408716) (lf 8117450176030667472910) (lf 120956816408716) (lf 120956816408716)) (lf 4899528773) (lf 8389566549) (lf 954870335063883822)) (node (node (lf 10920724719606218145800) (lf 1949806) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 7852433477) (lf 3383707) (lf 1144039662764933220))) (node (node (node (lf 7379454317793297612932) (lf 1080966177230372916) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1999029) (lf 59930162520133) (lf 3391835)) (node (node (lf 10330428900450345598984) (lf 8707854069482969071624) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12819325087) (lf 1639378441399517228) (lf 878296495538143256)) (node (node (lf 855771900802154638) (lf 1261594) (lf 855771900802154638) (lf 855771900802154638)) (lf 745551) (lf 2039993) (lf 878307492936286266)) (node (node (lf 7315234829) (lf 8781641078763290329156) (lf 7315234829) (lf 7315234829)) (lf 118211594469526) (lf 3195157) (lf 1135006071808557108)))) (node (node (node (node (lf 1106053) (lf 9371846792941266337816) (lf 1106053) (lf 1106053)) (lf 97318524477583) (lf 1117010369560772760) (lf 3457321)) (node (node (lf 9961593097067773902854) (lf 9372062992111659581512) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 12416622761) (lf 16040911015) (lf 3309933)) (node (node (lf 981886983952621714) (lf 7305703363693911605260) (lf 981886983952621714) (lf 981886983952621714)) (lf 565315) (lf 132507192058031) (lf 1116999920441557020)) (node (node (lf 123705863938193) (lf 96767761055776) (lf 123705863938193) (lf 123705863938193)) (lf 15906480269) (lf 139104664527069) (lf 1026930679290298440))) (node (node (node (lf 565253) (lf 9297969746852769595420) (lf 565253) (lf 565253)) (lf 1369129474381430828) (lf 68725987057693) (lf 3350935)) (node (node (lf 97316510998665) (lf 8781289765007005958152) (lf 97316510998665) (lf 97316510998665)) (lf 8389140539) (lf 16712081609) (lf 3539321)) (node (node (lf 51129505521677) (lf 84671925010446) (lf 51129505521677) (lf 51129505521677)) (lf 8412670170696942895236) (lf 811091) (lf 1116999921246863400)) (node (node (lf 6912548903) (lf 120959433146436) (lf 6912548903) (lf 6912548903)) (lf 22549364808) (lf 8523817025) (lf 131955758227542))) (node (node (node (lf 13356032135) (lf 9371846796239801221150) (lf 13356032135) (lf 13356032135)) (lf 106114751733905) (lf 9298167940976408625308) (lf 3244369)) (node (node (lf 10182981059645553131524) (lf 7305703361494888349704) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 4362592303) (lf 15906726115) (lf 107214867136570)) (node (node (lf 18144022421519) (lf 8117459183229922230286) (lf 18144022421519) (lf 18144022421519)) (lf 1477220814650114056) (lf 16712114389) (lf 1116999921649516590)) (node (node (lf 11879653513) (lf 8707746005082144538672) (lf 11879653513) (lf 11879653513)) (lf 121510330785989) (lf 3326217) (lf 136355549569144))) (node (node (node (lf 122891) (lf 9371846811632964010042) (lf 122891) (lf 122891)) (lf 1564857) (lf 15906676963) (lf 3277149)) (node (node (lf 101715631349897) (lf 7231763265011608305676) (lf 101715631349897) (lf 101715631349897)) (lf 17114325151) (lf 132507057823917) (lf 954870333587488792)) (node (node (lf 53328528793625) (lf 96767358402586) (lf 53328528793625) (lf 53328528793625)) (lf 1695949) (lf 8255135803) (lf 1116999922454822970)) (node (node (lf 130304007577741) (lf 8707854103567829532742) (lf 130304007577741) (lf 130304007577741)) (lf 15101255881) (lf 3473689) (lf 1035937875122503752)))) (node (node (node (node (lf 1204359) (lf 1080950782456741916) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 6241869851) (lf 3457327)) (node (node (lf 783713206245908614) (lf 1135043461646352504) (lf 783713206245908614) (lf 783713206245908614)) (lf 12953526425) (lf 15504023721) (lf 3285391)) (node (node (lf 2214830107) (lf 107761535320076) (lf 2214830107) (lf 2214830107)) (lf 1630403) (lf 140203773452463) (lf 954870333990141982)) (node (node (lf 123708011454617) (lf 8707755003485306273824) (lf 123708011454617) (lf 123708011454617)) (lf 647183) (lf 139104597410012) (lf 1135017070347386952))) (node (node (node (lf 1105927) (lf 7379562406379015110684) (lf 1105927) (lf 1105927)) (lf 97318524526737) (lf 12839492372788973043740) (lf 3227973)) (node (node (lf 792713258540826760) (lf 8707556831907562078216) (lf 792713258540826760) (lf 792713258540826760)) (lf 3959791645) (lf 1117024664420122792) (lf 3383707)) (node (node (lf 761885) (lf 107761669537806) (lf 761885) (lf 761885)) (lf 98530627489893313900199942) (lf 2056403) (lf 878307491996762156)) (node (node (lf 15503532199) (lf 120959567364166) (lf 15503532199) (lf 15503532199)) (lf 102157552558725185994768402) (lf 8389402689) (lf 131956429316192))) (node (node (node (lf 9740205143286557491204) (lf 1080962878158569516) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 7084346957107568115856) (lf 794657) (lf 3277139)) (node (node (lf 10671562903) (lf 8781442887394336833544) (lf 10671562903) (lf 10671562903)) (lf 4228341791) (lf 16846282987) (lf 123158389719136)) (node (node (lf 105014166282395) (lf 120955809267726) (lf 105014166282395) (lf 105014166282395)) (lf 1646791) (lf 16980549813) (lf 900827139937992756)) (node (node (lf 128654538801314) (lf 8707755012281399296048) (lf 128654538801314) (lf 128654538801314)) (lf 134705007206597) (lf 3260685) (lf 1144050657881211000))) (node (node (node (lf 1206988890263601156) (lf 9371846814931498893376) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 1564823) (lf 15906676933) (lf 3514795)) (node (node (lf 828750302635278472) (lf 84671790792716) (lf 828750302635278472) (lf 828750302635278472)) (lf 4362477601) (lf 9298240007368016167116) (lf 131951596429336)) (node (node (lf 10625756967207516225564) (lf 8707854079378573721626) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1695939) (lf 16980598971) (lf 954870336271843392)) (node (node (lf 61026184060967) (lf 8781713137456840015942) (lf 61026184060967) (lf 61026184060967)) (lf 15101239497) (lf 3277083) (lf 1135032460087623780)))) (node (node (node (node (lf 1597603) (lf 7084324429206577840156) (lf 1597603) (lf 1597603)) (lf 131404458745999) (lf 16846135515) (lf 3359031)) (node (node (lf 927837191354310790) (lf 76974940848136) (lf 927837191354310790) (lf 927837191354310790)) (lf 1531963) (lf 16711999689) (lf 3391859)) (node (node (lf 6241361947) (lf 108861046964236) (lf 6241361947) (lf 6241361947)) (lf 55531042054213) (lf 9372026984762365821102) (lf 1116999920575774750)) (node (node (lf 8265006124671624741008) (lf 130852622024736) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 16040714439) (lf 17114808558) (lf 1026937276360065108))) (node (node (node (lf 4764852231) (lf 9298023790048298139676) (lf 4764852231) (lf 4764852231)) (lf 106114751783057) (lf 123709890928797) (lf 3211591)) (node (node (lf 221203) (lf 96766150443016) (lf 221203) (lf 221203)) (lf 8389140533) (lf 1117024664285675688) (lf 3309953)) (node (node (lf 121506572230797) (lf 129751902421006) (lf 121506572230797) (lf 121506572230797)) (lf 8486430125394151096454) (lf 8121131109) (lf 1026927928967725100)) (node (node (lf 26940786663433) (lf 1802332) (lf 26940786663433) (lf 26940786663433)) (lf 8043744303020015894674) (lf 3162371) (lf 1035953271707844708))) (node (node (node (lf 92919001391241) (lf 1080987067414741036) (lf 92919001391241) (lf 92919001391241)) (lf 466997) (lf 6913024035) (lf 3424599)) (node (node (lf 14429708439) (lf 8117459179931387346952) (lf 14429708439) (lf 14429708439)) (lf 12953575599) (lf 1941613) (lf 136352529252472)) (node (node (lf 105014032031887) (lf 87971265249306) (lf 105014032031887) (lf 105014032031887)) (lf 13490495625) (lf 9298276040562678857908) (lf 131954483036212)) (node (node (lf 1417261) (lf 129754184122416) (lf 1417261) (lf 1417261)) (lf 1540278906820018198) (lf 3211535) (lf 774704907478728732))) (node (node (node (lf 112711552868493) (lf 1135039060378615872) (lf 112711552868493) (lf 112711552868493)) (lf 8120639541) (lf 1892455) (lf 3359079)) (node (node (lf 85232590831888008332066826) (lf 8117288045344570212364) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 4362477601) (lf 9298226494919463764140) (lf 1144021517937393688)) (node (node (lf 106113677910173) (lf 96767761055776) (lf 106113677910173) (lf 106113677910173)) (lf 1925315) (lf 16846119099) (lf 1035935129564659776)) (node (lf 61027123585039) (lf 14295834777) (lf 3211553) (lf 136355549151352))))) (node (node (node (node (node (lf 90119) (lf 1080949682676662296) (lf 90119) (lf 90119)) (lf 12819243183) (lf 16711753881) (lf 3375401)) (node (node (lf 918828892453707908) (lf 9298167929425630068808) (lf 918828892453707908) (lf 918828892453707908)) (lf 8120639529) (lf 16040911075) (lf 3539303)) (node (node (lf 981871590655615122) (lf 120955675049996) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115624206496) (lf 13503516619794991923246) (lf 1008913529384468508)) (node (node (lf 106113677893785) (lf 129753110380576) (lf 106113677893785) (lf 106113677893785)) (lf 13758931085) (lf 1024093) (lf 954873085252239432))) (node (node (node (lf 4630585349) (lf 7379508363183486566428) (lf 4630585349) (lf 4630585349)) (lf 35737416622121) (lf 1810525) (lf 3391803)) (node (node (lf 97316511015049) (lf 7231763262812585050120) (lf 97316511015049) (lf 97316511015049)) (lf 4362559541) (lf 16175112361) (lf 3449251)) (node (node (lf 270365) (lf 129751768203276) (lf 270365) (lf 270365)) (lf 8412670172896167502018) (lf 16175177905) (lf 1008913530189774888)) (node (node (lf 1859747) (lf 129754184122416) (lf 1859747) (lf 1859747)) (lf 184724396556360) (lf 8523849825) (lf 1144030866671910996))) (node (node (node (lf 11208351879) (lf 9150593952646429409308) (lf 11208351879) (lf 11208351879)) (lf 106114751766673) (lf 9298167940976811344028) (lf 3293515)) (node (node (lf 5704687641) (lf 129751499767816) (lf 5704687641) (lf 5704687641)) (lf 11658900736126495391772) (lf 7449960547) (lf 107213927612460)) (node (node (lf 120957017759884) (lf 107761669537806) (lf 120957017759884) (lf 120957017759884)) (lf 40136939708425) (lf 7852564565) (lf 1008913530592428078)) (node (node (lf 11879653543) (lf 130857722298476) (lf 11879653543) (lf 11879653543)) (lf 12544308438262509879364) (lf 3178761) (lf 131956831969382))) (node (node (node (lf 7379454317793767399558) (lf 1080969475765305396) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 466967) (lf 64328745918533) (lf 3178845)) (node (node (lf 88520954929289) (lf 8781641045777941495816) (lf 88520954929289) (lf 88520954929289)) (lf 17114325179) (lf 1639378441399468076) (lf 878300893584719896)) (node (node (lf 1318945) (lf 129752707727386) (lf 1318945) (lf 1318945)) (lf 876623) (lf 2056315) (lf 900827140340645946)) (node (node (lf 11879686285) (lf 129755526299716) (lf 11879686285) (lf 11879686285)) (lf 15101255893) (lf 3277077) (lf 131953878761530)))) (node (node (node (node (lf 1204357) (lf 1080980469002698776) (lf 1204357) (lf 1204357)) (lf 131404458762415) (lf 1117015867253129368) (lf 3522857)) (node (node (lf 9961593105863866925062) (lf 1117024664016584800) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 12416622745) (lf 1071983720075411622) (lf 3342701)) (node (node (lf 1286173) (lf 96766418878476) (lf 1286173) (lf 1286173)) (lf 581699) (lf 140203907735759) (lf 1135014318951071772)) (node (node (lf 123708011454621) (lf 107762877497376) (lf 123708011454621) (lf 123708011454621)) (lf 1695823) (lf 139105000128748) (lf 1035937878545055816))) (node (node (node (lf 9463472261) (lf 7084387479601361141788) (lf 9463472261) (lf 9463472261)) (lf 1369129474381430824) (lf 12839492374438441861204) (lf 3547567)) (node (node (lf 97317584773261) (lf 84671522357256) (lf 97317584773261) (lf 97317584773261)) (lf 3959857197) (lf 16712081577) (lf 3187075)) (node (node (lf 6241394717) (lf 7231817309306648477710) (lf 6241394717) (lf 6241394717)) (lf 8412670172895966150788) (lf 1666398940121808978) (lf 1135014319756378152)) (node (node (lf 6912532515) (lf 1605700) (lf 6912532515) (lf 6912532515)) (lf 5839167571) (lf 8523620417) (lf 1135024766928781398))) (node (node (node (lf 1122313) (lf 9371846801737359360040) (lf 1122313) (lf 1122313)) (lf 132504104607913) (lf 1843297) (lf 3260753)) (node (node (lf 2080579607) (lf 8117360100739585015816) (lf 2080579607) (lf 2080579607)) (lf 4362592287) (lf 16846266603) (lf 107215269789760)) (node (node (lf 17044242358287) (lf 108861181181966) (lf 17044242358287) (lf 17044242358287)) (lf 13490512069) (lf 16712114357) (lf 1135014320159031342)) (node (node (lf 12416524425) (lf 8781532981377116962864) (lf 12416524425) (lf 12416524425)) (lf 14832804037) (lf 3178765) (lf 138554572824700))) (node (node (node (lf 221195) (lf 1080987068354265146) (lf 221195) (lf 221195)) (lf 1515687) (lf 15369789637) (lf 3293533)) (node (node (lf 10805780617) (lf 7305550241306580729868) (lf 10805780617) (lf 10805780617)) (lf 1581121) (lf 139104396091565) (lf 1008913529116033048)) (node (node (lf 35736342732825) (lf 107762474844186) (lf 35736342732825) (lf 35736342732825)) (lf 1679555) (lf 17114833147) (lf 1135014320964337722)) (node (node (lf 129754184654988) (lf 8781641079862801956934) (lf 129754184654988) (lf 129754184654988)) (lf 16711950551) (lf 3162395) (lf 131954818285640)))) (node (node (node (node (lf 1335431) (lf 7379454319987958022172) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 6107586587) (lf 3211569)) (node (node (lf 927828394321764486) (lf 1144050660901109880) (lf 927828394321764486) (lf 927828394321764486)) (lf 16711688377) (lf 16712081639) (lf 3309935)) (node (node (lf 51129505521691) (lf 8707745985290935238668) (lf 51129505521691) (lf 51129505521691)) (lf 1728707) (lf 9372026984762366017742) (lf 1008913529518686238)) (node (node (lf 123708011454609) (lf 120957017227296) (lf 123708011454609) (lf 123708011454609)) (lf 7449731143) (lf 2089087) (lf 1144024269602144328))) (node (node (node (lf 1006706695) (lf 7822284264148849655836) (lf 1006706695) (lf 1006706695)) (lf 132503030849709) (lf 12839492374438441811996) (lf 3260741)) (node (node (lf 792721505079378060) (lf 87970057289736) (lf 792721505079378060) (lf 792721505079378060)) (lf 8389091357) (lf 1080990369708572840) (lf 3408255)) (node (node (lf 6241361933) (lf 108861181181966) (lf 6241361933) (lf 6241361933)) (lf 98531217785703672605851654) (lf 137455329886418) (lf 900827139401121836)) (node (node (lf 15503581351) (lf 1622086) (lf 15503581351) (lf 15503581351)) (lf 14430150867) (lf 8120967233) (lf 1117015865977405536))) (node (node (node (lf 9740205152082650513412) (lf 7084387488397454164012) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 8855234388183685070992) (lf 15101304993) (lf 3391829)) (node (node (lf 10268893319) (lf 8117450172732132589576) (lf 10268893319) (lf 10268893319)) (lf 4228243487) (lf 1958123) (lf 125357412974692)) (node (node (lf 88521357582479) (lf 129751902421006) (lf 88521357582479) (lf 88521357582479)) (lf 13490512009) (lf 16443547861) (lf 954870335466537012)) (node (node (lf 128655344124076) (lf 8781541988576371720240) (lf 128655344124076) (lf 128655344124076)) (lf 1098999269653364932) (lf 3293453) (lf 1144052856904466556))) (node (node (node (lf 1206988891270258698) (lf 1080987068756918336) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 104465954029718) (lf 16443547845) (lf 3375461)) (node (node (lf 1269787) (lf 87970325725196) (lf 1269787) (lf 1269787)) (lf 532529) (lf 9298240007368016167084) (lf 131954482806808)) (node (node (lf 10625756967207516225560) (lf 129752707727386) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 1794255) (lf 17114816747) (lf 963877535526600768)) (node (node (lf 34637904994319) (lf 129757136912476) (lf 34637904994319) (lf 34637904994319)) (lf 16711950549) (lf 3293467) (lf 131956831551590)))) (node (node (node (node (lf 873787397950718084) (lf 1080958479038251036) (lf 873787397950718084) (lf 873787397950718084)) (lf 8781505959783715618958) (lf 14832853147) (lf 3408183)) (node (node (lf 79724190736521) (lf 8117197971152999383048) (lf 79724190736521) (lf 79724190736521)) (lf 1414197357364863002) (lf 16711999657) (lf 3473779)) (node (node (lf 1946378253) (lf 8707754992490189996044) (lf 1946378253) (lf 1946378253)) (lf 11953868501719538221060) (lf 9372026984762097385646) (lf 1135014319085289502)) (node (node (lf 8265006124671490523280) (lf 107763951239216) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 13893165199) (lf 140204511707326) (lf 1035944475614822484))) (node (node (node (lf 9597689991) (lf 8265042150715703230492) (lf 9597689991) (lf 9597689991)) (lf 132504104607919) (lf 139103322218653) (lf 3227975)) (node (node (lf 14161240211) (lf 107761266884616) (lf 14161240211) (lf 14161240211)) (lf 4362444829) (lf 1925227) (lf 107212585435160)) (node (node (lf 121506840682637) (lf 130851414065166) (lf 121506840682637) (lf 121506840682637)) (lf 8486466154191170060422) (lf 8121131093) (lf 1135014320024813612)) (node (node (lf 31339370061833) (lf 129757136912476) (lf 31339370061833) (lf 31339370061833)) (lf 1744981) (lf 3195139) (lf 131956697751652))) (node (node (node (lf 110512261177481) (lf 1135039059036438572) (lf 110512261177481) (lf 110512261177481)) (lf 1507509) (lf 15504023779) (lf 3473751)) (node (node (lf 1253401) (lf 108860778528776) (lf 1253401) (lf 1253401)) (lf 12953575583) (lf 68726792429613) (lf 138551552508028)) (node (node (lf 720663361889681550) (lf 8707583863400931000346) (lf 720663361889681550) (lf 720663361889681550)) (lf 13490495625) (lf 2039929) (lf 1116999922052169780)) (node (node (lf 3288702989) (lf 130853695766576) (lf 3288702989) (lf 3288702989)) (lf 188022327394326) (lf 3260687) (lf 1008892088102420508))) (node (node (node (lf 774704907479523460) (lf 1144046259633373248) (lf 774704907479523460) (lf 774704907479523460)) (lf 4362543145) (lf 1612349146651181126) (lf 3408231)) (node (node (lf 85232590957989897477251082) (lf 87970325725196) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 106115691323553) (lf 9298240007367613317292) (lf 878300893853155356)) (node (node (lf 106113677910169) (lf 107762877497376) (lf 106113677910169) (lf 106113677910169)) (lf 1925339) (lf 9372081034554964132026) (lf 131954483134528)) (node (lf 11142112670088899641358) (lf 16711852185) (lf 3277089) (lf 138554572406908))))) (node (node (node (node (node (lf 155655) (lf 1080956279746527256) (lf 155655) (lf 155655)) (lf 11879702671) (lf 1008923978503880856) (lf 3408169)) (node (node (lf 1171471) (lf 9371954905720602493000) (lf 1171471) (lf 1171471)) (lf 8120639513) (lf 15504007367) (lf 3178861)) (node (node (lf 981886983952629915) (lf 1146892) (lf 981886983952629915) (lf 981886983952629915)) (lf 869299194036617376) (lf 13503584176538449985582) (lf 1026927927893983260)) (node (node (lf 123705863938201) (lf 130852622024736) (lf 123705863938201) (lf 123705863938201)) (lf 15906611405) (lf 8389501021) (lf 963880284506996808))) (node (node (node (lf 106501) (lf 1080962877084827676) (lf 106501) (lf 106501)) (lf 35737416605737) (lf 68725987057755) (lf 3195197)) (node (node (lf 97317584773263) (lf 78074452492296) (lf 97317584773263) (lf 97317584773263)) (lf 4362559533) (lf 16711983305) (lf 3473785)) (node (node (lf 6241394717) (lf 130851279847436) (lf 6241394717) (lf 6241394717)) (lf 7822338331541218279556) (lf 132507124990128) (lf 1026927928699289640)) (node (node (lf 1368103) (lf 130853695766576) (lf 1368103) (lf 1368103)) (lf 22549217352) (lf 8523849793) (lf 1008923977362178134))) (node (node (node (lf 13355835527) (lf 1117024659453181980) (lf 13355835527) (lf 13355835527)) (lf 132504104607917) (lf 9298167940976811278492) (lf 3178833)) (node (node (lf 5704687645) (lf 130851011411976) (lf 5704687645) (lf 5704687645)) (lf 11658900736126092673052) (lf 8255299691) (lf 107214061830190)) (node (node (lf 1302559) (lf 8707745986390446866446) (lf 1302559) (lf 1302559)) (lf 4899528713) (lf 16980582645) (lf 1026927929101942830)) (node (node (lf 11342766217) (lf 8117450194722365145136) (lf 11342766217) (lf 11342766217)) (lf 14832804051) (lf 3211529) (lf 1117019164512288870))) (node (node (node (lf 7379454317793767399556) (lf 9371846808334429126708) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 319511) (lf 1603345246266892386) (lf 3195229)) (node (node (lf 10805780631) (lf 129751499767816) (lf 10805780631) (lf 10805780631)) (lf 12819226783) (lf 139104396091627) (lf 878307490654584856)) (node (node (lf 18144022470681) (lf 130852219371546) (lf 18144022470681) (lf 18144022470681)) (lf 876635) (lf 8389615707) (lf 1008913531397734458)) (node (node (lf 15906250925) (lf 130855037943876) (lf 15906250925) (lf 15906250925)) (lf 16711868629) (lf 3326229) (lf 900825488254632000)))) (node (node (node (node (lf 1335429) (lf 1080987066072563736) (lf 1335429) (lf 1335429)) (lf 131403519221903) (lf 1117015867118911640) (lf 3359023)) (node (node (lf 9961593105864873598986) (lf 1135039062526099552) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 16711622837) (lf 16175128805) (lf 3162479)) (node (node (lf 2214830107) (lf 7305793435686459179020) (lf 2214830107) (lf 2214830107)) (lf 680003) (lf 140203907735727) (lf 1144021518205829148)) (node (node (lf 106113677861009) (lf 8117459193125526880288) (lf 106113677861009) (lf 106113677861009)) (lf 647239) (lf 139105000128732) (lf 131954818703432))) (node (node (node (lf 13221568645) (lf 1080966175619760156) (lf 13221568645) (lf 13221568645)) (lf 1369129474381414440) (lf 12839366271999406669852) (lf 3178821)) (node (node (lf 97317584773257) (lf 6493947543058389352456) (lf 97317584773257) (lf 97317584773257)) (lf 3959857181) (lf 16174882985) (lf 3219847)) (node (node (lf 237581) (lf 8781370833098833657870) (lf 237581) (lf 237581)) (lf 1630279) (lf 2056437) (lf 878300894926897196)) (node (node (lf 6912598055) (lf 129755526299716) (lf 6912598055) (lf 6912598055)) (lf 6107603027) (lf 8389599329) (lf 1026943873429831776))) (node (node (node (lf 40134926082057) (lf 6862999537914772619308) (lf 40134926082057) (lf 40134926082057)) (lf 132503030800529) (lf 794717) (lf 3293521)) (node (node (lf 5838675991) (lf 96766150443016) (lf 5838675991) (lf 5838675991)) (lf 8523358271) (lf 1941739) (lf 109964250185800)) (node (node (lf 10551816850933027127318) (lf 8707754993589701623822) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 13490512069) (lf 16980549861) (lf 878304193998700596)) (node (node (lf 828759099802173576) (lf 8117459201921619902512) (lf 828759099802173576) (lf 828759099802173576)) (lf 16443482325) (lf 3195149) (lf 139654084452478))) (node (node (node (lf 1155085) (lf 1080973874617188416) (lf 1155085) (lf 1155085)) (lf 1515671) (lf 130307497681093) (lf 3342685)) (node (node (lf 12416458905) (lf 78074720927756) (lf 12416458905) (lf 12416458905)) (lf 4362592289) (lf 132507057627309) (lf 1026927927625547800)) (node (node (lf 53330676293657) (lf 8781541976481743814682) (lf 53330676293657) (lf 53330676293657)) (lf 1794253) (lf 16980599019) (lf 1144021520219095098)) (node (node (lf 1433647) (lf 129755660517446) (lf 1433647) (lf 1433647)) (lf 15101255833) (lf 3195163) (lf 1144024266179592264)))) (node (node (node (node (lf 1597575) (lf 6641602571436743295004) (lf 1597575) (lf 1597575)) (lf 16040452239) (lf 12765696388745191374874) (lf 3309873)) (node (node (lf 927837190414786694) (lf 1144052859924365436) (lf 927837190414786694) (lf 927837190414786694)) (lf 12416524441) (lf 16175128777) (lf 3342703)) (node (node (lf 1946378253) (lf 8781532961585907662860) (lf 1946378253) (lf 1946378253)) (lf 1859779) (lf 9372026984762366017710) (lf 1026927928028200990)) (node (node (lf 8264866511433774596240) (lf 8707854082677108604960) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 5302181903) (lf 8523735103) (lf 963886881576763476))) (node (node (node (lf 4764803079) (lf 8412580074508629049372) (lf 4764803079) (lf 4764803079)) (lf 106114751783081) (lf 123709890977949) (lf 3342661)) (node (node (lf 792721505079378056) (lf 87970057289736) (lf 792721505079378056) (lf 792721505079378056)) (lf 4362510381) (lf 1117019166727536808) (lf 3441023)) (node (node (lf 88521223397517) (lf 120955809267726) (lf 88521223397517) (lf 88521223397517)) (lf 8486466157489772093634) (lf 2007157) (lf 954870334929666092)) (node (node (lf 8486285992611741450374) (lf 129755660517446) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14698586323) (lf 1729451534465302592) (lf 1135030264486920288))) (node (node (node (lf 9740205152083657170950) (lf 1080966176693501996) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 8855301943827497287824) (lf 15101296800) (lf 3359063)) (node (node (lf 14429659287) (lf 107761266884616) (lf 14429659287) (lf 14429659287)) (lf 8523341871) (lf 1925347) (lf 126456924602470)) (node (node (lf 105014166282383) (lf 130851414065166) (lf 105014166282383) (lf 105014166282383)) (lf 13490512009) (lf 16443547829) (lf 1008913530995081268)) (node (node (lf 128655344107682) (lf 120958090969136) (lf 128655344107682) (lf 128655344107682)) (lf 1761367) (lf 3326221) (lf 900803498022076440))) (node (node (node (lf 9887652997285959254020) (lf 9298167925027583557696) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 3825639465) (lf 134706081079493) (lf 3391845)) (node (node (lf 32437673631771) (lf 7231844329804901122060) (lf 32437673631771) (lf 32437673631771)) (lf 532513) (lf 8855504637150434525356) (lf 1116999920173121560)) (node (node (lf 10625756967207516209176) (lf 130852219371546) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 1925327) (lf 17114816731) (lf 1008913531800387648)) (node (node (lf 61026184060943) (lf 130856648556636) (lf 61026184060943) (lf 61026184060943)) (lf 15101239449) (lf 3440927) (lf 1117019161089736806)))) (node (node (node (node (lf 1089541) (lf 7379481341585722294300) (lf 1089541) (lf 1089541)) (lf 1450033) (lf 14698569883) (lf 3424567)) (node (node (lf 88520417992845) (lf 76974940848136) (lf 88520417992845) (lf 88520417992845)) (lf 12819325083) (lf 15503794345) (lf 3252619)) (node (node (lf 51129237069837) (lf 8781541968785162420236) (lf 51129237069837) (lf 51129237069837)) (lf 11953940559313576148996) (lf 9372022478413690945710) (lf 878307491728326696)) (node (node (lf 1335331) (lf 108863462883376) (lf 1335331) (lf 1335331)) (lf 16040714383) (lf 17114808510) (lf 131955624009812))) (node (node (node (lf 10134560903) (lf 9371846795140289593372) (lf 10134560903) (lf 10134560903)) (lf 132503030849681) (lf 139103053717661) (lf 3490121)) (node (node (lf 5704458259) (lf 108860778528776) (lf 5704458259) (lf 5704458259)) (lf 3557138461) (lf 7449976939) (lf 107212853870620)) (node (node (lf 87971467575436) (lf 7305703364793423233038) (lf 87971467575436) (lf 87971467575436)) (lf 8486466157489704943750) (lf 8121131061) (lf 878307492130979886)) (node (node (lf 1333096279248805926) (lf 130856648556636) (lf 1333096279248805926) (lf 1333096279248805926)) (lf 5704933445) (lf 3227907) (lf 1117018065000661092))) (node (node (node (lf 7379382255801213173892) (lf 9371846805035894243374) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16376070325) (lf 8634112179769926238370) (lf 3490135)) (node (node (lf 1677910025) (lf 8781541966586139164680) (lf 1677910025) (lf 1677910025)) (lf 17114341567) (lf 1639378441399517284) (lf 139651064135806)) (node (node (lf 855771900802187414) (lf 96767358402586) (lf 855771900802187414) (lf 855771900802187414)) (lf 1646729) (lf 206716307144760) (lf 1135014320561684532)) (node (node (lf 7315267629) (lf 108864805060676) (lf 7315267629) (lf 7315267629)) (lf 14430134471) (lf 3293455) (lf 131952939237420))) (node (node (node (lf 918820095555379332) (lf 9371900862525073948744) (lf 918820095555379332) (lf 918820095555379332)) (lf 4362543129) (lf 1612349146651181094) (lf 3424615)) (node (node (lf 85232590957988797898440714) (lf 96766418878476) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 106115288670369) (lf 1957999) (lf 878307490923020316)) (node (node (lf 106113677910161) (lf 108862389141536) (lf 106113677910161) (lf 106113677910161)) (lf 1053962173398220994) (lf 2072701) (lf 1116999922857476160)) (node (lf 11142328850567662002214) (lf 16711950537) (lf 3326241) (lf 1135043455203901560))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7379508360984463310872) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 16040468655) (lf 1117015867253227672) (lf 3424553)) (node (node (lf 9961448981879698046982) (lf 1144046260170244168) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 12953526453) (lf 16040911047) (lf 3195245)) (node (node (lf 981886983818403986) (lf 129751768203276) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115221553312) (lf 140203907735783) (lf 131954482839580)) (node (node (lf 106113677893777) (lf 7305703374689027883040) (lf 106113677893777) (lf 106113677893777)) (lf 14832738445) (lf 139105067180253) (lf 1008916280780783688))) (node (node (node (lf 4630618117) (lf 9150395794262824747036) (lf 4630618117) (lf 4630618117)) (lf 1369121227842879528) (lf 68725987057749) (lf 3309885)) (node (node (lf 88520417976457) (lf 8707502788712033533960) (lf 88520417976457) (lf 88520417976457)) (lf 4362559517) (lf 16711983273) (lf 3506553)) (node (node (lf 2214830093) (lf 8781713105571002810380) (lf 2214830093) (lf 2214830093)) (lf 8412634141899923931268) (lf 958563) (lf 131954482937896)) (node (node (lf 3154452519) (lf 108864805060676) (lf 3154452519) (lf 3154452519)) (lf 22549364814) (lf 8523817057) (lf 1026938375871692886))) (node (node (node (lf 13355901063) (lf 1144046257217454108) (lf 13355901063) (lf 13355901063)) (lf 132503030833297) (lf 9298154428528259072156) (lf 3211601)) (node (node (lf 10182981046451145162756) (lf 7231916385199915925512) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 4362592315) (lf 16040960235) (lf 107214464483380)) (node (node (lf 18144022454287) (lf 8781532962685419290638) (lf 18144022454287) (lf 18144022454287)) (lf 4899512329) (lf 16712114405) (lf 131954482987054)) (node (node (lf 12416589993) (lf 107763951239216) (lf 12416589993) (lf 12416589993)) (lf 14295916741) (lf 3227913) (lf 1135033563021803622))) (node (node (node (lf 106507) (lf 1080987067951611956) (lf 106507) (lf 106507)) (lf 1396149973103722518) (lf 1603345245797105732) (lf 3244381)) (node (node (lf 10268893321) (lf 130851011411976) (lf 10268893321) (lf 10268893321)) (lf 17114325167) (lf 139104396091621) (lf 900827138058944536)) (node (node (lf 35736342749209) (lf 7231916395095520575514) (lf 35736342749209) (lf 35736342749209)) (lf 12175328519692063621130) (lf 8523833435) (lf 131954483085370)) (node (node (lf 15906218125) (lf 120959567364166) (lf 15906218125) (lf 15906218125)) (lf 14430150809) (lf 3375385) (lf 131954281414720)))) (node (node (node (node (lf 1597573) (lf 1117024659184746520) (lf 1597573) (lf 1597573)) (lf 11745419407) (lf 1794139) (lf 3440943)) (node (node (lf 113810124972175) (lf 1144046261780856928) (lf 113810124972175) (lf 113810124972175)) (lf 12953526441) (lf 16711999717) (lf 3211631)) (node (node (lf 18143888236557) (lf 8117450174931155845132) (lf 18143888236557) (lf 18143888236557)) (lf 1614019) (lf 132507191861423) (lf 878307491057238046)) (node (node (lf 123705863905425) (lf 108862389141536) (lf 123705863905425) (lf 123705863905425)) (lf 909391) (lf 139105000063196) (lf 1117002671837872200))) (node (node (node (lf 13221601413) (lf 9297996768450533867548) (lf 13221601413) (lf 13221601413)) (lf 106114751783085) (lf 12839492374438441861148) (lf 3195205)) (node (node (lf 720655664502898824) (lf 84671522357256) (lf 720655664502898824) (lf 720655664502898824)) (lf 8389091381) (lf 1117024664420122824) (lf 3416479)) (node (node (lf 6241361933) (lf 96766553096206) (lf 6241361933) (lf 6241361933)) (lf 56630687899719) (lf 2007267) (lf 878304193461829676)) (node (node (lf 11745435815) (lf 130855037943876) (lf 11745435815) (lf 11745435815)) (lf 6107619411) (lf 8389599297) (lf 1035951072684589152))) (node (node (node (lf 9740061028098481635332) (lf 7084360466799689891884) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 132504104607889) (lf 6510321697) (lf 3342673)) (node (node (lf 5838725143) (lf 8707655911099364409352) (lf 5838725143) (lf 5838725143)) (lf 4228341807) (lf 16040943843) (lf 116561319952468)) (node (node (lf 88521357615247) (lf 8781541969884674048014) (lf 88521357615247) (lf 88521357615247)) (lf 110514274869385) (lf 16980549845) (lf 878307492533633076)) (node (node (lf 102266259734690) (lf 108863462883376) (lf 102266259734690) (lf 102266259734690)) (lf 16443416773) (lf 3244301) (lf 1135043458626453624))) (node (node (node (lf 1206980094170578948) (lf 9150485886046581620800) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 1564839) (lf 16443613413) (lf 3318163)) (node (node (lf 12416393353) (lf 84671790792716) (lf 12416393353) (lf 12416393353)) (lf 4362543137) (lf 139104127590573) (lf 131951596077067)) (node (node (lf 10625756950164884652056) (lf 120956614574106) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1925325) (lf 16980599003) (lf 900827140743299136)) (node (node (lf 26941189316623) (lf 130855172161606) (lf 26941189316623) (lf 26941189316623)) (lf 16711868569) (lf 3244315) (lf 131956428898400)))) (node (node (node (node (lf 1597587) (lf 6862963500321660567580) (lf 1597587) (lf 1597587)) (lf 131403384938639) (lf 14832853203) (lf 3326257)) (node (node (lf 927837191354318991) (lf 5903588682303826657288) (lf 927837191354318991) (lf 927837191354318991)) (lf 9150449853405299277976) (lf 16175128745) (lf 3482023)) (node (node (lf 237595) (lf 8117459182130410602508) (lf 237595) (lf 237595)) (lf 1613893) (lf 8855513644349823500462) (lf 131954482855966)) (node (node (lf 8265006124671624773784) (lf 129753110380576) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 7449731087) (lf 1720444884832075838) (lf 1008922877850550356))) (node (node (node (lf 1543626759) (lf 1080969474154692636) (lf 1543626759) (lf 1543626759)) (lf 97318524493969) (lf 139103322218709) (lf 3162439)) (node (node (lf 792721505079361672) (lf 8707583853505326350344) (lf 792721505079361672) (lf 792721505079361672)) (lf 4362510365) (lf 1117024664419893416) (lf 3473791)) (node (node (lf 121506840682651) (lf 1163278) (lf 121506840682651) (lf 121506840682651)) (lf 7896134315035445444742) (lf 8389599349) (lf 1008913530458210348)) (node (node (lf 1384489) (lf 130855172161606) (lf 1384489) (lf 1384489)) (lf 14698602707) (lf 1729451534465105984) (lf 1144037463741677664))) (node (node (node (lf 9740205152083657170948) (lf 1080969475228434476) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 8855301943827363070096) (lf 6913040483) (lf 3408215)) (node (node (lf 10671546515) (lf 8781532959386884407304) (lf 10671546515) (lf 10671546515)) (lf 12953575611) (lf 2056427) (lf 16107724944)) (node (node (lf 87421577519247) (lf 7231844337501482516506) (lf 87421577519247) (lf 87421577519247)) (lf 1646789) (lf 16443416757) (lf 1026927929504596020)) (node (node (lf 128655344124066) (lf 8707854091473201627184) (lf 128655344124066) (lf 128655344124066)) (lf 188022327492630) (lf 3162383) (lf 1134990678645768216))) (node (node (node (lf 95118293082253) (lf 1117024661869101120) (lf 95118293082253) (lf 95118293082253)) (lf 3825639449) (lf 1099008066820260036) (lf 3457381)) (node (node (lf 32437539397651) (lf 7305631306099873546252) (lf 32437539397651) (lf 32437539397651)) (lf 4362543153) (lf 9298240007368015970476) (lf 1135014318682636312)) (node (node (lf 88521357631633) (lf 8781713113267584204826) (lf 88521357631633) (lf 88521357631633)) (lf 1794243) (lf 17114816699) (lf 1026927930309902400)) (node (node (lf 61026049777679) (lf 130857722298476) (lf 61026049777679) (lf 61026049777679)) (lf 16711852233) (lf 3178785) (lf 1135033559599251558)))) (node (node (node (node (lf 872488965) (lf 6862999529118679597084) (lf 872488965) (lf 872488965)) (lf 26941189365801) (lf 16846119067) (lf 3506487)) (node (node (lf 97316511015053) (lf 78074452492296) (lf 97316511015053) (lf 97316511015053)) (lf 16845856923) (lf 16712081637) (lf 3375481)) (node (node (lf 6241361947) (lf 120955675049996) (lf 6241361947) (lf 6241361947)) (lf 97926681115941660810297348) (lf 16175194349) (lf 900827139132686376)) (node (node (lf 159435763007523) (lf 120958090969136) (lf 159435763007523) (lf 159435763007523)) (lf 130855776862350) (lf 17114710206) (lf 1117009268907638868))) (node (node (node (lf 11208302727) (lf 8412724189696705167388) (lf 11208302727) (lf 11208302727)) (lf 106114751766697) (lf 9298167940976811344076) (lf 3162443)) (node (node (lf 3557007385) (lf 120955406614536) (lf 3557007385) (lf 3557007385)) (lf 8388976669) (lf 7315742819) (lf 107212988088350)) (node (node (lf 120957017759898) (lf 96766553096206) (lf 120957017759898) (lf 120957017759898)) (lf 1646665) (lf 8389566565) (lf 900827139535339566)) (node (node (lf 1333096278779019272) (lf 1933420) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 6241820741) (lf 3252619) (lf 1135032463510175844))) (node (node (node (lf 7379454313395251101828) (lf 7084387492795500675124) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16376070325) (lf 1876069) (lf 3539287)) (node (node (lf 2214797321) (lf 120955406614536) (lf 2214797321) (lf 2214797321)) (lf 12819325103) (lf 1639370194860933164) (lf 878287699444989976)) (node (node (lf 855771900802187406) (lf 107762474844186) (lf 855771900802187406) (lf 855771900802187406)) (lf 647235) (lf 2040053) (lf 1144021519816441908)) (node (node (lf 59926672416781) (lf 120959433146436) (lf 59926672416781) (lf 59926672416781)) (lf 14430036119) (lf 3326223) (lf 131953476108340))) (node (node (node (lf 918828891648401540) (lf 9371909869724328706120) (lf 918828891648401540) (lf 918828891648401540)) (lf 8120705081) (lf 1612345298024710182) (lf 3457383)) (node (node (lf 102815008792731) (lf 107761535320076) (lf 102815008792731) (lf 102815008792731)) (lf 106115624272048) (lf 69826438291503) (lf 900827138327379996)) (node (node (lf 123705863954577) (lf 120957017227296) (lf 123705863954577) (lf 123705863954577)) (lf 14832738501) (lf 8389501021) (lf 1135014321366990912)) (node (lf 91277957943850287122137102) (lf 15101141145) (lf 3457315) (lf 7379400274593406222360))))))
set_option maxRecDepth 524288 in
private def p19046 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18f20cfc697033d194634b86768c871abc34c44158d5e1052320c6af0ce9188e35786228c1b1ac4306463f8cde1ae2313c66f0c4d0ec634883b08b7b1a742de463b8d3a18ea2ffc6ab0bfd16e635585b88c3f1aac346452b8d3614aa20ac66108290ec632883b086cf19041b346018c860d9a2ffc63f06cd099e30f8266833f17fc0cf45bb8c02067a003c5bb000d16f62de80068b7316e40034a0f872a01a45074b29805a0c9a53cc30f14f10cf6188833c866b0c4419a49fb862227ea1dcc31307710c96187832486770c4419d433786220cda22ec31508b90c8e187832286570c3c1954329861e0ca2193c30f064d28461cc8a1080870e74021460f861e183a593c0a5164b01141cd8a1c964718bc2e24b2188a62b0a58fc39906f92bf620c8afc95870dfc5614b1d86d20dcc2204209841209ca349c66f0d252c6e23584730a652a8e1ce8aa2962702ac1c38b1280cb02b41ae8064811700e4034830b0b8a176431c805100a602240458331019a0b4c0d38b10963315c40ea4b1780d217142ec80510112036c0a28194962b11e42594b1383c60202585c06716152c3e0538b0e96232a840288281142528ce1bf80ab1465224e44981bc961f0e1c09d8b0d805601f2582c341004e2c141d245c98c521722585c025160a2c0a584c37f14650f561ea80db08092c1e09b858e960b191c2e6806e96070d141d24b0183da0742032c0eb0392018e031800900c92856269820703a1186e01a8aa0842f099c2958a150c35010e021821701292bfe0ab827295fb105c2994acd839609ca310c2670c5618822f6c6ad0bd9291e26a8acc8ccb291c332445b897212dc22d848a95f715142c54a63861e0dfc1ad802d14c52be62e285cd8d5a173257bc31306f92bd606f805095e7280c0eb4af18eea1e042d3877c86bf00a41b0835f077e10c418d86698cd21a443194aef851e066a4b7c96f123e047c478496f823604cc4b74aed8aea1672575c58509c1184e309822895d30b841504ae785e208a2572c4d70a651a8e1c689b28cfb1a8c33e46178c52185a571c29105fd1a6634c852a95c310b4343cabf0c8d178634386ad0c8d015e35685e080ab015c00080548cb31a8c32c4adf862a13541be4add89ae13542994adb8076026c04a4ad98c9e17f631485fc95af0df4267c4d1099e14ca56ac30f005a0d641934ad3845205c40f6814501312b461c789ee959f0a640ea4acd8346075a565c3150a652b1e09a8ac700f91896356862495930a3c17f4ac786da040a562c1ed05d608a22eac6290ba92b0e1e584408bf71a442fd4ac189a607ac0e94abf8d5a199255ec4d303ae00641be4abb89a60df255cc097013200ec05b4ab78a9e162a55ac03b0136024a559c12b085d263e228898e956300ec0508092955f0bcc1144aad89a6075a555c387013a04ec03e4aa9803e01c2553c36315352a960528aa3841a0252550c01f00a517c634885f0953f00b40304a9d80820d3c19c4a9b952e01c254cc58503c204cc2708a0900e519ae344866a952f28242704a9581d20172549c487069a0ce2548c21501292a3e22689de8c2b19bc30a4a8d8c9e19b41d18361085929860138a609517002c544c3890105289e1c28a26950f019c012812100dd2a160a9815504e52a0e0d489f89503113c1d44a7f804a01d450484de8d1319bc3444a7d8706020a51fc2e3147d29ee2b8858a94f300b41ac832894ef0a2c12e4a758c5e191a539c07114e30e8c537c5d50c52193a2e3c69d0b8d29b6356868694d7062c1814a69830e0c0a533ca5f00e129962ec862f8d5a18ba531c3cb06492986037831b14bf1754314863481e309c40784a5d88d214ca52dc59d04e20f8252cc0eb00b9295e075819694ab0f142994a5185ce145a0afc54d02bd195629d8a070aba294432a4a13837a23de1338a130c05194e357865291eb23dc1a088f494a70a1c2a8825c8c33099c2ae861914a31ac434f4a4b8506292a304c6970c11293e2758306949b15342c64a4b838229262ae86090d2e1a920afc4e70b15056e0ad827102bd291e35685f8948b15442c64a4385ba0c12520c65b0cff1a5c33f4a3f8aee16722e0c5c10c32099a303c6a30c0d19e635886788bcf099c50985e68bd30a040e080e10c121a5c2f44a3d8aaa097a51dc35d147303ac0304a37868222ea51ac5770a65224e33c86b10c05224635886548bc715ac2cd45918d22178a2c7c41b02050c1e2c8852d0b1d0c0e1838269060521de43b88910b4a224a519c13b13ff00bc03e463185ba167230ec69d0c61183e01789fe83ff07fc133860f0d46187219cc311067128c6017838300fd184635b86970c2128be11386138b9a1ab43094a058126025402f805d01b20b9414a8a04945b081c28b45bf80e2173c2df8631063928ae2e88a298d2219a2513c4cd06f92896263837c9447079c27a4a2183ea287a038c06700e1287e034808a943b081404a4a1b8026003450cc1c900bd285e1488304942b1abc34c46378d5618da509c6b10c31284600c8013090e0ce2507c039011528361748a0b8ad616722ebc6ab0bad038e07182728bd71aac2f54a098d1219bc2e94a0787560f5a502c1b104e5280e1718577054128061ce809893ff0e0c19345118a2206ce0d9848a81ab0f8406a840c93fb115c23241c3838e070c13949fb808e0cf24fcc45708f9) (ReplayFast.packedGroup 6 0xa45ff4a67804e299c18d4c25871a0e92611c03300a516fe18485be94cb29945074c21806a2faa5e8c2290d4618545e84c1f8bae283a60ec4bd071e17fa60dc3a909be0cfc22f83289833077c2704c178056029c02e4c15825e300c515ca2b0859301660283411827191c3178b52982310442174c0f87ca0cda606c1bd03fb07f4306c60d0c05302e01c833288931a34554444388860db42244ae98ae22ba20d7c05d00be06bc5d244fb805613ea54bca9700e9302601c83308cef00b41a7867681932cac06482af08612d3e2088b4e8cd30c6c334842c980f29bc1d3468d803e00cc53080891542014416980cb043e069c3464c0586822f5a601c025025e01ba600c03506612ffe53a831a976b009c03744fb87122ed2279c4f306de13ea2b7c04d149515b62b6856f06f92ff61aa804116c12fee1a083a297f30c3c1bf837c97ef0e1c09d844097eb14f42ae42a185ae0a825f9c18b06012fc6022839b01292fbe173850d0bc52ba607f8ae897db19241d24beb87220e945ec8a1e97d302ac04046398b9e173430e8639063918ee31d8660912711341d0467d8bfe1a1427045298cfa196423e852907ad18e601a85c50c72014402983330c0b0a044494465837a181423242558a4209525f3c13717cb106c22046058c8218125f1c37b08812bd60108af497c32f7c5378bd697bf007c5eec12900dd2f6e225843e81db2f541d140e581da03941394b5b88e22d6a1e4c4cb09920f441e4853296972d2c3224bd98bbe193a5ebc44f07452f562e4864e957300d400f8ab88c7718ec3244bd394de01ba5e8c64d07492f3e00f84df141328240384bcd94de01c25e5c41106cd2b5e1888ad6979300440304b2f965e18025e3c57105412f1623883570c1d2d8e1c48b62859f027c5e241ff859e07fa5e2c1e3040a01fc04a836f002607425e1c039072a02225e0c1b7177f0d740314b5f86b62d7a55acab505ca2b6a56bc39915ad2ef60fa808c97770d4c33bc39b00820ce433b8336975700ac5d54a21872e28825dbcbb7018d2ee61a88b60976f00140284b5380522d4a5dac0a9176707a403f44d789ae03a223ac41f083a11b623684750a652ec61e5834b06492ebe0f18082975b00bc1c18bab8152078c03f4ba9805e0e0c1e58357064913d61c284f4974f036c0304acd838a2b325d2c0ef01ce09ca129c0a3040a094a104c093041202525d1c5e50cd92e8618c877684130b941044b89897a140a338c4bd0ce12ae60908b888433086455c4aff82b22bfa5cfc39b0622289a5c4cb8900dd224e0d4889315052e7620881470bb603e25cdc5c10c0607025ccc519091a147258fc311163d2e5e2388322809301241394b958172031a5c9c4bd09bd2e4625e84dc971f00cc0284b8d94be01ba5c5c5cd150d2e262e785c715e92e061c48b80970f00bc0f38a7c970b00ac053807c9707121c2594b8183ce020a5bfc1a308b92df62b88ae896f70b6417f4b7981420e740218a8515612dde050803b15230e745484aa5873a2a9252fca5f06392dd62be842a96e7132c26480e896e32bf429984cb06f92dbe187838106f919d6184867496db079427a4b03898e0e6428f8b02963f131c58f425d851a097253fc4cd03ca074217ec41d0a6509560528a7f041a010c0aa8153150a070c17e825496d7115c0d4847d0a862da633d864108c92d9e1c284f115ef16242c38afd15ee14ca33ac12f077e19d25b2c3890056029c5b1c1e700fd2d861cc869884a707940e4852304a52d7e1c0847116512d4626681e516a929760168b5082ef02540bb809885c70b8c2bb859a8ca311bc52e452b88ca19442954b5d854215c429184f696730e5c59c4b5b898e147c27a40e9878e0f3c29940e381d2038a5acc5d500dd2d5e16f82a08b1b153c2c64b558702148c23884f496a70efc18d4b51869e010402e4b4f8172046407c4b4d8af22ba25a5c5d70111176e2f885db01112d262bf84e2968f004402e4b45947e14725a1c4870669154e1938325078e154c23585329683287c2ee8615044d2cfe0f68a1e967b0d641924acf88be0eec19545ef87ce0cda0cec0b9082201a42de81ed143e17642f680071656067456745bd83a2074c0ce82990b7a17bc07e4b2396460c7259dc0ab167527fe1c189fe9677078c5184b398066288259bc39b008a07b404c40fb882203ea59ac57f08612cce2708365085d2cc600681d086430efc1904b2f8d26140a596c12f00e52cae20880b901f92c461ad806296032c045074b0b803e01ba581c4870a2d2b4601980889527077c55446b183be1ac253fc0a5041a0e7404b4a618066287a502c37503a11ae61cd8045152112261cd8045013106d624481b48d63009403846af80e2000450f46ad83ea283a355c00501111a7625e81f50a091a6e1a883388d33121c19c4697808a18a2348c39b008a024a346c01f162119de01d8a048ceb019c530467180ce29fa2dfc0270b7d19be1c68b0a8cc30e34581431b86120c6a18fc309063d0c861848320863b0c2418e40fd80d603f207dc06b01f50cce185833281f301ac07c408d80d20232043c069010d0226034808886630c2c198406f80ce01ba039c06700e501d603380748c570e34568462987322a4a2ddc62b0b75182e315860a8bcb18a42f245df8c52177a1b3c6ad06cd001e35680068cbb19c432e463d8ce2)) (q (ReplayFast.packedGroup 6 0xeac0668a830d0219741eb4055918201542f28cf7008a33e46198a81177226f267cc647157e29b44dc844f0b7133de460805519ee198454089b08bcb17944dd405580aa2f6e22883a882e701145dc89c080ab26fc322864714da18bc32686930c92171c32785fd19ee230455a83bb0612037c57a805500060e6c022838706a22ee419c847913820e3c25e8c1d0a06103c0f6821f0446122427081450afa2f6c0b94cf7918219242e380df188226ca67acc3313ed339e0358ce699e70774678c585166712f427045b983ba16140958b32817b02f42dc4b6988ae2da423e4cef8cc200d42fc4ced8cfe1a92675c6430cf62a0a674c6790d3e1572673c4111839339634484e299c7113c4ea4cc7877e331a0d7ccd7120a026c1ae81af073a338629287ea99bf0e3c1c689f085830bcc2c082c095cf07745734cb386ba32ca5d3c1b7174d337606c815c966f051459b4c8b83ba2baa500c1eb02ad19f61a3834111b5044e20881128ccb05d43328432843312f433e4113822610b20dac387191505660d081b482af00ec1ce821509a628040e8815702b200340d08acd0432018266bccd715ff0d044d9421981de2e9457f821899b7106c0824cd799ae0d1c4604cd988a20e9a66bc33f073624140d7c03b013600ac0d74cd5829e0412279c38509e6139427c4cd3882222ba668c38f13e9333e1c688da999b009c5e6cbcd07492db62668b6c96e30e145b84cc586d23312665c4cd040a074a1d1c42f08660d8418c83a299930d0461242fd883e0bf25abc1d516ae0742663c31b14ea0ea2660cc0700dd31ae013834119823092621ca6f18fd2e760f08c6a8aa70d5c2a946af82262e7215dc3910d5d0a9e15d82a6822b0d1c62140fd822a03f254cc06715313246014884c97e714e42ae43b1850e2fca186c30d07610c86014832082f70b6c0bd4c59813a3242605c39518152fd613c8bf4965704645954b7f805e3162195c3830655135626a8b7e998b0dd427b4cc3874a330653a831c997f106c09b844484370b6410d4a5194a2144a65ec44d074d29f60178a7c99770d3c5944c41806a310265ccc1317ad32de1c6834518c532d624584b299672e940304cb198fe29bc6464a598076028452c4caf82aa2b3250cc02d06b62862656c647185932ae08183730125312e04e81e7102d2c5e0198b16976f17340378649172b171c01a8c4a89eb133427a4adf808a2ee2565c3131595201e0628806951b0d841d145e5889e0d1c01183bf01be049454685c90bca2eda086c10d1729135e187837d15be135a516c4d30a4228b2654c41b026e2c82653c03515e932960f38a30994711c440c4ca187020d2c5cb4c9f899a07425f2c02d069e0c925d8c37f17612d361c38be4820304045a64c9d805e0f2c62c4c9b87222f5a28dc03b01462a8a0bdc17b188d145628d83750a29326602681c08d0f0e5c3434c978c9a0e9a5c6c45f1719325616d8300851b0a3412fc54b04bd324e368801a9923053c09a8ac700fa00441b48092991f04840b84295852a09ca646c12900e5244e0ed8912991704e40414c8983b62cb2643c391190b11346384c838d421572640cb45155930e61c885d7187131fe22783a698f70a540e64c75806a0d1463a8660943f0a2c12d468798f6287a14ec04100bd073e14e81ce859f1a1c217414983c60b3a01bc0370292022263ec2dd0b3d2e2e5c5864690df16ac4374c7b8bba1a4c2824c798896066263bc39100660e9463acbd500a531ce1a2866117aa186a2fcc6490b8e2bd22fbc5d901f31734601408d870e04e45864087828e05c42fc85f70bda175c046808706c2001407c42898512096a5b0c04516c131c66038c0298df0e3c4f24c6d805a0ca2635c585097a2a5a634c38f18cf2d4c53a889285a30b44310447f88ae11fa598c38f074d131625e84c50a552816263838515da0df2167c09f040a0b3c03f8009001a281404a42cf840a0da41b78b31059d2d76266807f001a07440ea820316b92cf6208811301f12b6e015838316792ad60118347063506be56d8ab5035d3196013831a90330d5c1e5881889cb0e141bd84e5088d318e01a833298c3077c0384c5f95fa10fa62ec1df154d2d662178b590cd928ae515807298b7033c5034049808e012262cc383064931560128c5498af11444cb410985d204225f2c13917c931560378c37871a30da5f6c033072201442e38bec95930924564432b805e0caa629c033072203b60768050949329240de4c51849e0c0a627c2db02ba09b41804a7194e201ba626c1b90c31312e0608c40842f115c10b4c49821e2ed25a1c04507360cda41ac34711c920ce1cc8b42906320c441983191069311e1488300988b0d2c1914c3b868e0e8a619c38f074903c614880f1060130262298bf690bf090c1814853872a3022427c39107452136096806e90330dfc1914817870e04ec04047e385d2167a3efc7df0fce0a8c3f142bb85760af4158885e902b205c153881505462062153c817054e0ab442740fd8172009461980fc902f205c42682b710a530be61d8c2e9887008c5918c41868e008c0284c3f804e01c261ec391143d30ee0ef8c30987319141d24c378b9a191c1d24c3588d22bf25c6c0271719068e0d18afc986717c42e880749863076c4d14c2f83ba241a616c391074930ae53a83a4985300a418d4c27874a) (ReplayFast.packedGroup 6 0x172c2eb839114aa2b440b4884e82af081424440fd81fa07840138b2e81fb03f40ab88b281fb0784013807115fe05cc01381e100e208744bc80fd02ae25f20b9c02703c221b44bc817297132bfc5434b8382ae26025bbc2dd05260c02436c86d16ee055c4598b8b18592dde436889e965f01c457fc5cd0c8e2f6a436c027126e291c49b839110d92ac61ba81d691bb06dc12845c98b022cca0abcab10b9201940ab8b27068e0d0412a88dc94930a0c52446058d461a4c3268c328b93172412a81568b9318142e48b77004e2e0a2e4cb7702ae087459789b70b922bfa5c1c8cb136d18160f0860496ef2c9c0ab4b2f83b22a940098a1494132824271415782ae0d1c1a08b2f00ca28b445e4b2f82ae0d1c5588aff80ca231257ccce50ba52ac60f0802715610d7e1af85d2959b004c006805c955728a4218433b80820cea553c0651181135624284d482af07840ab4a81871e2552436cc2d0d1b191432485d70b8e1a320abcaab004e16fc038845f0b9a191c56689791276055c5e683a90a420d445408aa70b6209244364aab83c22aaa572c36508552aae5558acd804e291a558c4bd152d2aae0f08027155614844bc893a9557055c1a887ea82af055c4994a97825a160454b4a8186a22e0a52acaa915f22e3a523c391179928260138a0886ab2ffc1d2429d86aa0a72517c133173903f601380fc945b0e642438a2c94030f3452a4991808a0cda4c6c1d7148e2b924bcc38f1799186e09b8cda833f06ac0cf44e1826e106c66a42978ac20a5a087c12f0afe2a5a05ec0bd00a101561758c7880a7014c1a3810f119a014c19f803b0c360e6c19b83df00aa02840758ab1195e018a02ac055021e13844c489db106b0e3c34cc635150d138656f861a82ab153423b410f80aa014c1a08347067e009c087815512f201141cd833908f220d40ef8c610ba6173434486930c8e1a6468183a711ce12f427085018b46140234cc39b067e011434c4835867e0d040aa883492f301540298347067e0d0408788db02ab00ec05080eb00c605541cd83370d220f7c65746b9945e31820aac1b7014200ec01389b503be31842e98615044e07b4048815382aa054c56646a3871e2e22087c055021e186c4c08adf0d460e3c4e046a3804e18e663086358b9a191c66c461b95fe014a087c05503b6043c4fb838f00aa009c03885cd0c8e315c1d3410f80a60d0456f89b480a7015402989a3021e186c0f08b6b1999186e27e85c915be26722e4c66f18d630942e48649172a3192087c10f00a62332302c38f1999172631686350c6e172465b861b0c0a3102213c121160903f61c6863880a70154029802718c2173432383a903be299c1d28c5d084e15f4225838b06c230cc2e9861507761ae44bc86a3008a27d4221813702ee25d40f680fd055208a24bccadf0d451ae602a8053004e31842e68647074a30cc2e98615021e01b405b86b90d462fc40f68ae713311ae60138c610b9a191c1d286b90d451f56228898c80a70154087805303b61f52029cadf00a6337c461897913691f5601387d492f30e94323862f18ca009c5db405389fa230c02989b48fab01c42e6864719e9043e4d0810f01d6028401d8055004e1f540ef8c610ba6173430a8647074a0e2c04a81ed1782089a3eac10f01d6028401d87d507360d4c19c8063092e1faa3eac055021e2ddc66f80eb0142009c1d286470b9a18bc0378c6506ba03043ea410f9342043c02a802712f231842e6864718660ea456f898788a226624bcc97900aa33d432385cd150e260a4bccadf021f01544c8810f12f2261c55589d292f30e340338b05024225e20abc0271195043e4e7810f004e01b461286470b9a01c40ec835d02ae2572087c38d00ce2c14087897893230154013899118c217343238c25131e0ea24c8c05514022a044c889f115572e2c6194a819402337c02a8067160a04844c14a0195020154036835d140225ca540c05513da0e340338b05021e260a465cc3700e123261cd8ab0915b32ac62c435f8d122e4a10cc445079a29ea02ac055061224141af833f068e0d0410c88ad00562332456c09d18b2296455588ad1192233c465806b008a0e6c56f8bf10672334c4688d0303da11e425e8b2e84330d1c10c802b118108665408347067e0c2462c8a591556340c10c8347067e29644724a81868e0d0419f809d19f62964540466b8cd6138a540cadf11b50d7e02a89051a0226fc540835f19560c244e08961071e12f4619806b0c8e19141b3862f19ce103c55a89b9077630221afc9bf1502316467e8d0518660e944ba8585023e0d7a682cc1319fb2aac4dc4cab8012002c04e814f026a32aa540ccfd008a13f454089b280a7014c3304d0180aa34044824d03871e239a680ccf91181086647388af11be07740358411043133fe0ee8b4899fb02745484cfb80122a4267cc02b06ba296267bcacd01c6018a34dc585023e10ba262c0350989133e2678a50898b008c26245e587361a6a262cc751802179419944c389861312670c14f160d17fe25e83930bfd335e25e839306cd08662c28218835f0d446704055835e335c02a890496d70e3c4ed405580aa2682029c035071a008c32386450c9218bc31b85c7156a0c746318b6b00a5015602a89809503008c330838d18ea191c32286490c5e18dc2e38ab5063a300463185e59882))) (q (q (ReplayFast.packedGroup 6 0x3ac5884bbf81d62efa52fc0eb00820d4c60b40f981f2191a505ca5114150fb60118a5f15510a561c883ec81a300ac04d807e80870e7401d804300ba017c17280d1052915ce2b98598982b0efc60a4a25873a28925f1c36f17c5035e51f82e902b6058457680d7020d30ee26681d296af15e45ab41cd84de09a40e646ab87221aac64d4bbb97862f64597482381362eea403c2db05fd1a8609786a084a7094c59840ed806a03b23ffc7ff0182201a3ffc7ff0186208a44ac03f174921ee1b78c6490ef069c10f81bc8d3b1a7443b889510f52c36020834f005a297402f83e709220cea43cc389188521d601781e7170228c409d80b48d3b164c43c42118b5221d20acc21102b117961cb869c883b029c5864203883a080a0cfc459033d0e5602285e4833b04640ce408b872a022a2dec06b0b79306e0a780a50d2128660568a188ddf0e3437786ac87ab0f2c1ea4a418bae18dc5204b4b828e0e440198b4b187517fe18585fe945728ac2e985cd07761a243238c1a96f30e444bd4a9580762de40508a948bdf32ec63683690bdd1aae32386ab0c8932ae0158b80878711a41e14c9783ce13e2648c02f166d31e604f805298d7113c01080df01d93196268855298b30d1c1c88c668ceb0d1c33a4169803e05a204bc39d012d315e3448c969887079c266807f06fa003408081d4986f2c6427c4c358c52002459b40ed871a0d140764c318a2629445764c25821610ca60cc4bd1831025e54884d3042a004c00a837d012e04045564bbd872e2ef24dac1df13692d1e0058b468b371434173859a983b0784618487990ee21e444ac5a9112921e62d08878912b16bc44a48758b42169c43a46a7846a0a3c5bd463d8c7a1a9a564c2d715912c2604e8b08970b04d45c2432b88be0caa607c14900a502f601080bc96eb0eec5ba4c0980a602c2355c5ed0bae1aaa1e4c3c917f1301602083390922017a5ffc00d16ad16e62278c7f0c8e2afc53685b8823b0474585482b828e2f0a40fc0a713fd205622b8cea854f076c4cd40d3902a0a9c069881f054a2082069c2b5055620aa068c0d101a6024a5fdc4c908b92f061fb8c0e967f175c59f4bb7842a2c0a172c09505ca024a5d9c1e317d118ee31d8cb6973b0b7416b857a972f01141cd833894c30e4453044b786a2121c25b4b91868e30cc5ec8b3896ab01d40294b0d870604d45864b3787022cda465c345003e232a59bc471069a0c9a52cc47114b12c1632386450b9a175c15d4ad995b205c2538c511096d26461c0847109e121b630980728cd3113c0148cb9077e0d843344839871a2c12409c38d1809203e1b28430901704a4621806e900b0d1467746f18722051c56886ef8bae191463f46af868e05ca350c02514e1194e1c68345006a17e45eb446f90720abc41543ed81721aba1e1c46f16e109ae135826f06010eb61a3886c86eb04ac1ba416f83c2172207ec0fd084e20d448c40fd902603f441a80df008a0e6c1a68991067211e41e1816f024a0e6c1a68991008a0ce41d6891e87870eb41e1416f9662193432785fd0d2605bc59b86a28787113c48f43ad862e108c5aa88190796112c1f683eb091a12444058b31101e1bbc37888050c8a14ec60e82830aba0eb4350865307852dce2288b3096ab12141ee830f06fe20641e5847315fa14cc2b6843e81fb03f4409c835102503f607e8835122103f61a3807501fa2412101c3dd04052cf62c28b330d1219343304b25803e25e255ccce70c8923ce2378c34884f052421342038176080a409c07511391836514864b18fd109e306839300ea0d04213889911e600d457a85c70c923362213c42700ea22cc34cc12d0cdd109e0338393084d183640980750c1a0e4c45986991131260e090863500dd18361a280351306183447949838fb60d141c98a7f03b22adc0f08982956f20745b98b5494ff007c5e64a5986ae12ca4bec4cd16dd25ee2278c70903b0e041ab8b96902701d445d897b11fe1f6e1a28ab88c1b2bd45ea8c328a370e245d943c58afe2e421bac585086509ce016835914b1028e0a4892480eb01d4051803b143101d613980750a362792170c1e5199509ce0a48065014600ec50c807511fe00ec051838f00ea286434c898a84b7009447f42538bc22e4a03ac14900ea24120fdc20514fd03fe1c7892481df287c03140e7819a195203ac35d00ca081403a80a3007602541ba80910392018c07380ef1436146c025821d010a075c12d812d05c60b84139815d034a03fc411883d103a204c13a82d503f618340e0407581462c94102807501460cfc0e4806301ce094c50d806500760254048838b06ea05ec12881d705c2057414f80ff078a076422580270fab301c03843c586e60da458e8ab7088901d6051833f0392018c032806d0076050c102809501220e2c096817b08aa09440ec802700ea17343238341078a31fc3ea87da878b0d044be4203878a0ee20e7c203039d1aae0a386ab16792e5618e831b08be0eec2794b2f871a2fea0b9cb9502e619d449a83850a4604b45974b95972a05ce0b98c90972b21b449c4b8f8b9a324258ccb1916ad2e3622688de874711342c183a2971712145b34b1588be2c525c4c58308652cbe5c68b6c95ff0e145b64a558bae2982520cc0b10a62f0c50781ad13f2290462d486d97122e0a0b9c5cd195905a603885cd0c8e) (ReplayFast.packedGroup 6 0x1eb238ccd1f094e12ac0b5c7bb06321e7203ec755051a16bc1758d1f1a1e04b403e816b0f3e03046868a770aaa1ef418c83ff174105ae187831302b7155c1e9407d8216343c689810705d62c0468f837706d60c54187800f06260c442238557146a1da422983f507e21bd45d0816b12b223d407a807d0e321f8c0ad851f18f11d5608585b11a96352450b84010eaa03143cb4d4b8b5e0bac687875b017e031468683f50f3d285e50b8753017e1ba26a4c3f319c9351e68b87810efe168c3ba4d399a721dea6a2c5451889350e06287a09a831f2c2d887b09a7f15446224af18f662bc2083c377002e041a689cd130b5e16a43e94d3d831e1b2a083ca3f020d34ee06086f48f6f1ec42d987c88f6734ec3db85a90f6534ee2d985ab0fa134e63e685ab0f6134de06184010de50a5e14b87989a6b091c36d4d338a920f4a696c315061e34b2698c0c30ded34be24f87ca9a5b151c23b4d2b8f921f342d087ca9a53169c3e44ce586ee15246724a158032285268cc36b001e34620afc6dd0ad6057a693c24506f2006411d81d09a4b337c0e84d239a4634943db85a10f6934962d385ad0fa5348e3e787d10b461eca690c3451175347e18789aa9a3b1b1c35d80bf0d793466041818700fd14262a783d285cf2c04173850d0b3d06ce18a83110a1206ca252c76f1a3212945804d1b9a322c04252878c9a33128424f8ba0910f221c3c84d179a2e1f4c2d587b49a2f16c42d287b69a1f343c3e785b30f6928ee0078015147534561f8879c9a271f442d287ce9a231c9c147877a9a1f16bc2d887b29a1b1bd42d786e499d700541b88c47812a05f404c4c458ad62b2a153c2a711fd1d263c787910b421e4a39ec7490e79305e60b872a8f8b1f143e3446f985a11bc3224c178e3a16bc39447c58f8a16bc3bc4ba18ede1e3c2d78790973b1f343e485a90ef52e2600f8345155217340454b7b86f20ddc1498b9d06012c063e587c90b5e1dea57dc0af0dad2bae3d887cb0b5a1f2247cc379003207940ea48898f9a16943e54887809a1bda41cc06710711cc61478234836306c4245472d97421dc2151c2a30e620aac3a742a3854a0a8c396487f83a207b45f546518ca2161c27b44c5804630ac18d831d0722198432286490c6e171c262487d99d6180c0de429781861bb2072c0e5052d045e075835d182d032608b8029019120be37e876105661dfa237c5d716010ae623782a3057220ba434c37f07963112404c44d17111ae609188088773002400583dd07720dcc19b466b96fe183c1dd845f0cd610c21cbc1df072e07d400086b890cb29b455f844d0afe2b94575485d8ad62bea2c6c43d0b19212e147824b14852126143883d84762dea404c12d026223e23a4c74b0b5e1d223f6c53b0ab90fbe1408bf2846b0b6411a830484bf097c443830284bf1fb40c3883d04be202405f828d10c9097e68683ef04be21921f7c3fb10fa0fbc0bd8c4701e20c0c43f884905b20b5c0e4888918b62174434884b0cbe069c13a82d09a1b06343f648898196033c40483ef10fd21c644488850b6621c2685c07701653426147823f05fd29ee17f81e514f5341e21d8a4e910f221c12787ec9a0b064c42f48d9865e236263ec2670cba0f6a55ec28517e5285e06280c10dc5142e05f870889db063450b4079849e18c451f8c7d0aea14342858abd00f213b45604b9b850e0bfa164c2c9034e09ec5cd4c5d8afe113462e4d01898e147c2894c57889a315c5a44cfd8bd6289267dc4190ada111a3eac3910fa9317662e8bd7980e3182319c153177d0f4658d881884d30dfc20b841916360c8c1e88268867311e41ca426986e60dec57e848508ba004c19c416184da09a40b0462d94f6034a2f5c41706e60f0a2c8c36509b9032605c8411077e2d4c31686330bd6164451480c897270e341a28bd6951b0e1c041468b835a13fc4fc461d834e088c0de442b8c6618745148649151a10aa2eac1df17261a1434585d70baa28840008c6098570e441a38c2a99ef2c6427b4677814219da67ac4cd07120df2570cae1074d308e02980b482bb0b940ae4b2380462c8c61143a195c20e8265bc1e7193d187e6198b69196d185e1c481e701a117960fa86850d161a2430f86170c9a179411485ab16612bb616e8aec992b0c0464a82d702090cae29d83ab0c85038606680e0853b0e3c65e40e383920a7201fc3bb065500f6071803f007a33da071c05d00be0714071432188be0c8253cc3bb14f131de5d88009177119ee1ab87ea8bff0e6c0228b43092a0cf2212c4250bfd0d7e1af8aa8872f07d41cb8b408c830d1c63b446788ae19ec320846699df1b74419c5a90db114c617480d90b3a14c41f044d18c5200241a6883306de1344192832707662c6a675c2d301961702673c34717d93396189830f06d611141e9457b8af62b2a66fc2d904720c1266dc2d904760c1266cc2830ab9335605b8b5501650b6e16d82d905152a260158a88999b27044dc8c691355332e1a38ccc99730644182401b8e0a006a4cac6ff00350a2e01d809084bf0a2c12f4971850621da31ec21f14910d2631e834892b7064418144f1871213c208fc9710256047c4ad4971932a04444b84957824e046c4ab4caf86d60ddc2204a49834e2922656c01903ad0a862b882a0993700945174c6585061952489c1dd1225310e04d86769623)) (q (ReplayFast.packedGroup 6 0x61600d8593037a348c69581850b421df415482cb83261b62154c5a104ba0c0a14bc0bf0de9097612786d8842f0a1c16b8300830b06f42c98d2300361dfc10b87a1030a0ffc37b825d031609e6060870a84bb06f42c98d2b1a46006c3bf827904ba29aa13cc1bd0b26348c10b837706d6111c22a4185842e1e8400d877f030a0a1c0de85931a46347c3a483190f7e155412583b104ce064418042678e161e8406086f6842f06f400d877f0b2634ac10b825d849e1b6a10bc593037a006c3bf81850aae092c6918287042e0c12125c37906ee0b5c2bd421783261b6a0c2c1bd0f9e006c3bf85931a56348c3ae8279030a0a3c12584970f8e128c3df8bf30d3e19e4345874b05b208d465c818b0dee02fc38541858e5606143d081bd0eba006c3bf85931a56348c10b83f10e561efc3e782791a4612d45f981b30d4a1d2c30489710e76341436d4217830a1e840de87cf0eba14f413c85931a56348c24684a10f8e1d240d483f507c6157437b87ab0d3e033419786790b8216542404185837a1f3c3ae853d04f2006c3bf85931a56348c68f82170f8e157434f867904ba1cac0d4826709421d240c28343110e1b6c24082910322337c27f874a84cf12d41ff8d3084bb06f42c98d2b1a3e128c25687bf06321d2210bc1bd0b2634ac68f848d042d088e0c98304842f1efc18c84950f2106160de87cf0a7a06a42c98d231496087400d877f018a030c38586f7030a0c0a0dec28d037a085c1f9879d1a6e1d6210bc7cb0b461ec20dec4a9093e06f43df8d1f001e0054188879106321e8424984ab07f60f943e3872b00c2221c11187aa837b127c2d181bd0f5a0a34200849f0eae0fcc14b41bd8952168c0078015062206f40e082170f2e0fec1f286eb09561e94249872300c21ebc0268223865e236a10bc40107e60fac3ca821709561c8210bc6e9001e005418881b7009a018445e832f09261e6a0e0c78707e61e0a0dec1c10526347c18c849309561e2c38f828d0ea209d40d485a31a3e0c643c382170c16030c0de86e7043a256a10bc6830d1620f439f41c18b26006c68f8d4707e61dec3b8849f07fa1ddc0d2c3190edd006e68f82eb0036164c2d28d471a2622241fe83f3093e05b63c880e18f420c643df401b80361f4c07082eb0f9e09fc0b687bf0a72069467481c0834b006c3e980e11a1e0bac3e7827f02da1efc0d28ba107d21eac29c87e30e360b2c0678619160208842568c16834b1f3c68f83190f422fcc34f86a90cf222440e087e30e360b8c3b581a507c61eaa0d2c0cf05a20c5418881a509161f1419783da83832c0427e850d0a0e1cf43e281ad13f105b60b682eb01c2006c17387d282db0bac070801b0fa62c0424687c50f9e09fc0b68217182e08845d08d1f0e7a088c133873b068e070415484fd04b90aa630586a90c0619e423e85270ab9099e13f861d04fe182c354855d062a0c4c29a82a5146a1daa12ec4e91a6a1492110cb010352069c3e281b30e79085e2518b0082db038417584a11601038600d8d2f0036347c3df80e102da3502070c01b0f7e347c07087b502db0ff43c8831907e61e82070c01b0fa6124c3e387bf1a3e0c5418984ab09521cac3c883190f420fec2a486f7146a05b43b581a9058e0fec37b827d009a0f943d580cd0bce038203ec54904b9006e2d8801b00fa345c6a0859b0aee0aa43b2407d80361da468f83f3044201f41fe81b309b60fac286859b0fc6158c2bb84010956085c35f82cb05921c843cd86e904ce1e52164c3190e4a1ee437687a704cf09ec0d480cd065e31f210bc71f0f061e2437387850ec61e2c13d81a90a8203341d582c7042d01f61108d1f02d601f2110c2eb062a0c4c2538547091e100424f88890f3a1c9c37987c307d628d413d81a90f521d9c1d580cd058e099c32e83d9065e346a00dc7691a3e006c11083f30bd20b2444483fd093e136a164cd1f06f20dc41f587e30b3a158c20083fd0592123c24f8516859313f4164878d0e3e1e0c3c487850a0e15041d58711902a1e2a164c6ff06321d1439286ed05921e9a37fc7410e421ba43ca82c98446013406682c88bd30ff425587190f19136e3c987c106321e8a110c5b10622345c6a087430a621e942558d410e4609ec0d382230926127c25487af0f5a1e1c47a832f07f611fc37586830c16326200dc7690b62006c6a087430e2612ac39182231a8212a43c388f507f61bac065804d0591006e3b485e909561da41f985e90036127c1fe8d1f0926136c3cc87450e2a1e2439287b907d6088413d81a70f4e033c1d5832f07b2100432d86ed0c12326226dc53f09b61bfc18c87108dff1c7c39f86ff0f151c463a087210f361bfe110827b034e115c23245e98ed20c54189888907e61e742f487bb0a8e28d415487668bd3347c18c807d87fa1e3200dc07d0ed2347c00c800f002a005c1fe85e90dfe127c00d831907e61c022f4c76907fa00541b880990bd2342c25587109a171ccc68586cc8e230fcc68f87110d9e0c6424f86d28e230ff468f8711048e31e624f83f30e720c6439a4711801e005463c80b48d7f1c5418c87108bd3062436281890d7e1da41fe81850312058c36686bb019612ac360804d034e088c2f44d0d8f16125c38f4d0b848e342a3b4cd130b5e28fc15487688b3b0ba42ce4c798802018247acd1f1a821e5c24f87558632) (q (ReplayFast.packedGroup 6 0x30e0af879e809b1b5c02681a501861b3c06b854f188a33bc15741a587e60afa0afc78f06321ef2061c3bb1a3e030c02682cd0802057c0d242cd8186013416683eb05a2057c1dd82af1a3e1b4c26d83190b521e3a168c0d706260c442b58a5a82bf0abc41986d702be035a166c0c307761b5c02682bf0811030e02683fd07fe030a062c54d0aa21d5a061c2af0dae013406b82cd018a030c36f8d07056a1b82166c0d7059a1d6c2a88260859b0abc2d482d1055e16a416642d181ae1b8c69f86f8859b013406b80c10dba1af4363856b08762912165c5510a650b1e15a872e85230b34163876c84770c5418784e708ed013602682910d9608ec36842b38f6e1dea148c0d70a8a0a4436842af809a1b2a148c04d0d96035c2d58c450db908ee2d986d8846b0c3c18983d2809b035c11d854f188a1b7402680d7047608d42d386d907f6294c68e404d809a1b42132cd290f61013602686cf01ae097e1878313086e1422122c37906d60c541b88af7028508ee02686ce846b013406b86cf037b153c0de42178a9e31120dec30f062610f41e9419184ca2244503404d855e035c02681bd0dae13f406b856b062a0c4c28385330daa15342a285510da61b643638a8319da2fd2026c6dd0dae0eec15986d11a3e0abc15f86d9050608d4250848d0d9a1b5410b81a90d3e1a9433c8609037e0d0c02684810d7613fc148819119b61b1211ac3bb05661b4468f86d3034a08ec36282350d16125436a423584761b141dd82bf0db20abc34186790c161a7c4b882350d861aec122895a847708ec16c884904be1b1c06186ba857f347c24f83fd03490ace68f85a70db21b5c24f84a903490abe1dd86c10dae128c68f84ad03490a1660e890683630c5418881b084fb0a1413e877c852f0c3c188899d0682266a00dc01b00fa1dfa0c2c07d030a1f4a143c27b0c39097e1488cb8846b0a143f642218526290a10bc53b19b107fe1c08b5a837b0b742f1407d8afa01f20c0c00d16c5022e00f808a82cb06ec626410f804a043a0adc1250cd103f60b180fc81eb0c2c66b40d78db601f603e815b01ae2bac110824f0032003c00a80170db216b464940d781ae01f40c0818501ea035c0ad807d03020c0c425821d049e08ec36c86c10d8a14dc52440f58606093c36e40d7837a01f40c08185002a1f3416e83e9046a1ea4110821d04be1d6410b83b10ece1c1c08383ff0de60a1406680f50e2e1f8c27e80d7010a2a8c10682490e8e1c9c0d381fe81eb059407a895884bf06f412f83ff0de5097e0de80c31a2908fe1bc8019055108d60ad87c8837b08840ad81bd04be01f40c0836b001e00541b882870e520a3c1248235047e025403f81c915f50a1e0ad81bd04be06143e6807d06f200640db8287052e0aa612181d0852f056c36c4287862a0c44538425f80fa06140de87cd05ba060400d85370f1a088410e8301062a0c441488d110de615bc0d381a90e8e14443e141bd837a088603e8181060506f6693807c834b1b4c36683190d9d062e3aa879682b701f41498181030a056c0c587cc82b701f40c0818502b606940de825f08060fdc37c80c30f4506f61498a43049e12a436641a580fa0a4c0d284a9093e01f40c081851a3e0de41bb84db0ebe152410b857a834b01f40c0818b85ba0c020adc07d030206140ad833f093e347c29685490c62136a0adcb7b159501f600d81850f0201f43a78a3f055101f600d8313062a06143c0818b146a01f43be85370b5a1dd40ad882e8317006c03e877d0a6e16b43ba815b0dfa347c2ab85550ee21ddc18c8ba107fe0a5a0adc01b030a1e040ad877103162e841f48773034a14b42ce870f019e006c3be8b01095a319460b41a58efa2e841f4877316022b2c2b184a5095a12543bb8c170f8a115c141832b1905062e00d815b03161dc20adc30f062610e40ad418b80361df45808d1f06321ddc2aa84a3182e33643528609031629dc372418b9602128c60b822100361df4141804d037d01f600d877b1a3e127c254807d034a1dda0c0c18500360ddc1b583110302062c3c082870eea1dec2498779057e1b940de86fd032e111421485310ee612ac2548a3b0e3a1dbc02688d8837b006c0c581810ef6127c3bb8d1f037a01f415941a5834a1dc20dec01b0302062c3a782af03790afe24f87771a3e0fec3b8831908061dba0dec77b093e1ddc68f81bd05671dc418c84a90edd0abe00d818b030a1e0409b8a0305530abc3b042878036062c143818b003606041f98d3d0dfa1dc414bc0c10dc9092e12586e30df603043a9424b942e1c0406186de831706040c2818b05ba0b5c125876d0a960abc3af418b8316060414982fe837b0c3c1898d328317061469387cd05f6167c1bc8a15045e32b40c28d27147e1f320c0c185003606043c08a3f003606040de85ad0eea062c143c1890d95062e00d882e830306f42d681850032003c00a8017031606046918aeb192601e415f8736830316b40c5810b06ee005c0c0819302061b741598a030d91062e143818b03261af2143c019001e005400b8703030e324a12ec2d7173506f60c2801b0efa1f4416e81bd050e0bfc00d877d04ba0b2c57541bd80361df40de82d104ba1c243ad801b0efa2bac0c88296837b006c3be875b055206f437a42d1830e1b62154c01b0efa06143e882dd15c506f636c81870a15) (ReplayFast.packedGroup 6 0x30437c40ad80b6005c1ff83f114a61b943b883fd04fa0fa43b980cd14a619543be4099887601340c4845480b7013402d801707fe0fc412540778f461e7c2d4877080b706240b54015801e00542b5825d002e01dc026805b015a0dac0738053181202d40e68083026a34645e3809881cf01341bc8019036502661518761058e1d3203bc015015a026403b8379062a0064188885d046e12c204cc315061e055203bc1a5002b02b40268379003200545f7824701ce013403b81ea802b02b442e80ad002e013400a809900b615ac0268379062a0064188858b0a9a12c40f5851100ee039a04cc0ad002a014c2b5804d016201dc3188017009a02b4611856b04ba0acc38383f1031e285a00ac0ad002e0d74183804d04860acc1b88231002a283404c845303c602ba073c10715e502b61b580ad0a460a945b640ad8b26005c19f857d06f20dac18a837115ee030c1888029015a26c445f899f05e60e3401a83a506aa31d432686450c9206ec31f86370b8e16d460080e700a1034e1888a17015a26c462a890281870d7400b40ad877e2d4c226842a802f056418880170cfa02fc007801502be018425584a7015a034c05f40ad817e003c00a815f00c212ac1bc83710936144c02680c3015a02842a28acb0ae2006418981c51a72086c4c6415f81d6030a0acc0bf1a8a038600d8377018601340c3836b032611140c680bf061e0c4c03e80e10a960f4c03e826681c31c2c05f875d19ca350a061c0bf009a01f406181850036088412787ca8187030c05f804d06f200640af80e105263492070c217017e084c0ac84ab092603820acc159017d038610980c302be005c05f854501c2013418a8313096614cc2b881bd0e5a062c1488c7907d60b2439086ff044a08f414b41bd837a030a109c0c3017e127c6a28d3902d710ec22a415f817e013442f816b02be13bc24f830710ba10ec69c416b87e6163421e856b149e34e20afc0bf0a8a31140c58d0704fd038605f801707f603840af821309de13ac0b54213809a061400d82430441057e10980e1017e030c00b837906d6057c1888303048a13ec33e4213817e0fec00d8545080231140c5849f1a71038610980bf07f601f400b8315062614cc696854501c1085e14180be842702fc1fd807d002e14b41098c451a5a0382109c0bf08020fec696818b802e013426d818b0b5605ac628872c82b334e4069c3f304fd030e05f82170a8a3114069804d06f20c541b8831101860a4c1818cdf049e092418085191a5a09bc65a40c3842e02fc2a28c45018608ec10b80d3017e151418a83130a6615c4061804d06f200640078015095618b41238c230a4a01840ac81d704262e92069c0bf042e15140618315062614cc11c82650ae213ac0694265817e085c2a280c3188a08e411dcd3908020fcc50b87068473151418a83130a6615c447c8302842f02fc0c28b770035057e27c849f09ed030e14680bf817e01340af8b9d0446064c06182490605030e05f815f0186088c0268b9d03260de41b88311060608e45cc826b08b5057e06180bf030a153411d40c58e1a1c242d486fc818702fc06280c315e1031605f804d06f20dc410b819302be12e406287310a31085e05f804d042e063412fc04d18a2088a10bc40b017e085c111c2650f99085e02683130622093c0d8c3e104da09c417f40c38186097c05f81848187005c13f80bf09b6030c02685a90e5a093c2d380d70315031625c81b1095d02fe15480c5017e085c25c804d00360a3c16e824904450aa605f821715d50a3e00d828f097109fe0b5801684bb0c5418982ca842f031405f8017042e05aa062c2a50189016602c8c7a846f14440e841b3846e0742062c07d0f9602fe062807d009a093c16e84ed03661bdc12e875d017e29a4385425d809a01e41278379003209740ea41b3809a031403c81a586f200645f781d0818b005c0d2801b188a085c152872d0aa2031418c8753056a0adc0d98734818b031415a82b70e7206ce683870106321c120d2c1a5054a006a0d2c1a5002e1ddc18c81b30ee1069600b81a504fe343c152c54d188909fe3d683190f2e06ce10b801a834b343c2d98c450a9e15340614017802e06940d9827f0507351400d427f834a005c3b787870b661e3a0d9c76f0f0e16ac3c94017834a01340d981c1002e0b742768c450a9e15142064017838206cc0d28787062a0c4c3c985a70f1e1514299857114a61d8c3a8804d0032003c00a801714d20ab44ca424d810633520e0c1c1009908fe11c82a8838308e411f804c834b06943c641b380fa1e420d2c24d0e3e07043c78283009a01f43c881a50f1214e42ae86a50c1209fc0d984eb0a4a12d428387930b5234143b741b38f1e1c7c39989710e7e06cc25a427f809a08f4123873f10ee1cca0e0c71f009a112c18a8313093e0fac0e0807d0f121e142a187910756151429985710ec6057c3b7827f048e0a9213fc07d0f220c5418985450a6615c43b1827f09d60a96152873284ff01f43c88315062615142998563093e1e2429284fd09261c420afc15f0099093612684ab0f1d0936026824d00fa1e440d2878904fe035c3b7427f8a7201f43c881b71a1a0134126827f0b5215743c9869f17de311433c873f0aa206b43a889f9056a13f439984eb0a490696026854d188a1e4c2d4876f02bf093c06bc1930605))))) (q (q (q (ReplayFast.packedGroup 6 0x2762076c0ed015906d64d78b5f118903b6068898101da2ea40e088bb135e13ec015899b03ea1ab42ee82f10c2a08a40ec8a89036a042c4af8451010d07060e084fb118107064e0818d134103b60688981068a00e407640d3884e014a068c0d101a506c65d489c881a724e44e18ba9084e014c4d640d193022ea406889310c2e201445d40d183ce114406988c1070e034449b40ed95ea2f545ed40d3804603b2056c0d3015a24120d0c45f14f102b64c080ad137226fc0d0838304922eac4d041a1937e26044dc80ad03a60704409899b00720a544af81c9015200ac5d581e306de06c40d041d38492204c4988075133507464d58b55126d06860e4803917d607b40e981d104a20b5c00981a1196502b64c08235047202b4126824a827f04fc5d7424b889e22ec461858504ba231425e8b310c8e2afc536824a84bb0e3401c8295115616e445c802f070601e626981e3040e01e2126c03918d5092e1ba803f09b908ee13d88f7050d02b64c08239046a194c11d824b015a0e3444f84270b7222e2056c1c1049a02b4452424f8b0a2aca126c8d1029222a20e0c249130102b61c1839d09a6085405681c08497228c4c082490292231a124c38d0b7108ee4c082390ca6239211cc981100a237a06bc039186619145f585d701ae2f0a11bc053068222fc262893481a708dc06982391302204c11d400b80162f2211dcb5f09f6244211cc0d30476260444c834504722e4a11dc981178a204c11d40d3846e034c27d8902848f191c322862f0c6e0c7458a833281a708dc4c080d3113609145a8890e848b091466440d39302034c5e2880511a5034e10e84d9117e008c0694245806a0d042fc424387121334511423d89062fea11bc235046e260411e8b5f135508f628f823d016e090c227851f098e0e3447f881d13220eec2be81250c1a10ca121c90f11360d5c1a287ea847b2f1411e89a881db037c076423d978a08ee32988ba846f08d411b8b5f11fe260411d823d071a31fa11ecb5f135108ee5af823b047a271a11fc41102bd08f65af89af0dde185c498423b8c8a175c4f089c50d5a185c4a04237846a0e344c08237120631fc11c8345113908e632485c7194e226211bc981178a26a4227823717262cc446b4237978a260469086490b8e329c45d42359302204c4dc40438056026c021422580d62f2a111c44d198108862268992843717dc356400f801e33ea10bc00f19e9084e007887883ab003c1e141cf801e2dc20e6c00f140907060078aba837b003c2b641bb801e289a0d9c00f06f9019e01284bd00ce0e345eb8c61153610942e541a399e2178414e40ef851203ba061c00f0a3e131c1c28a25018617ac2978483034611720d8c33f1436017c03181cf112906a655c8c32834b304c664419383ea2faa0c7c261051a287c1e6840c831b1ab45ec8cc882db16146458365026205b20c5c6ad0bae191414e418983ba161433541878b061134167884e82db0e340b683a4830b2904322416d8c8e191455f8a6d08622904271416b99e607742f2415f853a160c0acc44d059d05565ab81d481f7176c07d4107899a33da073c00f098e0e24512851f073a030c2f5848309e2282c68040e18c6e171c600805106ae0f5206bc63b035a0d1463a8bed050221f2069c38d068a330c1aa8cc90c7631d422b85430c9206a42e3846505023102066c4050952101a062c3bf06a9030e00784c7073a0e1467e8b66817f003c017887b070608341ce80be81830d1c66140bf86fa02b61c1802f06ae154c3078575173102660ed8bcc81070284145407d83b630fa03cc1d3053e154a02dc3bb18d901364e38053127d006e5e98b72802b0a4c2a282d714f5003e68f800f002a006a00cc02319cd005e0118354802b01f400a800f002e1f3c1fb800f01c1005e00780150776156c05f8017095a0fe439586f709421efc1f7869f0cf212543e381a908fe2a0c1c9855b017e0cfc61340178ab6005c00a83f307e202fa00ac04d0382035c00a4017801e2baa00ac015001e005c5754015802a003c0268379003208fc03e87a105ba013411084ed030e09e437b4017802a003c0268079049e01f400b849f095205b200bc07d001e0de41b580bf0f9e12b425084f90a4a143439587a10e961cec29d863c802b0614007c017002a016c04c800f009a061c0e0830280ef22c447088b70d56229a007c0ad00ee016c00a8017009a0ddc1b5800f044634e442f83f70106110435c8706815b005c25480ad00ee016c00a804d06d6003c578885f049e0932056c0ad00ee016c00a825f15e102b600b84a900ee016c00a80ad047234e2056c05b002a088a03bc07706d6003c04181e7060e005c0268077014e0dac007808303b202ac04e805b002a0cfc1bc8371195e0fdc11187b3092a13ac292851d03da0c445e888cd139e308449f407780ee016c65780c300b6005400b804d06f20dac18a837107ee02b4111824f15ee3022056c05b002a2bc203bc05b002a005c0268077031a100c578407780b6005400b833f06f20c3c1b88077044612642898ccc80ef005c061805b002a01dc0568197067e15f4026824f016233ac424823501a502b6026817d013334e42548af080ef013402d80150a8a088c578824f0a9e0c4c18881b1080d016e00b801500b6026405683ff07e2294c1fe80c500ee03042d48d3a8183) (ReplayFast.packedGroup 6 0x1b40358043068202e467c8930807b01ec036806b008600f405c80a700560d045b189e2807b00e403d806d00d6010c1a0838d01ea00ac053803d022e00442bf844d074e191c3228abf0bae02240a28ac712ce0464608403d80f603d40ee806d00d6010c053833f068200f45df81b701d62b3401c8069071a0c2c5a081ed12be104402a829903ae12ec30086891915015608c8b2b01f617cc2f881450c2a192c1168055074d00f605380eb168e00ac5638151007903d603d806b01730d1451b407b80d601ec19f860f08e226fa03dc06b00da010c05c833f014e01ec51840b980d60cfc3078345017211c447240e788e2233a05cc06b068a233405c806b067e0d146698131031102e6035833f00da010c09a8a7d00f70764307845f071a315a035c07b00d601440368935011b22b4021407b80a201b402188ad00f601ac1c68c67126101fe09a80ab13fd01ee028806b00da010c03d8135115a00bc5c0893880f70144456841d026a29f40ec802f0706227c33081910c8d01ae036804300d6014401c81350156078c5f4807b06de003443f406b934201ac02886610c8a175c31b80390326058c07980ce80d726840358051026a00e40c9808d0172107453e88e303b201fa05cc08d0072064c4de838d074a191c317803903262d4c4d7408d80d6014409a808d083a29f40ec807f117d02361c6806b074a19142eb8bc3028a014405c82350056023205cc06b03ba01fa046c0a7011a2b1a03fc38d074a191c5368039032605b2035c06b00a204d405c807f170e276203fc07f0072064c4e140dd8bae18dc06740b9817203740c68237135103760358237137901fe0288135170d01ae028813500d600bc5c089be80d701ac02584fd00a204d403f81c513c6035e6158b5280ff2e0400e82370a3e01fc4d440b9846e2752035c05100d61074017813517022392035c06b06da0e244728051026a0e341d286450bae2f0c0a28103011b004408b406b80a204d45c2806b0052239428f807f9702090c006845f196e0c740f68a6480d708dc4694051817201441c3898102762ecc0288ba9011a01ac26c807f00990236046807f01ba008407380f501ae272a07ac0e701ba01fc0e989a481cf037403f80e7138d03760288981161e01fc45c406b80d602e60b1824680d72604028806b14660c5c03f81b1161228cc587887480d701ac4c0408d9752014203fc24700a22ea403f80b9011a00d426c821d12be014c4948193098902e603f8007011b01fc26c8051161e0874046889f00a62352046c8d50072064c046407f80a201ac18b81c116122c3c10e887480d726fc0288c4b00a204ec03f893100a2332453a806a80ff01440f3813b17020034266846e80d72e04006801d03ce133458c8b9480a301fc4dc4007804200d405c806b071a0c2c33086470c8a192431d80070c6e171c600805101ba11640d5806b033e16ec32d868308fa03d420983d680ff01b4021814d167601fa0a6c06d008605344b5807f030e053403281190172104418588bb006a00840f18149033a05644a381a91289067610384d30b79061e03f81e9071201b402180ab16b9025e227898080ff0534036804300fe06944e3896907060c2c0ac892f134602740d480971349056608c8411030d01fe0368043029a06740ac81a500fe0854139892880ff257c1c1802f1252027403f81d9012e22ac4b18b3d12c9085667c892a82b306740368043029a06940ac811908220d5c0c489be82b30e3410a8cf9023210444a283a50b0a056210ac30b117626b449881a9013a18ec4d7847909a60e7454882150a3a004c579419d80da010c0ce838d074a191431b85d70072064c0b180ce833b01b40218237033a029c6528248833b0674124c9bf035b0464208803903260e3418581ac833b00e40c9838d061613340f3819d004207fc46241ad874a2fac323864503de2afc2f682250c6e2d3c25f8c0b10a611f4340865d18b62cd20d2cbc5046d034e17b859701a505360d289b8811b0e34014808c819f2f0c5078c0b10a60b4c0d680cf029a14a42fa424780da010a122c1e7099a060461b423983ce13340c08cf6846f06944d540d3889a034a073c4fd01cd08d627e84d9038b08dc4d4419194da2d245678864830b16145728c8a822b112c58b40e780460d1407340ed86060bd43f240ad815a00fc1ba40d38afe16da068c92316be2272056c5850b22093a02cc8f30375010e48280ad01a2010c069805900520d0427e80e7871a02366648cc3030a0d5202cc4d9181e24da021c9810086034c4df80e71182147c1ae84fb08a200e41a08029071a2eec59781470c8e091c4b0862f038a0a2409c808d063601643ff40e789fa03b2021c9811752010c0e080e71261010e08a819106ba010c49b41919186039c44f411586820e3401a8af501be17142e185c7022a18bc31b8649156a0ccc19883c113fa187c0c8867283a706341a0802301ad034605680d101a72ea44d540d181a202b4211838d13020d040698069007227046198beb0c8e19140fc81f70c4a03d42eb8637105600dc42983af07ae195c32f84150aca15a431082ef04b2048c16140ed80720d0457a80df0b8a170c08a862f148230a2069c4d901da034c49b40ed89b2303c49d40d1815a03b406881c1975226b2068c981070e03445d5824511c9034606889c3031a)) (q (ReplayFast.packedGroup 6 0x2f3208ec1db1341034620c841701a1045e03d8399098e147c2438d0114a20732068c46d10d101ee08a88c1000e01ec4d880d1126a2c0c61a81ed135229841a38c3881a301ec0038bb7136101ee48281070cea30d44d540498702034420f807a808f2ee402380490386158425b408b96de103c045411597fa041e00389b28127057404940dd889e0372082c1db125d040e0998cc081f7076c4ce40f98712079c07c8135010103e61c4823881eb04ec073c38503ce2e04006810681c30dcc576851881bb04a464685d30ba2034e30a85fb05f22b4a068c475036502560ed8aa88087077c03985d11452174c3448043034233fa046c4110d35005e17588dc800f005c0038904806b079404a4007811a001c543838d0c69001e003803480cf2d7c4df4007800e260406e8aa6806b26ac003898101a60194460834500ce0e344df8523006a2aa40ec8c0301a1034e03288c103c2232a068cab71375019e068806701a6078407040d181a2019c07080d3868a034a070cca31185034603380e101a2034e00f80d281c30d14068c89f04aa03444624067809601d40334035806a172c2e786370b8e318c5508479036e296204ac0a505c207ec1028013012a0244662814f16f9034e01a8453071a2064239846b15fa2c840858b0b0b9603842e74055825a3302003c05501ea001c046c12d1071015602a8007071a0d040138098800f001c4d0406f9946276201cccbd13c1001e4d58055000e01bc01c808d14c6328c34c88c2811b0e3404689810fb6034c5af897b1375034e012880b117d0236069838d04e61a6404640d381a6039c5af8939031626ea073c8bf0436227a069c0d30cde04bc49a403983be00e4068c81908be04b4338406794c6227a01cc1df071a00e44c08cb1137100f60128bd6807300e4139803d03be019c45f40398072077c0d18934807312f40ef838d00721ab40fa85d90d0e2c1453683a70b462cca037c38d00de270c0da8ca3068a26f422686a080df0d5c1c681df007a2314531805b1379010e2c2880f1531001e4d58055000e03446518a63008601bc46780e70fb62602037c35706fe0f2c192800914c6005c0378981016e2a443ed88a080df0d5c1bf83cb064a007440c846b08e6117c651845315fa2b0c21f810b0afa01bc60e8af880870d5c1bf83cb064a0074004881908d611cc22f8a631946005c02180e7016e2a4449c40e786fe0f2c40c846b08e6328c2298afd087e24e41ce81bd0b150346003805501f203441ab89bb126a131c28f881d070211c44c8839d01cd03e64d080f9071a03ec4c080250c7103ee0ef8357071a09cc02d893481f3230401ec38d068a007c01e40e7837a0c9c07380e881eb005c48540e7801a08f202ac0171209001e003805514c626aa003c055000e03d44cd881901f21a6407340f9917207845c440f581ea034c46a40f586fe0f2c651881906ae117c239846b064a00744df8043871a077c5eb8c610896174c34484e30afa317a003c0550086005c47f8ca31952005c4918017113223bc1a2800680ab01544dc40f388a21f5202ac05501a30e346424089889a1f5202ac0171216005c48f80550112005c48880cf80960342044c05501120cfc00b838d1222077402dc44d074e191c62b886508be016a05cc1eb0fb902261c683a50c8a175c31b804302c613f40d680ce80ab015404488de81170e04238899116ea0c8a044c055011603e41c6808881170154045406b81d2207202ac06b00aa042c337405580d6007c1a28055002e0214058838d01e6034c4eb89c503fe076405c40f3868a0e344498345071a191c32286490b9a175c2e3844881bb007c1a2838d0cc21a345e640d3803e0d141c68c730cc22f34322821f183d01ae02a8017010a02c41a28017120e23fc28f867a80ab01ac02a88b900d60154045810b071a077c03985cd0c8e02265c683a680ab042c337801711fa010c0b184fd011203cc02a40b9955205a453985cd022a2602035c06b011622e400b80850162237c0ef84d9025e07ac3ec408d990a22fa045c017113901ee074832280d70e341a2806b02c6010c5f0801f007a267a035c345071a01ac045801f007a0d144cf895d00f60472045c01711fa02261a2803909fa005c1c6830b0cc22fac31d86470c9a1914477890303e607bc112863f0bae12fc2608bc308fa052c341867f0c421adc069406b81e601aa03dc5cd011501ae27e8055868a198406e8644807b077c5e6401780da005c01e806d0276010a00bc043002e2c4c01e4017807a01b400b8b0f0085005e00b8341068a235419f8c9d007901461dd8c26802f00f400b8b0f048d005e02a805100da023400b405580da00f402a8b090085015602a8a630079005e035803d00a204e420d838700da005c1dd844108a6010a00bc38d113e005c498406b80f601ac01e8051010a0cb420d839f042d01ee01e8051027201ac655808900d6014401e8039071a021409c838703ce01ec05a8080811301ac028803d02722e1a03dc13908360e1c26381b303ce2e0440b8a8b003a00342c78c9f028a05fc2878089088213d42ec83bb08be18bc18f89aa80ab00f4028813908360152035c03d00a204e420d838d00720e9432285d701120514082806d00860e1c2298219088101564ff8b21016900f64dc806d00d6010c01e8b3b00ca02e201ec03d00f6) (ReplayFast.packedGroup 6 0x15fc596810f0ba20d94555400b88a60d4c0758137001604d4577806280170d4c005817d03d6215a09cc3911501028605081b48247001c4ce40e794ba01041a780e682070e74022848709120cf428a82e919b902e614280b881f7008c320400b81d6114c09b8b070c36295c564800a81f307ac0ee87dc81e331c44dd403f99fe00fc0c240e781ce2c341f38cbb06d20cda073cbe506d200b41a78c05065103661a6860f08e602744ff826101b1010e099804281cb0d4424384b7095e06dc22f819480e70e0c053807281b30e6c0228bf10d220e54172820f150a05e424880e481a70e5c0db81f503be175422f84b308f21a8c34786950b9a177c15d40ab9222014c47640838056208a039cad5161a2f92035c4c9099601aa028c19119420e6c1e4402981f200a400a808100e60bd4181845100a202ac041409f88aa0142041c389099a079c04180e6810300a400a807b01f2001c03980810836027c18182f501f6040c3f38919173e02ca04fc02901f2114400a807b13ca276c49282f9004e0c0c09381db0fce2ed466080b3016e174c2e8838b0076034a040c02901f201cc0038451002a01ec4e0830305ea01443f380b31356040c478891902220e6c41b8435037501ce00a802908aa03e42288050805300a406c81e9070a005403d80f9135601cc20d813901022a2c2c7809f02c22bfc51e8c9505ea20dc42b82bd10c501ce22884fb05ea048c0398451000e2dcc32785fd02ea05c40a280df115e236c0a388a5013e1a42039c1e909f6050c04f80070a3627bc0048072805303e409180288183008c060402981f201ec06c802901f627040788385000e246410184cd03ca194427a40fb922220d44f24029802a01ec4c0845105ea03ec0a78029024e0444478416988a2051c56c8b72805303c447882f5027a20dc0148c4f00ea20440a388ec81e3009c00d402985ea20dc01480f10036200c06f889c829f24944ba8c49000e17444f785fb191e05140a3815712a903ee17a8451122227944ab801b16e6007c32788d50bfa01d40b48c8e81b300540ae845501b203e40f484fb07120bd443980f1101a053c446858301f6237a0a7c85914a606ac2b88a4d16d9050e4ba88e71696255207cc0151301036606c801508aa057403d80f9071e053c48f812b028621020a7c1271982009c4d54103804e00d207cc9e5124a27d407ac02702522f742e88a29077e202206cc01502ba01ec47d8999132602ee1c78c70811f04e420d83851512020454580b50b1e023c10b40ab8272048c41b40938ae616642ba81b2810710ec27b407d980e01f2039c39b0d22024c62780d913f6095c24e8b4280a30c0c17a8872806b048400d401580e60e14055807b006a22b400a80ff1222053c229805117cd00560558073006a01ec2708ce101760b8c09b8385025a211c2298be7197e21041e685870b56067c299883708d2005427a403580e600d407a8904806b01cc055807b006a0bcc0ed80071356009c61f85d30c2a08b411481b703da03e44bc833f0206028404187e702f6018a081c33f0cfa13341cd8b43172e0f740ea8b8a81f325d44f7811b008a0e6c6238177106d00d608181c501f200d403a8152806b00d446640f9868e30cc32381cb0b9a046c5854073815601cc456807b01f2067448f892518d2053e0a788ad06820d1c48c88c91139067603d80ab00e603e40a7815f19a200d44ea81db000e332c4f388c911bd057e013844d0b0604cc0d040f9915a24444ef812f01f2271c6448a6f02bd03e6456891100ea306c46a866f13b901ce055807b00e6067407c891e833b01cc4e080f912de08fc4784103806a271a039c06d12de040c17981db000e01cc2e985cd0c2a191c11481ed02be009c0ce8979053a2cc41a389e7171a02845f8415f98de32f44ef410382be0714081803513a9072e01a896882070e3c013810282bf01b44b789c713be01d42c1815e833b27d4226819d1979071601a89da82a702842298bbf01d6072c0a9819905b60bfa0e0c023068e03120dac6330d2103e604e80f88363076c0d840ab815601ec0da81c1161e27044d089371356070e5c888c0838324dc0e1807b036a27044d58b65071e070465e8c33068e237a0e0c6470c8a18bc2eb8b390382237a0e1c0ab134105fe0bf8b0683830c8412141b5920a02ac03d89c1134224dc0fa89ab023a0bcc0d8c613187d06b62d585a3058902ae0d680ab01f106b648289ab0d5e2a9a081c44d020506ae43582ab10cd06a60d4881b10a20ab442a41a983520af41588860835320b41558824834b0f7419a415f889a057c0d0cb5906c2088a0afc01f004e334c0af88d6833f21142d38846833b0d846688c1501fd03861bd80e083370774160415586f605520cac3471645064e1c28af682cb14e40b24191869a09a20c6ca3f05be14520c5c1db0b7d06262ba8533076e0ed4204418790e2061c108886e830f221444185a1110105b60208353147105a64a1898b028e25aa0a6c88b029a22320aec4510441056622689d482a3338c4c4414d8b42223a0a5c7fb0ff216bc3f34135832a201c0cd41178572209c41085af105101ee003807b136503ee06f899280f701ec1c48b1f0732131c28f84871861030e22788b48027004c5dc407b822a001c03d8117120222f406180fb1946269a07dc9330722007c1a386af01f6))) (q (q (ReplayFast.packedGroup 6 0x2c9c4bf4017820e004401b8055002e00764e0886908be12f40f08bce802f0154476834b176221a422f83cb0772003400e837f027200cc49284bd07a206442398077087e111c225845302160e9c12980af11f6076406f801680ef15f42b884dd131a2cfc3424055923e078455485d30d1217244fa4037806e04e403c801f16a227cc1bf805508960d341e58bb110d200341dc8b1b08e6064456e8261087e2c642b881d70462022a01bc03700f201fc03b408b846608bc3ef407f88a2260203bc01f0272015201bc03716a232a4087403796a232a46688921003e0152008c9a1002200dc035c00711b500de00889ab006e05244d5801100d61a5c01b406b9356004401b88e7164e01ac07e8c9b112d01ce4218801107601cc41f406b8736055c03588e4806f00dc01088e6806f00dc648807f1676030c1c78423074e191c55f80770256047c046895880ef030c6698423085a10bc1dd8b7f067e15fc03b407f80fe0e3c1a68b7f0776030c1d38647157e04c4219858511c900de44e8423171a02ea008c9ab006e0042035c2e1020225f2031c34d194211c41f284b8806f018c01b806b16760d34307845f097a0e3c4c0858518fe178426e406b992226fa031c06300d62412031c06300f32d44491406b803e28ba01bc03700d60e3c03c898118fe191c5368abf000e025c056891880f3001c59d890080d7042401bcb5101ed00464d5801100f2022c05180a700d600dc4cc406b80d6052407c406b93322f7c2e88a29089e0e6c03589f6811701e4050406b8a460d5c035808a80f326ac00886971356004403c8007017e246203cc9ab0022029c03c8981006f007c094803680f31a5c0038078814f095459380a0802326ac008804f124a029c084c01f025e00da07ccb51124d029e5a889f6809f00840834037889a15fc0d0401780661914324864f0bae171c2fe8c3d009e05d40f6801680430e64290848709a2294402340119676004401086f11301008601b892d000e253c227802101be0d2c5bf83bb02262e8c0864037806e2604329894a806f0e640178521090e011c43d8a50802300dc0088007005e029c03c896c814f029c59b8976814f01ec4b94011802226043298079178a27c2008c02f00222cdc4fb407980f627b201bc037005e0e0c211813e806f2604010844f024a194c06f80370b0a01e40198c53067e2dfc1dd83750cca198c33382ed0bae171c61e804f034e07f41434079805e0e0c03c894e806f037c092844f0042161407c83910066314c19f8b7f07760dd433286630cce19b417685d70b8e17f401b8c3d009e069c05340f9945a24ea077c2f502e9029e019802101be013c11d81748023148424383991772011c008820b031a294428a837b0211018e0998b0b0b9a191c14e4043828611340038c711361002e005827300c5002e0218063005a002c02d816c8087018c531800b00c6029c02180f880b7125c2518a9d06d232ea021c063005a002c1ac804302da125c2518a9d06d22ca2021c0430016018c0538b5f14c60d64617800700b6246a053c359014e183c2518b108087018c5318b5f01ee010c0a14063934203bc0a9806281df018c58781351222045409a8063161e0a9c587825b00e227942e9861501de250a09ac063026a2c3c4824135822a24dc0ed802700e2174c30a89c101df07d455740a1800e27ba031c063014e00ac5b1800b014200ec03180a715221492050c06314be012c03180a700562d8c0a180a101d7001c49940a18722319c0058063014e0cfc09a80ef000e13f418385830fc203ac5df87d7092e12ac25182770fee1ff43f884570a721574676847a80c704dc050804b026e02840a18137014204dc029814700f624940318918828f04dc050813700a601ec3158c84826f04dc4d48137122204dc6438942826f04dc4dc4143800e279a09bc15f120904d6292800a80cf076c4bc401583b621b2005c00b16be00540054063868231a2005c00b00c6019a087c44d13e503e60038909139a321c49e407386922af2031c00b00c6029c5878307103e01cc1ac8b110c1e129c07c8a6b029503e61ac860f014e2c4425380eb081603e434e8531033103e640f8183014e28c456d835916220f3c1e38acd0d4e342416b898c80c7002c531800b01f219dc03181591216267c497839118e103e6031812280b700b400389170346016c54a891c80c7018c482405b800e016c1c888ea80c7002c53183591372077c0318b2d0776174c636868908be2d22005c0f90016297c58780a7000e27a418385830ff503e60058b0f014e0c1c2c087fa8017268400589e30016248c0058b5501ee2ff44a982f3036207d44fb40f7800e27b2025c00713b9002e00589130096001c4868bfd0142245447485e50b91012e179800b122607ac07c885714d204b440d400b83ba043c02582f30b02034c00581eb01f2216c42b8a53054229a40d440d3800e2462025c35d009630fc2e9863f0c2a1a2401382f30b0205bc116822914122a6c0db81a708be130425c855b0b6a0b5410086110b2d012e003802706ba012c0698a470faa30fc2e9863f0c4e18542e8802705e616040d8822d14122a6c0d381f3036e117c230846306320d9426084b90ab616d42cb86b30d6a188c3038659037e098c13a864307b6066c0d6830d01ee0a6a087c3070b0207ac42d4063825e) (ReplayFast.packedGroup 6 0x4ec0078453032e2fdc5f18b1d1382106420b863101c2147424980cd092a0352007c13b07220d1c1d286450bae2b440a28033187a07b400c80db18562ad41dd8453032e2d3422182a11382004c5564003801e006c001804f000e087400b8c09123200641c88347074a19142eb8ad1019603ec0198c3d03e619242e381b918562ad4011831d00d208740038309009a118402980bd0b761a0c23d802080a70d1c0d7404d80320e441a383a50c8a175c56880cb006630f40f980fb0372013c6158ab500460c742a1892716d2008201ac0790035008624387e90fe612a40b287f48037003c001821d00a624da00bc0170386006a00bc0030036087402988a5001e0874001805300c5000e00188c0802b063c2ac4003802a000c003807b13dd005600b8003001e005401a804d071e03041a38c330c9e17f422f8981070a087426681e70122023c58c8451001a0084546404d81a601ec00389ef00460d1c1c78059186500d6001804d000e00d44d8404d809a000c02a80670006001c1a3807b129e035c4f54067801e000c0268055000e008c1a3838f17220d541df894880ab001c1a3807b115a027402a89eb019225b202ac38f0182117c1c48244809b000c00a800700460d1c03d891d0102245a001c067009a0154001800f043a008c1a3806f016a023418e845f070a13340f381810122023c58c4091899a325a046c07b18562552037c07b009a04e4033800300460d1c1d2805986aa191c1dd862f02760e1426681e71702205c0488b94809b019c1cd800300b20132033c01500aa01ec492405580aa003c031cb91126d01560018017071e030422f804d87360e1426681e709f213540c94017802a2412001c003011a003c0118347071e2e441aa83bf1269000e03d8003137a000c00b834700f601340374017802a019a001c00f002e024c0268347186619242e3864d0d26191c011838f06aa03042a1821d09b20c244bf8af5077a015400181ed00c5024e00b8015123d0236045807b03820e444aa408b80f626f2033c07b01fe070202ac39b17e2122405b81e7042e040461d404f8722019c6654015801e076c00a807b0c56332a00ac00f002a076c03d81391995005600781db009e0154007834700f62aa42e68647002a261c1d4401580f60d1c53383bb07da117c022839b070a114c5f3897502360bcc00a81ed06a205dc6238830809f013c0074067868e0e4461680fb0c8a087c52a406389860d9c28285030ace115c2954055801e0d1c02784d9011632240c581330ba2173451486470745013e011834700cd011e1c888a48053044417a816880372304007c011062e006c007804700a60d1c1d286450bae24bc019808d01f600645688beb034e0a041698c0c801f0154027800f0036004401480b5068e001c0318351139d018e076898880530d1c011807b16d60c5c01483550776030422f83850276139403184eb102e2a34048ca8b001a2c640bf8be680c704ec048400f8036001c4e78011068e008c00d807b16d60c5c01483550776015402780c108be0e141cd806309ca003c0d9841b012213ac5ff8a8c8123079c279406380aa0e1403d804f0736024c00d8011062e00a42ff834700462dac1aa83bb00c60c0c1d2864f0bfa0e541a883dd092612140e78589030e112c4c4802181be0082031c13b013a205c27584530885013e00d807b13b6006c00883471866191c5c7890a809b02741cd82130d21011e1c8804c8037011c0a48011009e0044003801b012227b200dc011008e018c05089230046048456f801b13ed028607e83ad008a2ee4492406380c603dc0318091875a034a031c063164e265a031c3ad068e0244022806311f602945f881ed06721812031c0631249024660d88fa80c7083455285210205011e49b801100c6011c0f18055008e26041c3813b17d1011e008834702e623b40038011011a24040088047124902361c78347186619142eb803301f600645f58ad101960a040fc81f71425022e4fa807b13e500d61a38034808f121c1cc852106a203940d2855f099e011a02ac055137102061c780c480f331644dc406f82b62612031c0df003101560088023068e1134663404f8a460c5c040403582b6260200bc38f0381004600b80111199008608580ee8023004400b89c6803b01545fc4011803a2ea4008401d802e004400e8c7702450076008801700de001c4e7801d1215004600b801113a9005e00b88d5002e01ac00b8011004200bc5d888be80430084008801711be00d403188a4806b005c01a8b5111c900d600b801111be00d444e807f004a0e446608121116500d644e88e719520d341bf8bb1079621a4229800d0772117c2398add032204b421f867103b22c6200bc017002200d40258ba9028500d600b8011135600bc5d889b8802f005c01a8a2d009500d60278017802e279401a80378a46020201ac91113c612f400f81e1152d005e0088017006e050c0458079003e26040038035136d022e0a18ca301162604003891b01fa2472045c14300f302941bf820508a60f2c40c835708d611cc1928afd00120034590843f143a02445748ab0806f005c008803680ef0e3c4fb4037806e018e1cd819117f20d345a1805590d20f742398adc806f00dc1cd8045069a2d0c4f9806300aa0f7c55b82410411018e0e380558a46018a01bc9bd01fa)) (q (ReplayFast.packedGroup 6 0x31c06d8167153e06dc11540138026113c598864714da2afc0564013801e00341c780070023034c65889b51339003e007800d0006001c4a78b79175a2472007c00d001e001c1c7844f18e22462007cbad000500360018b5f0032000c5af801500062d7c227800f0022003403b8c70801f000c0078b5f0029003e0018b5f00220034001800f1886248a007c011089e004c00b80b3001e027a009c00316be004c00cc011001a27ca009c00316be004c00ac011001a265a009c00316be000c009807502720044006844f01e1004e00180190022003406740118006010450c800a801b004409c800d002605441d3864714da005c05989d5002a276a00bc0e700050056001834f002a183a009c9b90026005c4cc81e10011004e64d801280330d3c054860f161a2dfa00bc00301ce02a449240138026000c07380a911f5004e008813918fe191c536800300820d3c0e48a9f0026005622f83c4802701041a785ee801332342e68647089e0e9c1b0836300110046006800300ea310c5b5890b13b6000c03a8151074e191c536816e801b000c10e800d0026003409c8003069e183c5bf845f0776057400889b8802702cc073401198ae15fc65e81d90c8e29f455f8c24801f000c1a78b7f0c1e010402d848d153e0f9c19d400d800601041cd8c43001a0e3c07f8cd11332077c06e400d82ba0e9c32385cd0d62000c621891f03ba068c0018c4312490026001802d191a04a451540038006002446a800d0012333c007400d801e00340048adf008d003e003800911b6003463b8009171a0052006c00f001a04b40098019002e000c008800d03be0024338845f10d22e3200cc00911cd005e0048d03002b000c0088013007a0036006800f801201aa006c00f001a002444e400d805e2ec40048b8d0012011c00688de801f0024007889c801300540048904802b00540838ba9069a2dfc1dd860f08e611ac1c180170032121c1cc81a515ae103c17e89b9089a24dc4b0839102322b8200cc0171382000c0088013126e05ac4dc4017802a041c007c3570c1e11cc2358b7f17520e0c0178045073603641ca8b431782154c24683e707c606f426b818902ba0532006c013000600441d38647157e29b401f4009803e01b4007800906ae000c008801303be01c42e686470ba61a240368007043a136400b881908be138c26f857d06c60e9c4c7837f07960c940068ca908a610fc0f58154802f001c0018011002631744f340098026000c008800f002e00640ef801f138218a40048bb1003602244dc401b803e31744a84019800600440098a930b9a191c2e986930d12077c003838f097a0d7c60c8b310a7e00740f8801b0a01005e00c800f0d2e2702007c0030096000c48880130006004454985cd0c8e172c2eb801700460cfc00780030022004c01089e4804730b44a140219526172c2eb8b39128500760ef835f1526174c3448c190a7e1a4c30a80070d46089c0dc801a802f0074001801715be245200bc013000600440ef801d0042005c53f402195be31ba00ec0130006004404284d9043a0064055401b88ce11fa00cc013097a0e3c0018011003e2a4c0ef8b2517ae2a6c2e9833f0d262e5c23c8500801f003c4a14017867e2d844f24013802603dc00b8ca30006004c02540178006005c0098bc50095005e0098007123201ec31580428027007400980191946005a00cc01b002622fc009801900f604e45c68c711139006600c801d8026239200cc0190037324400980168033004c4728017073625f4068801706962d0c5cb839b12fa1334022832d000611c4650848517820f9c1f18049171a25bc0a08072802f000c46a4013937e004c6488015800626aa009c0030022004c00a892303b62aa42e585d7167229840f6821d13ee0e6424384d3168a2b0200ac017002a328c03d8925006628842eb8645053a240a00acca300f60e4400a8c8513e9005e488807b13ca00560198a210bb2173404a40138006004c03d89e30d2e254a009c00300220874009801500ee005c19f80190162149405c401996860e6c00189e30322007200bc017120d005600980030022006400a80031946250a00ac33f099a000c008821d073601445cb81bb18de121420c88f315fa0a9c0c98b670926244419f8aa90b9a191c1d3844b1402005200cc019027223b410e801f020a2f3200cc21d00a231bc1538a7f1221004e00980030022248c03b81db15521734323810f074d005e00f80988027000c0088013067e005c00c895511da08740828aa90b9a191c598844d1269006659b847109aa00341c08ca1099a006427c81d913822d0c1f284cd07362dbc00c83bb00060044010891f081e0e6c2268b310c8e2afc00d842c804313345b78aa90ba6185407483cf009215e4130814112de075c5628116802f000c488801f109a000c63785cd0c8e00e45988003151d004e266801308e213540018011002e23b407f834d19420eec1cd8b6f123e103c1cd844d0742006e024896e802f005c55485cd0c8e0e941d4844d19a100662a7838107362d0c5b781bd07660bf42104017843a0472009c0030022244400f81db18de2f32001c0031181003e1cc84d31772121c5088031187a07b464040038036000c00c80df1301000e00d8c2b156a0eec0198391068e005c00c83a501b619142eb8c3d15a207b40a280350006) (q (ReplayFast.packedGroup 4 0x1c1c889b1089e31fc32686450c9e18542eb85fd14420bc40958031045605d40db80db00c20cfc0ad4001800200440074001800a00540fa890505e20024001802b000200140b181e71702023c085807f010e258200ac001000a242c004816303ce023c0148968802700044d0401180260012000c009000613ec0008036801326fc004800103a2000a004c009004a00440048003043a002c0ef80f3130100464d080110012003c009c0270722260a008c0091706003e00089aa801b002c4c440098006002400081d080130034001810717fa00440048391074e27043268615001e2682008c00d08a20022007c1f515cd00260048002801b241400180a90056038c08340018002041a004c00b130100060018bfd0006298c003801300062d7c003800f001a000c00080750016025c4c089d313e2002400a891c8013077c004400f800e003c0068003000201d41c7800b13020044000800300ea002c04b801581360e0c01d802d06b62b5402f805d16fe0fd425187ee800300040038013801a26c2007cb5f000500060018b5f00020016001898100ca002a000c00f001a001c00089d3129e27c41c885b88003001c007844f001a000c00989d1129a2cc40fa86470c9a19142e680570c2a175c5de8a21006200040028bdd123604941ac8adb0776) (ReplayFast.packedGroup 3 0x44002800f01ea0024003800f002200340018009000201d4005838f02ba01f2006c00d106a0042006c003000201d4006400980120004083839b00060d745cb848516860f740e783cd03aa003c008800500ea002c03681bb06060bd420d8127027a20c2008c003002224140418001800224da008c0030012241430b800101d5001e045800880030004004807b1381000600283910002001c012880b1371001e0078001000a0e4400189050056004c0fa800700820d4c4dc844f18fe193432786150bfa0bc4095822b174e05d2003c01303ea000c0158001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19046 : (runProg 6 (evenMask 217) (s19046,get4 s19046 0) p19046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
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
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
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
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h47 h56 h74 h82 h85 h94 h104 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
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
  have u25 := (R (R (R (R Z6381 u18 18) u47 47) u82 82) u111 111)
  have u89 := (R (R (R (R Z6382 u18 18) u47 47) u82 82) u111 111)
  have u59 := (R (R (R (R Z6383 u18 18) u47 47) u82 82) u111 111)
  have u123 := (R (R (R (R Z6384 u18 18) u47 47) u82 82) u111 111)
  have u30 := (R (R (R (R (R Z7517 u18 18) u47 47) u82 82) u94 94) u111 111)
  have u40 := (R (R (R (R (R Z7541 u18 18) u47 47) u82 82) u104 104) u111 111)
  have u64 := (R (R (R (R (R Z7560 u18 18) u47 47) u82 82) u111 111) u128 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s19046 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4914,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1174 u21 21),(R u108 Z2268 108),Z3486⟩,⟨⟨(R Z297 u69 69),Z5771,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u27 Z1402 27),(R (R Z2619 u52 52) u59 59),Z3791⟩,⟨⟨Z660,(R (R Z6950 u18 18) u82 82),Z660,Z660⟩,(R (R Z1655 u94 94) u128 128),(R Z2827 u56 56),Z4156⟩,⟨⟨Z813,(R (R (R (R Z7406 u18 18) u47 47) u82 82) u111 111),Z813,Z813⟩,(R u101 Z1937 101),(R u64 (R u30 Z3173 30) 64),Z4552⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z5116,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z1203,(R Z2325 u111 111),Z3579⟩,⟨⟨Z384,Z6736,Z384,Z384⟩,(R (R Z1496 u89 89) u94 94),(R u116 Z2685 116),Z3859⟩,⟨⟨(R u10 Z682 10),Z7024,(R u10 Z682 10),(R u10 Z682 10)⟩,(R Z1737 u38 38),(R u116 Z2892 116),Z4280⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R (R (R Z7507 u18 18) u47 47) u82 82) u111 111),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R (R u40 (R Z2032 u38 38) 40) u56 56),(R u64 Z3265 64),Z4616⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5174 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1239,Z2377,Z3663⟩,⟨⟨(R u10 Z472 10),(R (R (R (R Z6801 u18 18) u47 47) u82 82) u111 111),(R u10 Z472 10),(R u10 Z472 10)⟩,(R u30 Z1522 30),(R u37 Z2708 37),(R Z3988 u8 8)⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z7131,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,(R u40 Z1819 40),(R u57 Z2952 57),Z4388⟩,⟨⟨(R Z1014 u52 52),(R (R (R (R Z7559 u18 18) u47 47) u82 82) u111 111),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u10 Z2137 10),Z3341,Z4692⟩⟩,⟨⟨⟨Z191,(R Z5594 u56 56),Z191,Z191⟩,(R (R (R (R Z1358 u74 74) u82 82) u89 89) u94 94),Z2547,Z3735⟩,⟨⟨(R Z590 u44 44),Z6871,(R Z590 u44 44),(R Z590 u44 44)⟩,(R u91 Z1591 91),(R (R Z2777 u38 38) u56 56),Z4064⟩,⟨⟨(R Z775 u111 111),(R (R (R (R Z7315 u18 18) u47 47) u82 82) u111 111),(R Z775 u111 111),(R Z775 u111 111)⟩,(R u37 Z1879 37),(R u116 (R u108 Z3098 108) 116),Z4472⟩,⟨⟨(R u30 Z1115 30),Z7757,(R u30 Z1115 30),(R u30 Z1115 30)⟩,(R (R Z2222 u111 111) u123 123),Z3413,(R Z4836 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5020,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1180,(R u108 Z2273 108),Z3512⟩,⟨⟨(R Z322 u8 8),Z5787,(R Z322 u8 8),(R Z322 u8 8)⟩,(R u91 Z1422 91),(R u116 Z2627 116),Z3816⟩,⟨⟨(R Z670 u69 69),Z6973,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u37 (R u1 Z1666 1) 37),Z2839,Z4180⟩,⟨⟨Z818,(R (R Z7429 u47 47) u111 111),Z818,Z818⟩,(R u101 Z1941 101),Z3201,Z4568⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z5125,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R (R Z1225 u8 8) u56 56),Z2345,Z3613⟩,⟨⟨Z391,Z6746,Z391,Z391⟩,(R u30 Z1504 30),(R u116 Z2690 116),Z3864⟩,⟨⟨Z686,(R (R Z7054 u18 18) u82 82),Z686,Z686⟩,Z1762,(R u57 Z2926 57),Z4304⟩,⟨⟨(R u27 Z945 27),(R (R Z7525 u18 18) u82 82),(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),(R u64 Z3271 64),(R Z4636 u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5276,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1244,Z2381,Z3691⟩,⟨⟨(R u10 Z484 10),Z6820,(R u10 Z484 10),(R u10 Z484 10)⟩,(R u27 Z1558 27),(R u101 Z2732 101),(R Z4004 u8 8)⟩,⟨⟨Z729,Z7139,Z729,Z729⟩,(R (R Z1842 u44 44) u52 52),(R u121 Z2975 121),Z4412⟩,⟨⟨(R u116 Z1034 116),Z7649,(R u116 Z1034 116),(R u116 Z1034 116)⟩,Z2148,Z3359,(R Z4712 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5671,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u91 Z1379 91),(R u116 Z2568 116),Z3746⟩,⟨⟨Z608,Z6891,Z608,Z608⟩,(R u91 Z1598 91),Z2792,Z4088⟩,⟨⟨Z784,(R (R Z7338 u47 47) u111 111),Z784,Z784⟩,(R u101 Z1889 101),(R u57 Z3124 57),Z4504⟩,⟨⟨Z1137,Z7784,Z1137,Z1137⟩,(R u108 Z2254 108),Z3436,(R Z4863 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5069 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1187 85),(R u37 Z2285 37),Z3540⟩,⟨⟨(R Z347 u69 69),(R Z5869 u56 56),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u91 Z1426 91),(R u116 Z2677 116),Z3823⟩,⟨⟨(R u30 Z674 30),(R (R Z6996 u47 47) u111 111),(R u30 Z674 30),(R u30 Z674 30)⟩,(R u101 (R u65 Z1698 65) 101),Z2850,Z4220⟩,⟨⟨Z822,Z7458,Z822,Z822⟩,(R u40 (R u37 Z1962 37) 40),(R (R Z3210 u94 94) u128 128),Z4584⟩⟩,⟨⟨⟨Z88,Z5138,Z88,Z88⟩,Z1230,(R Z2354 u38 38),Z3635⟩,⟨⟨(R Z402 u104 104),Z6776,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u30 Z1508 30),(R u116 Z2695 116),Z3881⟩,⟨⟨(R u30 (R u10 Z690 10) 30),(R (R Z7085 u18 18) u82 82),(R u30 (R u10 Z690 10) 30),(R u30 (R u10 Z690 10) 30)⟩,Z1787,(R u121 Z2940 121),Z4328⟩,⟨⟨(R u91 Z971 91),(R (R Z7533 u18 18) u82 82),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2086,(R u64 Z3280 64),(R Z4660 u56 56)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5439 u56 56),(R Z163 u8 8),(R Z163 u8 8)⟩,Z1248,(R u64 (R u40 Z2455 40) 64),Z3703⟩,⟨⟨(R u91 Z544 91),Z6827,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u27 Z1565 27),(R u101 Z2740 101),(R Z4024 u8 8)⟩,⟨⟨Z753,(R (R Z7158 u47 47) u111 111),Z753,Z753⟩,(R u116 (R u108 Z1852 108) 116),(R u121 Z2979 121),Z4432⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z7657,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,Z2160,Z3376,Z4728⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z5716,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u91 Z1388 91),(R u116 Z2579 116),Z3763⟩,⟨⟨(R Z612 u74 74),(R (R Z6927 u47 47) u111 111),(R Z612 u74 74),(R Z612 u74 74)⟩,(R u30 Z1620 30),Z2800,(R Z4107 u56 56)⟩,⟨⟨(R Z801 u8 8),Z7385,(R Z801 u8 8),(R Z801 u8 8)⟩,(R u101 Z1894 101),(R u121 Z3138 121),Z4520⟩,⟨⟨Z1155,Z7794,Z1155,Z1155⟩,(R u108 Z2260 108),Z3446,(R Z4892 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5091,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1194,(R u101 Z2310 101),Z3572⟩,⟨⟨(R Z352 u69 69),(R (R Z6717 u18 18) u82 82),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1447,(R u116 Z2681 116),Z3835⟩,⟨⟨(R u10 Z678 10),(R (R Z7004 u47 47) u111 111),(R u10 Z678 10),(R u10 Z678 10)⟩,Z1726,Z2856,Z4244⟩,⟨⟨Z828,(R (R Z7481 u47 47) u111 111),Z828,Z828⟩,(R u101 Z1996 101),(R (R (R Z3258 u111 111) u123 123) u128 128),Z4600⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5146,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1235,Z2368,Z3644⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z6794 u18 18) u82 82),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R u30 Z1513 30),(R u116 Z2699 116),Z3891⟩,⟨⟨Z706,(R (R Z7092 u18 18) u82 82),Z706,Z706⟩,Z1814,(R u57 Z2948 57),Z4348⟩,⟨⟨Z995,(R (R (R (R Z7552 u18 18) u47 47) u82 82) u111 111),Z995,Z995⟩,Z2112,Z3317,Z4676⟩⟩,⟨⟨⟨Z184,(R Z5490 u56 56),Z184,Z184⟩,(R u30 (R u10 Z1319 10) 30),(R u57 Z2503 57),Z3719⟩,⟨⟨(R u91 Z557 91),Z6850,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1584 91),Z2753,(R Z4040 u8 8)⟩,⟨⟨Z764,(R (R Z7302 u47 47) u111 111),Z764,Z764⟩,(R u108 Z1859 108),Z2998,(R Z4456 u56 56)⟩,⟨⟨Z1095,(R (R Z7679 u47 47) u111 111),Z1095,Z1095⟩,(R (R Z2194 u44 44) u59 59),Z3384,(R Z4753 u8 8)⟩⟩,⟨⟨⟨Z289,(R Z5748 u56 56),Z289,Z289⟩,(R u27 Z1398 27),Z2594,Z3784⟩,⟨⟨Z640,Z6940,Z640,Z640⟩,(R u64 Z1626 64),Z2804,Z4120⟩,⟨⟨Z806,(R (R Z7399 u18 18) u82 82),Z806,Z806⟩,(R u101 Z1899 101),(R u121 Z3150 121),Z4536⟩,⟨Z1168,(R u108 Z2264 108),Z3470,(R (R Z4898 u8 8) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4917 u56 56),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u85 Z1176 85),(R u108 Z2269 108),Z3508⟩,⟨⟨(R Z298 u69 69),Z5772,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u27 Z1403 27),(R u116 Z2621 116),Z3792⟩,⟨⟨(R Z666 u69 69),(R (R Z6953 u18 18) u82 82),(R Z666 u69 69),(R Z666 u69 69)⟩,(R (R Z1656 u94 94) u128 128),(R Z2829 u56 56),Z4164⟩,⟨⟨Z815,(R (R Z7408 u18 18) u82 82),Z815,Z815⟩,(R u101 Z1938 101),(R u64 (R u30 Z3174 30) 64),Z4556⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5117,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1206,Z2329,Z3591⟩,⟨⟨Z385,Z6738,Z385,Z385⟩,(R u30 Z1501 30),(R u116 Z2686 116),Z3861⟩,⟨⟨(R u30 (R u10 Z683 10) 30),(R (R Z7028 u47 47) u111 111),(R u30 (R u10 Z683 10) 30),(R u30 (R u10 Z683 10) 30)⟩,Z1759,(R u116 Z2898 116),Z4288⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z7509 u18 18) u82 82),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u40 (R (R Z2033 u8 8) u38 38) 40),(R u64 Z3267 64),Z4620⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5175,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1241,Z2378,Z3668⟩,⟨⟨(R u10 Z475 10),(R (R Z6803 u18 18) u82 82),(R u10 Z475 10),(R u10 Z475 10)⟩,(R u30 Z1523 30),(R u37 Z2712 37),(R Z3992 u8 8)⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R (R Z7132 u47 47) u111 111),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,Z1822,(R u57 Z2954 57),Z4396⟩,⟨⟨(R u116 Z1022 116),(R (R Z7564 u18 18) u82 82),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R Z2138 u44 44),Z3351,(R Z4696 u56 56)⟩⟩,⟨⟨⟨Z192,(R Z5604 u56 56),Z192,Z192⟩,(R u27 Z1365 27),Z2558,Z3742⟩,⟨⟨Z596,Z6872,Z596,Z596⟩,(R u91 Z1592 91),(R (R Z2779 u38 38) u56 56),Z4072⟩,⟨⟨Z777,(R (R Z7317 u18 18) u82 82),Z777,Z777⟩,(R u37 Z1880 37),Z3105,Z4476⟩,⟨⟨(R u85 Z1124 85),(R (R Z7760 u47 47) u111 111),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u108 Z2250 108),Z3417,(R (R Z4845 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5025 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1183,(R u108 Z2274 108),Z3515⟩,⟨⟨(R Z323 u8 8),(R Z5847 u56 56),(R Z323 u8 8),(R Z323 u8 8)⟩,(R u91 Z1423 91),(R Z2646 u123 123),Z3817⟩,⟨⟨Z671,(R (R Z6977 u47 47) u111 111),Z671,Z671⟩,(R u37 (R u1 Z1672 1) 37),Z2840,Z4184⟩,⟨⟨Z819,(R (R Z7448 u47 47) u111 111),Z819,Z819⟩,Z1958,(R (R Z3206 u94 94) u128 128),Z4572⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5127,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1226 u8 8) u56 56),(R Z2350 u38 38),Z3620⟩,⟨⟨Z393,(R (R Z6765 u18 18) u82 82),Z393,Z393⟩,(R u30 Z1505 30),(R u116 Z2691 116),Z3866⟩,⟨⟨(R u30 Z687 30),Z7058,(R u30 Z687 30),(R u30 Z687 30)⟩,Z1763,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4308⟩,⟨⟨(R u27 Z951 27),(R (R (R (R Z7526 u18 18) u47 47) u82 82) u111 111),(R u27 Z951 27),(R u27 Z951 27)⟩,(R u57 Z2067 57),(R u64 Z3274 64),Z4644⟩⟩,⟨⟨⟨Z141,Z5381,Z141,Z141⟩,Z1245,Z2435,Z3692⟩,⟨⟨(R u27 Z518 27),Z6823,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u27 Z1559 27),(R u101 Z2734 101),(R Z4008 u8 8)⟩,⟨⟨Z735,(R (R Z7140 u47 47) u111 111),Z735,Z735⟩,(R u108 Z1846 108),(R u121 Z2976 121),Z4416⟩,⟨⟨(R u116 Z1035 116),Z7650,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u108 Z2154 108),Z3372,(R Z4716 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5689 u56 56),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u91 Z1380 91),(R u116 Z2570 116),Z3747⟩,⟨⟨(R u108 Z609 108),Z6892,(R u108 Z609 108),(R u108 Z609 108)⟩,Z1606,Z2794,Z4096⟩,⟨⟨Z789,(R (R Z7357 u47 47) u111 111),Z789,Z789⟩,(R u101 Z1890 101),(R u121 Z3132 121),Z4508⟩,⟨⟨(R (R Z1147 u82 82) u94 94),Z7785,(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,(R u108 Z2255 108),Z3441,(R (R Z4864 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5078,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1189 85),(R u37 Z2294 37),Z3546⟩,⟨⟨(R Z348 u69 69),(R Z5870 u56 56),(R Z348 u69 69),(R Z348 u69 69)⟩,(R u91 Z1427 91),(R u116 Z2678 116),Z3824⟩,⟨⟨Z675,Z6998,Z675,Z675⟩,(R u101 (R u65 Z1703 65) 101),Z2853,Z4228⟩,⟨⟨Z823,(R (R Z7474 u47 47) u111 111),Z823,Z823⟩,(R u37 Z1970 37),Z3211,Z4588⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5139,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1231,(R Z2355 u38 38),Z3637⟩,⟨⟨(R Z403 u104 104),(R (R Z6779 u18 18) u82 82),(R Z403 u104 104),(R Z403 u104 104)⟩,(R u30 Z1510 30),(R u116 Z2696 116),Z3882⟩,⟨⟨(R u30 Z691 30),(R (R Z7086 u18 18) u82 82),(R u30 Z691 30),(R u30 Z691 30)⟩,Z1788,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4332⟩,⟨⟨(R u91 Z980 91),(R (R (R (R Z7534 u18 18) u47 47) u82 82) u111 111),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u121 Z2093 121),(R u64 Z3283 64),Z4664⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5443,(R Z164 u8 8),(R Z164 u8 8)⟩,Z1250,(R u108 Z2474 108),Z3708⟩,⟨⟨(R u91 Z546 91),Z6842,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u27 Z1570 27),(R u101 (R u85 Z2742 85) 101),(R Z4028 u8 8)⟩,⟨⟨Z755,(R (R Z7164 u47 47) u111 111),Z755,Z755⟩,(R u108 Z1853 108),(R u121 Z2980 121),Z4436⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z7658,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R Z2168 u74 74),Z3378,Z4732⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z5734 u56 56),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u116 Z2581 116),Z3775⟩,⟨⟨Z618,(R (R Z6932 u18 18) u82 82),Z618,Z618⟩,(R u64 (R u30 Z1621 30) 64),Z2801,(R Z4108 u56 56)⟩,⟨⟨(R Z802 u8 8),(R (R Z7389 u47 47) u111 111),(R Z802 u8 8),(R Z802 u8 8)⟩,(R u101 Z1895 101),(R u121 Z3142 121),Z4524⟩,⟨⟨Z1156,(R (R Z7834 u47 47) u111 111),Z1156,Z1156⟩,(R u108 Z2261 108),Z3447,(R (R Z4894 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5098 u56 56),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1199,(R u101 Z2311 101),Z3574⟩,⟨⟨Z380,Z6725,Z380,Z380⟩,(R (R Z1473 u21 21) u25 25),(R u116 Z2682 116),Z3839⟩,⟨⟨(R u30 Z679 30),Z7006,(R u30 Z679 30),(R u30 Z679 30)⟩,(R Z1734 u38 38),Z2857,Z4248⟩,⟨⟨Z829,(R (R Z7502 u18 18) u82 82),Z829,Z829⟩,(R u101 Z1997 101),(R (R Z3259 u123 123) u128 128),Z4604⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5150,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1236,Z2371,Z3645⟩,⟨⟨(R u65 Z450 65),(R (R Z6796 u18 18) u82 82),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u30 Z1514 30),Z2700,(R Z3976 u8 8)⟩,⟨⟨Z712,(R (R Z7093 u18 18) u82 82),Z712,Z712⟩,Z1815,(R u57 Z2949 57),Z4364⟩,⟨⟨Z1006,(R (R Z7554 u18 18) u82 82),Z1006,Z1006⟩,Z2117,Z3319,(R Z4680 u56 56)⟩⟩,⟨⟨⟨Z186,(R Z5504 u56 56),Z186,Z186⟩,(R (R (R (R Z1354 u74 74) u82 82) u89 89) u94 94),(R u121 Z2516 121),Z3721⟩,⟨⟨Z565,(R (R Z6851 u47 47) u111 111),Z565,Z565⟩,(R u91 Z1585 91),Z2771,(R Z4044 u8 8)⟩,⟨⟨(R Z772 u111 111),Z7304,(R Z772 u111 111),(R Z772 u111 111)⟩,(R u116 Z1860 116),Z3052,Z4460⟩,⟨⟨(R u30 Z1109 30),(R (R Z7680 u47 47) u111 111),(R u30 Z1109 30),(R u30 Z1109 30)⟩,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3386,(R Z4761 u8 8)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z5749 u56 56),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u27 Z1399 27),(R (R Z2615 u52 52) u59 59),Z3786⟩,⟨⟨Z642,(R (R Z6941 u47 47) u111 111),Z642,Z642⟩,Z1640,Z2805,Z4140⟩,⟨⟨Z809,(R (R Z7401 u18 18) u82 82),Z809,Z809⟩,(R u101 Z1901 101),Z3155,(R Z4540 u56 56)⟩,⟨(R Z1169 u21 21),(R u108 Z2265 108),Z3472,(R (R Z4899 u8 8) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4948 u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1177 85),(R u108 Z2271 108),Z3509⟩,⟨⟨Z300,Z5773,Z300,Z300⟩,(R u27 Z1404 27),(R u116 Z2623 116),Z3810⟩,⟨⟨(R Z668 u69 69),(R (R (R (R Z6954 u18 18) u47 47) u82 82) u111 111),(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1657 u128 128),(R Z2830 u56 56),Z4168⟩,⟨⟨Z816,(R (R Z7409 u18 18) u82 82),Z816,Z816⟩,(R u101 Z1939 101),(R u30 Z3178 30),Z4560⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z5123 u56 56),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,Z1212,Z2332,Z3599⟩,⟨⟨Z387,(R (R Z6743 u47 47) u111 111),Z387,Z387⟩,(R u30 Z1502 30),(R u116 Z2687 116),Z3862⟩,⟨⟨(R u10 Z684 10),(R (R Z7029 u47 47) u111 111),(R u10 Z684 10),(R u10 Z684 10)⟩,Z1760,(R (R Z2909 u104 104) u128 128),Z4292⟩,⟨⟨Z936,(R (R Z7510 u18 18) u82 82),Z936,Z936⟩,(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),(R u64 Z3268 64),Z4624⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5187 u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1242,Z2379,Z3689⟩,⟨⟨(R u10 Z478 10),(R (R Z6804 u18 18) u82 82),(R u10 Z478 10),(R u10 Z478 10)⟩,(R u30 Z1526 30),(R u37 Z2714 37),(R Z3996 u8 8)⟩,⟨⟨Z724,Z7134,Z724,Z724⟩,(R u40 Z1825 40),(R u121 Z2973 121),Z4400⟩,⟨⟨(R u116 Z1025 116),Z7646,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u108 Z2144 108),Z3352,Z4700⟩⟩,⟨⟨⟨Z193,Z5616,Z193,Z193⟩,(R u27 Z1374 27),(R (R Z2563 u18 18) u52 52),Z3743⟩,⟨⟨(R u108 Z598 108),(R (R Z6875 u47 47) u111 111),(R u108 Z598 108),(R u108 Z598 108)⟩,(R u91 Z1596 91),Z2781,Z4080⟩,⟨⟨Z778,(R (R Z7318 u18 18) u82 82),Z778,Z778⟩,(R u37 Z1885 37),(R u57 Z3111 57),Z4488⟩,⟨⟨(R u85 Z1125 85),(R (R Z7761 u47 47) u111 111),(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u108 Z2252 108),Z3420,(R Z4849 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5038 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1184,(R u108 Z2275 108),Z3536⟩,⟨⟨(R Z324 u8 8),(R Z5848 u56 56),(R Z324 u8 8),(R Z324 u8 8)⟩,(R u91 Z1424 91),(R u116 Z2674 116),Z3818⟩,⟨⟨(R u10 Z672 10),Z6992,(R u10 Z672 10),(R u10 Z672 10)⟩,(R u37 (R u1 Z1677 1) 37),Z2841,Z4188⟩,⟨⟨Z820,Z7455,Z820,Z820⟩,(R u40 (R u37 Z1959 37) 40),(R (R Z3207 u94 94) u128 128),(R Z4576 u56 56)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5134 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1227 u8 8) u56 56),(R Z2351 u38 38),Z3632⟩,⟨⟨Z396,Z6767,Z396,Z396⟩,(R u30 Z1506 30),(R u116 Z2692 116),Z3868⟩,⟨⟨(R u30 (R u10 Z688 10) 30),Z7080,(R u30 (R u10 Z688 10) 30),(R u30 (R u10 Z688 10) 30)⟩,Z1765,(R u121 Z2931 121),Z4320⟩,⟨⟨(R u27 Z954 27),(R (R Z7528 u18 18) u82 82),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u57 Z2070 57),(R u64 Z3276 64),Z4652⟩⟩,⟨⟨⟨Z161,Z5431,Z161,Z161⟩,Z1246,(R u64 (R u40 Z2449 40) 64),Z3694⟩,⟨⟨(R u27 Z522 27),(R (R Z6824 u47 47) u111 111),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u27 Z1560 27),(R u101 (R u85 Z2736 85) 101),(R Z4012 u8 8)⟩,⟨⟨(R Z747 u47 47),Z7142,(R Z747 u47 47),(R Z747 u47 47)⟩,(R u116 Z1847 116),(R u121 Z2977 121),Z4424⟩,⟨⟨(R Z1036 u82 82),Z7654,(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R u108 Z2155 108),Z3373,(R Z4720 u56 56)⟩⟩,⟨⟨⟨Z247,(R Z5713 u56 56),Z247,Z247⟩,(R u91 Z1381 91),Z2573,Z3749⟩,⟨⟨(R u108 Z610 108),(R (R Z6896 u47 47) u111 111),(R u108 Z610 108),(R u108 Z610 108)⟩,(R u30 Z1609 30),Z2795,Z4100⟩,⟨⟨Z796,Z7368,Z796,Z796⟩,(R u101 Z1891 101),(R u121 Z3136 121),Z4512⟩,⟨⟨Z1148,(R (R Z7788 u47 47) u111 111),Z1148,Z1148⟩,(R u108 Z2256 108),Z3443,(R Z4867 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5089,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1190 85),(R Z2299 u47 47),Z3550⟩,⟨⟨(R Z349 u69 69),(R Z5871 u56 56),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u91 Z1428 91),(R u116 Z2679 116),Z3825⟩,⟨⟨(R u10 Z676 10),Z6999,(R u10 Z676 10),(R u10 Z676 10)⟩,(R u101 (R u65 Z1704 65) 101),Z2854,Z4232⟩,⟨⟨Z825,Z7476,Z825,Z825⟩,(R u37 Z1971 37),(R u64 Z3220 64),Z4592⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5142,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1232,Z2359,Z3641⟩,⟨⟨(R Z404 u104 104),(R (R Z6788 u47 47) u111 111),(R Z404 u104 104),(R Z404 u104 104)⟩,(R u30 Z1511 30),(R u116 Z2697 116),Z3883⟩,⟨⟨Z699,(R (R Z7089 u18 18) u82 82),Z699,Z699⟩,Z1812,Z2946,Z4336⟩,⟨⟨Z985,(R (R Z7536 u18 18) u82 82),Z985,Z985⟩,(R u121 Z2096 121),(R u64 (R Z3286 u56 56) 64),Z4668⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z5450 u56 56),(R Z166 u8 8),(R Z166 u8 8)⟩,Z1252,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3716⟩,⟨⟨(R u91 Z548 91),(R (R Z6843 u47 47) u111 111),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u27 Z1571 27),(R u101 (R u85 Z2745 85) 101),(R Z4032 u8 8)⟩,⟨⟨Z758,(R (R Z7165 u47 47) u111 111),Z758,Z758⟩,(R u116 Z1854 116),(R u121 Z2981 121),Z4444⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R (R Z7673 u47 47) u111 111),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,Z2170,Z3380,(R Z4741 u8 8)⟩⟩,⟨⟨⟨(R Z272 u38 38),Z5736,(R Z272 u38 38),(R Z272 u38 38)⟩,(R u27 Z1396 27),Z2584,Z3776⟩,⟨⟨Z621,Z6936,Z621,Z621⟩,(R u64 (R u30 Z1622 30) 64),Z2802,Z4112⟩,⟨⟨(R Z803 u8 8),(R (R Z7390 u47 47) u111 111),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u101 Z1896 101),(R u121 Z3143 121),Z4528⟩,⟨⟨Z1158,(R (R Z7835 u47 47) u111 111),Z1158,Z1158⟩,(R u108 Z2262 108),Z3463,(R Z4895 u8 8)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5105,Z35,Z35⟩,Z1201,(R u101 Z2320 101),Z3575⟩,⟨⟨Z381,(R (R Z6726 u47 47) u111 111),Z381,Z381⟩,(R u85 Z1487 85),(R u116 Z2683 116),Z3854⟩,⟨⟨Z680,Z7007,Z680,Z680⟩,(R Z1735 u38 38),Z2858,Z4272⟩,⟨⟨Z830,(R (R Z7503 u18 18) u82 82),Z830,Z830⟩,(R u101 Z2000 101),(R (R (R Z3260 u111 111) u123 123) u128 128),(R Z4608 u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5156,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1237,Z2374,Z3658⟩,⟨⟨(R u10 Z463 10),(R (R Z6797 u18 18) u82 82),(R u10 Z463 10),(R u10 Z463 10)⟩,(R u30 Z1517 30),(R u37 Z2703 37),(R Z3980 u8 8)⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z7109,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,Z1817,(R u57 Z2950 57),Z4380⟩,⟨⟨(R (R Z1011 u18 18) u52 52),(R (R Z7555 u18 18) u82 82),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,(R u10 Z2126 10),Z3321,Z4684⟩⟩,⟨⟨⟨Z189,Z5550,Z189,Z189⟩,(R (R (R Z1356 u74 74) u89 89) u94 94),Z2537,Z3722⟩,⟨⟨(R u10 Z567 10),Z6854,(R u10 Z567 10),(R u10 Z567 10)⟩,(R u91 Z1586 91),(R (R Z2774 u38 38) u56 56),(R Z4048 u8 8)⟩,⟨⟨(R Z773 u111 111),(R (R Z7308 u18 18) u82 82),(R Z773 u111 111),(R Z773 u111 111)⟩,(R u116 (R u108 Z1864 108) 116),(R (R (R Z3076 u44 44) u52 52) u59 59),Z4464⟩,⟨⟨(R u30 Z1110 30),(R (R Z7736 u47 47) u111 111),(R u30 Z1110 30),(R u30 Z1110 30)⟩,(R u108 Z2198 108),Z3388,(R (R Z4809 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5760,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u27 Z1400 27),(R (R Z2616 u52 52) u59 59),Z3787⟩,⟨⟨Z643,(R (R Z6947 u18 18) u82 82),Z643,Z643⟩,Z1649,Z2806,Z4148⟩,⟨⟨Z811,(R (R Z7402 u18 18) u82 82),Z811,Z811⟩,(R u101 (R Z1904 u69 69) 101),Z3158,Z4544⟩,⟨(R Z1170 u21 21),(R u108 Z2266 108),Z3475,(R Z4901 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4981,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u85 Z1178 85),(R u108 Z2272 108),Z3510⟩,⟨⟨(R Z321 u8 8),(R Z5785 u56 56),(R Z321 u8 8),(R Z321 u8 8)⟩,(R u91 Z1421 91),(R u116 Z2626 116),Z3811⟩,⟨⟨(R Z669 u69 69),(R (R Z6956 u18 18) u82 82),(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R Z1658 u94 94) u128 128),Z2837,(R Z4176 u56 56)⟩,⟨⟨Z817,Z7425,Z817,Z817⟩,(R u101 Z1940 101),Z3192,Z4564⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5124,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1224 u8 8) u56 56),Z2341,Z3603⟩,⟨⟨Z390,Z6745,Z390,Z390⟩,(R u30 Z1503 30),(R u116 Z2688 116),Z3863⟩,⟨⟨(R u30 Z685 30),Z7034,(R u30 Z685 30),(R u30 Z685 30)⟩,Z1761,(R u57 Z2916 57),(R Z4300 u56 56)⟩,⟨⟨(R u27 Z941 27),(R (R Z7522 u18 18) u82 82),(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R u64 Z3270 64),Z4628⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5189 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1243,Z2380,Z3690⟩,⟨⟨(R u10 Z481 10),Z6819,(R u10 Z481 10),(R u10 Z481 10)⟩,(R u27 Z1554 27),(R u101 Z2729 101),(R Z4000 u8 8)⟩,⟨⟨Z726,Z7135,Z726,Z726⟩,(R u40 Z1831 40),(R u121 Z2974 121),(R Z4408 u56 56)⟩,⟨⟨(R u116 Z1033 116),(R (R Z7647 u47 47) u111 111),(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u108 Z2145 108),Z3353,Z4704⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5634 u56 56),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z2565 u18 18) u52 52),Z3745⟩,⟨⟨(R u108 Z600 108),(R (R Z6876 u47 47) u111 111),(R u108 Z600 108),(R u108 Z600 108)⟩,(R u91 Z1597 91),Z2790,Z4084⟩,⟨⟨Z783,Z7333,Z783,Z783⟩,(R (R u37 Z1888 37) u38 38),(R u57 Z3117 57),(R Z4500 u56 56)⟩,⟨⟨(R u85 Z1131 85),(R (R Z7782 u47 47) u111 111),(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R u108 Z2253 108),Z3432,(R (R Z4855 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5051 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1186 85),Z2276,Z3539⟩,⟨⟨Z335,(R Z5849 u56 56),Z335,Z335⟩,(R u91 Z1425 91),(R u116 Z2675 116),Z3820⟩,⟨⟨Z673,Z6995,Z673,Z673⟩,(R u101 (R u65 Z1692 65) 101),Z2842,Z4212⟩,⟨⟨Z821,(R (R Z7456 u47 47) u111 111),Z821,Z821⟩,(R u40 (R u37 Z1961 37) 40),(R (R Z3208 u94 94) u128 128),Z4580⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5136,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1229,(R Z2353 u38 38),Z3633⟩,⟨⟨(R Z401 u104 104),(R (R Z6774 u47 47) u111 111),(R Z401 u104 104),(R Z401 u104 104)⟩,(R u30 Z1507 30),(R u116 Z2694 116),Z3875⟩,⟨⟨(R u10 Z689 10),(R (R Z7083 u18 18) u82 82),(R u10 Z689 10),(R u10 Z689 10)⟩,Z1773,(R u121 Z2932 121),Z4324⟩,⟨⟨(R u91 Z967 91),(R (R Z7529 u18 18) u82 82),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u57 Z2076 57),(R u64 Z3277 64),Z4656⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5432,(R Z162 u8 8),(R Z162 u8 8)⟩,Z1247,(R u40 Z2450 40),Z3696⟩,⟨⟨(R u27 Z531 27),Z6826,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u27 Z1564 27),(R u101 Z2738 101),(R Z4016 u8 8)⟩,⟨⟨Z752,Z7143,Z752,Z752⟩,Z1848,(R u121 Z2978 121),Z4428⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R (R Z7655 u47 47) u111 111),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u108 Z2157 108),Z3375,Z4724⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z5714,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R u91 Z1387 91),(R u116 Z2578 116),Z3756⟩,⟨⟨(R u108 Z611 108),(R (R Z6918 u18 18) u82 82),(R u108 Z611 108),(R u108 Z611 108)⟩,(R u30 Z1618 30),Z2797,(R Z4105 u56 56)⟩,⟨⟨(R Z799 u8 8),(R (R Z7383 u47 47) u111 111),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u101 Z1892 101),(R u121 Z3137 121),Z4516⟩,⟨⟨Z1154,(R (R Z7789 u47 47) u111 111),Z1154,Z1154⟩,(R u108 Z2259 108),Z3445,(R (R Z4885 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5090,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1193,(R u101 Z2307 101),Z3551⟩,⟨⟨(R Z350 u69 69),Z6716,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1446,(R u116 Z2680 116),Z3830⟩,⟨⟨(R u30 (R u10 Z677 10) 30),Z7003,(R u30 (R u10 Z677 10) 30),(R u30 (R u10 Z677 10) 30)⟩,Z1712,Z2855,(R Z4240 u56 56)⟩,⟨⟨Z826,(R (R Z7480 u47 47) u111 111),Z826,Z826⟩,(R u37 Z1974 37),(R (R Z3237 u47 47) u59 59),Z4596⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5144 u56 56),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1233,Z2367,Z3642⟩,⟨⟨(R Z405 u104 104),Z6790,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u30 Z1512 30),(R u116 Z2698 116),Z3884⟩,⟨⟨Z701,(R (R (R (R Z7090 u18 18) u47 47) u82 82) u111 111),Z701,Z701⟩,Z1813,(R u57 Z2947 57),Z4344⟩,⟨⟨Z989,(R (R Z7537 u18 18) u82 82),Z989,Z989⟩,(R u121 Z2102 121),(R u64 (R Z3288 u56 56) 64),Z4672⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z5460 u56 56),(R Z167 u8 8),(R Z167 u8 8)⟩,Z1253,(R u57 Z2490 57),Z3718⟩,⟨⟨(R u91 Z550 91),Z6846,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1580 91),(R u101 (R u85 Z2746 85) 101),(R (R Z4036 u8 8) u56 56)⟩,⟨⟨Z761,Z7297,Z761,Z761⟩,(R u116 (R u108 Z1858 108) 116),(R u121 Z2982 121),Z4448⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z7675,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3382,(R Z4749 u8 8)⟩⟩,⟨⟨⟨Z287,(R Z5747 u56 56),Z287,Z287⟩,(R u27 Z1397 27),(R Z2592 u82 82),Z3780⟩,⟨⟨Z624,Z6937,Z624,Z624⟩,(R u64 Z1624 64),Z2803,Z4116⟩,⟨⟨Z805,Z7395,Z805,Z805⟩,(R u101 Z1898 101),(R u121 Z3144 121),Z4532⟩,⟨⟨Z1167,(R (R Z7846 u47 47) u111 111),Z1167,Z1167⟩,(R u108 Z2263 108),Z3469,(R Z4896 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5115,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1202,(R u101 Z2322 101),Z3578⟩,⟨⟨Z382,(R (R Z6734 u18 18) u82 82),Z382,Z382⟩,(R u85 Z1493 85),(R u116 Z2684 116),Z3858⟩,⟨⟨(R u30 Z681 30),(R (R Z7022 u47 47) u111 111),(R u30 Z681 30),(R u30 Z681 30)⟩,Z1736,(R u116 Z2886 116),Z4276⟩,⟨⟨(R (R (R Z852 u18 18) u21 21) u25 25),(R (R Z7506 u18 18) u82 82),(R (R (R Z852 u18 18) u21 21) u25 25),(R (R (R Z852 u18 18) u21 21) u25 25)⟩,(R (R Z2009 u104 104) u111 111),(R (R (R Z3262 u111 111) u123 123) u128 128),Z4612⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5172,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1238,Z2376,Z3661⟩,⟨⟨(R u10 Z471 10),(R (R Z6800 u18 18) u82 82),(R u10 Z471 10),(R u10 Z471 10)⟩,(R u30 Z1520 30),(R u37 Z2706 37),(R Z3984 u8 8)⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R Z7113 u47 47) u111 111),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,Z1818,(R u57 Z2951 57),Z4384⟩,⟨⟨(R (R Z1013 u18 18) u52 52),(R (R (R (R Z7558 u18 18) u47 47) u82 82) u111 111),(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,(R u10 Z2135 10),Z3322,Z4688⟩⟩,⟨⟨⟨Z190,Z5587,Z190,Z190⟩,(R (R (R Z1357 u74 74) u82 82) u89 89),Z2541,Z3724⟩,⟨⟨(R u10 Z576 10),(R (R Z6869 u47 47) u111 111),(R u10 Z576 10),(R u10 Z576 10)⟩,(R u91 Z1590 91),(R (R Z2776 u38 38) u56 56),Z4052⟩,⟨⟨(R Z774 u111 111),(R (R Z7310 u18 18) u82 82),(R Z774 u111 111),(R Z774 u111 111)⟩,(R u37 Z1878 37),(R u116 (R u108 Z3092 108) 116),Z4468⟩,⟨⟨Z1111,(R (R Z7754 u47 47) u111 111),Z1111,Z1111⟩,(R u108 Z2205 108),Z3390,(R (R Z4834 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5767,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u27 Z1401 27),(R (R Z2618 u52 52) u59 59),Z3789⟩,⟨⟨Z647,(R (R Z6949 u18 18) u82 82),Z647,Z647⟩,(R (R Z1654 u94 94) u128 128),Z2824,Z4152⟩,⟨⟨Z812,(R (R Z7405 u18 18) u82 82),Z812,Z812⟩,(R u101 Z1936 101),(R u64 Z3172 64),Z4548⟩,⟨Z1173,(R u108 Z2267 108),Z3483,Z4911⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19046 ok19046)
