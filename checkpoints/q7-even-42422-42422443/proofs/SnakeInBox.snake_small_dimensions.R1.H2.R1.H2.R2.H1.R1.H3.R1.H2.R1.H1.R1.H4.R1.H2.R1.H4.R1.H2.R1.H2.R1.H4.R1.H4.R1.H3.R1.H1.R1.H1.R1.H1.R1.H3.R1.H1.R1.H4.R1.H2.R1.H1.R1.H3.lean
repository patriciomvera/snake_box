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
private def s20780 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150539907251877609496) (lf 57349) (lf 57349)) (node (lf 134153036562613) (lf 122055186694156) (lf 134153036562613) (lf 134153036562613)) (lf 69825498701855) (lf 140203773386943)) (node (node (lf 122891) (lf 954873083440300072) (lf 122891) (lf 122891)) (node (lf 4228341791) (lf 8707745986390446866446) (lf 4228341791) (lf 4228341791)) (lf 130307497435301) (lf 3424565)) (node (node (lf 12684861595) (lf 1144030867007455316) (lf 12684861595) (lf 12684861595)) (node (lf 1044945627757707400) (lf 127557308317776) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 68726792478821) (lf 3375481)) (node (node (lf 8412490009117514285188) (lf 107761266884616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1098999269653364932) (lf 127557308317776) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8389566565) (lf 107215270019136))) (node (node (node (lf 1335435) (lf 810742501396086812) (lf 1335435) (lf 1335435)) (node (lf 4362543145) (lf 8191291194421656813580) (lf 4362543145) (lf 4362543145)) (lf 9371950412022486253726) (lf 16712081633)) (node (node (lf 11745222791) (lf 9150593959243499175976) (lf 11745222791) (lf 11745222791)) (node (lf 4362592317) (lf 90170288537626) (lf 4362592317) (lf 4362592317)) (lf 128108608413863) (lf 3178821)) (node (node (lf 14966579355) (lf 138554572865660) (lf 14966579355) (lf 14966579355)) (node (lf 1794187) (lf 8707601877799440515098) (lf 1794187) (lf 1794187)) (lf 1135037413930598572) (lf 3539327)) (node (node (lf 31338833158153) (lf 8707754990291166740488) (lf 31338833158153) (lf 31338833158153)) (node (lf 6510272597) (lf 8117459212916736180292) (lf 6510272597) (lf 6510272597)) (lf 16712114409) (lf 131954281373760))) (node (node (node (lf 13221601413) (lf 1080966175619760156) (lf 13221601413) (lf 13221601413)) (node (lf 138001528610971) (lf 114358739402766) (lf 138001528610971) (lf 138001528610971)) (lf 6913040483) (lf 3211529)) (node (node (lf 14429659287) (lf 109964049088576) (lf 14429659287) (lf 14429659287)) (node (lf 125908377215173) (lf 130852890460196) (lf 125908377215173) (lf 125908377215173)) (lf 1621361843598295080) (lf 3293521)) (node (node (lf 1581213) (lf 7305541231908302716936) (lf 1581213) (lf 1581213)) (node (lf 14966972615) (lf 7231970443788607258660) (lf 14966972615) (lf 14966972615)) (lf 140203773452495) (lf 837755301926486044)) (node (node (lf 1044936279962452104) (lf 8117206980551277395980) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14832853203) (lf 8781587036667273412678) (lf 14832853203) (lf 14832853203)) (lf 9372081034554964132026) (lf 1008922877850550356))) (node (node (node (lf 11208351879) (lf 1080989265364287516) (lf 11208351879) (lf 11208351879)) (node (lf 11658900736126696718364) (lf 8560027918612425900046) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 64328745918533) (lf 3162395)) (node (node (lf 85232590957989897410068490) (lf 131954818531374) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7896134315035445444742) (lf 129754989428796) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9150666052579048063144) (lf 3309929)) (node (node (lf 95119098552483) (lf 114358336749576) (lf 95119098552483) (lf 95119098552483)) (node (lf 16174948553) (lf 108864268189756) (lf 16174948553) (lf 16174948553)) (lf 132507057856721) (lf 1135014318951071772)) (node (node (lf 131404458745999) (lf 130851279847436) (lf 131404458745999) (lf 131404458745999)) (node (lf 12839366271999406669852) (lf 8560289170271767347292) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 16980484285) (lf 136355549569144)))) (node (node (node (node (lf 90119) (lf 900806797361922076) (lf 90119) (lf 90119)) (node (lf 516119) (lf 7305757406889440149516) (lf 516119) (lf 516119)) (lf 105784551419033653416149022) (lf 17114833121)) (node (node (lf 1269899) (lf 1117002670025932840) (lf 1269899) (lf 1269899)) (node (lf 12953575611) (lf 8191246159524894654478) (lf 12953575611) (lf 12953575611)) (lf 9003056068993060733092) (lf 3424567)) (node (node (lf 14832345229) (lf 1144031966519083094) (lf 14832345229) (lf 14832345229)) (node (lf 745551) (lf 127558113624156) (lf 745551) (lf 745551)) (lf 200119438647396) (lf 3539321)) (node (node (lf 6912548903) (lf 127552476479496) (lf 6912548903) (lf 6912548903)) (node (lf 134155184283844) (lf 127558113624156) (lf 134155184283844) (lf 134155184283844)) (lf 16980582645) (lf 16107724972))) (node (node (node (lf 1597603) (lf 954857689472204828) (lf 1597603) (lf 1597603)) (node (lf 12953526453) (lf 8560280119092047478796) (lf 12953526453) (lf 12953526453)) (lf 6510338129) (lf 1144052860462170336)) (node (node (lf 1171593) (lf 1117024660258488360) (lf 1171593) (lf 1171593)) (node (lf 1581241) (lf 108861986488346) (lf 1581241) (lf 1581241)) (lf 1071984270166999238) (lf 3342661)) (node (node (lf 14966579343) (lf 8265105231896812109908) (lf 14966579343) (lf 14966579343)) (node (lf 6376005711) (lf 8191237158922709663770) (lf 6376005711) (lf 6376005711)) (lf 69826438291503) (lf 954846693215076376)) (node (node (lf 92919941079177) (lf 8560226073697495678984) (lf 92919941079177) (lf 92919941079177)) (node (lf 6510272537) (lf 8560226106682844512324) (lf 6510272537) (lf 6510272537)) (lf 8523849851) (lf 123158725681248))) (node (node (node (lf 1006706695) (lf 9298023790048298139676) (lf 1006706695) (lf 1006706695)) (node (lf 137451571470490) (lf 129751902421006) (lf 137451571470490) (lf 137451571470490)) (lf 15369789603) (lf 3195149)) (node (node (lf 14429642887) (lf 117661167353942) (lf 14429642887) (lf 14429642887)) (node (lf 1026930679425286276) (lf 1704016) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 132506789404841) (lf 3277149)) (node (node (lf 1843393) (lf 8707493781512778776584) (lf 1843393) (lf 1843393)) (node (lf 14966972559) (lf 8781532974780047196196) (lf 14966972559) (lf 14966972559)) (lf 9372026984762366017710) (lf 109964250284060)) (node (node (lf 130304812884109) (lf 8781289767206029213708) (lf 130304812884109) (lf 130304812884109)) (node (lf 16846151899) (lf 8560289158177139441734) (lf 16846151899) (lf 16846151899)) (lf 14020088513050675347548) (lf 1117009268907638868))) (node (node (node (lf 1122313) (lf 1080956280149180446) (lf 1122313) (lf 1122313)) (node (lf 139100906021037) (lf 108861181181966) (lf 139100906021037) (lf 139100906021037)) (lf 128108474425541) (lf 3490079)) (node (node (lf 6862900449933387776138) (lf 131954818580532) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 114912455614661) (lf 120959433146436) (lf 114912455614661) (lf 114912455614661)) (lf 7449976939) (lf 3260781)) (node (node (lf 125906229436579) (lf 129751499767816) (lf 125906229436579) (lf 125906229436579)) (node (lf 14698586323) (lf 114362363281476) (lf 14698586323) (lf 14698586323)) (lf 1666398940121808978) (lf 107213927809064)) (node (node (lf 130854635823246) (lf 90169349013516) (lf 130854635823246) (lf 130854635823246)) (node (lf 139103053766869) (lf 8707908159957497610334) (lf 139103053766869) (lf 139103053766869)) (lf 139104127525053) (lf 774711505085333528)))) (node (node (node (node (lf 1106053) (lf 9371657643955939688476) (lf 1106053) (lf 1106053)) (node (lf 1515671) (lf 8781532961585907662860) (lf 1515671) (lf 1515671)) (lf 140202699612375) (lf 17114800321)) (node (node (lf 147336437276682) (lf 8265096200508301541416) (lf 147336437276682) (lf 147336437276682)) (node (lf 12819325103) (lf 8560226076996030562318) (lf 12819325103) (lf 12819325103)) (lf 57731273252903) (lf 3277117)) (node (node (lf 1302559) (lf 1035953272043389028) (lf 1302559) (lf 1302559)) (node (lf 12175328519692063621130) (lf 129757271130206) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 139104127639725) (lf 3391869)) (node (node (lf 15503515811) (lf 8560136001704948105224) (lf 15503515811) (lf 15503515811)) (node (lf 122609976631495) (lf 129757942218856) (lf 122609976631495) (lf 122609976631495)) (lf 16980549861) (lf 109964250480692))) (node (node (node (lf 2483101701) (lf 1080959578549895196) (lf 2483101701) (lf 2483101701)) (node (lf 12953526441) (lf 8707908114877520871436) (lf 12953526441) (lf 12953526441)) (lf 15101321437) (lf 1144050660901912768)) (node (node (lf 1712265) (lf 1008901985586118702) (lf 1712265) (lf 1712265)) (node (lf 1630403) (lf 1343524) (lf 1630403) (lf 1630403)) (lf 1071983720075411622) (lf 3260743)) (node (node (lf 8191210140077751713934) (lf 9150593984532266614870) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7449731143) (lf 103365099356196) (lf 7449731143) (lf 7449731143)) (lf 140203907735787) (lf 1008913529116033048)) (node (node (lf 128105521160357) (lf 8707854069482969071624) (lf 128105521160357) (lf 128105521160357)) (node (lf 8120868889) (lf 8781641078763290329156) (lf 8120868889) (lf 8120868889)) (lf 16980599019) (lf 16107765899))) (node (node (node (lf 1543626759) (lf 1117002669220626460) (lf 1543626759) (lf 1543626759)) (node (lf 35738222026781) (lf 8707556835206096961550) (lf 35738222026781) (lf 35738222026781)) (lf 8634112179769926238370) (lf 3326221)) (node (node (lf 3825410057) (lf 136352865026168) (lf 3825410057) (lf 3825410057)) (node (lf 12027736550504854511682) (lf 1933420) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 132506789388457) (lf 3318163)) (node (node (lf 15235080355) (lf 78074452492296) (lf 15235080355) (lf 15235080355)) (node (lf 184724396580942) (lf 8781541981979301953572) (lf 184724396580942) (lf 184724396580942)) (lf 9372022478413690945710) (lf 963877533110681628)) (node (node (lf 129754989961356) (lf 103363488743436) (lf 129754989961356) (lf 129754989961356)) (node (lf 9224371956933029675162) (lf 8191345275000580702288) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980599005) (lf 1008923977362178134))) (node (node (node (lf 1188972293469052934) (lf 109962706878504) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 139100905971869) (lf 127552879132686) (lf 139100905971869) (lf 139100905971869)) (lf 125909316706469) (lf 3457327)) (node (node (lf 8043618172539877081226) (lf 131954818629690) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 114912455614601) (lf 114362497499206) (lf 114912455614601) (lf 114912455614601)) (lf 8255299691) (lf 3211631)) (node (node (lf 125906229469349) (lf 90169080578056) (lf 125906229469349) (lf 125906229469349)) (node (lf 14698569875) (lf 129755526299716) (lf 14698569875) (lf 14698569875)) (lf 2056419) (lf 131952669949963)) (node (node (lf 20401618990) (lf 7674584201973245181964) (lf 20401618990) (lf 20401618990)) (lf 1135030266232520916) (lf 1720444884831944766) (lf 1116987275789402136)))) (node (node (node (node (lf 1597573) (lf 7822176177757792567324) (lf 1597573) (lf 1597573)) (node (lf 104465954029718) (lf 8560181039900245147660) (lf 104465954029718) (lf 104465954029718)) (lf 8265145767599913156766) (lf 16980582625)) (node (node (lf 1171471) (lf 8265105207707556298792) (lf 1171471) (lf 1171471)) (node (lf 17114325167) (lf 8781641049076476379150) (lf 17114325167) (lf 17114325167)) (lf 131407277777123) (lf 3408193)) (node (node (lf 10551960982613777367054) (lf 131956832010342) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1695883) (lf 130857722298476) (lf 1695883) (lf 1695883)) (lf 139104127590573) (lf 3383707)) (node (node (lf 1384489) (lf 8707745983091911983112) (lf 1384489) (lf 1384489)) (node (lf 122060220809366) (lf 8117459208518689669180) (lf 122060220809366) (lf 122060220809366)) (lf 16443547829) (lf 131954483085370))) (node (node (node (lf 4630814725) (lf 1080962877084827676) (lf 4630814725) (lf 4630814725)) (node (lf 16711622809) (lf 1163278) (lf 16711622809) (lf 16711622809)) (lf 15101305041) (lf 3514795)) (node (node (lf 14161240211) (lf 1135006073687605300) (lf 14161240211) (lf 14161240211)) (node (lf 1459221260487139394) (lf 120957285662756) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 66527500754985) (lf 3178833)) (node (node (lf 1581215) (lf 5239505895649074839560) (lf 1581215) (lf 1581215)) (node (lf 7449731087) (lf 120957285662756) (lf 7449731087) (lf 7449731087)) (lf 140203907735759) (lf 1135014318682636312)) (node (node (lf 1044936279962468516) (lf 78074720927756) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6376104027) (lf 8117504250012521594950) (lf 6376104027) (lf 6376104027)) (lf 17114816731) (lf 138551888470140))) (node (node (node (lf 10134560903) (lf 8265105201110486532124) (lf 10134560903) (lf 10134560903)) (node (lf 68723570860061) (lf 7305649321597894688782) (lf 68723570860061) (lf 68723570860061)) (lf 64328745951333) (lf 3293455)) (node (node (lf 101165338640520) (lf 1135023665873649748) (lf 101165338640520) (lf 101165338640520)) (node (lf 127008023060679) (lf 114361826410556) (lf 127008023060679) (lf 127008023060679)) (lf 136905372803241) (lf 3408231)) (node (node (lf 10773132748219717271556) (lf 90169080578056) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 184724396580942) (lf 8707854084876131860516) (lf 184724396580942) (lf 184724396580942)) (lf 16175194345) (lf 131954482839580)) (node (node (lf 4228243471) (lf 120955675049996) (lf 4228243471) (lf 4228243471)) (node (lf 53332555767837) (lf 8781650092559614853200) (lf 53332555767837) (lf 53332555767837)) (lf 16980549869) (lf 1117015862219309152))) (node (node (node (lf 13490266249) (lf 1080962877890134056) (lf 13490266249) (lf 13490266249)) (node (lf 9298023808193998979228) (lf 7305793436785970806798) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 134705812644037) (lf 3309873)) (node (node (lf 51131384569883) (lf 1144024269400817728) (lf 51131384569883) (lf 51131384569883)) (node (lf 128106595131529) (lf 129755660517446) (lf 128106595131529) (lf 128106595131529)) (lf 16040943843) (lf 3482023)) (node (node (lf 125905692565637) (lf 8117306057544056471560) (lf 125905692565637) (lf 125905692565637)) (node (lf 6241820741) (lf 127556637229126) (lf 6241820741) (lf 6241820741)) (lf 2007157) (lf 95669055479854)) (node (node (lf 1387172460931514421) (lf 107761535320076) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 1135030266232471708) (lf 17114718431) (lf 1117002668952191000))))) (node (node (node (node (node (lf 90117) (lf 8265105198911463276568) (lf 90117) (lf 90117)) (node (lf 134152768102564) (lf 127552744914956) (lf 134152768102564) (lf 134152768102564)) (lf 69825364451359) (lf 1148555359906676926)) (node (node (lf 221195) (lf 1026930677478359080) (lf 221195) (lf 221195)) (node (lf 4228243487) (lf 8781532962685419290638) (lf 4228243487) (lf 4228243487)) (lf 134705543946405) (lf 3506485)) (node (node (lf 14832345243) (lf 1008923977697722454) (lf 14832345243) (lf 14832345243)) (node (lf 1044949476249747592) (lf 129756331606096) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1639378441399517284) (lf 3408249)) (node (node (lf 8412526037914533249156) (lf 108860778528776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 120960574963908) (lf 129756331606096) (lf 120960574963908) (lf 120960574963908)) (lf 8389566549) (lf 13423370412))) (node (node (node (lf 1597579) (lf 837764099160358940) (lf 1597579) (lf 1597579)) (node (lf 4362543129) (lf 8560226075896518934540) (lf 4362543129) (lf 4362543129)) (lf 1843297) (lf 16712081601)) (node (node (lf 11745353871) (lf 9298167911833444024360) (lf 11745353871) (lf 11745353871)) (node (lf 1441187619047702584) (lf 1261594) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 131407143526599) (lf 3195205)) (node (node (lf 10671546511) (lf 139654084493438) (lf 10671546511) (lf 10671546511)) (node (lf 1053962173398139018) (lf 108861986488346) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 1135039063399366828) (lf 702645114081869848)) (node (node (lf 57727112224777) (lf 8781541966586139164680) (lf 57727112224777) (lf 57727112224777)) (node (lf 8120885333) (lf 8191246189211708604484) (lf 8120885333) (lf 8120885333)) (lf 16712016057) (lf 131954483134528))) (node (node (node (lf 13221798021) (lf 9297996768450533867548) (lf 13221798021) (lf 13221798021)) (node (lf 104466222637210) (lf 120955809267726) (lf 104466222637210) (lf 104466222637210)) (lf 7181492323) (lf 3227913)) (node (node (lf 10671546515) (lf 1008911881190768704) (lf 10671546515) (lf 10671546515)) (node (lf 117111478853765) (lf 1540156) (lf 117111478853765) (lf 117111478853765)) (lf 132506789404901) (lf 3342673)) (node (node (lf 1843357) (lf 7674476113383164837896) (lf 1843357) (lf 1843357)) (node (lf 16040714439) (lf 7305793448880598712356) (lf 16040714439) (lf 16040714439)) (lf 140203773452463) (lf 878304192388087836)) (node (node (lf 103915460010125) (lf 8190993956846249820172) (lf 103915460010125) (lf 103915460010125)) (node (lf 16846135515) (lf 8560280150977884684358) (lf 16846135515) (lf 16846135515)) (lf 2072701) (lf 1026937276360065108))) (node (node (node (lf 13355835527) (lf 1117024659453181980) (lf 13355835527) (lf 13355835527)) (node (lf 103916399665325) (lf 8707601871202370748430) (lf 103916399665325) (lf 103916399665325)) (lf 59930162274341) (lf 3391773)) (node (node (lf 102815008792731) (lf 1144024268192858158) (lf 102815008792731) (lf 102815008792731)) (node (lf 8486430125394151096454) (lf 130854501072956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8855486620552901755048) (lf 3178861)) (node (node (lf 125905424130211) (lf 120955406614536) (lf 125905424130211) (lf 125905424130211)) (node (lf 1080987069898670280) (lf 127555966140476) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16175177937) (lf 109964250300446)) (node (node (lf 104465350049934) (lf 84671790792716) (lf 104465350049934) (lf 104465350049934)) (node (lf 12839492374438441861148) (lf 8781650099156684619868) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 16980353213) (lf 139654084452478)))) (node (node (node (node (lf 155655) (lf 7895918118056491204636) (lf 155655) (lf 155655)) (node (lf 1396149973103722518) (lf 7305793435686459179020) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 105785658228184424664121374) (lf 17114833089)) (node (node (lf 1155085) (lf 1135017068535447592) (lf 1155085) (lf 1155085)) (node (lf 12953575599) (lf 8560181040999756775438) (lf 12953575599) (lf 12953575599)) (lf 9003074083391570215076) (lf 3473719)) (node (node (lf 14832607389) (lf 131956429357152) (lf 14832607389) (lf 14832607389)) (node (lf 876623) (lf 129757136912476) (lf 876623) (lf 876623)) (lf 139104396091627) (lf 3187075)) (node (node (lf 6912598055) (lf 129751499767816) (lf 6912598055) (lf 6912598055)) (node (lf 1761367) (lf 130856648556636) (lf 1761367) (lf 1761367)) (lf 16712114405) (lf 109964250431534))) (node (node (node (lf 7158066364012550996100) (lf 1008900885000749084) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416622761) (lf 8781641047976964751372) (lf 12416622761) (lf 12416622761)) (lf 6510321745) (lf 1144052860462170304)) (node (node (lf 1712271) (lf 1135039058768003112) (lf 1712271) (lf 1712271)) (node (lf 565315) (lf 120956614574106) (lf 565315) (lf 565315)) (lf 1071984270166999206) (lf 3162439)) (node (node (lf 14966841503) (lf 9150548947436481200212) (lf 14966841503) (lf 14966841503)) (node (lf 7449747535) (lf 8560181047596826542106) (lf 7449747535) (lf 7449747535)) (lf 13503516619794991923246) (lf 954870333587488792)) (node (node (lf 128104447402149) (lf 8707800026287440527368) (lf 128104447402149) (lf 128104447402149)) (node (lf 8120885273) (lf 8781587035567761784900) (lf 8120885273) (lf 8120885273)) (lf 8389615675) (lf 125357748936804))) (node (node (node (lf 1543577607) (lf 963880281889751068) (lf 1543577607) (lf 1543577607)) (node (lf 137451705688218) (lf 130851414065166) (lf 137451705688218) (lf 137451705688218)) (lf 15772475619) (lf 3244301)) (node (node (lf 7895918115861830975622) (lf 123158725492832) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8412670170696942895236) (lf 1802332) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 136904835915977) (lf 3342685)) (node (node (lf 1008911880251736216) (lf 8781280757807751200776) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 16040714383) (lf 7674737337554715590692) (lf 16040714383) (lf 16040714383)) (lf 8855513644349823500462) (lf 954848892238331932)) (node (node (lf 103365704188044) (lf 84671790792716) (lf 103365704188044) (lf 103365704188044)) (node (lf 14967070875) (lf 8707863110767084290118) (lf 14967070875) (lf 14967070875)) (lf 14020088513050675347516) (lf 1135023663659057236))) (node (node (node (lf 9740061028098481635332) (lf 131954818400286) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 139101174472885) (lf 114358739402766) (lf 139101174472885) (lf 139101174472885)) (lf 128108474425509) (lf 3195173)) (node (node (lf 8043492070650799079562) (lf 1144024268595511348) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 128106595147973) (lf 127556503011396) (lf 128106595147973) (lf 128106595147973)) (lf 7315742819) (lf 3309933)) (node (node (lf 99517413531813) (lf 130851011411976) (lf 99517413531813) (lf 99517413531813)) (node (lf 14295916691) (lf 120959433146436) (lf 14295916691) (lf 14295916691)) (lf 2056437) (lf 109964250382376)) (node (node (lf 1071961176664227982) (lf 6936714439023520940044) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510733455517) (lf 8781695136252470034526) (lf 121510733455517) (lf 121510733455517)) (lf 9335178535360133824700) (lf 1080956279746527256)))) (node (node (node (node (lf 1138821) (lf 774711505353768988) (lf 1138821) (lf 1138821)) (node (lf 1564839) (lf 7674737324360576057356) (lf 1564839) (lf 1564839)) (lf 122610245099679) (lf 17114734817)) (node (node (lf 1206980094170578948) (lf 1080980470076440616) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12819325087) (lf 8707800029585975410702) (lf 12819325087) (lf 12819325087)) (lf 13208364209916567371814) (lf 3309885)) (node (node (lf 52228882915343) (lf 131956697792612) (lf 52228882915343) (lf 52228882915343)) (node (lf 1695939) (lf 130856782774366) (lf 1695939) (lf 1695939)) (lf 139104396091621) (lf 3416479)) (node (node (lf 11745419399) (lf 7305793433487435923464) (lf 11745419399) (lf 11745419399)) (node (lf 118211661586583) (lf 130857453863016) (lf 118211661586583) (lf 118211661586583)) (lf 16980549845) (lf 131953476067380))) (node (node (node (lf 4630585349) (lf 6862999529118679597084) (lf 4630585349) (lf 4630585349)) (node (lf 16711688377) (lf 8781695091172493295628) (lf 16711688377) (lf 16711688377)) (lf 15101321425) (lf 1135043461647171776)) (node (node (lf 114358739894408) (lf 837768498280611892) (lf 114358739894408) (lf 114358739894408)) (node (lf 1728707) (lf 107763145932836) (lf 1728707) (lf 1728707)) (lf 1908841) (lf 3342663)) (node (node (lf 1302685) (lf 1080990369707769956) (lf 1302685) (lf 1302685)) (node (lf 5302181903) (lf 107763145932836) (lf 5302181903) (lf 5302181903)) (lf 132507192090799) (lf 131954482806808)) (node (node (lf 128104447385737) (lf 8560289124092278980616) (lf 128104447385737) (lf 128104447385737)) (node (lf 8120967193) (lf 8560289157077627813956) (lf 8120967193) (lf 8120967193)) (lf 16980599003) (lf 16107765827))) (node (node (node (lf 2617368583) (lf 1135017067730141212) (lf 2617368583) (lf 2617368583)) (node (lf 68723839311931) (lf 90169483231246) (lf 68723839311931) (lf 68723839311931)) (lf 1876069) (lf 3162383)) (node (node (lf 1261038683667218440) (lf 139651399909502) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12027664488512300269574) (lf 1949806) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 136904835899593) (lf 3514795)) (node (node (lf 124255955353763) (lf 7231763262812585050120) (lf 124255955353763) (lf 124255955353763)) (node (lf 184724396580942) (lf 8707800041680603316260) (lf 184724396580942) (lf 184724396580942)) (lf 132507192107241) (lf 1008892087766876188)) (node (node (lf 1062952877763625100) (lf 107761535320076) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1810525) (lf 8560280156475442823248) (lf 1810525) (lf 1810525)) (lf 16980598973) (lf 131955758227542))) (node (node (node (lf 1188972293469052932) (lf 963864889532268584) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 139100905906333) (lf 129751902421006) (lf 139100905906333) (lf 139100905906333)) (lf 134706081112293) (lf 3178801)) (node (node (lf 1286173) (lf 1144024268998164538) (lf 1286173) (lf 1286173)) (node (lf 128106595147913) (lf 120959567364166) (lf 128106595147913) (lf 128106595147913)) (lf 16040960235) (lf 3285391)) (node (node (lf 125905424130181) (lf 6936714436824497684488) (lf 125905424130181) (lf 125905424130181)) (node (lf 8043744303020015894674) (lf 130855037943876) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056403) (lf 131952670171176)) (node (node (lf 20401618984) (lf 8191093036038052151308) (lf 20401618984) (lf 20401618984)) (lf 1008927827197329564) (lf 1720444884026638398) (lf 963880281621315608)))) (node (node (node (node (lf 1138823) (lf 8264898035527627112476) (lf 1138823) (lf 1138823)) (node (lf 4362543157) (lf 8707754992490189996044) (lf 4362543157) (lf 4362543157)) (lf 9371954918371161194654) (lf 16980582593)) (node (node (lf 9961593097067773902854) (lf 9150548923247225389096) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 17114325151) (lf 8781650056275731136526) (lf 17114325151) (lf 17114325151)) (lf 128108608643271) (lf 3440961)) (node (node (lf 10671579287) (lf 1117019164847833190) (lf 10671579287) (lf 10671579287)) (node (lf 1794243) (lf 90170288537626) (lf 1794243) (lf 1794243)) (lf 1135039063399416036) (lf 3408255)) (node (node (lf 2751782921) (lf 8117459179931387346952) (lf 2751782921) (lf 2751782921)) (node (lf 118211594469526) (lf 8560181066288524214332) (lf 118211594469526) (lf 118211594469526)) (lf 16443416757) (lf 1135009370007896122))) (node (node (node (lf 11074084997) (lf 9297969746852769595420) (lf 11074084997) (lf 11074084997)) (node (lf 9150449853405299277976) (lf 103363622961166) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 15101305041) (lf 3547567)) (node (node (lf 115459056910483) (lf 864793394579767354) (lf 115459056910483) (lf 115459056910483)) (node (lf 1459212463387459588) (lf 122056797306916) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 66527500738601) (lf 3211601)) (node (node (lf 1843359) (lf 76974940848136) (lf 1843359) (lf 1843359)) (node (lf 14027448519) (lf 122056797306916) (lf 14027448519) (lf 14027448519)) (lf 140203907735727) (lf 878288799225069596)) (node (node (lf 1044928033423917192) (lf 78074720927756) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6241869851) (lf 8191291226307494019142) (lf 6241869851) (lf 6241869851)) (lf 17114816699) (lf 139651400097918))) (node (node (node (lf 11208302727) (lf 9371909845535072895004) (lf 11208302727) (lf 11208302727)) (node (lf 35738221977629) (lf 7674584203072756809742) (lf 35738221977629) (lf 35738221977629)) (lf 59930430971973) (lf 3326223)) (node (node (lf 1269787) (lf 131956429127776) (lf 1269787) (lf 1269787)) (node (lf 127007083520135) (lf 120958896275516) (lf 127007083520135) (lf 127007083520135)) (lf 132506789159081) (lf 3457383)) (node (node (lf 10773348927599102173218) (lf 1114120) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 22549364817) (lf 8781641061171104284708) (lf 22549364817) (lf 22549364817)) (lf 132507192074449) (lf 1116978478823964700)) (node (node (lf 7449468943) (lf 122055186694156) (lf 7449468943) (lf 7449468943)) (node (lf 68725987057693) (lf 8707908152260916215888) (lf 68725987057693) (lf 68725987057693)) (lf 16980549853) (lf 1117015865977405536))) (node (node (node (lf 110512261243017) (lf 900822191330246696) (lf 110512261243017) (lf 110512261243017)) (node (lf 4362592303) (lf 8117450176030667472910) (lf 4362592303) (lf 4362592303)) (lf 128108474179749) (lf 3326257)) (node (node (lf 51131384569869) (lf 1080987068756918336) (lf 51131384569869) (lf 51131384569869)) (node (lf 1044949476249747652) (lf 130855172161606) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16846282987) (lf 3391859)) (node (node (lf 125906229436549) (lf 8191093033839028895752) (lf 125906229436549) (lf 125906229436549)) (node (lf 7852433477) (lf 129755660517446) (lf 7852433477) (lf 7852433477)) (lf 8389599349) (lf 107214464712756)) (node (node (lf 103916265447589) (lf 108861046964236) (lf 103916265447589) (lf 103916265447589)) (lf 1826911) (lf 17114718399) (lf 1144024266716463128))))) (node (node (node (node (node (lf 286725) (lf 9150548914451132366872) (lf 286725) (lf 286725)) (node (lf 134153036538020) (lf 130851279847436) (lf 134153036538020) (lf 134153036538020)) (lf 69825364418591) (lf 17114833145)) (node (node (lf 1155211) (lf 1035937876733116456) (lf 1155211) (lf 1155211)) (node (lf 8523341871) (lf 7674737325460087685134) (lf 8523341871) (lf 8523341871)) (lf 9003074085041039229124) (lf 3359031)) (node (node (lf 121506572230797) (lf 131955758268502) (lf 121506572230797) (lf 121506572230797)) (node (lf 1044949476249731208) (lf 130855843250256) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 200118431989860) (lf 3424633)) (node (node (lf 8412526040113556504708) (lf 120955406614536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 134155184283858) (lf 130855843250256) (lf 134155184283858) (lf 134155184283858)) (lf 8389566517) (lf 125357413204068))) (node (node (node (lf 1335443) (lf 864785696924631068) (lf 1335443) (lf 1335443)) (node (lf 8120705081) (lf 8707800028486463782924) (lf 8120705081) (lf 8120705081)) (lf 6510338141) (lf 16711950529)) (node (node (lf 7600842271574514024582) (lf 1080989266169593896) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1581247) (lf 103364428267546) (lf 1581247) (lf 1581247)) (lf 127008828350631) (lf 3227973)) (node (node (lf 14966579351) (lf 1144050658216755320) (lf 14966579351) (lf 14966579351)) (node (lf 1695823) (lf 127553684439066) (lf 1695823) (lf 1695823)) (lf 1957999) (lf 878287699444989976)) (node (node (lf 3825541129) (lf 8117504215927661133832) (lf 3825541129) (lf 3825541129)) (node (lf 5839167513) (lf 8560181070686570725444) (lf 5839167513) (lf 5839167513)) (lf 136905574121656) (lf 116561655914580))) (node (node (node (lf 882795696314450053) (lf 900825489059872796) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 137451705696443) (lf 122055320911886) (lf 137451705696443) (lf 137451705696443)) (lf 15504023779) (lf 3326217)) (node (node (lf 14429642899) (lf 1135012670757371968) (lf 14429642899) (lf 14429642899)) (node (lf 1026937276696404162) (lf 1605700) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 128108608659657) (lf 3227993)) (node (node (lf 1581209) (lf 8117197971152999383048) (lf 1581209) (lf 1581209)) (node (lf 13893165199) (lf 8117450188125295378468) (lf 13893165199) (lf 13893165199)) (lf 140203773255855) (lf 878307490923020316)) (node (node (lf 130304812884133) (lf 8559928838321111941132) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832853147) (lf 8707854103567829532742) (lf 14832853147) (lf 14832853147)) (lf 68727732019261) (lf 131955624009812))) (node (node (node (lf 13355901063) (lf 1135039057962696732) (lf 13355901063) (lf 13355901063)) (node (lf 139100906021045) (lf 103363622961166) (lf 139100906021045) (lf 139100906021045)) (lf 107598678076773038304280612) (lf 3359007)) (node (node (lf 120407060603027) (lf 1080966177230372916) (lf 120407060603027) (lf 120407060603027)) (node (lf 8486466154191170060422) (lf 108864805060676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9150666052578913616040) (lf 3195245)) (node (node (lf 99517413499043) (lf 122054918258696) (lf 99517413499043) (lf 99517413499043)) (node (lf 6107603027) (lf 130854501072956) (lf 6107603027) (lf 6107603027)) (lf 16175145169) (lf 131954482855966)) (node (node (lf 130854635823270) (lf 7231817308207136849932) (lf 130854635823270) (lf 130854635823270)) (node (lf 12839492372788973043740) (lf 8707908158857985982556) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139104664527069) (lf 1135043458626453624)))) (node (node (node (node (lf 286727) (lf 8264852999531353325596) (lf 286727) (lf 286727)) (node (lf 1564857) (lf 7674728317161321299980) (lf 1564857) (lf 1564857)) (lf 140202833862871) (lf 17114800369)) (node (node (lf 1206980094170578948) (lf 1144024267790204968) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12953575583) (lf 8707754993589701623822) (lf 12953575583) (lf 12953575583)) (lf 1892455) (lf 3522871)) (node (node (lf 121508719730829) (lf 1117015866312949856) (lf 121508719730829) (lf 121508719730829)) (node (lf 647179) (lf 130856648556636) (lf 647179) (lf 647179)) (lf 139104127639781) (lf 3219847)) (node (node (lf 11745435815) (lf 130851011411976) (lf 11745435815) (lf 11745435815)) (node (lf 5839151175) (lf 127558247841886) (lf 5839151175) (lf 5839151175)) (lf 16712114389) (lf 131954482987054))) (node (node (node (lf 1089541) (lf 131952939335708) (lf 1089541) (lf 1089541)) (node (lf 12416622745) (lf 8560289126291302236172) (lf 12416622745) (lf 12416622745)) (lf 123710025212113) (lf 1144052860462039232)) (node (node (lf 1155209) (lf 1144046258022760488) (lf 1155209) (lf 1155209)) (node (lf 581699) (lf 127553684439066) (lf 581699) (lf 581699)) (lf 1044962122311188646) (lf 3211591)) (node (node (lf 122606218076303) (lf 9150593983432754987092) (lf 122606218076303) (lf 122606218076303)) (node (lf 5436465167) (lf 8707755000186771390490) (lf 5436465167) (lf 5436465167)) (lf 13503584176538449985582) (lf 963877532842246168)) (node (node (lf 128104447402121) (lf 8191345235418162102280) (lf 128104447402121) (lf 128104447402121)) (node (lf 8120967253) (lf 8191345268403510935620) (lf 8120967253) (lf 8120967253)) (lf 8523833435) (lf 126457260564582))) (node (node (node (lf 2617319431) (lf 1008916278163537948) (lf 2617319431) (lf 2617319431)) (node (lf 1548349) (lf 84671925010446) (lf 1548349) (lf 1548349)) (lf 15504007331) (lf 3260685)) (node (node (lf 1253401) (lf 126457260376166) (lf 1253401) (lf 1253401)) (node (lf 1026937276495052932) (lf 1818718) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 128108608430249) (lf 3162463)) (node (node (lf 11208532131) (lf 78074452492296) (lf 11208532131) (lf 11208532131)) (node (lf 8781650092566125265038) (lf 8117459195324550135844) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9372026984762365821102) (lf 954870333855924252)) (node (node (lf 129754989961380) (lf 90169349013516) (lf 129754989961380) (lf 129754989961380)) (node (lf 14698569883) (lf 8781650087062056714310) (lf 14698569883) (lf 14698569883)) (lf 14020088513050675216444) (lf 1135023667417153620))) (node (node (node (lf 1188963496369373188) (lf 1144024267119116318) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 103915996946589) (lf 120955809267726) (lf 103915996946589) (lf 103915996946589)) (lf 130307497681093) (lf 3227941)) (node (node (lf 8043618172539944263818) (lf 1135039059573309492) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 110514274869385) (lf 129755526299716) (lf 110514274869385) (lf 110514274869385)) (lf 8255283307) (lf 3342701)) (node (node (lf 95119098552453) (lf 84671522357256) (lf 95119098552453) (lf 95119098552453)) (node (lf 14698602707) (lf 122058944790596) (lf 14698602707) (lf 14698602707)) (lf 2007267) (lf 954855489308098600)) (node (node (lf 4362461225) (lf 7231862344203410636812) (lf 4362461225) (lf 4362461225)) (node (lf 139103322218709) (lf 8781713156148537688168) (lf 139103322218709) (lf 139103322218709)) (lf 2089087) (lf 954857689203769368)))) (node (node (node (node (lf 1204357) (lf 6862945485923151052828) (lf 1204357) (lf 1204357)) (node (lf 1564823) (lf 8117459182130410602508) (lf 1564823) (lf 1564823)) (lf 140202699579551) (lf 17114734785)) (node (node (lf 11611119757) (lf 9150539916047970631720) (lf 11611119757) (lf 11611119757)) (node (lf 17114325179) (lf 8781587005880947834894) (lf 17114325179) (lf 17114325179)) (lf 13208337187768711561254) (lf 3350935)) (node (node (lf 10551816850382935736334) (lf 1117018065336205412) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1794255) (lf 129757942218856) (lf 1794255) (lf 1794255)) (lf 132507057823917) (lf 3539325)) (node (node (lf 15503581351) (lf 8117450172732132589576) (lf 15503581351) (lf 15503581351)) (node (lf 122609976533143) (lf 7305793462074738245692) (lf 122609976533143) (lf 122609976533143)) (lf 16980549813) (lf 131954483036212))) (node (node (node (lf 2483134469) (lf 7084360458003596869660) (lf 2483134469) (lf 2483134469)) (node (lf 12416524441) (lf 8781713105571002810380) (lf 12416524441) (lf 12416524441)) (lf 15101321425) (lf 3252619)) (node (node (lf 10403111059) (lf 864790096044884020) (lf 10403111059) (lf 10403111059)) (node (lf 1859779) (lf 108862657576996) (lf 1859779) (lf 1859779)) (lf 66527500755045) (lf 3162443)) (node (node (lf 1302681) (lf 1117024664285020260) (lf 1302681) (lf 1302681)) (node (lf 7449862223) (lf 108862657576996) (lf 7449862223) (lf 7449862223)) (lf 140203907735783) (lf 1116976279800709144)) (node (node (lf 128105521160329) (lf 8707863076682223829000) (lf 128105521160329) (lf 128105521160329)) (node (lf 1549304248956256280) (lf 8781650085962545086532) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 16980598971) (lf 16107765955))) (node (node (node (lf 4764852231) (lf 1144024266984898588) (lf 4764852231) (lf 4764852231)) (node (lf 33539064504349) (lf 6936714440123032567822) (lf 33539064504349) (lf 33539064504349)) (lf 57731139264549) (lf 3211535)) (node (node (lf 10268893321) (lf 1008922876307046484) (lf 10268893321) (lf 10268893321)) (node (lf 12027736546106338197510) (lf 107764756545596) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 136904835899561) (lf 3457381)) (node (node (lf 1351717) (lf 8117206978352254140424) (lf 1351717) (lf 1351717)) (node (lf 22549241934) (lf 8781587017975575740452) (lf 22549241934) (lf 22549241934)) (lf 16175194349) (lf 1008913529384468508)) (node (node (lf 1433647) (lf 108861046964236) (lf 1433647) (lf 1433647)) (node (lf 68725718605853) (lf 8560289163674697580624) (lf 68725718605853) (lf 68725718605853)) (lf 139105067180253) (lf 1117010368419266646))) (node (node (node (lf 11342651529) (lf 1008900885806055464) (lf 11342651529) (lf 11342651529)) (node (lf 9298023808194401697948) (lf 130851414065166) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 130307766132933) (lf 3211569)) (node (node (lf 33537051025421) (lf 1135039059975962682) (lf 33537051025421) (lf 33537051025421)) (node (lf 128107132035269) (lf 122059079008326) (lf 128107132035269) (lf 128107132035269)) (lf 15906726115) (lf 3309935)) (node (node (lf 99517413499013) (lf 7231862342004387381256) (lf 99517413499013) (lf 99517413499013)) (node (lf 1744981) (lf 120959567364166) (lf 1744981) (lf 1744981)) (lf 1859795) (lf 131954482937896)) (node (node (lf 1482805) (lf 8781388846397831544844) (lf 1482805) (lf 1482805)) (lf 1135030266232520860) (lf 17114816751) (lf 1008916277895102488)))) (node (node (node (node (lf 1335431) (lf 1080956280014962716) (lf 1335431) (lf 1335431)) (node (lf 3825639449) (lf 8781541968785162420236) (lf 3825639449) (lf 3825639449)) (lf 9371954918371161129118) (lf 16980517089)) (node (node (lf 9961593105863866925062) (lf 8412724196293774934056) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9371810785588751483038) (lf 8707908115977032499214) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 131407277777095) (lf 3522881)) (node (node (lf 10671579279) (lf 1144040762612105318) (lf 10671579279) (lf 10671579279)) (node (lf 1925315) (lf 7231862351899992031258) (lf 1925315) (lf 1925315)) (lf 1080994218402152620) (lf 3441023)) (node (node (lf 2751766537) (lf 8191246156226359771144) (lf 2751766537) (lf 2751766537)) (node (lf 122060220711062) (lf 8781541995173441486908) (lf 122060220711062) (lf 122060220711062)) (lf 2039929) (lf 109964250579008))) (node (node (node (lf 13221568645) (lf 7084387479601361141788) (lf 13221568645) (lf 13221568645)) (node (lf 11585104751533025091610) (lf 107761669537806) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1843421) (lf 3383707)) (node (node (lf 2080579607) (lf 109963646435386) (lf 2080579607) (lf 2080579607)) (node (lf 1459221259480481796) (lf 127554355527716) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1621353597059760168) (lf 3244369)) (node (node (lf 1286297) (lf 6051162634893771505672) (lf 1286297) (lf 1286297)) (node (lf 14966989007) (lf 129753378816036) (lf 14966989007) (lf 14966989007)) (lf 131407411994799) (lf 810733704162213916)) (node (node (lf 8560118005452542083208) (lf 7231763265011608305676) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6376087579) (lf 8560226107782356140102) (lf 6376087579) (lf 6376087579)) (lf 16846250171) (lf 963886881576763476))) (node (node (node (lf 13355786375) (lf 1080987066340999196) (lf 13355786375) (lf 13355786375)) (node (lf 68723839311925) (lf 8117306060842591354894) (lf 68723839311925) (lf 68723839311925)) (lf 59930430971941) (lf 3408153)) (node (node (lf 32437673631771) (lf 1117015864433901664) (lf 32437673631771) (lf 32437673631771)) (node (lf 127008023044231) (lf 122058407919676) (lf 127008023044231) (lf 127008023044231)) (lf 136904835670185) (lf 3539303)) (node (node (lf 10773348921001831055364) (lf 107761266884616) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14027448521) (lf 8781650068370359042084) (lf 14027448521) (lf 14027448521)) (lf 16175194321) (lf 1116999920441557020)) (node (node (lf 11142328850567594819598) (lf 127552744914956) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 68725718556701) (lf 8781695128555888640080) (lf 68725718556701) (lf 68725718556701)) (lf 16980549821) (lf 1135030260728823904))) (node (node (node (lf 7379454317793297612932) (lf 1080966176425066536) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4362592287) (lf 8191237152325639897102) (lf 4362592287) (lf 4362592287)) (lf 134706081079493) (lf 3375413)) (node (node (lf 1279072875734867980) (lf 1135039060378615872) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 936859236700815496) (lf 120960238452816) (lf 936859236700815496) (lf 936859236700815496)) (lf 1126030764565946594) (lf 3473779)) (node (node (lf 6641602578041397330052) (lf 8707601867903835865096) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121510330785989) (lf 120960238452816) (lf 121510330785989) (lf 121510330785989)) (lf 8121131109) (lf 107214867365946)) (node (node (lf 103366442524836) (lf 114358605185036) (lf 103366442524836) (lf 103366442524836)) (lf 69825498701911) (lf 17114587327) (lf 7896161310237346398232))))) (node (node (node (node (node (lf 548869) (lf 9150593950447406153752) (lf 548869) (lf 548869)) (node (lf 466967) (lf 7231970430594467725324) (lf 466967) (lf 466967)) (lf 105785658228184424664186958) (lf 17114833137)) (node (node (lf 1171595) (lf 131954818482216) (lf 1171595) (lf 1171595)) (node (lf 8523341855) (lf 8117459183229922230286) (lf 8523341855) (lf 8523341855)) (lf 9003074085041039229092) (lf 3408183)) (node (node (lf 12684861581) (lf 1117010368754810966) (lf 12684861581) (lf 12684861581)) (node (lf 647235) (lf 122060555403356) (lf 647235) (lf 647235)) (lf 200119438647402) (lf 3449251)) (node (node (lf 8412526040113757855876) (lf 122054918258696) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 134154714497220) (lf 122060555403356) (lf 134154714497220) (lf 134154714497220)) (lf 7852433461) (lf 16107536523))) (node (node (node (lf 1597587) (lf 109962706780188) (lf 1597587) (lf 1597587)) (node (lf 8120639529) (lf 8191345237617185357836) (lf 8120639529) (lf 8120639529)) (lf 53332690051153) (lf 16175079617)) (node (node (lf 1171597) (lf 1080990365681238056) (lf 1171597) (lf 1171597)) (node (lf 1581245) (lf 107762474844186) (lf 1581245) (lf 1581245)) (lf 131407143297191) (lf 3293509)) (node (node (lf 12819095695) (lf 1144052857240010876) (lf 12819095695) (lf 12819095695)) (node (lf 5436465223) (lf 130852219371546) (lf 5436465223) (lf 5436465223)) (lf 69826438324327) (lf 109964250251288)) (node (node (lf 7046766601) (lf 8191291192222633558024) (lf 7046766601) (lf 7046766601)) (node (lf 8120967255) (lf 8781541999571487998020) (lf 8120967255) (lf 8120967255)) (lf 2056315) (lf 117661167542358))) (node (node (node (lf 1105927) (lf 1080969474154692636) (lf 1105927) (lf 1105927)) (node (lf 1126004373065261210) (lf 127552879132686) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 15772459235) (lf 3178765)) (node (node (lf 14429708439) (lf 116561655726164) (lf 14429708439) (lf 14429708439)) (node (lf 954873085387358340) (lf 1622086) (lf 954873085387358340) (lf 954873085387358340)) (lf 136905372803303) (lf 3195229)) (node (node (lf 1843353) (lf 8559919828922833928200) (lf 1843353) (lf 1843353)) (node (lf 16040845519) (lf 8191237164420267802660) (lf 16040845519) (lf 16040845519)) (lf 9372026984762366017742) (lf 109961632899100)) (node (node (lf 130303739076749) (lf 8707502790911056789516) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967070931) (lf 8781641079862801956934) (lf 14967070931) (lf 14967070931)) (lf 68726792364093) (lf 1117009265149542484))) (node (node (node (lf 13356032135) (lf 1144046257217454108) (lf 13356032135) (lf 13356032135)) (node (lf 103916399599773) (lf 107761669537806) (lf 103916399599773) (lf 103916399599773)) (lf 130307766132963) (lf 3440927)) (node (node (lf 120409073901723) (lf 1080969475765305396) (lf 120409073901723) (lf 120409073901723)) (node (lf 8486466157489704943750) (lf 114362363281476) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1925227) (lf 3244397)) (node (node (lf 125905692565667) (lf 127552476479496) (lf 125905692565667) (lf 125905692565667)) (node (lf 14430150867) (lf 108864805060676) (lf 14430150867) (lf 14430150867)) (lf 1085498367919587536) (lf 94569275416616)) (node (node (lf 130853629116558) (lf 7305604284502109274124) (lf 130853629116558) (lf 130853629116558)) (node (lf 123709890978005) (lf 8781695135152958406748) (lf 123709890978005) (lf 123709890978005)) (lf 139104664395965) (lf 1080949682676662296)))) (node (node (node (node (lf 548871) (lf 1080950782456741916) (lf 548871) (lf 548871)) (node (lf 1515687) (lf 8560172032700990390284) (lf 1515687) (lf 1515687)) (lf 123710025162911) (lf 17114800353)) (node (node (lf 147335430619140) (lf 7896161319033439420456) (lf 147335430619140) (lf 147335430619140)) (node (lf 17114341567) (lf 8781541969884674048014) (lf 17114341567) (lf 17114341567)) (lf 61029942616135) (lf 3359035)) (node (node (lf 990895282651873420) (lf 1144037464077221984) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 876635) (lf 127558247841886) (lf 876635) (lf 876635)) (lf 130307900350637) (lf 3375485)) (node (node (lf 15503532199) (lf 7305757404690416893960) (lf 15503532199) (lf 15503532199)) (node (lf 6376054855) (lf 129757271130206) (lf 6376054855) (lf 6376054855)) (lf 16712114357) (lf 837768496066019380))) (node (node (node (lf 872488965) (lf 1135001674567352348) (lf 872488965) (lf 872488965)) (node (lf 16711622837) (lf 8781650055176219508748) (lf 16711622837) (lf 16711622837)) (lf 15101321437) (lf 1144052859925168320)) (node (node (lf 1712269) (lf 109962841129006) (lf 1712269) (lf 1712269)) (node (lf 1614019) (lf 129752707727386) (lf 1614019) (lf 1614019)) (lf 1071984270166769830) (lf 3227975)) (node (node (lf 122608365592719) (lf 1080987070233313366) (lf 122608365592719) (lf 122608365592719)) (node (lf 6375989319) (lf 8560289133987883630618) (lf 6375989319) (lf 6375989319)) (lf 132507192090855) (lf 1008889888743620632)) (node (node (lf 101716168319113) (lf 8560280116893024223240) (lf 101716168319113) (lf 101716168319113)) (node (lf 6510256153) (lf 8560280149878373056580) (lf 6510256153) (lf 6510256153)) (lf 17114833147) (lf 16107765771))) (node (node (node (lf 4764803079) (lf 131954818383900) (lf 4764803079) (lf 4764803079)) (node (lf 35738222026805) (lf 7305604285601620901902) (lf 35738222026805) (lf 35738222026805)) (lf 15772442787) (lf 3293453)) (node (node (lf 1677910025) (lf 16107765932) (lf 1677910025) (lf 1677910025)) (node (lf 1630279) (lf 1900648) (lf 1630279) (lf 1630279)) (lf 132506789388489) (lf 3277151)) (node (node (lf 15235063971) (lf 6051171642093026263048) (lf 15235063971) (lf 15235063971)) (node (lf 1712209) (lf 8191246171619522560036) (lf 1712209) (lf 1712209)) (lf 9372026984762097385646) (lf 963856091493089308)) (node (node (lf 129753983254668) (lf 1146892) (lf 129753983254668) (lf 129753983254668)) (node (lf 16846119067) (lf 8707908146763358076998) (lf 16846119067) (lf 16846119067)) (lf 16980599021) (lf 1144030866671910996))) (node (node (node (lf 1188972292462395396) (lf 1080987066475216926) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 139100905971885) (lf 122055320911886) (lf 139100905971885) (lf 139100905971885)) (lf 130307497681061) (lf 3309861)) (node (node (lf 8043618171440365453450) (lf 1080969476167958586) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128107132035271) (lf 130855037943876) (lf 128107132035271) (lf 128107132035271)) (lf 7449960547) (lf 3162479)) (node (node (lf 125905692598437) (lf 7674539163777948139528) (lf 125905692598437) (lf 125905692598437)) (node (lf 14430134419) (lf 127556503011396) (lf 14430134419) (lf 14430134419)) (lf 2007251) (lf 1008898684836642856)) (node (node (lf 20401471528) (lf 7305649320498383061004) (lf 20401471528) (lf 20401471528)) (lf 139103053717661) (lf 1720444884832075838) (lf 1008900884732313624)))) (node (node (node (node (lf 1335429) (lf 900812294920142876) (lf 1335429) (lf 1335429)) (node (lf 1368215) (lf 8191246158425383026700) (lf 1368215) (lf 1368215)) (lf 9371954918371161194702) (lf 16980582641)) (node (node (lf 774704907278172292) (lf 9298113868637915480104) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12819226783) (lf 8560280120191559106574) (lf 12819226783) (lf 12819226783)) (lf 13208364209366475784230) (lf 3375425)) (node (node (lf 10551960982613777399830) (lf 1144039663100477540) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1925327) (lf 130857453863016) (lf 1925327) (lf 1925327)) (lf 139104396091565) (lf 3359103)) (node (node (lf 8486285992611741450374) (lf 8560172030501967134728) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 122060220809414) (lf 8781532987974186729532) (lf 122060220809414) (lf 122060220809414)) (lf 16443547861) (lf 864793392365174842))) (node (node (node (lf 4630618117) (lf 900818891990007836) (lf 4630618117) (lf 4630618117)) (node (lf 16711622825) (lf 90169483231246) (lf 16711622825) (lf 16711622825)) (lf 1843423) (lf 3318163)) (node (node (lf 14161207443) (lf 109963243782196) (lf 14161207443) (lf 14161207443)) (node (lf 1613893) (lf 114360215797796) (lf 1613893) (lf 1613893)) (lf 57731273498665) (lf 3195211)) (node (node (lf 15100797081) (lf 1117024664419237990) (lf 15100797081) (lf 15100797081)) (node (lf 6375989263) (lf 114360215797796) (lf 6375989263) (lf 6375989263)) (lf 132507192058031) (lf 1116999920173121560)) (node (node (lf 828755251310133384) (lf 8707908112678497615880) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1794139) (lf 8781695121958818873412) (lf 1794139) (lf 1794139)) (lf 17114816747) (lf 136352865214584))) (node (node (node (lf 9597689991) (lf 1080980469271134236) (lf 9597689991) (lf 9597689991)) (node (lf 68723570860085) (lf 7231862345302922264590) (lf 68723570860085) (lf 68723570860085)) (lf 59930162520133) (lf 3244303)) (node (node (lf 12416393353) (lf 1117009267364134996) (lf 12416393353) (lf 12416393353)) (node (lf 12027736550504384708614) (lf 108864268189756) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 136905372803273) (lf 3359079)) (node (node (lf 55528894308389) (lf 84671522357256) (lf 55528894308389) (lf 55528894308389)) (node (lf 184724396580942) (lf 8191345250811324891172) (lf 184724396580942) (lf 184724396580942)) (lf 132507192107217) (lf 131951865454620)) (node (node (lf 3154436111) (lf 114358605185036) (lf 3154436111) (lf 3154436111)) (node (lf 68725987057749) (lf 8707863116264642429008) (lf 68725987057749) (lf 68725987057749)) (lf 139105067049149) (lf 131956429316192))) (node (node (node (lf 13490135177) (lf 131952939434024) (lf 13490135177) (lf 13490135177)) (node (lf 9298023808194401632412) (lf 7305757407988951777294) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 130307766132901) (lf 3244337)) (node (node (lf 51129237069837) (lf 131954818678848) (lf 51129237069837) (lf 51129237069837)) (node (lf 114912455598217) (lf 127556637229126) (lf 114912455598217) (lf 114912455598217)) (lf 16846266603) (lf 3342703)) (node (node (lf 125906229502117) (lf 7674584199774221926408) (lf 125906229502117) (lf 125906229502117)) (node (lf 5704933445) (lf 122059079008326) (lf 5704933445) (lf 5704933445)) (lf 137455329886418) (lf 1116985075893731368)) (node (node (lf 11363716799950966136868) (lf 103363488743436) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 1135028616763703452) (lf 17114816735) (lf 131954818351128)))) (node (node (node (node (lf 1204363) (lf 9297915703657241051164) (lf 1204363) (lf 1204363)) (node (lf 8120639541) (lf 8117504218126684389388) (lf 8120639541) (lf 8120639541)) (lf 9371954918370892693662) (lf 16980385985)) (node (node (lf 9961593105864873598986) (lf 1080987067146305576) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1581121) (lf 8781713106670514438158) (lf 1581121) (lf 1581121)) (lf 131407277777063) (lf 3547567)) (node (node (lf 12819095707) (lf 136355549610104) (lf 12819095707) (lf 12819095707)) (node (lf 1925339) (lf 7305649328194964455450) (lf 1925339) (lf 1925339)) (lf 1135039063399415980) (lf 3506559)) (node (node (lf 7046766629) (lf 8560181037701221892104) (lf 7046766629) (lf 7046766629)) (node (lf 999917328870719638) (lf 7674737355146901635140) (lf 999917328870719638) (lf 999917328870719638)) (lf 1693419988130267192) (lf 954870336271843392))) (node (node (node (lf 11074117765) (lf 900822190524940316) (lf 11074117765) (lf 11074117765)) (node (lf 105016045559963) (lf 108861181181966) (lf 105016045559963) (lf 105016045559963)) (lf 1843409) (lf 3178761)) (node (node (lf 5838725143) (lf 1135009372222488634) (lf 5838725143) (lf 5838725143)) (node (lf 11953940565910645915652) (lf 129753378816036) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1621361843598311464) (lf 3260753)) (node (node (lf 15100780697) (lf 76974940848136) (lf 15100780697) (lf 15100780697)) (node (lf 16040730831) (lf 130852890460196) (lf 16040730831) (lf 16040730831)) (lf 140203773485231) (lf 878300893853155356)) (node (node (lf 1044936279962468488) (lf 7305550241306580729868) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14967087323) (lf 8707800060372300988486) (lf 14967087323) (lf 14967087323)) (lf 16846119099) (lf 1008922874092453972))) (node (node (node (lf 10134610055) (lf 9371954881531346681884) (lf 10134610055) (lf 10134610055)) (node (lf 68723839311901) (lf 8191093037137563779086) (lf 68723839311901) (lf 68723839311901)) (lf 57731139018789) (lf 3490073)) (node (node (lf 85232590831888008332066826) (lf 1135030262943416416) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8486466157489772093634) (lf 127555966140476) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 9150666052579048063176) (lf 3211625)) (node (node (lf 10773348927599102173188) (lf 108860778528776) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 15101206729) (lf 107764756545596) (lf 15101206729) (lf 15101206729)) (lf 16175177961) (lf 1134992877333479452)) (node (node (lf 131403384938639) (lf 129751768203276) (lf 131403384938639) (lf 131403384938639)) (node (lf 12839492374438441861204) (lf 8781713142954398154832) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 16980484317) (lf 1135030264486920288))) (node (node (node (lf 106507) (lf 1080969474959999016) (lf 106507) (lf 106507)) (node (lf 8523358271) (lf 8560172033800502018062) (lf 8523358271) (lf 8523358271)) (lf 134706081079461) (lf 3391797)) (node (node (lf 10537361549) (lf 131955624050772) (lf 10537361549) (lf 10537361549)) (node (lf 8560226109437932765320) (lf 122059750096976) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1941613) (lf 3252619)) (node (node (lf 8412526040113757855906) (lf 103363220307976) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 134705007206597) (lf 122059750096976) (lf 134705007206597) (lf 134705007206597)) (lf 8121131061) (lf 105564660129856)) (node (node (lf 1098981675520925860) (lf 120955675049996) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 53332690001951) (lf 140204578824415) (lf 8265096191712208519192))))))
set_option maxRecDepth 524288 in
private def p20780 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32dc2f585910b1218c42ac8a23034e309c6058a0d005a0b3265bc62f0c5a15642ce8a23034e309c60584c1141a00b465b4bd3864e0c342e18bd30b8e289401784370bf2024431786490ab21c3467a8bda97a70c9c1868a1f005e10dc2fc80910c5e19242ac870d17a633d63208cea99e70cbc1938cf195fe33be1928cb499db0d9c2bb4ceb834e302a674c32715b11bee37d85688e3f00740c046d397a2288464f8bd68cd31c7c369866899cf0cc41938b0499cb00dc22d863499c70f8456bc6c70d75190e3218ad699c31b9438686ba99ab18bc65f854c943700dc4ceccb1011d190e4ce8a1b19aa2be2039c6ff0c8601c6039800100e12a3617a8a8c99a70de462f4a1b9436334c57a8337147d33661bf837d16f5286e50d899d19a6170c21683bf07e20c9466c8cb519bf17e4632841699bb156c1b14cdb818e0e6a66cca3f06722bea66bc18d03c9334e0558a1a951b15941b14a1b95e2286c4ce832d19a6029c5464cd58b8e2bca669c329065a286c4ce85c3021232040538a8899030efc6404cb986462dee27d84f90aed286e4ce830d061632e450d8b75193e2dea668c12919512a3654685c7150d286e50d85c7142932e66688cb915e13346578832d147e0cac1928129196a2bea666cc9d0432168c3194bc1979a2f0419a8bba979b0cac1948bcc933b26740578ccc933b26745784ccf834e01ba654c43719511806300841c999b267457880b116f627ec130898299971574664c5f90a99331e0e8882c998b15742fc8cb50c5e107431885b30b1217aa661c5b50489330615a8576997f075414f81f0997b1a54328499d933a32ee1968a3e933b2674194812915e932e61948af48d8f1c343634a4f802200740fa499d865a0cac194832506160c244ce8a8f151a2a2453b8cb50bf2141c54386e90de61b2421b841d0796293c07c842b07c532de22982cc933b2b5c1958329064a0c3418580a9196e26844ce899b193e029c4a04cb7814e2dec13089fa93470efc20e499d933a268c65ac3bf0bf210bc20e4cb3855e010423d82c884c300bc33041f584c207d40e8817c9963194434a86c306b532be017808e995b0d6c0f98ca1991e1b02330c30b194112f625e82bc811b023432386490e161c34330864101be002c0374cab805e01ba654c5f90839177601e807c8ba7174c2ee8576994f017417682e2994b067c6164ca38ff60ecc4924c6d98da0a8a650cc9b011d327e2e380fb0a0e19b40484c9d854a0aa410c4c9b8cda141a375c6d10dd6141a64cc42b144d32460178c90992f127417582e2992b170c2834c938c6614ec3164c91834e30aa647c6d10cf132360948418824f048c093821899171b44375441f80860b2a20dc41f062a106a29cc317063e1062298c5390a620c8a644c0c50731321e11b81be990b08b410046538ca61c2c31f4c83842208340984c8188620fd263fc04918fb023c324870d0c8201b263dc6a30d7531e601b8c77811e31d61a98c738ca21a543614c718526090a637c6ff0c85311e1ba83f08e2f311c38b46858e1a1b9211ec68503f1037606e823c98db1a5c635c7190e2d31a61de811301bd319e62e808e8d471c343514c5f855600dc62f808c98cb031c631c36707353186155808f18bf0aec62ec6510d2a1aa262dc6af0dfe195a62cc6cd0e161ae2340c7070d011a3e38c868e98af0a5c0f14aa781ee2a9a62ac4c918a7063c2564c4f8516313a628c4670aed313e0c681e2989b0a642a54c4b81f62b7a135c26b045231262ca8200988f1c6438047058e0e1c12620c089188131161148200988719fc381469d954a03dc56d463b8c761a72620c28904851b6e37c86da8fe3111425646858d3219fe389867e8c7b18f4342820a8daf1c6436b465f8196086231cc6390cbd092e2dd857683d316ec12541e783ce084c0f447ed8fe20eb43f64197829a065a61fc367070d30f61e280ea987716d41244c39818230de1b383988eef162c400476f8b2617aa3b6c76f0eee0eb43b64c35832211342554c258ad615cc1c248a186f2290a44dc5df0c660fc444ac2370b1a1692447c59709091b8611a81be897b1a9c25e86378c6e1b82403cc25184e201637386718dfe1a921c4c04105910b8e15882e287070e0c2b7838883831be433841bb8376083c0e04801846e16923ffc7ff100220141d08806847308e42d248039006226c45083a11129200e401889907462242401c3a7075a223a3ffc7fd10060e8c3ff47fd874e0eb43fe4c33886a107a618c195185f11142554c2d806a30ae04781ef185319243868674984f0aac22d8033057918d6047864b0c6a1a9415e4c2588b61412611c6f30d913086155846300720af260fc3690aed307601881a300dd306e0148021067e306627983228cdf1b443374c17878e15da60ac0551827076c04e4c1187960c8a104c0350412023e03f808e981f00e4606c19d1817013c037409d81020272355c70b0d553026105867d0e321a12603c0550139301638586529807035410c4c018e161982336c6eb0da2193a104c15d0c961bfc3364207840e0824151458387ae160c2e64bff831e0862125c29504952ff614a85bb048d2fee0b18173005501ee11a80c107362fcc06c834100ba01ec1714bf98a862fde0ca84b0926f24dc25b88a897eb063c2554bf381820e625f8c44109252fbe0b0816d0055) (ReplayFast.packedGroup 6 0xac46984d3d80ce086269dc4f3182302246084d3987ee03bc149c293198534de6918092944b0d0c5124d35893a138a699c1c7007e025a698c4f3101d34b60ed8d2c9a5f11d44e34d219a4227c2696c3370226027a695c43d07e934a624682e69a4f00dc22f8d25811e348e62e82bc9a431954324808e9a3f13dc27a85769a3b063468c4d1b8a3e0c8c2e183b707c934660be818108fe080268bc5c307bd34561c782d29a271b4c2bb84f70645344615783229a1f177c2904bd589e60d0c2a98bd499ef0cdc67b4d0d829e126c2284d0b804a0602684c481060d341e11782009a0b0b5462d89f09a07067436fccaf0dbe32aa680c00d041133fe08e80a499fb14341914cfb879a15da33dc5e50baa1b4c33d857699f30a4466142d785ae1b7c6574cf78226026a67ac5d90aed33ce2ef851a99e30bb424089c699df08ac2cd820099d7010c24082cc99d316bc3014c518266029214ac2950b76180a36ac47318a1119623286d50ad1339e36d820a99cb07540f74ca9867232a266fc4f30aa6147266dc1a700de269c15d4c038b36321206bc0d71805334e1ca80ca99a332f40494c9788be0af2386c5590e1a17e464b4ccd8bf2105a123c5bf048d332e602809a998f0dd415d4cc5893a0b7a608c347182132de1638cb58b2e121a654c0491825325e18f8546991b03dc0484bcd829e2f3236cc6ef0db132261bc82ba98d30534015448388e2120c2bb4c5f87961c3261ec5f90c5d30ce24782d4985301240364c07805e024a5ecc03705752f5e1c78a1e97ab12742a54bd38092026a5e8c34305c12f36235849908a12f061a2806301492e0e047800101392dfe2dd8295048929460ed89f08e0f044c383800b0135293e27481db0a59289624e82e29443018c37c4a1f80aa0b4a506c0490c8e301404e44bd855612f203dc36700f51ff619383548e3301fc669471385563392388c07f18bd1a4e1a586928e1b0d1c654470b86963342300c3470c011c1e0418c688dff0ecc3fe42bb85560aea15fc2ab057d0ae615582b8857b0aac15e40e181060382168c2ad05a10b5615682d48dfb12d448f40df8106037a04fc081013d026e040809a85a70ab4169409180fe0242049c07f01251a7e34f86fb864e2f3237cc343192d1a561a38cb48d131c1c344465b8d2a196a188c70d062119ae386866a8dab1be436a46ef8e261bea366c7130e21198e38986628ccb1c6433246c58dfe1b12357c6ff0d5d1a2e385868a8d6f1c2c37746b58e161b322b4c6fd0ad10c4635b83108d171ad4188420b8d16082a344c68904151a1e343820a93e30ccc0408c06938f00f416449ab86de322220fc2af083d219e0448c3c81db022407640e9811203a2077c08901dd03c604480f085cf0ac417342df85620b7a052c087014903ae04480ea86e70acc1b94097810a025a172c2b105c90b8615882e088a30ad422842c5855e0b12166c2af05990b2e15782ca85930abc1644777855e219a26ac4d50eed0e2615783888de70dd41f946cf8de61b3a4d3c6a30c81219e021837f09060b32407c34306451b4e1e186d28d5b0e3c18882d30d6e1c3435646f5862a0fca368c6d10de91f9e23484790aed1ba61a483bf0862323202dc05900b60862373c347077e10c420c4651900a1412322c6950c89061e32886950d860d520bfc1b10431005e0c3801702fd1b4e1e085768c6b00dc31a469f97820cbc1988bd8836b06d410c468d84161a7c3464643807606cc0c342c7855e0b1a08cc643066604643698a3a8dcb069c03846df8c82192638686488d2305bc0dd467b85660c8a183c2af00860b2216bc02f19d504663218333065e1b4c52281f5015e0c94321833303ea1b4c08c833114961b7c05884350bf21574348829f027232a4619831f07960e2c665854703aa123416b89c701ea294216bc33306160c1c0f886750cf61c3434a86e50d66141c16b85c7009e255236fc0f3086a0efc65a8cdf07e504660fa80af0c860ccc19881f50da6292c19783250aba04640998cc68cd30ebc1f241198aba17e421a8cc502820514433880f0fce0a1c05e85f30cd20462369c0ab03e91b262e385068d4b00bc0d3808f185207ca046c02f01191a4e2fd81e10a99091e14982468d2315742fc8cc50c5e18c42c485eb0ae60f2466d841683eb190c674864306660c9c52080a70c860cbc19381f502522dfa0fac64319ce0cbc19381f519e219e64eb80fb15f90c3634a867a83eb02a4321832719ce0cbc186830b03ea250c4d389ab19de327c4d241f58d4a190c193832f0d9207d45e88a2117ae171c13041f58c861a94364832719ce021c192830d0d222894048864f0da219e434981f103e607540cc819d014a2d4c008801d00c2017c0fa8c9d17a51a4632186a50d920c9c043832506161a4419385c716f91b261938ce7010e0cbc192830d0d9228845eb82610122170c32786d1087a19e40f881f303aa069c0528bd500c2017c2ac8c9d0c5e17ec66646c999de339a348c2610a0e1b94374870d0de619d434881f103e607540cc819d014a293c4f846a58152190c1938ce7061a0c2c67986a51286269464f89aa8d4b190c673832719e60cbc186830b0da6190c673832719e60a7c5e98b830c860c9c192830b0612141c37286e70dd21c3437f86f30c821b7c35286c904c2287c1f28375086e17e4668831b0792)) (q (ReplayFast.packedGroup 6 0x37dc4b54cd188da11f4571c6d307e11bce07986f2808b066c582804515f60ccc0558a4a8ddf031c1cc4045808a1bbc589452388ee148a377c3371496066c0558b0485e30ba41634045961a1bbc571804505e2278466886cb058e2bba668c19b160a0ba457786cb86f23182022c19b160a10d4022456587c6334436540459632066c582804506f22bbc1748041008627842b28ac0808b2c6402282f1833602bc582404593c20114560804318c22bba022c9e103362c140aa856505e20ba4022456583362c14192830b06c619b42b24ae38dde2c640cd8b05064a0c2c1c182e915c60b841c883850b2e0b241c4804313c22b046fa866d151a2c5a6fac19b086a2c12571c19b160a0e0c17483250022019c1648597070a15d41c882df0956130c57145658aca2c5a377c6ef15de066c5828b0d06f237d4178896b00660aec3548cbd1bef066c58280af195e27826fac19b160a0c9457f4d8381720dca57fc4330ac60d8a377c19b160a0c9417486ef15c710d41b146ef8336158c58246878b260e122e2c1a7033a2c5c56082eb08f60b220cdc19b13c20cb40538a4a8543178429141a5877e10bc6c1419b833625ac19680a91495066e017808f0c921aec325867118de193c647832715f60cb45258063069e0ca457f83251bee0af4630837506f20dec1bb8b0d025210c4052835b03aa0ebc038806d1bc637d40f881a50336012c5718b190542115c33086870b8a1bba6fbc02f011e193c6478c8b064e2bec1968a4b00c60d3c1948aff064a0c2c5778df7163204a4052850503aa114c64881ef033a2c5c56082eb060d37de017808f0c921aec1968a4b010e0c9c57d834f06522bfc192812906b6108c2158b0d077e35fc2ef8d1107220fc41bf8d1e9beb31841ba8379161a0efc6c14aff95fe0cac5894d3d80ca34f26ccc1051b3137ce07a87069be3010416648dd91ba0ec446a4def812a07426f6c6bf06a5203e158880e9bd7018c1a282e0998b0d0c6624de981820e6a63ec049005e31f26b8c2d51b020d52665c02503052a7601e82cc95030ccc50f4a63865a0d4a039c0730c9529860898bd2918b231452b8a6108b6298a462c8c508be118c54e48c59502117453f48bb821a025a45ac39b1ae20e62412c4831047010c1664821904622d4410824f104922d6411825104aa22d2459c049199601ba411c8231166096c45d48bf821609da45ccde9118a22e412788be9bd337a445d8257116937a6129825d1165379e019806c9bcb00dc0474de38216178c1fc47079802301419b87069bc3116c15e4ddf8aaa36a26eec19f033a259a69bc4670da5243601b8d36920f0314015490389460b9a3fcc59b04051fd62ed859707f11fce3f989030fea0e9c3fc490387560ea448647f392061fcc1d989069bb70cb404f4dd988520d6619483589baf0cb41aa4dd598f60d526adc57f1ab5318601b8c6099b700c4498c04900dd24b603282e2925701246d549298066336a3ffc4cb0b491bfe3ff86ff12520ea41d2892c925324ac1d789308dff0ec437f83ab1251374e26287f09ba3016c03e4dcf910e244c25d891e9b9b0cfc2ae83629b9713a4195868a9b0b36141ab44198222106206fc0f70776037a6e4c3b906520c426e3c64b0c9219c435d82bb06a60dd421183f89b8b0cb45e94dc380aa0b526e0c42b06a506f611a81bc9937326c04948678206219a6dfc3cb02421062169c04f05a536f6215837906a636ee63d82ba9b7300dc0494db789ba20026dac5371b6706542554db1879603b26d7c5b10b660c8a142c2850bdd2896179805d1449246e08483f2922b135444a82ca922318c43178589100119b601a845d0cd918d61558634911309fc151488584fa0a8a441c9111112221425a88829223245425d84b91221245648d84b712293166194835118b2101a403cc27100e19c46d6c30b0d7a0d526d5c32d06aa1b0c04e4da989e6147a6d3c56106c536961df83470645368e01a808e9b430cac1aa4d9f9b021ff2301c29b0c0534e669c80ea9aff0efc6bf4d9d863e14726cdc1031b330f141f94d97863e0fca6cac42f199b0d1c6664ccb999618fa6c9c5df087a0fd418f851a9b2315d427e4d898c92362435d83529b1f0fc46c6c4f709ea0dfc6c5c37d0aed362602786470c961aac637806d07520b4a6c3cccb0d711b0e32d86c29b0b1a2c35c46458c8a1b0a605cc0b05a9360e2ef83f09b031abc35e4d7f869210626becc8b0d820d52336c5050cda023a6bdc02f1af31ff46bbcc73011d35d61dd8310981712dc6054d7383de027c339cc050ce511261588449088a00ac17282e3068226aa65cc2b1197135c61a082e2991300cc6444d6f89e615326b0c5991ac119be15e86a70d5219bc322815d1adb00340374cb385d632ca6b5c303071135a6322806e9acf0f241e38d509acb00e423182be9ac70154199809a9ac305dc0ff4d2f85f234ba6afc5f90a8d32e61a18cb89abb076c04f429381de0a4c0754c138672304a6adc21f0b3d356610b81e49aaf0fd41f985930b6215da2e5c6cd0b9535561b383849aa70f3c1e68d5188da11f42bb4d4f87420b4a6a6c191089a054a6a5c46303693526063839c836b13a428241ad835a06d26a3c3350d1535161b7839a9a8707b443a4d41877e0fc269fc6410c92301a0b4c169005530ce02f806104310cc61988c329a63) (q (ReplayFast.packedGroup 6 0x26d67578c6d06960adc5e5806301520c14171848d006e023c6bb8c611436193c19483ad0c6e2fa44da81a7097d2f2e01b8ebd011e2f2c32486bb1bb131b675782b701520c1409483fb0696149476280630be737845e082e303aa150c6da886b12460a1c01b808b011e233c32781d1191e17cc1268e1b18da07c2762c0371cde3af434a8bc49d870ca42148c789d13040c7444ec1854e04040a54ebf856a053c01541fb83f60862430c4bb10c13ac61958eb09d7b0c9c73d44f182160fe2277c4ef09e13aee0d38b149d7313242b34eb783a2233a75ac431077e1802759c3490252029229dc53b0a861382758c4e90a553abe05389ce9d2f0e2c08884088577171c284400386f210ac1558dd90d761a8c74b82bb00063722756c6bd1bb13aae60182010b2a0fe2754cce10a113a9e3558d149d4b0e3c3d34c95820a0f1464a83f69d47129c1734e6f86f210ac7374de78ffa1aec35185c50d7a31bc35c86ab064e0b4c1d28de69d431a8c6444d6d80660c9c6de41599ada056274fc14f08a13a76215835a9d37171c74cc4e90a0d3a5e18786a30d8e0ae615c850107bd17fe2ff85c09d2b150c1734e77810639da749c39d0dfd356610a8d589d23322c2844c4384ba310a05ac0b50055194601c84630ca13a3e273850699a700e46de4ca186aa32840f74c7b98f6334a6d6c1af03520862610cc210072118c3388dad0ca13a3614881e49d1700940be41e183c22f02146ce8b17820a3414d862c9d170a64145862c893f372c35c417f835605fa0cbc49f032d3a261e280ec9ceb020c73a4e8788c61412742cd57064505a60bd81689a1700546854e83877603dc1f14e81863e147a73fc11d01d931760498c5d057539f6195832917c539ee01b8d779aee0d5273cc51b063e0fc273bc3291ceb0ef4345404586560112739c5610a3533ee1e78cfa9ce3114c31a4e6f857631ec1ad4e6d863e1482735c6bb06b139a618282e283ff16640ff4e678ad615c42444e65818e0862731c5e902163202730c2bd18f60d625c1c32d17051c361a3870c993f01fc64f4c43843e310a3e5c0f30f95316e21b8c5a97af0ccc5eb4cd38072325a032c06519a5380601d8e009beb09fc2f84dc38666370a25bc4b71be92bfe19e8afe92070d0c48147ff8b1a1ffa6f1c43d1bc5317e0908c5e8ca3194415e412f869204bc14c80a49cbf010416347f9845a1fe272ec0c118c52f3627c8bcc9cab39541aa4e5b8402005a72cc2b10645395e1e2880e9cab31ec15e4e53878a040c1fa4e51806e3852727c0371c9b35dc6eb440987721022626cc4d0a8d36e61968dbc8de72f643798db89c97010404b4e4985da271a17bc2f7138d391e1e18d509bcf013c6f3419b864e066a60ac101047e047c07444bd82420f2c08080ea8663015419983311829123e24784bc9c8b1aec721c32d1b81390601b8dbc9a8f0c8c660c2b31981337619f8cdc984f069c6a38c269c7f00cc6de4e05806206747024e3d801a057271dc2f51c7311ec1834ded98de1af46e04d15809e34526d3c2f51b4d0f861f08329184637b271bc03d05da0b1a718c1a3048f00c470340e781ce091a6b4c19d1c0d026e19b809a9a8f35a43544cf986ce0e5a2a7c3b91a8d09a61348cf88a93153c18b8548988738c46218d5a98d30ac40338c689a2b0cbc68a45458a7e151419145cd8b56173271ac57d0976089e113859e8263031c09845858b0a07e2719c08904860924106856b0b4938c62bf81f69c5f16540ff479b821638b22f8c5a90be11e5e148854c8f1f1e5c3c7825d0f3538b62f183f49a7f00bc0248d3f00dd38ae2cd8c3e9c4f163c7134e2980a2014c3444e27845e16923eec22f0b1e07fa3e5c7cb0fba0f743df406b98de01aa712c5e90a3d1f2e71283d907b61f2a712c74b07ae1d7a711c2b1056637a2710c58d0471387e0ca81ea98b717f4095841c8663316c1984e1d831e06e270dc1ef044207c2086c10d1c19386607d80909c070cb402481a71c05385e0d584a1032d385604786490d7636822f3c5e70aed38461df833d1c21384e0ce81ee811b01fc0464e11885a1072707cca903b619ca530c33714c119ce33981ee9c1b00fc0e180969c0b013c70287fc9c1701541984ad795ae0f8a38fc0110e3d382602e82e2895311142544e07865a01241aa8e058c8a01ba701c3550c8a32aa08dc0b5023603aa0fec22b03f938060d4814d02f937fe23f846f0aed37f609d80a486b3109c1ac4dfb86560ca45da4df9860a0cec1804df5831212522f9c2870be5125622084949bc30d2c03184a305c5302e01986bb0d721af435186ab18de302c15e4c9b86560d5a58cc1431a650b5619982d489e313a427884648e3b1c742f84b139baa378250fc477038e337a2e2c0330575106617c89c685ab1aac6028055143e026c1c584188337013c16a4045808a066c58280ab016202bc6fa8a4b12d627843258049066631bc57d8cab05de069c58b40458b8a2bbc022819b160a0c946fa864b0ce231bc0558a4b066e2c4c1df80b112d602bc4f0802f009210ec18582bb19560dd40d383f307e22c5c07985c31b4e326c58c45c583362c146fa864b18de02ac52580b112d602bc4f0802f009217140218ac11bef067403745c583362c146fa864b18de02ac525833315f602c44b580af13c200bc02485c500dd37d60cd8b050162) (ReplayFast.packedGroup 6 0x228a42dc85b0eb5217e03383431d45216e3a583ad0ea521663a5875b07461d3a417c14d0301203618d83f28fbb163c72d87dc8d3b1a7440689d090570b9417083431869139623b84e4902331a425546fd8dfa2462406c69d139603e44ec44bb897624dc49a480b87ba0f6c3e04289851209121ffc80b07fe2164202885e87ff10041ff885a9017203440583fd102115ae100856b048920a6415882f07ae20a20f5c18d014607aa765c7fd1b022a02741c03518ed348e01c8db89a0b10cc5464669877619a47414ce199c23682666c33315023d841c5831f199930660198d23195d264602a83331a0925e60b58f6a92670fb41c147039a9226ac1cb836d01e119de2ab83628b97021c1a58c1882bf10f42ef83f882b715fc6ad85cb0e05056601886750cee19ac6378158800b057c002815a914f229c4c88978914f067c0ce89ae914b103c6a445718aea15c41e8444f846616920a9c02902a615d42b8844f1d9512ee25d88a5096a229a25dc4bb097224ca16ec9ab00560b74064839c836f084c10681b69eef044c4594c278066309a7bacd670a1e34426a3cd630d863b92285c5d50a1617946a34f7389e60d1c6884f7183aa3ac264dcce119353dbe5bd8f1c885b10b47b6c33d06c53dae1158e2e99d30a646744317862a0c5c2e04f23807a3c8a7b4c0631d6530360188c0c9ec700f4176805d00f925ce4b98d35833a26460d38abc92e726440cf89728357088c44241978356065a2adc55b1a69395e0448e56949f0ce45274f4588623d8a78fc46f1e3d3bbe01b8eee9d6b04ac75a4d45818e3d12062c0c51a89355e18f8d5680d706740178da30412192c006806a9ecf165c1c24f6596fe106a7b1c3bf12353b5e3558ed69ec301542fc83471a0b15342a381d5091a341279cc32d1e710cd627483350a553d7e32486bb1d3939163248e449ebb11ec7244c7b98f60d526fbc0311bed3bde2338ef69eb701047824f1f829e128c78f4cdb833a336a7acc1db1b5530a61aa864518513d5e0178d769eab1be40088f049ea7071c28e4f51989a078a750cca91d4219526e6c43f1b993d3e0ed8ca49e9b0c5c28d4f4b8aea15b41c24cdd85ea3372177c2ef19b9357619c8d5c9e930b7c7a3c92d186d3d162078c369e870cb458980011b553d0610681e29e7f03dc5544f3d8bda101a553caa715d13cee1ce87f295572aac4e941eb852e07aa339c6730139112e29e819508953c8e72482ed00ba11247914f3988520d4c6c08bd69e6f177c6954f3588a637c2799c3470bf21542798c11901653cbe0e488ba9e5b00440338c2f05913cae0908866825b04b420e4c3d886e30f266cccd91e393ca60e48f278bc2377a792c4331b993c8e7248cb51c6d3a562088e94889b0cac6e04191832211342564f218b1a355217bc48105ed3c7e27a845081b3085c06c4c0b809e0c9c605835498cb0efc6668c650d293c761578da49e37304c78cc6c306b53c5e2ef8dde812703dc0494f1586de031405d409b8092026a6cfcd9f033519b601a866d061635da789c063068a0b8a788c1a71c0d3c3e6d086c319513c360ce8c2c9e1713cc6d24f098d76375a783c0351c993c1623a82eb05913c0e1a780b29e0336ac0008e4c9b8f00dc486808f01e6371a77fc4750a35190e0e284770c853bf624081ca9a9f353c1a94efb84ba094c47243e5861e0f92424c2eb1d5920f6424825710793be60e480969def11cc68940098012003c6e542cb88a60dd41654e3985d638e2225c44b09553bd658989dc9de700bc70a4d3788e634da735cdc91cd53aae1168eaa9c8f0f0472347858f0a3452756c47505891e163578eac82af1dec0ab8784818303041ce4ef193a63bbe01a8ab299c333840da448f88be123a555c37913b121461958329145d1a7634e80f501f62aaa425c3bf085e212a426c0f101d60404122484b8bbe286a2f3c84b10a20e9c42645d78bae179a776c91f123212e44434eeb8b2e0e042ba84889dd30de45854265802e342c1324ee786f22c22772c32706a53b8e05c83869dc30de457e4edf8bbe10f473c471981f61c6272ccae101f62c2a6fccdf91cb20c0276ec25d106d349619e842d1a4936261938d889d9f0cac54d4c7f98c200dc63f832d1d9d3b6e17982e08a4317a42904ed9851e153276bc3a115013b560888d629da703bc05c85769da30bbc1b1419780c2065a767c3af18f13b3624e85490c221382765c3d106453b2675886d10d823682748ce910c9d3b1e2cc8c8485cb0174172450389d2140a625cc4b1611116e231845b15793b161dc83de893f127c6d0426584ca03ba757c32d1bae1b0c04f4dbb861e0f7a69ac2ef1a6936d61bc8af29a4b0efc16a48c588a6349231ac8c50c69331e6638de28db316b436c4d7986ea35066dd835498bb195c3578bd6979704440a546f38c921a8c37940d9841e036250dc03707e20fd41ba80f318b926d62168d40823304645644073833a01cc6d145f382521c3208cceaf0be626d401b8bcb011e35dc32483290cc21aec2e1835b08462b340948a1b023231b62ac85f9054e18ba5e5cbcb006e35dc5f4c32916212f2e0948ec51437127438645f38be63abc4dac037008a35da2f9ceaf006e26d43898d7706522c3c75789b50e2600dc7378d771af231841ba8a1b00c60ca41a58525056e02a409483050be5286e08c8de31785)))) (q (q (ReplayFast.packedGroup 6 0x99e2ef803f090211dc58489dd0d962baa0b9c03b007e120423b845302e6259c4ee8c1915d505ce2ef848108ee143428c85910a260e0c0b985a50422173c6ff826705f2231c207cee115cd0be600c8013002a0d8c664831506760e741b942678a26178424085df070600ec01f802d0a32114c13382bd0d5219c465e86bd05f2258c4ec88cb0852301c6d08b070d3a317c58642f986f223fa133cae90856232a0b9c4810bbe0e0c0b984770a263bb424682f9081e23fc1338ae9090f10ac48542678076177c016801308a60af435086710d561af41bc89631b42066c6ec8b0d15e62c1c1338d31079237fa207c38315ce3b8447f42f986c60cec19f84a885231a7448689d084d31a744274267802600441a182e106da34c2131c5b318e508f617c8866845b027c0ed8001185507fe1758cc483ef1a04382859f08ba07da0e1c1c31c9507f60048e98831f16d42f5413f84a2096c47240b58fda0ebc1d988d680b3022402c80b4825b0f2c1a4812c826f0be417684ac81c702f413e863c81b70ebc630407b81c6036c03d892511f207f4493823d11d6248c2bd8855044a04dc2cf813f0ff60ec41d589011212351443687dd0d2e1a3c2d588f304c6063c1088437186d063e0c78d61122d04fe259857b045a063c48b859902ee145414881ff090e1fe438782630aea240434788f3027e099c436418f9c6a12d4446891d031e24d209bc2250e1218ec442886d026e0894384863b110a09a4436429182ee08b43fc81ff1202098c1ee893711e508f611e886d124a01ec09a87fb04d30ec41d58f97120108f649280db03fa249c47c857b044a08f43ee41fd9246187403d4137826e1fea09fc3b107461fec484840f17e5036e03d88f9124a038c42a80db124e0944479826911c6096c475897903da2232071c14300f5036e126825f04ba094c42a88eb11e604fc3fd80db03fa223206dc24d01b6245c2cc81770409036e1268e350e021994148820f041a07b447180e310da090c13e80bd01b6045404c81e285233e4c12682910ad501ee469807b11d619fc492890f0c5a09bc601857e81c709a4071892704be215233fcca3121d01ee492890f00f615fe1d6890080f7249447c890f07661fec7cd83a71212356c3b7857f044a01ec33f86991f2901ee25987bb03ee05540cf888d046a387403d4f9591f20ecc3fd876f044a3e527cdc92511f2243c1d987fb0ede0894384863b1f2b221409a886c8edf096c12e88551f2a249a1f7c3ef0edd3e561d68901074e0fbc2c98f949f330dac1b482929f2f3514484497984de25e2133c24d04da09bc42a85ab124d038e13380e283fb05ac0fe4f95870a0d9c4844f9383da238a7c8c3bf07e9061e0c3809087ff050409c83fe9a7b34f41734c33986602927c7c3f5184930261d787248b0b30242c2421d843a07e27c6c19504313e2e2a381950a992486240851c91e323dc490825311e13e2627985530a8d3e1e2af85cf0a353e160ed8b729f07330436985ca996332c46d14c77865a31da716c43d1c59364e79b855f1b253e060a585a50152320a224ce3706fa0dfc724805d05da00f419083c3089215da7bfc5350c593df61538c3c8baf00f417c8419058e11a423c837d0da6175c1fa4d939a6e364a345cc0509d21a2c0078c12891f067c2474e858da63a12723ce471cd93dee2e18e989da315843f3c33b1da100761e083c30fce0b141bf8315063e1b4c24d8451003a0b8a7bcc4a31d3d3dce369837d16f634427b5c3c106420c5477b4d679ace3dca79ac3cd1bfd3a8e0198e549cd3173c2ec8cc08cdf00cc33748c5842608340df46ef806e17a4462851a8827104c3774e29831614a45f8479b877e1e6a6c3c0011b0d0f8621383b907c1102e20581d50bda15326f0c05d05e601f26eac19d1c1d36161828de09b030cb46ea4d7d86da10441e84867807a271c43382c706d61f9a683cd630d861ff22d5c5ab01b90c5e1e485f7062e1072664c33d078e0c8a639c36d1bfd309e0248c2698e3019c25382e298cf155c2a64c298b2628361b483849393114c6794653809224c43298c12934735f474c4919868e1554664490780e20eac25f47dd844a2212117c22f0fb919761e48416840f088c32e8699040e034a2c7c58f1a0d038e0718c708d7f163c117820281930324483452786ce22d2187c3751e690b461c7830f061610a435f86cf080e149c6ec8d8105a11afe35f8dd88e3b0cb419589c887db0fb41c046ed8b4a12ea371c063068a39a235bc349086204a44d14673941a32ba186c4e90a0a1b8c3768c05197a304c000808e813f076c19c867280130cac37186b70dda0c3460281db149e304c04f81f11c3609fc00484031c5216b438e48df865630140ed8a4f1826027c0f88e1b0b5209fc00484031c521c7246cc3291aed23561de8d84914731cc65748978df200441758cc509f60b1c16483670fcd224e1608382857f00dc63382be90cb224c1ee88aa90af215c42e83d710c920a62dc8c168be300ec2f8415982b207ca40dc32d18510f6e41483db11b2237a1edc3dd07b6235240cc89710360f6c1eb8818912f225c45183d9103d206e48c881a91b30f6446c4e5b86420c6c015482f878a0f0405d45f1835220ba140c0371cdd037614080dc8803100414385f0926f09642e6493582d613240dc46fd8dfa244a48cc89107ba) (ReplayFast.packedGroup 6 0x46417e8583015a12c42d488f8827f2b6463c89d0812f056c05e8143004e100400c83ed012e0c6c25782270b6a174407788f90d3a1c941d8875c81bb136c38440bd8286056c20082af056205242bd80dd0b6a24cc3a6873f0e8a1c942c384b9043608743418639091601a405e83a50e7622943a840dd855e24cc2bd85b50b4e052430e80dc81f32abc57080f9161503763cc87950f4604fc3e28587043607e433e868f01ba04ec3b245a9863a0c4c15888a1132236d22bdc15b056a0abc15982b11982174c2ed82fd0c3a15ec056876e8b070abc15882fb05fa01e4270457b8636009c09d80ea89b3162466044b58c7a1df21f7c3ef0c0e1e22139c2731bdd0fbe73484b5012a3cc425a8e69095e16bc1f786050c1213640ad44b5895e1814304815b055e0ac425a859305fa136603b81648973096c1278742896b182473485af06360abc15985eb070e0fca257c2b50566174a09fc13f0f45122e15882af05f9100615782b111190e062f3815a850b11dc479427f83b609b601b8d20844f0ad41598916844335944028e8683d709b46f7415b8f6a07ac0ad82210c1a056c11387a884431e743d487bb0442089e3db86810f520ac41d687a51cba1a62110c6170f720884126825d0b1e1e42110c6170f72089c390863b0e361b342d485830f4a222411082230ed61c9c26c8e20844f37d420083fb07fa1d8c48487a683d707ac30a87b483d7056c3d480c70d42188c3da415b8f6a056c3b588850c421edc313861d0c261e743dc87bb0b52089c268827f050a07ac3c5427f8af60ad415782b30e361b3425787a50b2e0e0444783d309fe17220f5c27f0b520acc1588df503d617ba113c27f0b5208942ce82b305621eac38284b50e021b5c6358e291bea17bc3c581eb87f614941cb81eb0f4e10143b1415b8c421edc0ad82270c3a1ee2113c6210f6e1eac15982b10c4e184c71a879d0f761c040f686d718d61e2c6fa87dd07f61eb41cb8ea5096d056e30e87b90af6189c309879d0f7607b42d4827f0f161e0c3ee85150f5a122c25c8791044e09740ad8c430e02194463584e90bdd12be1d183b1095d245e2ca85768b33031c2cc87c08f0305940ba8e23075a1e0225ac57d096a167a47cc69d0e990fb615782b307d9122e0bb82b5055e122a3b4c7690fa51f460ed8a6a8e63084410b81be82cb05d40b283b1075e1f6a0b2c73102ca1cda3e0c7c10e5a23e439547c18fa223e41d487c08fa31f441d787bc921f031c480c90f12021f441d987d4921f1cc439b83a70e59031e18d82b306260ac41cb839b018e1072484c2b30562031c1cf490187560ea43ed48f9874a0e8439842858a520a120b2c3ad02c923ce27b8f8691d7042c716479b885e1e6a415c05d1055239619e8d048cef00dc15e446b88d634320efc33f0ced065e0ef819691c7019c70b441386da104a46bc34318e123461998f609197156476648c9885e3192463c0351c29223603b82fc8ed30eac399415782ae1da2441caf3110627623aac14902821d5239cc3b10e71221615a82b10f5a31543b548839d7a2bf2436c2af05660e1a2ccc593055e0acc1c0440d85660ac4206448b8b32122a433c3a50ea121560a483f490870a2c76c483d954e274a3fdc593070d1fb639983b10f891f7615a82b10a6e2fda3c0c3a30fa10fb62c983ec8ef73e14533476f8d3a1d623a4c1390149103620683968e1f16bc66043d787ae1d52384c2af056201e417f47058f5612d43db46a98b16146a350c7b70d330e9c3d346818e4e0ecc3db467f8eaa0d7c3a4465d98ea024231ec781049e1dea2f3c2b1055e0bea281c1a70ca512be3d38e230e4d05d63e087c902cb0acc15883b3074e1cac6f487bc81a705940ba802a817b02f4069423d80ba3b6a0fec03d078e271c7b382c6837b20f4127825d108503d60a380d5007a12bc1a08347138e0b1c0de80c508a60dfc1b580bb020604847448c81083616ec12585c30c0a08f42418d51088a181c03a8eed157a02b405480b101ea288c4e28a3303fa28c207ac0f51d22368a07ac0b101ea2f6a257c01f01aa00f415789c7058e06f41bf836b077e344405d844702063a120dec03d138e0b1c2cb836b070903d60de8e5d08623194229837d1c421ba425785e701e632045238aad162e170c07a8f0915be1a142f485031629179e7108431027a179a257c08b0862040c0908e891902106c2dd85e3090635440e988cb11920e9c46841bd86fa0dfc71083070592271c01680d9037a12bc55e863d12ce2bdc5c08d891b4512be164801311063dbc257463d871227722bfc089078a34c2289c65d024a318a286c5f50b810d76279833f18cd0a460198e6084c729443618da082f7083c1008e0082e705ec30d850d02e6004c00c851306ba0c8c131835f0b9e37fc1b48267828a1bfa0bdc4530a32143424085df02e6099c00980190a260d7419185e102f600fc2bf810f187620841488a068b570124494426788ee120401d817304ce02ac18242678cfe18f42d582670bc2120456a80fb034e34fc51e467f8c7a00ec240895c8c7b114c48685df0bc200fc00a80f30d3a15fc14945ab8b9e17842ef803f002a12042298ae91bfe15ac486457f8b663cd2289c1730076120423b830482e7144c0b985df007e00542f085cf1bfe15ac0a1884e8ad703cc34e83cd05250be67c587f10a8d)) (q (ReplayFast.packedGroup 6 0x25aa12ec36104ba1306027832709822ae21b0cd6d04bb02b41b08962800b0c9c1aa86c10c6e323c35d866b0d0a097400244cf8222261c1c586e68983303c320863f18de1a8c35586bd1a9e171225cc0a7055d0d8619384b8855f0d84298832712a60abc52b436186c22ccc4c08dd516e6154c2c4436192b601be558826300de133c77242258606221a002c45d06c2067c0f98005098208942c245a18b422e4c2d3cdd513111686292898900de0c4c1ac8b8c899f360426742b5868e0ad22c4c4f30a4a16841ac85888b4301bc599459f868e12d424c8d5e8b330dd42cac42b0b0116264688b6c857310ac1bc82b88b0f254408c89808b073ce438689868b03171c6dd86c889f70d1c27d457b87920c8a2b4cb3f064e303463786bd0ad2390c5c545699b822a621c6c38d0ad115160198e0689f70f2427d83228a6335b44a6452384c6290a158c4f30aa60ac4242448f810e10ba158c2b11a6e123a287c4f319e514261a784d68107020c52644dd8a1e36346f844db83c6152226ccb7109af046453944cf8b8a303476b863e8973334c4ac44b5868e0ff4258c347182e0c8a257c0831ae9123e2f4851a81a710ac74140198032034a02cc01900b1122e00c8cfc8193006406444858032172a16ec01905b9110e00c8d3a885f0064785441780323bda0b4c01902d1103600c8d12880300642a243fd803236ba1fdc0191b490fbe00c8d1a87db006460843d9803214c21ebc01917f50c8e00c8322874700645f7402b803200aa1d0c3c1078637fc736439b838a148a1c0c1cb0a390ac600c85530b963dac158436f820a02e469c436386fe11e46f843618ffa1174754435f86ea0c762158ce31c850c6e38386b8862713cc2aa88d081bb044c06e425d88ba067c12e42df8b7e09220d0c3b9084e0f8a0cdc039091d062e1b88dfe822f006427985cb0aa63dac679406f810200c40278327055a1aec35c86bd180a1aac63789f11ac6066c169806f03160a0c05f81a10d121a3433386dd0926110c1888dc90776045a15ac5f905f10ace1df8d948563072c6ce42af9bda3032139c64506b10976284800504ba07ca137c54319d108be5bf8630844f09bc717421d8bbe286c6e3831f1391086e65b89c683f30db41b78d31102105d62cb8cec82cb0df41f9415b864e35c2063cdcf0fe23bb204bc2ad07721ab2014cf7f0c65009e19d82e905c23cb416f401980320abc5624023854e18ca004c4e90012141200cc0c7003201e40ad4019812e031c0148019004e056c31984dd004503762138d46818f031c01180dd0b4221b2063c1650052031c3e2815b0916006418d815b04360fc406682af027a02ac057817511422aac63e896282cb031c03b815a818f00a400c82b30562008c01380dd018e168466083970bee10dc31740c7818e00a401387a2818f031c0148774818f00a40fc87330032008c06e831d0a360c4c06387d30752056c3eb84cb06be183c2a3811903cd03760148019004e08bc31540c7805207b43c640238702008c18e831b055e056c0588df8805300a406384d702b500a60148380818f0abc158815b06c20bec0ad836105660ac406e821d02ca0e5c0ad821b028610f4063872b0e6e0e8c39640c7818e219c3a640c78032031c157815b05620bf405682270f920eac3de422787ba220a0b2c0dd02c9087606e816507f603740ad83610abe04642ac84b30846184c217821d06f207e400c80270f9a1e7c3e187c90f9e1604112859f0e2e37d210ecafd05620d6c35c8c0515e62c345288a4282af0d546c38d4081bb0abc1c1815b0032009c06e843d0c590376157836106ea00642af80dd06360acc30983f501e61c441c3859b03f2009c085810302122ff40ab41f9843a07e4267815a83f3087411381f9045f0064013815b0c661f8410d840d0ed1089e10e8019004e07e4315421d82b60e0410e8019004e0c7418d82af0566008c158835f06c237e431980770b161694108839b0f8108761598597055e0e1a013c0190292009c18d82af02820fd41c1421b86be1002063c0c70fc907ae0c6854a82eb05d43e6876107b21f7a0bac80b07ae1d32013c02702b60d7c20086270c4a1fb43f040c78e721f3204bc15b06be122a013c15b012e100400c831b07e2025c245831b004e02b41538141027203ac34e88f918121d5204bc01906360fc418d8027015e05141538141027203ac34e88f90e4a0ebc33f4019812e00640ad835f018e164c0b2c2b305621e040ba81650fb60e846f487d4818f025c00c815b06be0d84063870f0c61031e04b801902b60d7c30580c7028a240200cc61b003100a61b0815a803312bc30c83130c2e181418d80c7082e00640148add0fae1f8c1fe87d2805308743ac87a304a21e6200cc589012e1864189861706c636dc73482b5043a00640f5822e803339a40148019030609cc11341f989a6056a0abc0290032060c0e88157096a27aa05ec079037d025e0ad83ef012e086c0fc8631091613642e880bc856b0ad415784d30909089e25a8157166108762da84d88437056c15782b105fa056c04b80770c2e086a0fcc141012e0abc15981f90ff6203210dc3ef121d07e60ad82af0562223404b83ef0b3102f603b8598812f0fbc0ad831b056a0abc01382b1017a16541f68619012e09bc30e81430402081410781771cd2089c2da85d101de) (q (ReplayFast.packedGroup 6 0xe340698491020a289431286270d96189653d862314ad04162488e4f0922034c1968625020a2cca313ca5d1a4e2a5a312c2d316891246069838d144a274c4dc89cd0072110c6dc8a28871b124431385a901a627ec5b3855309e61bbc6f2864b0ce2072c1c68cde892316a406986250b52034c2488b67006e16a431cc6391c9a296231ccda3006e192c3388c971e0e2a2a313c5a901a6189c5cf85a914261b2c5dc46278b52034c3138639006e16a43658e4d150d18e653c8b43020a2e82313c9bf1416285469189ee8c4b2d2c5098bbd1a4e2e7a248c9bf141628644f78443865a31ea069c0d3007a34bc1ddc4f70aaa124421e85df08fa0eec16343ed8fe21522069c0d305da017471b8e4917a211f46aa41b998723d8c0dc82110731034e06985a915e1034e2d48b750b52034c4fd84430c4a296458f832d07d918964fd86239ebe368a069c6210b522cd42d4861d01a518862d489fa859b13cc6888d6705991876194832d1511162635d86c709b915461a384f30aaa10dc2a845698b12251a02dc05b016e00aa166c3c70ad20b3230bc2050b3611f454e461586da0f42309c5f50c5118366a884f68b9701542e5460788a613da300c485078613dc237847f1f0517ae0e58f168bcf03dc334412b82561802258c4fb0961174e6888eff185233aa2e5cc5d19ed17265bf8d6e8b6b13cc2aa851c8b5f071479345a9800a2b22131c4f304c612122d0c6cb15cd1666733859882a70f440a98371005516662b883d10ade12222c4cd35033e24f22c1c571064515ee7a8854a8aa30ae42fc8f8b0aa115e61e685391be215a6343851a88bf117c0d1866e8aa3315c0f1841b042a318a29cc0891aa60c8a291cd350a4626a2298c183032212ea027c04f1be1148e69a819f12ed02863f880a10a950ab61b880ba84c71204675804f9852146a002c0051af6013a06ec1c519bd013e4ad87fd009e0ab435c8c050d56358c0888a810716148c1318acb0dce0372291c00501ee098c06e8c5f1545013e02780048a1f0714290450789e615542a342a1838a0a8227bc5550a1d13ae3bb8043059a3a7c6c544918aaa124226ec4271d89133e1be8cea8983005466544b989ee15ea257c6c314c10e5e1b68396892702a44dc44918bbe143c21e847d08da0b0457143ed81ee061a1f2c5df087a3a046c7851e87770df46a885f50c52113c317438d88a619da150c55505410e0606b865e800b00144e7435f8abe3b7a1a6c4f307010c762498bf109d61412189c5c707ca327a169c0351aed0b3e1c58f3c857313cc48c41059c8a368a07fc1cf119d03c615381ca81730264059404f864e061a002c0ad000a03c40538312800b029c002804f01720d3c16782b9015a00140278105017203c41e28085064e0d3c16782d3021a03fc1a683231492139c1e283550d761a1428385c31a550c4e51e8de7129902e605680f1000a013c04282cf014e02e452280a70f0a2532169c0f1129a381451b42b9878a04140208f2f1c96021426e832301fe0d32157c105078a3cda149c4e719290a0e771829281e303c413140ff9e5610c40908db1018a3d92078c005009e021416780b901bb3ce456640b99e560fec2188121018a14e2002cacb015a00145628d6d12b501be05c80f0800b01bc00280ff01b901be0568005020e01bc06e80a70ffa1ae435586bb0d0a28e47058ac30b8e141c4ad8ad309ce0fb468a8acc82b70ee42138ad706b101be0378005009e03fe07f835e80df0014083803f0ffa2b3c56186bb08f61b1c342859905990016298806f055e0d84056805502b612447658dab1a0e0a0c05f800512e10abe1578e0515610abe02a8f59055e02b44c642af815a0c9c1aa86b9180a358c08886ab1b8612342c1898880df01bc15780551eb202642b442af80de02b402a8f59131901be291806f05a62b42037c2af057201bc56842b989822daa037c06900de0ae2157c2af015a25a4169c04f01fe02b4020831d05a62c242d08abc85a713cc2a9804108ea3bfc16685931f320e12157c099015a258c4b482af12cd070e66c8f44809f029c51c838d064e0d5435c86ab05a60e2c0278c0503863d646b1811106261b9c569438d838602b44b680a7015a254419383550d721aac60280551eb2358c5408cf7099e26321afcd3315a1098e1318ad2838703745654107820e070a18ec1071df10ae625c8b6e855b02a451c40dd81ba03e43fe833115461ae43558dc3091a30144f881d500aa1aec19382ad095e139c5698f330625037615c80dd01f3029c51c40dd9546037402a8f59158a02040428327055a0eec1af80f906aa36ac35d86b903aa075c1888c050d56139c27584ed19ee370c5408acd091a124c5678ad3068e154436d8bcd06460e342bc882881f32c5423d882306ea0c740798e0d01f10d7e5628d3319d603cc1af4585833e256215cc2b90a6302b43fe86bd18de029c51b8c0d12990ae615c8523815a148a18dc31b06b1148e4ad83619c622ac215cc0ad05710c4e5518cf715990ae602a895b1eb238143fe8aa1157a2b0435c8d9f180a12346b18a6102221c3455d40dd95962a8c06e82ad07760c9c3fe86bb0d8e1a8c15c84ae84bb04646108a3681bb097406e83131616302c0538b090a46287c586431381ba02b44b140dd9ada0374056896881bb029c0568957129a037413189650626) (ReplayFast.packedGroup 6 0x2de2139ca7908be2a2a114c209009e16a41148b7484b316241ac42298b5228fc1398b7680cf1554033404f81a601ac10482cd02a206ec02780851a620b7c113c97f1312067c04ac55510ee21f404a881d04aa094412c887910fe22ac114822682a30214698834309e62f542a98150859b0824035834d059a06862aa81a0869b021469883cd079e13cc2a986d507c50b360698305037615546ee888683272dfc3cb8244820b083c251857a80e7021469883cd079e13cc2a986d51b3a146c0428d31012a1554279834c809f01ac042804f068601cc0208555059901ce2aa8073041201ac0428d310686034c279819303760c142084067868613cc0428d31078e13ec15c85f90a8e3e2c25181e30aee0a2c2ec86a90c55013e2aa806b00e608241ee804109e602146988343009e11f47ad810500ce15ec16d8a0d1cbd04161a181050b720ff47c5854d03c6083414585a50c550f762aa820900e601ac0428d31068613cc0c9834309e60824039806b010a34c406981bb0b32146c1fe83d106da217c2bd83dd020a0b6c208cd35110d0f7600882b1860a2f420c9cbd502a3127404e81930af504161a18104813b0d0c24e8f8905ce16e46be40738aaa01ac0d080851a620f341e780d300e6054422986d503760ac42c88597013a34d45b5830511160f7444042b1856201ac0428d3102a233ec22280851a620f2c1a184f3079a15ec1f7c2170732217a158c0d300d6021469883cf079a054436a81bb08a6068403982b10b22165c04e8d3510ca2ba2158c06b01a6021469883cf079a054436a81a11b0a33ea0a8c06b09e60214698851b02a20826053806a83430d0c27980850af234c2039c34309e601ac0428d31079a0f3c1e580d30342147474084530daa16442e18cfb1b0a027403941a180d6021406982b104121a4404a81a085630ac403584f3010a34c41f1c51b02a305442ec8cfa82a30d0c251845102a215ea158c06b010a34c4279809505620d3628c85d9068633ec34984a308a2330c2a58025014603a2158c06b010a025427980d30a36082434881a19a6a207204ecd350cdd01ce2798539079a33ec36a84450a960754039832d0092027432a86570d8e31bc60e8bb303422eba039ca7b02b629f2035c06b00e62ada035c0730b5201ac57840e79912269c6fb406b80e627f406980b300d63d5403982b101cd0826239846702a733ec69840e78b422bf2035c07313ae034c0598035011e034c039806b01ce148c1a6864f191e12141e083c300c617a40f781d5178204ec20984f112060dfc2bb40e78bd601ae035807313ad01ae06980b301a606ec039852300d626a44d280e712de03dc03183430aaa104465240e781a601cc0358455135101ae035807315f901ae0a980d3037601cc291806b0aaa00d4047864b18de13cc2f0851b08a608240068df680d700d4047848500c60d0c0398ad901f601ac65286a503aa2f0462880e7102a204c1298517103d01ae0398ad901f619346118485076e021c1a184f3039636a428e83ef0b86114c1f183af00d5123e0318cfe88ab018c1a1862519fd104640e81d518a10d361a6807315cd0eee3258c6f12610d3603980d3069a288c22f8942869b349c0a9cb0100e7054c4e6815301a601cc4ac42cf86520cb44bd848f129d01ce0a9807301a60d34059802f0aaa12141e083c3010e10bc1678d5107750b3e27982ce877723645a3434d80e6155427986ef1ce20d320a9c1530c76034c059807301a6054c043842f0c4e25920a9c3bb0b52054c4ea43bb80e6034c1dd82b101650eee208832900e615fc0a9803108aa125c69a862309ee11f423686d31a62004c1dd4623937a3ddc4f2449780e612141e183c10c1a034c69a81bb0aaa0c14443445588220ca40a98c7b13b91046322815300e6021c21789da82a7034c0a980b2859f146c2f4834c82a701cc1588d350c0e340436f407381a601cc4ac8073157201cc4e680db805e10ac4ce407381a6188c0a982cf00e6036c31389ac81b7036c01a8ca51c9a07547b4895481b7036c4d689af1eaa3b0c4ca40db868626bc24e85f91f1101ce039862702a501ce0a980730092340a039c1530b52149406d81a31b46329465880731a06193c352800d0096013431b822304f6082434684550dba0ecc24b84be81b7188c16780db0c7a10445f08a21175918f654b8f5514f5036e0a980db196110461a185f90a0e12745c440db81b601ca167c42b1962054e4ec84110772109c19481530c461914031834306b21ae435a89dd093a0b3c7c444118c46054c31e86230c8a054c31d803100c60d0c328849d1f120b9c5008411090919467378a0e859f0b3c17341538856191404384f30c460d0c069863b096606ec0a989f91a22068c1a1835b0d821af4647863718de33940318bc11bfa104c1738899091a241a322c0d3016518f67aa89dc88170cb460286b50816376a31dc0d31275188e31185a915e5188e31186208c4b0754652438d865a37043228cda84e709cc66d40d38152034a0a9c0391cdd034e05680d2820b054c1e8836d10bd034e082838d01a627f4092cab7144a349c58040d381a62b9c082c38d144a017406981050c4a0492313c32905a518962f4810b1cc615fc27b8555087a0a9c3fa862f0c66122411c85fb120604c40a541258bd60412032c12500c912462c585a4820b))))) (q (q (q (ReplayFast.packedGroup 6 0x34e4218208807f00fc27b8024817b1214059403f809e11fc0128f1f0da600fa03ec8dd0fdd01be02e88d701ae01f2012c04f0b5e009201fc4f3101e121404280b2804b155402784f3004a071c0428d311a66029c1a1803f00de11fc28f83fd1bfe0dc4634836906da04f458c86ff0c0a15340f1820d0b4901be012804f038e16d2035c8c1116e093c45e40258aaa01ac027806f08fe113c027806f004a01ac2798343108605140a4847f188a02a409c80d30d3a050415480eb035202f43a3823081d7120402e803b09e601f40a9813f1c0203ac112413f82ce1464309813e82a70e0c42d413f80ba00ec015818b1a61034e23f8f1f02a501ae012805d009e00ec037847f1e3e01ac2c7820102e23b1c108807d1126054c087869d01a603be3ad874b07621c8a069c169055a34c2035c555004a013c037847f00d608e403b814711ae18c42fd80d680d7013c037847f1e3e07e401280a900ba013c037806b01de034c03c84d507ae2f440a889aa81df022434e875681a7013c700848107060d0c02e803b08fe3c7c279807d01d605f42bd802105b2034c2e784b50636092434e882102b22b62069c34309e63a040778373059e034a035c04f00de11fc24084531e3e0d0c279851902a630f434e82cf037a2b64035813e8463017401d807d17a2058c0648dac80d710a4215806b193100962aa806f009e3c7c23f802503f3054c08740eb802a3a2a069c50d1bfd0256462823103410096027806f03f202cc012869d0902034a012c087068613cc23f8f1f19f6047473f848b023603ac5bf8095002a0094120858f188a18aa120c17d046e08c431541f9809e3c7c037847f0902054c0bc81670166021c031802b1e2a0ac20a9c08902a507ae33c8ad8812b064c2dd82411f16086203ac1eb11de239c12b88fc80df01bc0278f1f0686051416685d90b9e321404a803b00ba01d403b81831c122f442bb802103f1025616685cf0bb20d0c2798555009e3c7c0598147026a021c0318bc10aee08e4318880f0a860db4173406f812a043c09982cd009e15542ec85cf1e3e0d0c2798cfb0aee064c03740958aaa02520f0cc4b13b906fe4238841049e20e20d1c8e904b623da04ac095059a013c78f81a300f20c6c13441a3859a0d0c2798095009e3c7c059873100c6078434e81a31242034a0d1c087055e0e8a04ac555009e0b340d1834d068602542c78c4904d6083c10680a902a2320c0f1814b0c1235ba04ac04f03460d0c27982cd0bb23c7c2e7857700760d3467881830042053440784b106da025430285a50a9a083405481e2812b1a741c18095037e1bfc5558423012202a43248b0115d61aec53188a0869b3c7c18dc34303c313cc2ec85cf19f6064c76941a381660b34043834307fa13cc407804f1e3e068c66181e104d217641828c1f19d5078608e8e7f01d20f342d98917098103be1a180eb01de31a462b85c883470d0c0d181e085bf211c40e81ed10610b3e5bf8797048504fe56c8add06520d4c35d8649012204fc50342cd8aaa0a6a157c2ad09090a6e279851a84a7214c76e8844837b06f4419883b04a620d214bc7bf0fb20ec4397425586860e441e382e70a6a1082114c3c90bfd089e3d0824f0f25089602e83430af60b641c041319cca04c420a8f8a84133e2c0f1854c83d73bec476824f11e9072631985f519e906fe04a81bf14461c445d441bf837e1c445d983e1175d06fe51683e11451068639881a1037d068e14d82970a9906865ff81ea82b32b7451d8adb06362a920a8c5f9086e18c2069c305109d025640e886110c501ae4868bac80cf0a7c45c404f959216a40338b3501a6019c2d4895f009e01ac04a80670b52054408b815908ea13da0acc085085e18745bb819d02b229e4303866e82b3067401888b302262c8a0a8c04f055e01aa04ac5a900ce2ad403380d30b52257c06985a900d6013c03381bb16f2068c04a8d6b0212392c28a8224812b0bfc2aa888680cf01ac042804f068634c41e08067082e13da033c06b009e13cc72b8085085e034c0338151039222ec290802d0082114c0ac80a71a6a02541948e55163a3ddc52b4159859e39544ba415181a6019c4b8806b010a34c4279804f1cae034c10482df00ce06ec21781511a6a025419482cd06a902565a3854514bd019e069806b009e019c0ac81c911760104042842f12ce02544ae415980d6021469884f3009e395c069806705be06ec113409598f60ca44c3406780d63ca406981bb00ce068c03580851a6213cc0278e5705be054422f809516bd054603580851a62013c1e083c30c19019e03580851a62013c1e083c300ce18345b74067856e01ac02780d3037613cc72b80851a620b7c0848b63060a067440b887b04aa09440ac404f80d63ca402785a900ce2ad2039c5bf0489019e104806b00ce01ca04ec0331e2101ce03980d3009e2562039c06b034201cc1a6815080e70214698806300e602720d0c04f167201ac10480d3037608a402780851a62068416f8e9d059b34d435c8c0516760b345308b1a859b025452a4273806639ba114c209009e2af455980331e2228da027c06b1e52013c11485a901a6257a114c06b045213cc042834706460f1c27d82730aa61b5428d85d90b3d09ce03585a9009e0824114808509f609cc279834706460f1c6a885511be109ce13980311e22) (ReplayFast.packedGroup 6 0x141c6b780e3090a0dc41b6801900b70324043817f00be0e8a00cc0870b46132c02d8f8d00be006405180cb027a15ac11340e380ae013c01285a900c2287c23b82a10aa60d2c279803f0b9e064c04381170ba6038c31882fd00b6230445e814304a2209a071c0570aa601841a585070996233a06ec02f11b1016602c8af2807f00fc02b40c985fa1392063c3c106dd02f61df81fc80d7087c035409588ee037203dc3270c3901e6040868a80d715f40fb401d85d60072032c22301c5018602b8061009e287c69780b280c3013c02b847709ee16a4012804f00ae287c03080650b5200940278057143e078c4ea4065973e29e45058b9503920282030c057009e11dc03081b30aa616a40128a1f038a0e6c32182711b3a09940f5882c80c3013c02b8a1f0165016e5048b950d962e6202ccf3f13a9015e02780570aaa177c02d8263009e016c2798555090233ac1ba85a9004a015c2ef804300b2182c2e180d3068e018403c816280c3013c02d806b02b5016e2d4802500ae17842ef8555009e13cc02d8f5300c22e945e18b9b0e322862030c04f0b5200942aa80570bbe016430d861f012a0bec02d84f31ea602cc01d860b00f61ec437e81a9189e064406982b905ba050464e831502a60ffc08d81ea80b716a4012809505f6015c02c860b0c36173c2f085df0aaa170c02784f30a3205cc15a806105f20c64032805b018e2ef45d28bc317920de412c4095815200942d4805700b2182c279855506960be430d82ff012a2bda03dc04f007600942aa805700b201e630d826b0a6101960b9851908a602cc17f80c9044a031a02cc0590152019202cc04f017a019402c806b80f2342202cc55500d605442d4802500ae1784279804f0aaa084c7a9806b00ca00ec2ef85c302d207e40a980590c120bec3d886fd119e04ec0a1819105ba01ec48284050316202202cc5a9004a015c2ef84f3009e15541098f530bc2170c0b481f900d6019401d80bd0c6217ec6d682fb0f621bf40c88c530a8201642c1406b817a015c2ec880080cb013c2aa80570bbe056c13180bd0aaa015c0968151004a0bfc05e84f3118a16a42aa815b0696068411a822b00ae178402782131ea6173c0c9812d0bbe170c0b4806b02da05840fc82ff010e1bf4629857500ca0bfc3f981690286068c0df412d918a1cc43028237190e2ffc0c68548817b04dc0548057009e155409b85df04c616a4012805709e6013c2aa82131ea604b42ef82ff017904de096804f0aaa084c2d4802500ae17842ef85c302b608a40be8ceb1a120dd40b1803b097614c47a58c49041e04da114c555025a05420bec5a9004a015c0278555042613cc7a9812d0bc2177c2e1816903f20bec6e7415b89e6013c2aa82131ea602ca096c213004a015c2f08555009e13cc302812d0076056c1a585470322163c0c1415b809e084c096803b004a015c30285550bb2389c2d28183041e08340c884da82a72eec5d1817d142d04b62d4802500ae181430c84f3009e15541098f530bc2177c2e180b306961a4c7c585471ade330c0c884ad03aa054c2c784c10306010c24282ff02b604b4087869d044f20fc41b824f1089056e0ea8af70ae2028c07480f315e2056c4cd8c911429056e0ad8af4844b34cc24082ff0e622c6409e8f3a84270094027848105f6015c2aa8519119d07e65de8bc9174a28645e183b9006e109c07d8564818f031c10781f8812b02546e741f9829a34620f5c9d5107a078e6da8c60838f228c1ad416397862ef412c8bc880d701ac0b4405b80b637fa02bc057068e009427985550bf20be428d40a1865a061a02bc4f30aaa015c28d406184260a3c14583ec80af013c6ef8061090205bc02b802505f60aa41528163009d015e6ef804f02ce11fc23780610076155401284f30142021c1a580570c02121417c802b0b7233ec1b883d08143013c240802505f602820d7ce5b06e502862d48025009e377c0e38555038a12040b48177035e028431741af82d210f40a1818b04a501862aa8061053502f66e78a1917861b2c5d240a196fe23c2030c04f1bbe071c059834b009e377c0e380bd009e155401284f305f217d46ff8ddf02f2059c0e383710166396c03080a082c700ec0a28dd080b700ec0d7816300b636b20e4ca0b01f62e820c5cae503d6187473d89d482fb187473d417186e215da0b4cad914122b747618b9482a72e6c5048c91131d03ae087814a81932ef44cf8bc317920a445d2406581920e7a012c04f004a01942a9834309e612746268f8908ee2f5478f86090c0a182c29d81c9036205fc1c98d3c80cb009401fc55309e6013c23b851a804b00942ef8025009e03ac2178021003e00fc678857f1e3e13cc7318eb5048608a41df843107e2320475a803b027a04cc03286e71b5a05640ba818281d70d0c01f804f004a3c7c27980eb02a617942ea867b0da615dc010805d007605040a483f306ce09ac1708079030614640be415381d6013c0128f1f09ee11fc369813f82822152075c0250bbe00942aa804f09ee3c5c0bb84f3068603ac2bf813f059e0c840428f3701e6054c56c8add0652061c4e841599c560fc20a9c2270f1d04fe027802509e6203c1e183c11bfe13da075c03f009e33c40128f1f09e6071428785e91c4a11fc3698d3106860174085827907ee05c461f82e70a6e1dfc3b381ed0ef1)) (q (ReplayFast.packedGroup 6 0x2c9a0f1c08106520aac4c6896d09d210a446a411f887a0ca4155834306aa1ae4602811f0066381c40d80491d462f4c0cc80cd1b56114c08881d51196052a08fc32912da10a41de8113023e39d20e9cacd00062b240df843d000e0c140d04157959a000c56480bf0652042421e81a91bc6178c15383751ca618bc0f482750ff2055c0a541a9887a07340d441c985fa06820dfc0ad017d03f612e8ac8817f2b245668003017e3cc4034810b049a0ca41e9843d1bc60a9c01183750b3a3b0c214835110ba23ec35e80fd0d8a198c10383b4817f2b2400180bf159906c60e781e904ed055e0888156835310a446d41a3836637820cbcb01144a2c120c4c4e9044105be144822e82d7042421e83c51b32394c2ed828282bb02b44eb4003800e000c0ae8aec82c73c64654415d80062c2c566815d0006058c1ac86bb0d4632244c54163815a2b340ae8003065239044ef415d80062c0a0a9cd2717b5000e001811c823f139c2054003800604645648acd0652047c056815302ba25540198161914235020aec005065226140198ea300923c3c70384531b562e2c0cc81ed16ea10a40ea849d09c2232c2a4860f11f5054e4c2803302a62c4c54b4153984e2e220a4c00515c9047e08f89ff023a000e56480031599047e08e8ac91d862b3208ec007158904360028af8818f395c27c8343078a0214086877719723dcc063400983b62382003cad1001202b4003400995920024064409b800a2cd41c68a688013001c5648acd00120bac1c48e5f08a604b42148c9b15a50026004809b15922b340dd842901fe10f444f40f794ba117454b400981ee026c0038ac9159a047417583891cbe114c09684290012326c53a898d071a2cfa004ca6d00122e2a08ec09b000e2b2456681bb01fe10a444f832906ae1aec35c8143028e04ec0a48e4b0fd621a443f81cd044609f412682a30d2e31ac35a8429113e1dc43b9832915960ee46e48dcb09da17bc20388ad0756183c45440ff9a6a16144c4409b81ee001c71c8ac9159a03fc084842906520d5c35e8c6f0d7230144ad8acf034e32b4038829f1472033421e8bcb013503fe0038ac9159a10a419483570d761a14363810701fe2b0a08ac115057503fe56580ff022b0c3c2c040ff95960aec56140f7814e001a051ce83156901ae0cf845d02b9001e5668ac9000e01ac05180dd800a27ea035c06b05da03fa035c2ed0852242c4678f5d03a20934176803d028e04ec0a48f630fee21ac47b891502d605bc0d5891f11d2244c035869a8147028c064c005158d028e19482ed0152028c0c484291d063c8c5128a3701922b02051c42901ba10f405140dd86520d5c35d86c705da2b2c07b88cf1216051c0b040a3807a0bb4163837d138e11c43bb8f5d0152017405181d102f61e1c08f8c2f05ca26ac5f9816280ff117471e8c1c800f2b245668007000a01fc06e811d128210a46ec82eb0d821ae4368811502a6251208ac6b5000a250405982eb065228847898115129612347b8411d800a275406e82eb08523764360890b191e1b44059813b14423c4c5e0848d03aa0cd470989f4822b37ac74b8bc081bb06ec0cb80b3110e0c0c1a2806306520d543608c8f0852227c6728dfc80ff0ca406e84291d062562003c00715922b340028e3900fe275207bc41f0f661ebc48983751cd6140426e400795922b3400383030086001403f89411432069c21488871216051c39889150fee0e7448f83ab120901fe00283291eae257a003cac9159a001c21e80a300fd02fe21e807f8852074446d400795922b340038423139e0ca41ab86bb0c9232bc4ad400795922b344e7832906aa1aec3248caf130a0ca46bb800706aa1aec3248caf030e01fc3608c8f084e0ee47358e1901ee127c27689570166047404c886f178207540f88e1b04fa0a8c34b8c6b0cca17bc08a80bf18b10686214890a832f34d42b441938c6609bc318419180ba0dac1b3882b0055062e5288bde823f15dc1a18b7b0bea0ff4069862e804710f42f1802280af047c11f80568313073c3c3417f89aa10620bec34500c6167425f8c371a5105b67b98b7b1ef105a60028a170cda2d3a0b1c3d71ec505860b78f6282b7393454d4153803a23ac0e988ce826f00047ac412d85d612741a18f4703fd045e612817481db0d9c071c3990422085409180cb9ab230ca064c22d0332076c186845309c6123475886f10dee192432d8b82816f193c3688c8f0c8e29f446f8bb480a313a40ed8339061a08b46098a4f14a2357470d852b031212dc028828719cd019603286968147178c3bb8043054e23ac6f1843d07860f0436986330906053c7138895030501f66688e7880e728741698b5080c311f428d405f8d72301435d864903b62e0a02dc0b500f9015e08080ec809f0c7c1e183c11bfe146a01fce5b005631042e0402580e6090c0448322803300fc2e7805700c2013c5e685d90aee00640cb82a9193a049c02f80b7028a032c1b68484803301840548025007e176402b855309e601841a5804f179a173c2bb847705421a4c04381170ba6287c00c8605014612141b8805a814718140cb834b179a028c0d8817f024e017c05282fd17f2137a051c6050696342c38f853b18a215ac4164019804a16a401f85d900ae154c27980610696013c5e685cf0aee11dc15081930d26021c08b85d3143e) (q (ReplayFast.packedGroup 6 0xfe404e83f482d7001470a8a8e82b702dc564817b000e159c01b884b1c2a35dc194815a82c30ca40b540fd8bc603f46f1862d047a17f461c415d80ba382417285270de902d62ef80b4816f001c2ac801902a602dc26c41539c9e2b2205bc713148d00e601d8038816b07141d088ea8047008c05a80ad13a502d6054802314ce008c00380b702a6058405a855f16e62ccc7a78b6e816b001c05b802302f602b40a981610ace2bb40e7815d0169058600c8a2515da2ccc3368b6e82a72b9c011c0a90046049605689ce8047001c0a9855f0045027618a8c390479008e0928023006e023c0d68a53167e027459e415d887a0bcc08580fd1bc60a9c2f1823d1c120d9c45f8279098e126c2cd824b0c59054e092802302f6001c2b3843d0bbe394c0a98a53167e2c6c0ed884b1d5e044c59d4153806e368c3258671192e3c1c5384125804602dc51280190371008e05480b7000e0494011855f14d62e0459b8f4f1709008e00380230acd02de0a980b7015a03740ae80b7815202dc0bd81610392062a0b0c0b7000e15642af8022816f02dc0a9c14916d102de05689cf015200dc05b80050c7102de0b0801902a502d617980ad1de2023c63b80b7077e0d0462d823d1c120e5426384c90942086464e80d7047608142cd80b4816f191c602864f0da2322c19681e300f23a645278d5d080602da0f1c429176907262af8006835b00dc7278c211c2a2a7a0c5c037011e192c3388cc7006e07d46bb40239bca193c645818b00462a4c54a8d4b14b5008e6f284b300462c0a0c5cde50c9619c433b8de50c8e30140d68463177e062c54941b99c9e18d20bdc0ad02f62b120d4c08f0c8e301432786d1191e06a45e2417b959605ec4e7419b813a023a0bdc281015a05ea0bfc85f135631a204ec64f013a191a0bdcae713ae103c63041539bca192c33881530ced05860b08a5b16aa05fc55e416182c22a54542819b152105860b08f4f02f506b65a58a5b04fe2d520a9c45b02a62d4a0cbc9bf151e231c52c417f86622d2a0bdc1611756349c5aa416197522ef413f8bdc823f0cb419489c280a300f408f40238c8e301432786d1191e01440cb4009800a28fa003c0ad0012001c011813781922b2202fcf4f16f1001e0038ac900120064054805f13a61c744f081611a8204dc4dc416186ea0694555405f800e00245648019015205845338dd700be2bba0b0c0a9006e212c727817b065605820bdca83006e212c7378a9880132b240e48007037203741a082ed00ba0b841ca80bd194e02a462d817f03c600244e081ad0f36271c71b8597088a30bc65a81d102f500261a08ca70152387c1768009140906e60038ac9039206e40e981e305da02a4521879b1d6d078e1768437090d074e00280a9147d06e60dc80c8835b12840d680d71ec506e60bf81b915a5072656481c913be2bb40548e4f149107264e78ac9158a02a438980370392393c6bb8a47144a01120e4c005197639ea0dfc0fb193e0c2c0c341b983b63c020d4c051178d01d6317863317fa389c03a40f5886e12f40908ec100ee03d20d0c5c31ef905fe21b82ed02fe235c06b80bd025505fe51285f900ba10dc1768f6317a2235c48883951939047e0bf891480fb2dec1044007815a001a011c07d02ad001e00380030046047c03e80c88323001457d411f8046000c003800502ae2b1a03ec4491a5e10f42ef8f37027e04f444d8f628047047c0038003087a177c01183e500fa363477e8cf2823f000c0038d2f02ae006458280a91602047c5784157807a34bc1768e371c92017423e838506ce064418c82e0823f0cc45204103842e06e2003c157000e000c00c811f0352274c4ed82ab13c2376435c8d93087a040c0d089cb05e639dc16889d48353001c08f815707062aac47f82f301b9055e00389f90152001c08f8003003221440ab843d0bbe06a45178a2d13863d64221800113e635040278c468353177c21e8e5308520d4c35c8c0513c226e469689ca82af001c08f8003003221440d48a2f144e055c4e141a98006001c08f801910a227844ec84291b7a000478d89ba82af04dc6de411f93ae001e054811f1592055c5b68ac90006047c003815780060064761816b02ad001e00c8dfb0852376474186bb0d72192400380f30121001e21e85df1e6e394c0278007163a295c6f98b4082d70cb47674157887a087208fcac90006006408f8b6d006e055c1958dbd170d055e5f18db91535047e5628ec3159104760cf81131ae503c60788632821b09d413b81c50405008e6f180230b1a0a9c2f1810b087a175c7298e211f0103f618a88ea817f3924176803d1e46086c18c8445194d027664786d1180a0142001c003023900e66d6806e800f042c21e8de30bc60a9c317829504ea1fe40a58603078623aa001c119000e292400180bf159a2b2400381bf087a042404e8329007204344c580331a820dd448d8d9707f20f0c1e0846b0bb615da01cc43d065203f44be81a9007235e46f140fd865200cc2a283551a82067435c8375180a36645308b20813b2e4404e898a800f2b240018007159a02fc0df811f01fa00140848329023210f40ab8587006635041ba891b07f2365c2ed8a6908d61b4a0abc1190b0e201c53840fd81fa047e00180bf159a2b240df810902ae38341948007087a074c0b581c9023e078c7878355095e) (ReplayFast.packedGroup 6 0x32419683550d72301435d86851b0217141ba80331e220d3c5698ad1017e00ec065cb8d14c22c9205fc2931cad02de04180a30176014c63f89e1069e046401d80b68177020c6c085c506ea028c1a780cb016b00cc7378aca8107028c0418033069e046405a805301460d3c08c80830076292a041c0bb0106028c1a7811900a6292c05f8431077e02140848f4507f60fd41ba84e70b86171437586a6817f028c1a78f308177028c1a7811904e6290a041c0a30a11014e029834f01460464041894c80a7014c04180a312d1020e05d80a300660cac6a083751b421aec342834f02323c3c26b80bf01ae0edc1e2808281af04247bd83f681070aac041849e817f00cc1958d411e1e228205dc0bb01460d3c08c8e51129224e4029c1db1e860204002832b055636847ac849f1d921b0400080530da239546a08a4f08c2115c24a83650db102ee19580a3069e3c3c08c89b9006635da051c95b069e006405f80d702c202ec0518033021235041ba815e81af02ec05183bf02123cda05fc0a7017702fc4e740a38176028c56540bf819202fc0198e4d01ae0d3c00c8a4a817f32bc32486bb0c9631bc63083751832114c06b80f5069e006415b80bf1cf60d6c19483af0dca0d7c5f540f58176035e0198e14817702ec1a78019161902ee019834f003202ea06ac4ef062214b429585ad0882119205fc6b7017e1ba2065cf451e61030e6c8838680fb0acc1b3843d068e17e434a8eb50186176c03e40c386ce317c2fc8347187a18a4154858d16f604c205fc3bf0692021c19184f5097200647b483910532347c66b81e5034a06542c681750dc6157c27040bd8bf215642a340bb808a36f2050cf450142232205bc11f00663bd44ef40b5948a0ca45238b13149102a6196832b1531028e1958e3e814302141fd84f9021210c46ab8391056502461a280630eee010c0438ceb099e36342068d111d7e20bc10882150186032a03bc345010e0efc6888d8d034901ce1a2848f1782048c09d813300b20fca037cf6905d63c4c25081e505321ada02fc0411e0a02141a083bf1a220bac1c48e5f08d213f408484310b623e3a02ec03115810166031808706fa02ec1cc802b058637aa02bce4707e901462148c98807f231466b4025848a16f4012403d85d60e242348e5f010a07fc09684fb02e900ee2ac800280731b4c4754023800a2dd2004c1a9150d001e5648007007e0322003c017007602b456480090072178c21e8e530f3601dc0038019016a02a44288005142e28644df89e713de01cc0ed811c800f00e40038017007602b42b3802300ad00e60048ac9002e02b406e8157000e005c0568ac9001200f406e8567007202fa01ec0091592005c01d80ad000e014402e80a905da055c05f8567007a2f441c589ff023e276c21383590d721ad420489b90226278a028c0ad0c420026003803b00de159c00b8ac9015a00140048e63016a01dc34f807300a202a40cb405180be2cd2004c00700de159c00b81571592001400b803b015a014405480f500b20284004405195920014003806f0ace005c01d80ad0d3e02440288059030d0246002809108520b4c5a7406f802e00ec051806f00470a9c08585e31bc623ac3cd831f078602a41be843d1ca6008a037cac90146005c01d8137007200f45658acd06b21aec3248c8d154500f6176805d17a226ac01e80fd00dd028e00b803b015a006402b80bf0145015e1538056814702a456480050146074c196842b0121028e5a68f07150d024600280a280ef1124475406f982a01ba02bc10b0bc610f472980568047120c18384eb004600a464187fe80af06c40e7862d0d7e09e2028c101054e178424081c50be239b413c8057023607ea01dc0a9007500fe00b8d2f144a02da01dc017026e00fc05e8137007e01dc0288017015a006451d80910072124c01d8a42807f005c176805d000e11244e3803f01ae38dc05b837d19e23cdc236813d0bba2fd465382e50a4e0d040814077802e04dc03b80bd82ae02de00b80070ace02f47b180d5016e130c72440b785da017417285271c6d01de0288017026e001c00c8343194e14d429b8ac3015a024401c81d100ee27fc17680b701fa1a74087882681fb0bb402e8bd1135602241eb8e48816f0bb402e8bd1007a3d8c0378147028a04f409a8c3917e60a741ed856f031d01de19682ed007a01dc5c78e590852197203bc0771595024651280be80a304dc56c8051016d01de07d80910c9e19346458c2300ed014600b82ed00ba001c22489c71c6e0dfc1be803f01ae159c21e8cf10bbe3cdc28a846d0c2e04fc09e88b90bba092c028862c81af38dc1be82ed138e017405e84c31ec60b9406a88b4807f005c71b837d06fe112402e803d000e28941a18ca7087a14bc2518535197215dc00f80210ba2170401f8e330c5902de00b813702ae02da05ec4d11c9102de56c8017026e02b458180b713ad00e6176805d17a20d0c1ca80bd18b600e205bc0b705da00f4048864f0c9a322c611807716f902de0568678813b196c76a407781f60aec1658312807706fc70c86490d760d645c74017802e2b12011c0770295005e09280a9006e008c01d817b000e2b2405b81e702a6056c0b581a305e6238c06a8147027a05140ae84c701ae03f417981b30076068c0a380d5027a057426180ad1d56005c0e885171902)))) (q (q (ReplayFast.packedGroup 6 0x8e053802301520d5435c8c05171632a45364023814e008c01c8107065610ac0b180e3147500e60538023020e00b42158e9d0d761b1c342811516c9008e00e802d004603b46d086bb0d721a146028ca901ee06d2011c34f003a00b427f85671a6a06ec04d802d0ee21dcc2158e9d093e227c35d81430d0a20741ea8e98803b008c06b80391e0601f401c800513aa00e40338e390072019c01d82eb1e263534250848d004601f4020801d00e500ee016807d004600e41a7806705d613fc0e78f13094212346f5834500c601045e087491bfa048c09383990ae6180c2d186311d72014404888b08073008c01684ff069e00ec01c80a7007b014c05b80491eb22dca01cc02301ae029c011803900f600140c883550d7230146548a3e807300b427f82eb19660e242348479007a04247258039039900f61758e5f004604b401180a705d632cc01e838908a6017c2148c9b0059017e04d80ec807b05841c48453005a0d5435d86bd0d0a31bc0da8a9b19b62d72011c03d069e02cc011803d00ce0bac789848d1ed20754510807d005a3b244f0404183aa00b427f81cf03ca06dc01688711d9206744fa403d807a02840208085007a0efc0118341064600b427f84311e8a04247c8859307fa030a020c03d010a008c1a0804105d60b1c1b182c908d23dcc011805f007b00f40118cb3016900f60538023011600f4051819d0062381c05bc05314cd028e0298b328117029c045805301ea028c0ce80b68147014c05140f580a62a0c5d8838d169103b65ad80ed1531026e59f838d14e9022e011802d09fe010417582c908f211a41638085068230941c284fd06d20c8a011c07d000a008c045809b137e3c3c50e409b8136008c01681910656042464085c3134503b60188d688137022c0118053000a026c05fca791e1e2e9a04dc08b0046026c0c88005017e2a1c6ea8b4c817f0014534842b02c5026e002802d09fe0d3c23d882306ea041c0fa83550d761ae43638685180a026c6548a871d3629da04dc02d178e16545ce402380fa00144fd802300a601bc0a4402380fa03740298023029202fc04d40e3805a0d5c35d86c70d0a045204dc08b013502fe002802d09fe0d3c23d81071be207d41ba83550d761b1c342802d0b2a2d82045c0a701ba01f605f802d005e023c32486bb011601f427f834f0006156437d835481af038c01640bf81ae022c016802f011e192435d807d09fe0d5405f835b0cc2108c2e18c6c81af022c03e802d005e023c32486bb1b4232bc32486bb000a13fc74e80bf0f362f1a03ec34f0166019c51080451ead019e029800516ce014c4fc802d00a6019c03e8053195e192435d8dd71eae0ca453e407d9de632bc32486bb1bae3d5c1ad8a8304c2108c2e18e9d14f60efc2ac807d07e1019e076805300ce284401684ff069e00ec029806701da03d45084067805a014c06b80ed005a014c7b48caf0c9e323c0ea81f10c921aec27f8f5706b609842e1806701eb12742f94067884604a42158bb1077e35fc35b879b1ca605645fe8b9703a2019a076c0531de6274a071c4ff069e00ea06bccaf0c921aec27f834f06aa00ec6fd40bf869e07d47ab402d805a032205ec49d112e15640418002805b00b44ad40919a86230a037c085038500b6568834f003200b451c892b03b62b4a016c0a70059015e74a8400805b00b402b89df17d23d5a02ec0430eee018c1a280870a6e14cc1738d1113563afc3694059839e34d40dd887680af015c7b48087016a016435b853f1e39016601680b500c6015c37c8f6903aa016451880db17c9016664889de80af0d3c7b481d5016a00b40318345010e015c03783bf0d6e00fc2b3805d1a2204bc2db80590896079427e820f0ada111c3764057805a3da40ea80b500ae38e402e832b00b201de0d38ca080bb28d46488bec80b33bcc5184057869e3da401681cf00ae00fc2b38d3510ed015e01681cf1ed202d41758f130942079446782eb1bd60e4478984c7098610dc1468687058900b6053802d016a015c1a78019008638e467584810122018c1a28f4b00b203b41734059986a2fd425581830302083c2cd81c50401015e01680b500ee01741a7801900c60d14043805900ae39f47ab8a2a80b30d3c0318345010e02f402bc0d71b1a0df468883e707d20fac02b81cb054e01641738bf30826052a02cc087068a363468883c506fe1b4c6a680bf094a01645e08211024d035e0dd8d3500c60d1404380d705ce038c5e08c511bfa104c1f940e3869e00646ac83990782344421e83f10a16144443b40d7868a0d3c03180bf18a2057a05fc019089636cc61881950ada343c0f28e8d0396083414585e90216043202ec0d7069e006402e842b06b61aec32480be81af0cac4e782d3156101de01680b510920bac6f58367069e00641a280e2805b029c05a834f00323da40ea802d1c7201da05ec32b1eae27fa03bc07713c2324458b40779de6273a016c34f1ed2075400c80b500ee02f40168a2b1e1a2d6a016c0b5017a3da40ea8e9d0d761b043248c8f005a34d40f7402d869e0064782802d017f023c4f040bd80ee3da40ea80bd13fe3c3459c40bd889a3da40ea86c1191e1aec3248caf1c2627a205dcf57192237ec0ea8f68816f383c53340b580a62b12051ca571e1e2d22041c3470179014e4ad80830146014c05d80b5016e) (ReplayFast.packedGroup 6 0x153c1ef84e70b8639cc4c5407180ce3a844b8406783b60ce4058804b8ce6260201ac073006a012c6ea827f016201c4033899a809702c4025407396ae2d1401b819b16b200f45a68067887e3b4202fc89d1dd62242026c0010052018c21a804d0162011402f86cb006e2ce46ea827f00e23b444cd405f83b60ce455980351b4619cc3238067180a3b4452889928097012c5a2404d800200a4007c0b1008a01340078dd51a4e2622007c1db06723d3c3398996800b27b41bc89ed157a16ac49e40018052018c19c80810002011402f81db01622ac40398077077210946d186730c8e193460280791846304c007854f09ce25a4002856106ea345c77f4077816237544c2407383b60ce4339898680bb10fc546400180522394014800100ba37540588f4f13110176058804d80ba25c2000c001009a3754058807700e6250203bc331128d0136026807385d22bfa000c9cd1baa02c44a48001128d01c60cd89b080df001c006406d8b8e179c036406b86ee0dec06a406783362662032c3311341018e022805f00b200a403180651baa2ac2032ceef12ba10ec0cd81db12d209b42b087e712bd018e014805900be01140328dd5005e0bd40318ca9087615846d38657085a0cec3578abb1a2a2ad2032c959006a10ec0cd89690ac211d46d385df1e9900a602c80290019018e0cd8abe80bf016402f85a71579017e02c804500ba3d3c4ac405d805e34d432940598162001a02bc33f0031014e021802705d20bc41c88f67060d004619d82e31e920044178405186760ba41838043004e0bc423883670732085c255892c809b2af419889ee800b0bd47564001833e0014000809e800b067c0ed8004809737544ca4045939e0106057803a80533754014403f8266384201ecc5d14a1000e00187d08077000c564403980062e02018c003177500b60018bbc8053000c55b40238662290a006c00312c1001604f81ef001a001433a401d9e96045a005c00313ad0016335806a80070d3c003895b00a6001400e80230006002c5058ba5034e3d5c7018c910dbe0ca453c81d5008e3acc5d1400b807200bc657864b0c9231bc35d800b034e1a947018c91199e3684038822304f6012c026820b03820772005c0530072002c001801d14fe00bc726400b805a014c01c8caf0c9631bc3238c010c9e322c0178003068a00a40d386a51eae3244667807104460c2418583290cc2075413d800b009601342828bc11ed2123c22c811116520234070868d01be097c38a85cc8053014c01c8caf0c921aec001801d005237645d9402980520d140168039195e192435d864f191e00bc001801d069e3da437185370a7a150c6bb835b0cc2108c2e18cd48053014c01c8003003a00a405d8bb680533bcc01c4003800a000c01880290076380c534403b800600ea018c00300460074016834f060600ec0d38029195e3d5c64886df0c9e0c2c192832903aa011c6458505014a114c09482c9008605a2014c00300460372001c34f004602cc014802d09fe0d3c01f804100621ddc01e805d000500f61a28063010e2f0409d8123026600f448186d31ee60fca018c023007e00c40d3804503aa324465083291401011601684ff004600a400e81cf037600c40d3843d10ea00fc1a28063178231440918135007a1fa41d48872808300fc00e802d09fe0d3c2b38002807f00a41a28063010e00c4011801d005a0d3c7b4803f00ae1ada01fc34500c63da404383bf1a22112c173839109fe159c0208777007e1adc14c85b703ca120c10786ec808313fc0284029868a018c0438031034e007401684ff069e00e40178c91195e1a947ab866d038e07543278649053e0c2c194866108462f047b48c8b0c6e1aec28285c30246114c00185670082208c0be80290c5a0b9c20983d880833a745ab40398046273a018c01d008200e40184041805a021c1a28041006200bc6578d770c9e0c2c645850508a601643bb882306fa05b40224059805e35dc194801d1a6a2af461681d51ed22c3a028c56700b101060188051005a32bc32486bb005e35dc33085c30c9e323c1948e15003a017c0328be11ed232fc020406581b600c202fce9d17cd0146657864b18de191c600802f1aee0ca41a2801d1a6a2af46168cab03aa002c5e08f69091e04445f080df165d01060318f69025230f42fc84370e16324c12a841b07923c84412403d8732104c0b24039805e393452340318046007450140238192014c5628023006200e407c832d06aa1ae40638c05154629840378acc8073029c018803906c2007469a8247157900e6011802d007a294c01c806f1bb229ba01ec01d148d00c65658041065a00f40188ac28083029c52180a7006200b474e842b0d761b1c342811514c900c601881a7014e09340838041065a24ac1aa81d70d821ae435e8c8f180a31bc0f98dc500e201940d54041805a29b452980391d3900c6053801d00622d8c5c48a71065a00f621580e28063029c00e81071a6a2af40188e0714e100e635e8c6f0d7619ac0d3803100fd008e02980050046029c05f8023003a00b41a78d6b08a6338401c403b800a007457b40398322008e02980a7004600e4195877b00ee014c00e8b6e807300e4011c023069e00b427f801d0ace02145698da10d761a14084800306820efc6408d110b863a3a011c0a7004600f201cc05316e5)) (q (ReplayFast.packedGroup 6 0x6421f8dcd0162005c01485e1003a00b40e585b4805f182c266849904de33ec087806a805b000c00c802309e60cfc04c8519098a15ec06c805a8053006421f8dcd004613cc6d4851b09a603c200bc00f000600640588dcd01320c0400b85e10bb2002a00bc003001e008c04c8da903960046011801909e6146c6e680b1060210fc19f82a70c66162c24481050b49003e003800301320e0c00c833f004613cc21f8dcd0162003c5e6828508ee025428d85d9003a004400b8322802333ec0878010803b1814265803c802333ec34e83d106da1bfc06c81450af6064c26682de801f00640588dcd087e0e0c1808f1f001e17642e785e1003202c421f833f004613cc00a80111a62005e044810f0d3a216a008ccfb021e004200ac5d900320cfc01184f30c0a16940148f8b1e81004667d869d07a20db442f86ff0af60514370819305bd003e78f8019067e008c2798da90a3601340e2847f02f205dc0b38b7f0bea0034044810f0d3a1d7c3a0873d04ae2b6a006c32302fe15ec16d81710055002e00c833f004613cc0e585b500a212242bd857507dd001e001801900460cfc27980570876012c27b85df1e2e042c0a081cb08ee013c03a89f714362d7a001c0410066001c033843519ba000c006800b00ca2f3a005c011001e273c01780490066019c003843519ba000c006800b034e32ac320864905ae2cb40498bc48023273c007803300ce001c21a8cdd0006003458a8049034e32ac31f8d2515f1000e019800700ce002c001800d139e003c01780490aba00dc657806318fa192c3268bc3165631bc611806d0bce06845cd400f80ce001c00680b100ca257a001c00700ce10d41a383bf001a273c0018caf00c6191c16a8af6801b019c019800705d23c92005c435068e022409083cb1b7e13ec095884d002e005400e80c4800f001c0068b10800f00cc0058011000e12cc00680430092003c71d8caf0c9631bc6fb8b3a801f00040188333195e31f4339864f0c8e034406781d903ae322c355820b1b861b6c18e400d8022002c0068caf0c8e1aac68a8ac6801b000c03740078016001c02c8043000f00440058007195e018c32386ab1a2a2de2003c00b0022001c00680b113060e3c02a842507720cfc19b808117ae003c35884e70d9e101c2f6855d13210036019800b0022001c00680b11309003605880171306172c4b64007800e003465780630c8e3a9c0164017867e10ec00b4011806600e400880bc80b3018c587404380b2259201cc0330086002c02c800d00c600e2005c03300160cfc02e80688023127400840699402280c034800b087e01c403984250aba24fc0d3889f0e620e74497838f13f501ce058800a80e300cc021800a80d3276c019800b008627fc005843b067e00cc00b89fb0b96272a021c2e91b99005e0448d9b00ae13e400b4033958a019c03489cf008601c4019808f18c231f432383a50d562a04563407180e201cc21a8033077e0bbc37986411d7624c2038c033184e023c60c864b08a631bc49881990ab62b3a021c069139e019c0388033011e318463e83a50c8e1aac5408c0506ea010c21d8d9b15ea2984554407180d2273c038806680e73ba4630407195a200cc613808f18c23064323864b06ea114c6028c6f126206642ad8ee70876366c065406980d2256a035c69d05bd01a6058806780de01a405c40658aba00da031c02f195e069c1dd4037867e00da004c0890012122a030c0cd06ea0ebc14b405781120f141914053841e374c2bd404586d20112028c591088a1222026c019067e13cc01185470a3618bc31484c504661242025c01909ee177c21c83f507f21fd41b48386808b1a1c030838480871b2c56540378bf210cc4688ccd063e1acc04e841c803b0ba4178801d059100261e683cf1bfe3672001c0b112b500060208009000201140aa8003008613fc4ad80370556076c19c80811952140c32a86590d461b4415e806b17b1010e022800303b6002419c8673006e066c4c54003813201140ed800300120ce40254009813202b4004401185d2004201fc0570a0d00f602b8f88806b0f346c1402986ba0062013c1df0031009660d80188047155c00c401786fe3dca007c32f012d002600180b1002d000e0008045000638ec292800900a2008c17b800f161e00f457b40238162149471d8051001e008c017819b1629008e007895f007a26ca007c33112be00bc28140099c761494058800907a6003c012802f004500964c483311305008e32981a7159d0026004848119d6158c5658d8d19e5002621a8e3b008614940148023060e0b1c23880270a4a12a40f380090f360df40e88483119a22bc2fb852911a5008e014852503ce0cf421a8e3b05d200241df879b18b607440128023104626d423885d109fa34440ed877880470efc3cd877700860b040114029816210d471d80430a4a00a418382c708a611c401a8027804e003c0ba83bf0ba217dc01f8f8e805302c419e84351c76010c1748985006a1ddc1df879b08a6316c0e88823004a008e1be80290042053c68885770ba216dc2898316801300bc292800900462c2201ac30d00ca26da014c18119de0612001c0450672001c00680030ce5003e71d8052800300a40318081000201340078045006a019c15583791d4202c40388da303120afc323864d08a6308c4c383b9084a) (q (ReplayFast.packedGroup 5 0x6419f802309e6026400380090006177c2f08019000a007401382e9067e008c279800b027a00340128d110036004c007400d872e011437f400b8012000c2ef85e10032001400e802705d20cfc279801f0112003467c869d00161d4a006c00d0182004200fc0090006177c00c8005067e008c2798d11008a000c002801d00320cfc058802705d213cc68883971b4e33ac0dd80ff100500260028003004613cc00c833f1b52146c77f8481003a009c05882e905821a4400f8321001a1db41f8813d0012229a00fcd111eea0e5c1338632803b000c00bc43f0031004604480210026006c007869d10b100160018019015e0012006c297001a1f1c1d98728801b01841d6873480171d6c1d3874e80131f2c42b40058006006401184f30132001421a8f6d0012002c26580828017008c00c8f6d0bf2005402640098006001404c8019004613cc19f80078bf2034c0a840058006006401184f31b9a001400384d3003a146a003c003004613cc00585b50a3617840e58099000613cc0118019067e001c1e9843f000a3b4400b800b0a36182c2f085f502de00246a480c10e0603aa004c005000600646e6809900460cfc279800707a60e0c21f80b11da20024005857b099a2f3428d85d90bc2005c2fa86ff190a15dc260802f06e5002e00383d30706000c00c843f016200147688009013213cc011833f1b9a13142bd4009842e036474940058006008c2798099000a146c00a80030046006427980050a3617642f08dcd01620c0400383d30132002c1c180191b9a02c41808009004613cc28d85d90b9e178421f833f1e3e00342a5857b041e05340c6885f07de08040c1836d002634c2006c60b06020e0c25382d904de1bfc09e86e10aee00d403540098032373421f8023007e18c416c8266800b000c00c8dcd01620c0421f800707a60e0c011809908a600a42fa80091c4e18142c58db70c2216946d48211041e003400884890aea0e644818b7f008e007c07980050d96257469a8d3e800b0014015894701ce283a015c3d31556067c4ed842500bd007e1e98383103225cc01681bc801b008c2798019067e3c7c0b381791bfe00342bd801f00360b640d740098132000c00c843f1b9a02c40148301000e0f4c1c1802b1bbe3c9c2ec8009001500b607d81e1033e0012004cf271bbe008c2798019067e05cc004810f0d3a00b42a5857b041e053468e402d8c16129c16c826f0dfe1b8416f402b8bea006421f833f004613cc28c8633054e04e40a281410dfe26ac5bf80e90d3a03bc30a83228053008c2798019067e013400a801781a618c2007c10f01120c8c072802a800f003c00383830006) (ReplayFast.packedGroup 1 0xec0558a39000600045694003800600640578003000e006419f80050132005c6d3801509e6006419f8da7004e0ba4011851b08fa014c2d240078006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20780 : (runProg 6 (evenMask 217) (s20780,get4 s20780 0) p20780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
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
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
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
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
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
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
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
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h21 h22 h24 h36 h38 h44 h56 h72 h74 h80 h85 h102 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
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
  have u25 := (R (R (R (R Z6181 u10 10) u21 21) u74 74) u85 85)
  have u89 := (R (R (R (R Z6182 u10 10) u21 21) u74 74) u85 85)
  have u59 := (R (R (R (R Z6183 u10 10) u21 21) u74 74) u85 85)
  have u123 := (R (R (R (R Z6184 u10 10) u21 21) u74 74) u85 85)
  have good : Claims4 f s20780 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5026,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z6966 u21 21) u85 85),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,Z2392,Z3257⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z5373 u36 36),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1565 27),Z7134,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2586,Z3566⟩,⟨⟨(R u80 Z700 80),(R Z5760 u36 36),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R Z1868 u108 108),(R (R Z7268 u10 10) u74 74),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2758,Z3858⟩,⟨⟨Z932,(R (R Z6808 u21 21) u85 85),Z932,Z932⟩,⟨(R Z2164 u108 108),(R (R Z7608 u21 21) u85 85),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u57 Z2951 57),(R Z4328 u22 22)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5089 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u27 Z1399 27),Z7011,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2434,(R u128 Z3307 128)⟩,⟨⟨(R u72 Z332 72),Z5400,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u24 Z1608 24),(R (R Z7174 u10 10) u74 74),(R u24 Z1608 24),(R u24 Z1608 24)⟩,Z2630,Z3632⟩,⟨⟨(R u80 Z754 80),(R (R Z5784 u36 36) u56 56),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u101 Z1902 101),Z7317,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R Z2804 u102 102),Z3886⟩,⟨⟨Z1003,Z6853,Z1003,Z1003⟩,⟨(R u44 Z2224 44),Z7735,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u128 Z3089 128),(R Z4538 u56 56)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5134 u56 56),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1489,(R (R Z7045 u10 10) u74 74),Z1489,Z1489⟩,(R u57 Z2490 57),Z3352⟩,⟨⟨(R u91 Z548 91),(R (R Z5454 u22 22) u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1752,(R (R Z7213 u10 10) u74 74),Z1752,Z1752⟩,(R (R Z2673 u36 36) u56 56),Z3694⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z6722,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u101 Z1995 101),Z7512,(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2849,Z4142⟩,⟨⟨(R Z1041 u88 88),Z6895,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z2307 101),Z7774,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3155,Z4596⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5179 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1526 u22 22),Z7091,(R Z1526 u22 22),(R Z1526 u22 22)⟩,Z2558,Z3441⟩,⟨⟨Z644,(R (R Z5547 u36 36) u56 56),Z644,Z644⟩,⟨Z1813,(R (R Z7245 u10 10) u74 74),Z1813,Z1813⟩,Z2695,Z3799⟩,⟨⟨Z910,(R (R Z6756 u10 10) u74 74),Z910,Z910⟩,⟨(R u72 Z2056 72),(R (R Z7579 u21 21) u85 85),(R u72 Z2056 72),(R u72 Z2056 72)⟩,Z2897,Z4184⟩,⟨⟨Z1194,(R (R Z6915 u10 10) u74 74),Z1194,Z1194⟩,⟨(R Z2351 u38 38),Z7833,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u128 Z3199 128),(R Z4712 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5063 u36 36),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u27 Z1372 27),Z6983,(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2404,(R u128 Z3293 128)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z5379 u36 36),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1580 91),Z7140,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2591,Z3575⟩,⟨⟨(R u80 Z712 80),(R Z5767 u36 36),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u37 Z1879 37),(R (R Z7279 u10 10) u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R (R (R Z2779 u22 22) u38 38) u56 56),Z3864⟩,⟨⟨(R u27 Z945 27),(R (R Z6814 u21 21) u85 85),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z2169 u74 74) u108 108),(R (R Z7619 u21 21) u85 85),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,(R u121 Z2973 121),(R (R Z4356 u22 22) u56 56)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5093 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1421 91),Z7023,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u44 Z2440 44),(R u128 Z3311 128)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5412 u56 56),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z7179 u10 10) u74 74),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,(R Z2641 u123 123),Z3641⟩,⟨⟨(R u80 Z759 80),Z5789,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u37 Z1960 37),Z7357,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2824,Z4086⟩,⟨⟨Z1018,Z6859,Z1018,Z1018⟩,⟨(R u44 Z2230 44),Z7744,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 Z3106 57),(R Z4564 u36 36)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5146,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7050 u10 10) u74 74),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R u121 Z2523 121),Z3373⟩,⟨⟨(R u91 Z558 91),(R (R Z5465 u22 22) u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1761 u102 102),(R (R (R (R Z7219 u10 10) u21 21) u74 74) u85 85),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2680,Z3746⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z6728,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u101 Z1999 101),Z7529,(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2854,(R Z4152 u36 36)⟩,⟨⟨Z1141,Z6899,Z1141,Z1141⟩,⟨(R u101 Z2316 101),Z7787,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3179 u64 64),Z4612⟩⟩,⟨⟨⟨Z141,(R Z5204 u56 56),Z141,Z141⟩,⟨Z1535,(R (R Z7098 u21 21) u85 85),Z1535,Z1535⟩,Z2570,Z3465⟩,⟨⟨Z665,(R (R Z5613 u36 36) u56 56),Z665,Z665⟩,⟨Z1845,(R (R Z7251 u10 10) u74 74),Z1845,Z1845⟩,(R u37 Z2703 37),Z3814⟩,⟨⟨Z918,(R (R Z6761 u10 10) u74 74),Z918,Z918⟩,⟨(R u121 Z2096 121),(R (R Z7589 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R Z4256 u22 22)⟩,⟨⟨(R (R Z1198 u85 85) u88 88),(R (R Z6946 u21 21) u85 85),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2361,Z7843,Z2361,Z2361⟩,Z3204,(R Z4937 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5072,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z1381 91),Z6999,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2420,(R u128 Z3297 128)⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z5383,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1590 91),Z7148,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2604,Z3602⟩,⟨⟨Z724,(R Z5774 u36 36),Z724,Z724⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7284 u10 10) u74 74),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2788,Z3874⟩,⟨⟨(R u91 Z977 91),Z6835,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2207,(R (R Z7627 u21 21) u85 85),Z2207,Z2207⟩,(R u121 Z2977 121),(R Z4432 u36 36)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5111 u56 56),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1425 91),Z7031,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u80 Z2465 80),(R u128 Z3315 128)⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z5424 u22 22),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z7202 u10 10) u21 21) u74 74) u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R Z2646 u123 123),Z3647⟩,⟨⟨Z776,Z5820,Z776,Z776⟩,⟨(R u37 Z1970 37),(R (R Z7490 u21 21) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2834,Z4096⟩,⟨⟨Z1030,Z6871,Z1030,Z1030⟩,⟨(R u44 Z2239 44),Z7757,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z3136 121),(R (R Z4574 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5154 u36 36),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1503,Z7065,Z1503,Z1503⟩,Z2537,Z3380⟩,⟨⟨(R u44 Z585 44),(R (R Z5470 u22 22) u36 36),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1786 u36 36),(R (R (R (R Z7224 u10 10) u21 21) u74 74) u85 85),(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2686,Z3756⟩,⟨⟨(R u65 Z872 65),(R (R Z6735 u21 21) u85 85),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z7537,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,Z2858,Z4160⟩,⟨⟨(R (R Z1145 u85 85) u88 88),(R (R Z6906 u10 10) u74 74),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2325,Z7803,Z2325,Z2325⟩,(R u128 Z3187 128),Z4624⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z5317 u22 22) u36 36),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1545,(R (R Z7103 u21 21) u85 85),Z1545,Z1545⟩,Z2577,Z3540⟩,⟨⟨Z670,(R (R Z5668 u36 36) u56 56),Z670,Z670⟩,⟨Z1851,(R (R Z7257 u10 10) u74 74),Z1851,Z1851⟩,(R u37 Z2714 37),Z3820⟩,⟨⟨Z924,(R (R Z6793 u21 21) u85 85),Z924,Z924⟩,⟨(R u121 Z2109 121),(R (R Z7594 u21 21) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2939 121),(R Z4297 u56 56)⟩,⟨⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),Z6951,(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,(R Z2376 u102 102),(R (R Z3234 u59 59) u64 64),(R Z4963 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5079,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z7005,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2430,(R u128 Z3302 128)⟩,⟨⟨Z300,Z5390,Z300,Z300⟩,⟨(R u91 Z1597 91),Z7161,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2621,Z3615⟩,⟨⟨(R Z749 u16 16),(R (R Z5779 u36 36) u56 56),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u101 Z1897 101),(R (R Z7290 u10 10) u74 74),(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2797,Z3881⟩,⟨⟨Z989,Z6845,Z989,Z989⟩,⟨(R (R Z2219 u108 108) u123 123),Z7699,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u121 Z2981 121),(R Z4500 u56 56)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5123 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1430 91),(R (R (R (R Z7040 u10 10) u21 21) u74 74) u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u128 Z2475 128),Z3337⟩,⟨⟨(R u65 Z450 65),(R Z5441 u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7209 u10 10) u74 74),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2656,Z3689⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z6713,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u37 Z1974 37),(R (R Z7495 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2840,Z4116⟩,⟨⟨(R Z1037 u88 88),(R (R Z6884 u10 10) u74 74),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z2278 37),Z7770,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3143 121),(R Z4584 u36 36)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5165,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1510,Z7086,Z1510,Z1510⟩,Z2552,Z3388⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z5479 u22 22),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1799,(R (R Z7240 u10 10) u74 74),Z1799,Z1799⟩,Z2691,Z3786⟩,⟨⟨(R Z904 u22 22),(R (R Z6750 u10 10) u74 74),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z7554,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,(R u128 Z2890 128),(R Z4176 u56 56)⟩,⟨⟨(R u24 Z1156 24),(R (R Z6911 u10 10) u74 74),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2342,Z7810,Z2342,Z2342⟩,(R u128 Z3195 128),Z4662⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z5348 u56 56),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1552,Z7128,Z1552,Z1552⟩,Z2581,Z3550⟩,⟨⟨Z681,(R Z5716 u36 36),Z681,Z681⟩,⟨Z1860,(R (R Z7262 u10 10) u74 74),Z1860,Z1860⟩,(R u101 Z2738 101),Z3830⟩,⟨⟨Z928,Z6800,Z928,Z928⟩,⟨(R u44 Z2128 44),(R (R Z7601 u21 21) u85 85),(R u44 Z2128 44),(R u44 Z2128 44)⟩,Z2946,(R Z4314 u22 22)⟩,⟨⟨(R (R Z1330 u10 10) u25 25),(R (R Z6961 u21 21) u85 85),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,(R Z2381 u102 102),(R u128 Z3245 128),(R Z5018 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5029,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z6967 u21 21) u85 85),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,Z2398,(R Z3263 u123 123)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5376 u36 36),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z1570 27),Z7135,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2587,Z3569⟩,⟨⟨(R u80 Z701 80),(R Z5761 u36 36),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R Z1869 u108 108),(R (R Z7269 u10 10) u74 74),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R (R Z2774 u38 38) u56 56),Z3859⟩,⟨⟨Z933,(R (R Z6809 u21 21) u85 85),Z933,Z933⟩,⟨(R (R Z2165 u74 74) u108 108),(R (R Z7609 u21 21) u85 85),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,(R u57 Z2952 57),(R (R Z4332 u22 22) u36 36)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5090 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z1400 27),Z7012,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2435,(R u128 Z3308 128)⟩,⟨⟨(R u72 Z334 72),Z5401,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R (R Z7175 u10 10) u21 21) u74 74) u85 85),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2632,Z3633⟩,⟨⟨(R u80 Z755 80),(R (R Z5785 u36 36) u56 56),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R u101 Z1904 101) u102 102),(R (R Z7323 u21 21) u85 85),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,(R Z2805 u102 102),Z4050⟩,⟨⟨Z1005,Z6854,Z1005,Z1005⟩,⟨(R u44 Z2226 44),Z7736,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u128 Z3096 128),(R Z4540 u56 56)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5136,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7047 u10 10) u74 74),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,(R u57 Z2499 57),Z3353⟩,⟨⟨(R u91 Z550 91),(R Z5457 u22 22),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1753,(R (R (R (R Z7216 u10 10) u21 21) u74 74) u85 85),Z1753,Z1753⟩,Z2674,Z3696⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z6723,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u101 Z1996 101),Z7522,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2850,Z4144⟩,⟨⟨Z1138,Z6896,Z1138,Z1138⟩,⟨(R u101 Z2310 101),Z7783,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3158,Z4600⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5187 u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1531,Z7092,Z1531,Z1531⟩,Z2560,Z3452⟩,⟨⟨Z647,(R Z5550 u36 36),Z647,Z647⟩,⟨Z1814,(R (R Z7246 u10 10) u74 74),Z1814,Z1814⟩,Z2696,Z3810⟩,⟨⟨Z913,(R (R Z6758 u10 10) u74 74),Z913,Z913⟩,⟨(R Z2058 u102 102),(R (R Z7584 u21 21) u85 85),(R Z2058 u102 102),(R Z2058 u102 102)⟩,(R u128 Z2899 128),(R Z4216 u36 36)⟩,⟨⟨(R (R Z1195 u85 85) u88 88),(R (R Z6919 u21 21) u85 85),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R Z2353 u38 38),Z7835,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u128 Z3200 128),(R Z4720 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5065,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z6992,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2406,(R u128 Z3294 128)⟩,⟨⟨Z247,(R Z5380 u36 36),Z247,Z247⟩,⟨(R u91 Z1584 91),Z7141,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2592,Z3577⟩,⟨⟨(R u80 Z713 80),(R (R Z5770 u36 36) u56 56),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u37 Z1880 37),(R (R Z7280 u10 10) u74 74),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2781,Z3866⟩,⟨⟨(R u27 Z954 27),(R (R Z6815 u21 21) u85 85),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2170,(R (R Z7621 u21 21) u85 85),Z2170,Z2170⟩,(R u121 Z2974 121),(R Z4384 u36 36)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5095 u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z1422 91),Z7025,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u44 Z2446 44),(R u128 Z3312 128)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z5413 u56 56),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7182 u10 10) u74 74),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R Z2642 u123 123),Z3642⟩,⟨⟨(R u80 Z760 80),Z5793,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u37 Z1961 37),Z7366,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z2829 u56 56),Z4088⟩,⟨⟨Z1019,Z6860,Z1019,Z1019⟩,⟨(R u44 Z2233 44),Z7746,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z3112 57),(R Z4568 u36 36)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5149 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7051 u10 10) u74 74),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R u121 Z2525 121),Z3375⟩,⟨⟨Z560,(R (R Z5466 u22 22) u36 36),Z560,Z560⟩,⟨Z1762,(R (R (R (R Z7221 u10 10) u21 21) u74 74) u85 85),Z1762,Z1762⟩,Z2681,Z3749⟩,⟨⟨(R u80 Z826 80),Z6729,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u101 Z2000 101),Z7531,(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2855,Z4154⟩,⟨⟨(R (R Z1142 u85 85) u88 88),(R (R Z6901 u10 10) u74 74),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u101 Z2317 101),Z7788,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3180 u64 64),Z4614⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z5273 u36 36) u56 56),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1539,(R (R Z7099 u21 21) u85 85),Z1539,Z1539⟩,Z2571,Z3489⟩,⟨⟨Z666,(R Z5616 u36 36),Z666,Z666⟩,⟨Z1847,(R (R Z7253 u10 10) u74 74),Z1847,Z1847⟩,(R u37 Z2706 37),Z3816⟩,⟨⟨Z920,(R (R Z6762 u10 10) u74 74),Z920,Z920⟩,⟨(R u121 Z2100 121),(R (R Z7591 u21 21) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2931 121),(R Z4276 u36 36)⟩,⟨⟨(R Z1199 u88 88),Z6948,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2362,Z7844,Z2362,Z2362⟩,Z3209,(R Z4948 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5073 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z1387 91),Z7001,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2421,(R u128 Z3298 128)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z5386 u56 56),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u91 Z1591 91),Z7149,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2616 u59 59),Z3603⟩,⟨⟨Z739,(R (R Z5775 u36 36) u56 56),Z739,Z739⟩,⟨(R u101 Z1894 101),(R (R Z7285 u10 10) u74 74),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2790,Z3875⟩,⟨⟨(R u91 Z979 91),Z6839,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2211,(R (R Z7628 u21 21) u85 85),Z2211,Z2211⟩,(R u121 Z2978 121),(R Z4454 u56 56)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5115,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1427 91),Z7032,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u128 Z2469 128),(R u128 Z3316 128)⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z5431 u22 22),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7205 u10 10) u74 74),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2647,Z3651⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5853 u56 56),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u37 Z1971 37),(R (R Z7491 u21 21) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2836,(R Z4108 u56 56)⟩,⟨⟨Z1031,Z6874,Z1031,Z1031⟩,⟨(R u44 Z2242 44),Z7759,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z3137 121),(R (R Z4575 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5155 u36 36),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1504,(R (R Z7082 u21 21) u85 85),Z1504,Z1504⟩,Z2541,Z3382⟩,⟨⟨(R (R Z586 u10 10) u16 16),(R (R Z5472 u22 22) u36 36),(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R Z1787 u36 36),(R (R (R (R Z7225 u10 10) u21 21) u74 74) u85 85),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2687,Z3763⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z6738,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7543,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2886,Z4162⟩,⟨⟨(R Z1147 u88 88),(R (R Z6907 u10 10) u74 74),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2329,Z7804,Z2329,Z2329⟩,(R u128 Z3188 128),(R Z4636 u56 56)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5319 u22 22),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1546,(R (R Z7104 u21 21) u85 85),Z1546,Z1546⟩,Z2578,Z3545⟩,⟨⟨Z671,(R Z5671 u36 36),Z671,Z671⟩,⟨Z1854,(R (R Z7259 u10 10) u74 74),Z1854,Z1854⟩,(R u101 Z2729 101),Z3823⟩,⟨⟨Z925,Z6795,Z925,Z925⟩,⟨Z2112,(R (R Z7595 u21 21) u85 85),Z2112,Z2112⟩,(R u121 Z2940 121),(R Z4299 u56 56)⟩,⟨⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),Z6954,(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,(R Z2377 u102 102),(R (R Z3236 u59 59) u64 64),(R Z5013 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5081,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z1395 27),Z7006,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2431,(R u128 Z3303 128)⟩,⟨⟨(R Z322 u8 8),Z5394,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1598 91),Z7165,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2623,Z3616⟩,⟨⟨(R u80 Z751 80),(R Z5780 u36 36),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u101 Z1898 101),(R (R Z7307 u21 21) u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2800 u102 102),Z3882⟩,⟨⟨(R u24 Z995 24),Z6850,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R Z2220 u108 108) u123 123),Z7701,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u121 Z2982 121),Z4506⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5125,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1446,(R (R Z7042 u10 10) u74 74),Z1446,Z1446⟩,(R u80 Z2476 80),Z3339⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z5443 u22 22),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7210 u10 10) u74 74),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2662,Z3690⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z6714 u10 10) u74 74),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u101 Z1985 101),(R (R Z7496 u21 21) u85 85),(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2841,Z4124⟩,⟨⟨(R Z1038 u88 88),(R (R Z6888 u21 21) u85 85),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z2285 37),Z7771,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3144 121),(R Z4588 u36 36)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5171,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1512,Z7087,Z1512,Z1512⟩,Z2553,Z3390⟩,⟨⟨Z618,(R (R Z5490 u22 22) u56 56),Z618,Z618⟩,⟨Z1801,(R (R Z7242 u10 10) u74 74),Z1801,Z1801⟩,Z2692,Z3789⟩,⟨⟨(R Z905 u22 22),(R (R (R (R Z6751 u10 10) u21 21) u74 74) u85 85),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z7555,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,Z2891,Z4178⟩,⟨⟨(R u24 Z1158 24),(R (R Z6912 u10 10) u74 74),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2345,Z7812,Z2345,Z2345⟩,(R u128 Z3196 128),Z4664⟩⟩,⟨⟨⟨Z187,(R Z5353 u36 36),Z187,Z187⟩,⟨(R u27 Z1558 27),Z7131,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2583,Z3551⟩,⟨⟨Z691,(R Z5734 u56 56),Z691,Z691⟩,⟨(R Z1865 u108 108),(R (R Z7263 u10 10) u74 74),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u101 Z2740 101),Z3835⟩,⟨⟨Z929,Z6801,Z929,Z929⟩,⟨(R u44 Z2131 44),(R (R Z7602 u21 21) u85 85),(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R u57 Z2947 57),(R Z4320 u22 22)⟩,⟨⟨Z1344,(R (R Z6962 u21 21) u85 85),Z1344,Z1344⟩,Z2382,(R u128 Z3246 128),(R Z5020 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5033,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z6969 u21 21) u85 85),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,Z2401,(R u128 Z3291 128)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z5377 u36 36),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1571 27),Z7137,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2588,Z3572⟩,⟨⟨Z706,(R (R Z5764 u36 36) u56 56),Z706,Z706⟩,⟨(R Z1870 u108 108),(R (R Z7270 u10 10) u74 74),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R (R (R Z2776 u22 22) u38 38) u56 56),Z3860⟩,⟨⟨Z934,(R (R Z6812 u21 21) u85 85),Z934,Z934⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z7610 u21 21) u85 85),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u57 Z2953 57),(R Z4348 u22 22)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5091 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z1401 27),Z7013,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u44 Z2436 44),(R u128 Z3309 128)⟩,⟨⟨Z352,(R Z5404 u56 56),Z352,Z352⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z7177 u10 10) u74 74),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,Z2636,Z3635⟩,⟨⟨(R u80 Z757 80),(R Z5787 u36 36),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1958,(R (R Z7328 u21 21) u85 85),Z1958,Z1958⟩,Z2806,Z4052⟩,⟨⟨(R u24 Z1006 24),Z6857,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u44 Z2227 44),Z7737,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R (R Z3102 u108 108) u123 123),(R Z4556 u36 36)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z5138 u36 36),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7048 u10 10) u74 74),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R u121 Z2516 121),Z3359⟩,⟨⟨(R u91 Z554 91),(R Z5462 u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1759 u102 102),(R (R (R (R Z7217 u10 10) u21 21) u74 74) u85 85),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2676,Z3727⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z6725,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u101 Z1997 101),Z7525,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2852,Z4148⟩,⟨⟨Z1139,Z6897,Z1139,Z1139⟩,⟨(R u101 Z2311 101),Z7784,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3167,(R Z4608 u56 56)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5188 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1533,(R (R Z7096 u21 21) u85 85),Z1533,Z1533⟩,Z2563,Z3460⟩,⟨⟨Z651,(R Z5594 u56 56),Z651,Z651⟩,⟨Z1815,(R (R Z7248 u10 10) u74 74),Z1815,Z1815⟩,Z2699,Z3811⟩,⟨⟨Z914,(R (R Z6759 u10 10) u74 74),Z914,Z914⟩,⟨(R u57 Z2070 57),(R (R Z7586 u21 21) u85 85),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u128 Z2902 128),(R Z4240 u56 56)⟩,⟨⟨(R (R Z1196 u85 85) u88 88),Z6922,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R Z2354 u38 38),Z7837,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3201,Z4724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5066,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z1379 91),Z6993,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2414,(R u128 Z3295 128)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z5381 u36 36),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1585 91),Z7142,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2594,Z3579⟩,⟨⟨Z717,(R Z5771 u36 36),Z717,Z717⟩,⟨(R u37 Z1881 37),(R (R Z7281 u10 10) u74 74),(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2784,Z3868⟩,⟨⟨(R u91 Z967 91),(R (R Z6816 u21 21) u85 85),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u44 Z2172 44),(R (R Z7623 u21 21) u85 85),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2975 121),(R Z4408 u56 56)⟩⟩,⟨⟨⟨Z35,(R (R Z5098 u22 22) u56 56),Z35,Z35⟩,⟨(R u91 Z1423 91),Z7027,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2463,(R u128 Z3313 128)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5414 u56 56),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7184 u10 10) u74 74),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z2644 u123 123),Z3644⟩,⟨⟨Z765,Z5799,Z765,Z765⟩,⟨(R u37 Z1962 37),Z7367,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R Z2830 u56 56),Z4092⟩,⟨⟨Z1025,Z6869,Z1025,Z1025⟩,⟨(R u44 Z2235 44),Z7754,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z3117 57),(R Z4572 u36 36)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5150 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1500,(R (R Z7055 u21 21) u85 85),Z1500,Z1500⟩,(R u121 Z2529 121),Z3376⟩,⟨⟨Z565,(R (R Z5468 u22 22) u36 36),Z565,Z565⟩,⟨(R Z1763 u102 102),(R (R (R (R Z7222 u10 10) u21 21) u74 74) u85 85),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2683,Z3750⟩,⟨⟨(R u65 Z859 65),(R (R Z6731 u10 10) u74 74),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z2009,Z7533,Z2009,Z2009⟩,Z2856,Z4156⟩,⟨⟨(R (R Z1143 u85 85) u88 88),(R (R Z6903 u10 10) u74 74),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u101 Z2320 101),Z7789,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3181 u64 64),Z4616⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z5276 u36 36),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1543,(R (R Z7101 u21 21) u85 85),Z1543,Z1543⟩,Z2573,Z3491⟩,⟨⟨Z668,(R Z5648 u56 56),Z668,Z668⟩,⟨Z1848,(R (R Z7254 u10 10) u74 74),Z1848,Z1848⟩,(R u37 Z2708 37),Z3817⟩,⟨⟨Z921,(R (R Z6766 u21 21) u85 85),Z921,Z921⟩,⟨(R u121 Z2102 121),(R (R Z7592 u21 21) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2932 121),Z4278⟩,⟨⟨(R u24 Z1206 24),Z6949,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2367,Z7849,Z2367,Z2367⟩,Z3211,(R Z4957 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5076,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z1388 91),Z7003,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2427,(R u128 Z3299 128)⟩,⟨⟨(R u72 Z287 72),Z5387,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1592 91),Z7150,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2618 u59 59),Z3613⟩,⟨⟨(R Z745 u16 16),(R Z5776 u36 36),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u101 Z1895 101),(R (R Z7287 u10 10) u74 74),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2792,Z3879⟩,⟨⟨(R u91 Z980 91),Z6842,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2214,Z7688,Z2214,Z2214⟩,(R u121 Z2979 121),(R Z4456 u56 56)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5116,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1428 91),Z7034,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u80 Z2470 80),Z3322⟩,⟨⟨(R u65 Z443 65),(R Z5432 u22 22),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7206 u10 10) u74 74),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2649,Z3661⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z5857 u56 56),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u37 Z1972 37),(R (R Z7492 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2837,Z4110⟩,⟨⟨Z1035,Z6875,Z1035,Z1035⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7761,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 Z3138 121),(R (R Z4576 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5156 u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1506,Z7084,Z1506,Z1506⟩,Z2545,Z3384⟩,⟨⟨(R u80 Z596 80),(R Z5474 u22 22),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1788 u36 36),(R (R Z7238 u10 10) u74 74),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2688,Z3780⟩,⟨⟨Z883,Z6742,Z883,Z883⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z7544,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u128 Z2887 128),Z4164⟩,⟨⟨Z1148,(R (R Z6908 u10 10) u74 74),Z1148,Z1148⟩,⟨Z2339,Z7808,Z2339,Z2339⟩,Z3192,Z4640⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z5320 u22 22),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1549,(R (R Z7105 u21 21) u85 85),Z1549,Z1549⟩,Z2579,Z3546⟩,⟨⟨Z679,(R Z5703 u56 56),Z679,Z679⟩,⟨Z1856,(R (R Z7260 u10 10) u74 74),Z1856,Z1856⟩,(R u101 Z2732 101),Z3824⟩,⟨⟨Z926,Z6796,Z926,Z926⟩,⟨Z2117,(R (R Z7599 u21 21) u85 85),Z2117,Z2117⟩,(R u121 Z2942 121),(R Z4300 u56 56)⟩,⟨⟨Z1307,Z6957,Z1307,Z1307⟩,(R Z2379 u102 102),(R u128 Z3239 128),(R Z5014 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5084 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z1397 27),Z7007,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2432,(R u128 Z3304 128)⟩,⟨⟨(R Z323 u8 8),Z5397,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1603,Z7167,Z1603,Z1603⟩,Z2626,Z3619⟩,⟨⟨(R u80 Z752 80),(R Z5782 u36 36),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u101 Z1899 101),Z7310,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z2802 u102 102),Z3883⟩,⟨⟨(R u24 Z1001 24),Z6851,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z2221 u108 108) u123 123),Z7703,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,Z3052,(R Z4516 u36 36)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5127,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1470 u25 25),(R (R Z7043 u10 10) u74 74),(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R u128 (R u80 Z2477 80) 128),Z3341⟩,⟨⟨(R u27 Z518 27),(R (R Z5444 u22 22) u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7211 u10 10) u74 74),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R (R Z2670 u36 36) u56 56),Z3691⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z6717,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u101 Z1986 101),(R (R Z7498 u21 21) u85 85),(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z2845,Z4138⟩,⟨⟨Z1039,Z6891,Z1039,Z1039⟩,⟨(R u37 Z2291 37),Z7772,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3149 121),Z4592⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5174 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1513,Z7089,Z1513,Z1513⟩,Z2554,Z3433⟩,⟨⟨Z621,(R Z5491 u22 22),Z621,Z621⟩,⟨Z1811,(R (R Z7243 u10 10) u74 74),Z1811,Z1811⟩,Z2693,Z3792⟩,⟨⟨(R Z906 u22 22),(R (R Z6754 u10 10) u74 74),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u72 Z2044 72),Z7559,(R u72 Z2044 72),(R u72 Z2044 72)⟩,(R u128 Z2893 128),Z4180⟩,⟨⟨(R Z1174 u21 21),(R (R Z6913 u10 10) u74 74),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2348,Z7813,Z2348,Z2348⟩,(R u128 Z3197 128),Z4666⟩⟩,⟨⟨⟨Z191,(R Z5359 u56 56),Z191,Z191⟩,⟨(R u27 Z1559 27),Z7132,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2584,Z3563⟩,⟨⟨(R (R Z697 u10 10) u16 16),(R Z5748 u56 56),(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨(R Z1866 u108 108),(R (R Z7266 u10 10) u74 74),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z2748 u85 85),Z3839⟩,⟨⟨Z930,Z6803,Z930,Z930⟩,⟨Z2148,(R (R Z7606 u21 21) u85 85),Z2148,Z2148⟩,(R u57 Z2948 57),(R Z4324 u22 22)⟩,⟨⟨(R (R Z1354 u74 74) u89 89),(R (R Z6963 u21 21) u85 85),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,Z2388,(R u128 Z3247 128),Z5021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5039,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z1365 27),Z6982,(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2403,(R u128 Z3292 128)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z5378 u36 36) u56 56),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1572 27),Z7139,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2589,Z3574⟩,⟨⟨(R u80 Z711 80),(R Z5765 u36 36),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u37 Z1878 37),(R (R Z7278 u10 10) u74 74),(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R (R (R Z2777 u22 22) u38 38) u56 56),Z3861⟩,⟨⟨Z935,(R (R Z6813 u21 21) u85 85),Z935,Z935⟩,⟨(R (R Z2167 u74 74) u108 108),(R (R Z7618 u21 21) u85 85),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,(R u57 Z2956 57),(R (R Z4354 u22 22) u56 56)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5092 u22 22) u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z1403 27),Z7022,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2437,(R u128 Z3310 128)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5408 u56 56),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z7178 u10 10) u74 74),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,Z2639,Z3639⟩,⟨⟨(R u80 Z758 80),(R Z5788 u36 36),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u37 Z1959 37),(R (R Z7330 u21 21) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2817,(R Z4084 u36 36)⟩,⟨⟨(R u24 Z1008 24),Z6858,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u44 Z2229 44),Z7739,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3105,(R Z4560 u36 36)⟩⟩,⟨⟨⟨Z88,(R Z5144 u56 56),Z88,Z88⟩,⟨(R Z1496 u89 89),(R (R Z7049 u10 10) u74 74),(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R u121 Z2519 121),Z3372⟩,⟨⟨(R u91 Z557 91),(R (R Z5464 u22 22) u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1760 u102 102),(R (R (R (R Z7218 u10 10) u21 21) u74 74) u85 85),(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2678,Z3743⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z6727,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u101 Z1998 101),Z7526,(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2853,(R Z4150 u36 36)⟩,⟨⟨Z1140,Z6898,Z1140,Z1140⟩,⟨(R u101 Z2313 101),Z7785,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3178,Z4610⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5189 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1534,(R (R Z7097 u21 21) u85 85),Z1534,Z1534⟩,Z2568,Z3463⟩,⟨⟨Z660,(R Z5604 u56 56),Z660,Z660⟩,⟨Z1817,(R (R Z7249 u10 10) u74 74),Z1817,Z1817⟩,Z2700,Z3813⟩,⟨⟨Z916,(R (R Z6760 u10 10) u74 74),Z916,Z916⟩,⟨(R u121 Z2093 121),(R (R Z7588 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z2908 u88 88),(R Z4254 u22 22)⟩,⟨⟨(R (R Z1197 u85 85) u88 88),Z6923,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2356,Z7838,Z2356,Z2356⟩,Z3203,(R Z4917 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5069 u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z1380 91),Z6997,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2415,(R u128 Z3296 128)⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z5382,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1586 91),Z7143,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2600,Z3589⟩,⟨⟨(R Z722 u74 74),(R Z5773 u36 36),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u37 Z1885 37),(R (R Z7283 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2786,Z3873⟩,⟨⟨(R u91 Z971 91),Z6830,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u44 Z2175 44),(R (R Z7624 u21 21) u85 85),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2976 121),Z4422⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5100 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z1424 91),Z7029,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u128 Z2464 128),(R u128 Z3314 128)⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z5421 u22 22) u36 36),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7185 u10 10) u74 74),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R Z2645 u123 123),Z3645⟩,⟨⟨Z770,(R Z5819 u56 56),Z770,Z770⟩,⟨(R u37 Z1969 37),Z7388,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2833,Z4094⟩,⟨⟨Z1029,Z6870,Z1029,Z1029⟩,⟨(R u44 Z2236 44),Z7755,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z3132 121),(R (R Z4573 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5153 u36 36) u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1501,Z7059,Z1501,Z1501⟩,(R u121 Z2532 121),Z3378⟩,⟨⟨(R u44 Z574 44),(R (R (R Z5469 u22 22) u36 36) u56 56),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1765,(R (R (R (R Z7223 u10 10) u21 21) u74 74) u85 85),Z1765,Z1765⟩,Z2685,Z3754⟩,⟨⟨(R u65 Z866 65),Z6734,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z2011,Z7534,Z2011,Z2011⟩,Z2857,Z4158⟩,⟨⟨(R (R Z1144 u85 85) u88 88),(R (R (R (R Z6904 u10 10) u21 21) u74 74) u85 85),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u101 Z2322 101),Z7791,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u128 Z3186 128),Z4620⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z5294 u56 56),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1544,(R (R Z7102 u21 21) u85 85),Z1544,Z1544⟩,Z2574,Z3495⟩,⟨⟨Z669,(R Z5659 u56 56),Z669,Z669⟩,⟨Z1850,(R (R Z7255 u10 10) u74 74),Z1850,Z1850⟩,(R u37 Z2712 37),Z3818⟩,⟨⟨Z922,Z6771,Z922,Z922⟩,⟨(R u121 Z2106 121),(R (R Z7593 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2933 121),Z4286⟩,⟨⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),Z6950,(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,Z2374,(R (R Z3233 u59 59) u64 64),(R Z4959 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5078 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z1390 91),Z7004,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2429,(R u128 Z3301 128)⟩,⟨⟨(R Z298 u102 102),Z5388,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u91 Z1596 91),Z7159,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2620 u59 59),Z3614⟩,⟨⟨(R Z747 u16 16),(R Z5778 u36 36),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u101 Z1896 101),(R (R Z7288 u10 10) u74 74),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2794,Z3880⟩,⟨⟨Z985,Z6844,Z985,Z985⟩,⟨(R (R Z2217 u108 108) u123 123),Z7695,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u121 Z2980 121),Z4470⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5117 u36 36),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1429 91),(R (R Z7039 u10 10) u74 74),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u128 (R u80 Z2471 80) 128),Z3326⟩,⟨⟨(R u65 Z447 65),(R (R Z5433 u22 22) u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1712,(R (R Z7207 u10 10) u74 74),Z1712,Z1712⟩,Z2651,Z3663⟩,⟨⟨(R u80 Z810 80),(R Z5863 u56 56),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u37 Z1973 37),(R (R Z7493 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2839,Z4112⟩,⟨⟨(R Z1036 u88 88),Z6878,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2276,Z7764,Z2276,Z2276⟩,(R u121 Z3142 121),(R Z4580 u36 36)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5161 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1507,Z7085,Z1507,Z1507⟩,Z2547,Z3385⟩,⟨⟨(R u80 Z608 80),(R Z5478 u22 22),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1789 u36 36),(R (R Z7239 u10 10) u74 74),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2690,Z3784⟩,⟨⟨Z898,(R (R Z6748 u10 10) u74 74),Z898,Z898⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7552,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,Z2888,(R Z4174 u56 56)⟩,⟨⟨(R u24 Z1154 24),(R (R Z6909 u10 10) u74 74),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2341,Z7809,Z2341,Z2341⟩,Z3194,(R Z4660 u56 56)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z5323 u22 22) u56 56),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1550,Z7119,Z1550,Z1550⟩,Z2580,Z3547⟩,⟨⟨Z680,(R (R Z5713 u36 36) u56 56),Z680,Z680⟩,⟨Z1857,(R (R Z7261 u10 10) u74 74),Z1857,Z1857⟩,(R u101 Z2734 101),Z3825⟩,⟨⟨Z927,Z6798,Z927,Z927⟩,⟨(R u44 Z2119 44),(R (R Z7600 u21 21) u85 85),(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4302⟩,⟨⟨(R Z1329 u25 25),(R (R Z6960 u21 21) u85 85),(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R Z2380 u102 102),(R u128 Z3240 128),(R (R Z5017 u36 36) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5086,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z1398 27),Z7010,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2433,(R u128 Z3306 128)⟩,⟨⟨(R Z324 u8 8),(R Z5399 u56 56),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1606,Z7170,Z1606,Z1606⟩,Z2627,Z3620⟩,⟨⟨(R u80 Z753 80),(R (R Z5783 u36 36) u56 56),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u101 Z1901 101),Z7311,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2803 u102 102),Z3885⟩,⟨⟨(R u24 Z1002 24),Z6852,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z2222 u123 123),Z7733,(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R (R Z3074 u59 59) u64 64),Z4520⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5128 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1476,(R (R Z7044 u10 10) u74 74),Z1476,Z1476⟩,(R u128 (R u80 Z2481 80) 128),Z3351⟩,⟨⟨(R u27 Z531 27),(R Z5452 u22 22),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1737 u38 38),(R (R Z7212 u10 10) u74 74),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R (R Z2672 u36 36) u56 56),Z3692⟩,⟨⟨(R u80 Z816 80),(R (R Z6718 u21 21) u85 85),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u101 Z1987 101),(R (R Z7499 u21 21) u85 85),(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2847,Z4140⟩,⟨⟨(R Z1040 u88 88),Z6892,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z2304 101),Z7773,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3150 121),Z4594⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5177,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1516,Z7090,Z1516,Z1516⟩,Z2557,Z3437⟩,⟨⟨Z640,(R Z5492 u22 22),Z640,Z640⟩,⟨Z1812,(R (R Z7244 u10 10) u74 74),Z1812,Z1812⟩,Z2694,Z3794⟩,⟨⟨(R Z909 u22 22),(R (R Z6755 u10 10) u74 74),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u72 Z2055 72),(R (R Z7578 u21 21) u85 85),(R u72 Z2055 72),(R u72 Z2055 72)⟩,(R u128 Z2896 128),Z4182⟩,⟨⟨Z1193,(R (R Z6914 u10 10) u74 74),Z1193,Z1193⟩,⟨(R Z2350 u38 38),Z7815,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u128 Z3198 128),Z4668⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5369 u56 56),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z1560 27),Z7133,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2585,Z3564⟩,⟨⟨(R u80 Z699 80),(R (R Z5757 u36 36) u56 56),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1867,(R (R Z7267 u10 10) u74 74),Z1867,Z1867⟩,Z2753,Z3854⟩,⟨⟨Z931,(R (R Z6807 u21 21) u85 85),Z931,Z931⟩,⟨Z2160,(R (R Z7607 u21 21) u85 85),Z2160,Z2160⟩,(R u57 Z2950 57),(R Z4326 u22 22)⟩,⟨⟨(R Z1355 u89 89),(R (R Z6965 u21 21) u85 85),(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2389,Z3251,Z5022⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20780 ok20780)
