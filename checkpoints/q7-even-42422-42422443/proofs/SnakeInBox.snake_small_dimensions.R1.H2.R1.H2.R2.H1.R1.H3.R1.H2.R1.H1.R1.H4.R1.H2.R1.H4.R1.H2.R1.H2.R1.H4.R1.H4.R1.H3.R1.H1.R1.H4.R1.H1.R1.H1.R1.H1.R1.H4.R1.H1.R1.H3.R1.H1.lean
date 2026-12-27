import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s37247 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162371) (lf 1044956066809085978) (lf 57349)) (node (lf 11745419399) (lf 1144006673658003496) (lf 11745419399) (lf 11745419399)) (node (lf 1035945575395639430) (lf 9150485867354883948574) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266394278) (lf 108861583835156) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5436219405) (lf 3375425) (lf 8707854102468317904964) (lf 5436219405)) (node (lf 131403384938639) (lf 954865384912748602) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262509879316) (lf 8265006138411358617658) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7449960551) (lf 140750776959046) (lf 7449960551) (lf 7449960551))) (node (node (lf 10404369013426366930962) (lf 3375481) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1564839) (lf 1026938372113596502) (lf 1564839) (lf 1564839)) (node (lf 6376087579) (lf 10737836064) (lf 6376087579) (lf 6376087579)) (node (lf 7852564565) (lf 882802288551657484) (lf 7852564565) (lf 7852564565))) (node (node (lf 6510092321) (lf 954870333855924252) (lf 6510092321) (lf 6510092321)) (node (lf 4362592287) (lf 7379472334386467536924) (lf 4362592287) (lf 4362592287)) (node (lf 123710025212065) (lf 1071955128611618852) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304224719069) (lf 1044913185855504398) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1335431) (lf 3244303) (lf 999887084515360800) (lf 1335431)) (node (lf 128105521160357) (lf 1144008872681259052) (lf 128105521160357) (lf 128105521160357)) (node (lf 876635) (lf 9150485872852442087464) (lf 876635) (lf 876635)) (node (lf 66527500738601) (lf 15570108442) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 99516071190675) (lf 3244363) (lf 8707908146763358076998) (lf 99516071190675)) (node (lf 4362477609) (lf 900827140743299136) (lf 4362477609) (lf 4362477609)) (node (lf 134705007206549) (lf 8265042170506912530496) (lf 134705007206549) (lf 134705007206549)) (node (lf 7449976881) (lf 129757942218856) (lf 7449976881) (lf 7449976881))) (node (node (lf 2214830093) (lf 3506559) (lf 2214830093) (lf 2214830093)) (node (lf 8120639513) (lf 1135030264486920288) (lf 8120639513) (lf 8120639513)) (node (lf 105181121531399715324264476) (lf 2023504) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 974935) (lf 122052099571724) (lf 974935) (lf 974935))) (node (node (lf 1008911880453062808) (lf 878294296917508126) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1581121) (lf 7084387479601361141788) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 127555362160720) (lf 1876069) (lf 1876069)) (node (lf 141304358985919) (lf 8117288049742616723476) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 11074183301) (lf 3293467) (lf 8560172045895129923620) (lf 11074183301)) (node (lf 3288702989) (lf 1116988374428614702) (lf 3288702989) (lf 3288702989)) (node (lf 6241755149) (lf 7896107278036934131756) (lf 6241755149) (lf 6241755149)) (node (lf 1117020816129425608) (lf 107763145932836) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2080579607) (lf 3162463) (lf 1071986461069115472) (lf 2080579607)) (node (lf 483379) (lf 1144021520621748288) (lf 483379) (lf 483379)) (node (lf 15101255893) (lf 9298122893429356281928) (lf 15101255893) (lf 15101255893)) (node (lf 8657707057) (lf 792714901499052044) (lf 8657707057) (lf 8657707057))) (node (node (lf 52229017165839) (lf 900827138058944536) (lf 52229017165839) (lf 52229017165839)) (node (lf 12752216242) (lf 1144040762276560998) (lf 12752216242) (lf 12752216242)) (node (lf 69825498701855) (lf 16576102412) (lf 69825498701855) (lf 69825498701855)) (node (lf 17249018089) (lf 5903624714399380570126) (lf 17249018089) (lf 17249018089))) (node (node (lf 95119098552483) (lf 1035914785042776094) (lf 95119098552483) (lf 95119098552483)) (node (lf 9445602264933327044768) (lf 8486403079600620503068) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 130307497681093) (lf 213004) (lf 130307497681093) (lf 130307497681093)) (node (lf 8658083961) (lf 999880487445594132) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 1171471) (lf 3260715) (lf 999895880608383024) (lf 1171471)) (node (lf 130304007577765) (lf 1008905281906409524) (lf 130304007577765) (lf 130304007577765)) (node (lf 663625) (lf 9371954891426951331886) (lf 663625) (lf 663625)) (node (lf 16846282987) (lf 130853695766576) (lf 16846282987) (lf 16846282987))) (node (node (lf 10330428900450345598996) (lf 3539303) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9002839869819446395028) (lf 963886877818667092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950537) (lf 135804584968243) (lf 16711950537) (lf 16711950537)) (node (lf 2023603) (lf 140746078502924) (lf 2023603) (lf 2023603))) (node (node (lf 2214846493) (lf 878288799225069596) (lf 2214846493) (lf 2214846493)) (node (lf 4362510365) (lf 9297870667660967264284) (lf 4362510365) (lf 4362510365)) (node (lf 1843297) (lf 1112485874513608718) (lf 1843297) (lf 1843297)) (node (lf 17114816731) (lf 8560027918612425900046) (lf 17114816731) (lf 17114816731))) (node (node (lf 6641602578041397330052) (lf 900812293779554344) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 954873085387358340) (lf 8486529180390187106332) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9003056068993060733092) (lf 90169483231246) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 141304359002361) (lf 1153009474127265818) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 286727) (lf 3416479) (lf 1153049056546455578) (lf 286727)) (node (lf 1384489) (lf 878304193461829676) (lf 1384489) (lf 1384489)) (node (lf 57729796874311) (lf 6862963506918730334248) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 127553281785876) (lf 1908841) (lf 1908841))) (node (node (lf 82814444134824463330082835) (lf 3178821) (lf 8781695121958818873412) (lf 82814444134824463330082835)) (node (lf 1071953480082833550) (lf 1008908580441292858) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14295916693) (lf 8412616119798322495546) (lf 14295916693) (lf 14295916693)) (node (lf 8523735087) (lf 15838576720) (lf 8523735087) (lf 8523735087))) (node (node (lf 18143888236557) (lf 3473785) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023591) (lf 1117010368419266646) (lf 2023591) (lf 2023591)) (node (lf 14967070931) (lf 12013830180) (lf 14967070931) (lf 14967070931)) (node (lf 16712114405) (lf 1044931877552914444) (lf 16712114405) (lf 16712114405))) (node (node (lf 106113677910169) (lf 1008913529384468508) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341883) (lf 9150359765465805717532) (lf 8523341883) (lf 8523341883)) (node (lf 17248821469) (lf 135801497845808) (lf 17248821469) (lf 17248821469)) (node (lf 1153060609606975724) (lf 8707854072781503954958) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1597579) (lf 3227925) (lf 8191345248612301635616) (lf 1597579)) (node (lf 1044936279962468516) (lf 878307492130979886) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1925339) (lf 6862999537914772619308) (lf 1925339) (lf 1925339)) (node (lf 7047028777) (lf 90170691190816) (lf 7047028777) (lf 7047028777))) (node (node (lf 99516339658901) (lf 3375445) (lf 999920069864292432) (lf 99516339658901)) (node (lf 97318524526761) (lf 963877535526600768) (lf 97318524526761) (lf 97318524526761)) (node (lf 12618104422856248672326) (lf 9298167925027583557696) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8657952849) (lf 140753327095916) (lf 8657952849) (lf 8657952849))) (node (node (lf 51129237020685) (lf 711652313336627224) (lf 51129237020685) (lf 51129237020685)) (node (lf 16711622837) (lf 1035953271707844708) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218709) (lf 16577708126) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023639) (lf 140746078945292) (lf 2023639) (lf 2023639))) (node (node (lf 15235063971) (lf 878300893987373086) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268019740704) (lf 8412553052910864777244) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 59930430971973) (lf 130853897093200) (lf 59930430971973) (lf 59930430971973)) (node (lf 140204578824415) (lf 738671708118220820) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1105927) (lf 3227941) (lf 1044925280483409956) (lf 1105927)) (node (lf 368653) (lf 1144009972192886830) (lf 368653) (lf 368653)) (node (lf 7449747535) (lf 9150485875051465343020) (lf 7449747535) (lf 7449747535)) (node (lf 1117020815994978472) (lf 122056797306916) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10268893331) (lf 3342687) (lf 9445732885811436437596) (lf 10268893331)) (node (lf 1532083) (lf 1008916277022687304) (lf 1532083) (lf 1532083)) (node (lf 15101255881) (lf 8486529204579442917448) (lf 15101255881) (lf 15101255881)) (node (lf 13577380158383141290032) (lf 999880487445102604) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 105014166282383) (lf 1008889888743620632) (lf 105014166282383) (lf 105014166282383)) (node (lf 137451705688242) (lf 1144050657881211000) (lf 137451705688242) (lf 137451705688242)) (node (lf 105785658228184424664121374) (lf 107764152565772) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445854497302812360888) (lf 8781316789903305113614) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 125905692565667) (lf 1134993976845107230) (lf 125905692565667) (lf 125905692565667)) (node (lf 581699) (lf 8265096193911231774748) (lf 581699) (lf 581699)) (node (lf 130307766132933) (lf 13153894412) (lf 130307766132933) (lf 130307766132933)) (node (lf 8658083905) (lf 8560280123490093989908) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 86871016292486) (lf 3440943) (lf 8707908134668730171440) (lf 86871016292486)) (node (lf 15839109284) (lf 1035926879670681652) (lf 15839109284) (lf 15839109284)) (node (lf 14430150867) (lf 9297996781644673400884) (lf 14430150867) (lf 14430150867)) (node (lf 7315693613) (lf 120959433146436) (lf 7315693613) (lf 7315693613))) (node (node (lf 88520954929301) (lf 3285391) (lf 88520954929301) (lf 88520954929301)) (node (lf 516135) (lf 1026937272601968724) (lf 516135) (lf 516135)) (node (lf 1117015867253227720) (lf 417804) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1859795) (lf 87966299193356) (lf 1859795) (lf 1859795))) (node (node (lf 35736342749209) (lf 878296495806578716) (lf 35736342749209) (lf 35736342749209)) (node (lf 8389140509) (lf 7084306414808068325404) (lf 8389140509) (lf 8389140509)) (node (lf 70925010329681) (lf 16576544794) (lf 70925010329681) (lf 70925010329681)) (node (lf 9372081034554964132026) (lf 8117360104038119899150) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8412526040113556504708) (lf 963862688562855976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 9150620974244193681436) (lf 1630279) (lf 1630279)) (node (lf 61029942616135) (lf 9530114062) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304358969537) (lf 107757508788250) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 8560081971703559094304) (lf 9518817198302440767492)) (node (lf 10920940892388331929636) (lf 1008900883859898412) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 15638012103) (lf 7379508369780556333096) (lf 15638012103) (lf 15638012103)) (node (lf 8121032807) (lf 10737680410) (lf 8121032807) (lf 8121032807))) (node (node (lf 1220629) (lf 3293509) (lf 1044943972181082182) (lf 1220629)) (node (lf 1450033) (lf 1035935129162006586) (lf 1450033) (lf 1450033)) (node (lf 14832804037) (lf 9150593969139103825978) (lf 14832804037) (lf 14832804037)) (node (lf 139654017663206) (lf 127558113624156) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1946378261) (lf 3219847) (lf 1946378261) (lf 1946378261)) (node (lf 3825639465) (lf 1144031966183538774) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057749) (lf 16577331248) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549845) (lf 999906875724562444) (lf 16980549845) (lf 16980549845))) (node (node (lf 123705863938201) (lf 1035935127148740636) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953575583) (lf 8412499009715336232988) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564941984) (lf 1112510067393658948) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1153060609204256988) (lf 792714901499101204) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 7158066364012550996100) (lf 3424537) (lf 9445732852826087604256) (lf 7158066364012550996100)) (node (lf 7181033507) (lf 954870335063883822) (lf 7181033507) (lf 7181033507)) (node (lf 5436448837) (lf 7084387488397454164012) (lf 5436448837) (lf 5436448837)) (node (lf 128108608659625) (lf 10738073632) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 117110136348821) (lf 3408215) (lf 1153042459476590672) (lf 117110136348821)) (node (lf 864788446912544936) (lf 1026927930309902400) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430134471) (lf 9372081002112122585152) (lf 14430134471) (lf 14430134471)) (node (lf 7315726417) (lf 720654007852449804) (lf 7315726417) (lf 7315726417))) (node (node (lf 10738704532) (lf 878297595049787416) (lf 10738704532) (lf 10738704532)) (node (lf 12416524441) (lf 1135032463510175844) (lf 12416524441) (lf 12416524441)) (node (lf 1135030266232520916) (lf 16577822828) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 13872528070710259515448) (lf 1044957166320730124) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 55528357437477) (lf 900806796221415454) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115288670369) (lf 7379562406379015110684) (lf 106115288670369) (lf 106115288670369)) (node (lf 59930162274341) (lf 1112516666074136668) (lf 59930162274341) (lf 59930162274341)) (node (lf 9445881521099733975230) (lf 8117360107336654782484) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11208351879) (lf 3408169) (lf 7305793455477668479024) (lf 11208351879)) (node (lf 26941055082509) (lf 864790093830291508) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302181903) (lf 9150593961442522431532) (lf 5302181903) (lf 5302181903)) (node (lf 8255299691) (lf 140748495257636) (lf 8255299691) (lf 8255299691))) (node (node (lf 10671546515) (lf 3539297) (lf 9445795942803289505896) (lf 10671546515)) (node (lf 3825639445) (lf 1035937874786959432) (lf 3825639445) (lf 3825639445)) (node (lf 14430052505) (lf 9372081006510169096264) (lf 14430052505) (lf 14430052505)) (node (lf 111830139851395718072385586) (lf 87963077918732) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 122608365592719) (lf 1035935126880305176) (lf 122608365592719) (lf 122608365592719)) (node (lf 8389140539) (lf 9150395792063801491480) (lf 8389140539) (lf 8389140539)) (node (lf 140202699612375) (lf 16576544780) (lf 140202699612375) (lf 140202699612375)) (node (lf 8389615675) (lf 1152999578522566670) (lf 8389615675) (lf 8389615675))) (node (node (lf 125905692598437) (lf 878296496611885096) (lf 125905692598437) (lf 125905692598437)) (node (lf 1859779) (lf 9371900838335818137628) (lf 1859779) (lf 1859779)) (node (lf 128108474179749) (lf 14898937868) (lf 128108474179749) (lf 128108474179749)) (node (lf 70926889590849) (lf 9445777882225291624468) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 2214715405) (lf 3473717) (lf 8781541999571487998020) (lf 2214715405)) (node (lf 7449485359) (lf 1135006071473012788) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 7822320306140008218676) (lf 14698569875) (lf 14698569875)) (node (lf 139104127639725) (lf 130855037943876) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10805780629) (lf 3482023) (lf 10805780629) (lf 10805780629)) (node (lf 1515699) (lf 1117009265149542484) (lf 1515699) (lf 1515699)) (node (lf 1117015867253129368) (lf 9529876494) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2007157) (lf 1062937480237678604) (lf 2007157) (lf 2007157))) (node (node (lf 2214830105) (lf 878300893853155356) (lf 2214830105) (lf 2214830105)) (node (lf 8388976669) (lf 8412471988117571960860) (lf 8388976669) (lf 8388976669)) (node (lf 53332555735073) (lf 1112496870838009888) (lf 53332555735073) (lf 53332555735073)) (node (lf 8658067565) (lf 8117450176030667472910) (lf 8658067565) (lf 8658067565))) (node (node (lf 6912548903) (lf 1026913083346157608) (lf 6912548903) (lf 6912548903)) (node (lf 98531217785703672605851654) (lf 9372080982320913285148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777123) (lf 129751902421006) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304224555201) (lf 1071964470836232218) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1335429) (lf 3260685) (lf 8560172043696106668064) (lf 1335429)) (node (lf 128104447402149) (lf 1116987274916986924) (lf 128104447402149) (lf 128104447402149)) (node (lf 745551) (lf 7822320299542938452008) (lf 745551) (lf 745551)) (node (lf 57731273269289) (lf 13288128538) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 46732801187861) (lf 3227975) (lf 8560280150977884684358) (lf 46732801187861)) (node (lf 4362477615) (lf 1135014320964337722) (lf 4362477615) (lf 4362477615)) (node (lf 14295802005) (lf 9150611983537613340730) (lf 14295802005) (lf 14295802005)) (node (lf 1144045712696983726) (lf 127558247841886) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 6241361947) (lf 3383707) (lf 6241361947) (lf 6241361947)) (node (lf 4362543129) (lf 1035951072684589152) (lf 4362543129) (lf 4362543129)) (node (lf 105181121531399715726983244) (lf 16577511494) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16443416757) (lf 1044943972181000204) (lf 16443416757) (lf 16443416757))) (node (node (lf 1008894837821505688) (lf 1135014318951071772) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114325179) (lf 7084360458003596869660) (lf 17114325179) (lf 17114325179)) (node (lf 15772459235) (lf 108863664291910) (lf 15772459235) (lf 15772459235)) (node (lf 115457138711704186634616894) (lf 1071938082556821524) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630618117) (lf 3162395) (lf 8707655926492527198244) (lf 4630618117)) (node (lf 1342130966965354530) (lf 1026916381881040942) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6241755205) (lf 7379562415175108132908) (lf 6241755205) (lf 6241755205)) (node (lf 136904835899593) (lf 129753110380576) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7822230218758660702340) (lf 3178845) (lf 1153043558988234832) (lf 7822230218758660702340)) (node (lf 105564995961000) (lf 1116999922857476160) (lf 105564995961000) (lf 105564995961000)) (node (lf 122609976631495) (lf 9150539933640156676168) (lf 122609976631495) (lf 122609976631495)) (node (lf 7315529777) (lf 1044913185854963724) (lf 7315529777) (lf 7315529777))) (node (node (lf 120957017759892) (lf 878304192119652376) (lf 120957017759892) (lf 120957017759892)) (node (lf 1531963) (lf 1117019164512288870) (lf 1531963) (lf 1531963)) (node (lf 1135030266232471708) (lf 17181335680) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17249018101) (lf 1071984262045827084) (lf 17249018101) (lf 17249018101))) (node (node (lf 88253503491431971867082756) (lf 1008893187278503966) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 869299194036617376) (lf 7822320292945868685340) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 107598678058756990325784612) (lf 1153057309863182440) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70927023841401) (lf 8560172037099036901396) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 891803995751956615) (lf 3522857) (lf 8781532981377116962864) (lf 891803995751956615)) (node (lf 59926672416781) (lf 954862086377865268) (lf 59926672416781) (lf 59926672416781)) (node (lf 663631) (lf 9150620983040286703660) (lf 663631) (lf 663631)) (node (lf 16040960235) (lf 120958090969136) (lf 16040960235) (lf 16040960235))) (node (node (lf 14429642887) (lf 3359079) (lf 14429642887) (lf 14429642887)) (node (lf 134702322458773) (lf 1135017066589290568) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101239449) (lf 9298276031209849946212) (lf 15101239449) (lf 15101239449)) (node (lf 2007251) (lf 5368922124) (lf 2007251) (lf 2007251))) (node (node (lf 999903581619609742) (lf 1135014318682636312) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 3959791645) (lf 7895918118056491204636) (lf 3959791645) (lf 3959791645)) (node (lf 1008928926708973726) (lf 135805256138764) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 16980599019) (lf 8560009904213916385294) (lf 16980599019) (lf 16980599019))) (node (node (lf 99517413499013) (lf 837761898996252712) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 8412724189696705167388) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705543946405) (lf 17180917772) (lf 134705543946405) (lf 134705543946405)) (node (lf 8658034785) (lf 990879885126008858) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 5436088335) (lf 3178813) (lf 1062957271447371844) (lf 5436088335)) (node (lf 131403519221927) (lf 864793392365174842) (lf 131403519221927) (lf 131403519221927)) (node (lf 46734814781461) (lf 8486511179185817124916) (lf 46734814781461) (lf 46734814781461)) (node (lf 138554371817644) (lf 122059079008326) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 32437673631771) (lf 3424627) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023609) (lf 1144030862913814612) (lf 2023609) (lf 2023609)) (node (lf 6241869907) (lf 12013699092) (lf 6241869907) (lf 6241869907)) (node (lf 8121131061) (lf 90165322481676) (lf 8121131061) (lf 8121131061))) (node (node (lf 53330676293661) (lf 878307490923020316) (lf 53330676293661) (lf 53330676293661)) (node (lf 11658900736126092673052) (lf 6420241642551826022428) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 12987084341976450596896) (lf 882803944261713956) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141304224768237) (lf 891790796914212878) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 11342766215) (lf 1116985075893731368) (lf 11342766215) (lf 11342766215)) (node (lf 1035945575462789314) (lf 9371720695450234617886) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 128108608413863) (lf 87970862596116) (lf 128108608413863) (lf 128108608413863)) (node (lf 9482770506747171569856) (lf 120952453726234) (lf 9482770506747171569856) (lf 9482770506747171569856)))))) (node (node (node (node (node (lf 286725) (lf 3227907) (lf 1062970465587003418) (lf 286725)) (node (lf 15503581351) (lf 1144021519011135528) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 9298059819944828796958) (lf 1646665) (lf 1646665)) (node (lf 9076843046387410583718) (lf 9932767252) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5436219425) (lf 3440961) (lf 8781641078763290329156) (lf 5436219425)) (node (lf 131404458745999) (lf 954870335869190202) (lf 131404458745999) (lf 131404458745999)) (node (lf 12544308434414017740820) (lf 9298023806540972556346) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523735147) (lf 14764703824) (lf 8523735147) (lf 8523735147))) (node (node (lf 10404369013426501148690) (lf 3408249) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1564823) (lf 1026938375871692886) (lf 1564823) (lf 1564823)) (node (lf 14967087323) (lf 12013797408) (lf 14967087323) (lf 14967087323)) (node (lf 7852564533) (lf 891809487940616204) (lf 7852564533) (lf 7852564533))) (node (node (lf 88521357631641) (lf 963856091493089308) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523358271) (lf 7822194192156302082076) (lf 8523358271) (lf 8523358271)) (node (lf 17248821471) (lf 1153057305299779620) (lf 17248821471) (lf 17248821471)) (node (lf 141304224653533) (lf 1062927584633421838) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1597575) (lf 3293455) (lf 1044923081460154400) (lf 1597575)) (node (lf 128105521225897) (lf 1144021519279570988) (lf 128105521225897) (lf 128105521225897)) (node (lf 12175328519692063703106) (lf 8486529186987256873000) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 57731139051561) (lf 15838576666) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 99516339626131) (lf 3260747) (lf 8781695123058330501190) (lf 99516339626131)) (node (lf 4362477609) (lf 954868683447631936) (lf 4362477609) (lf 4362477609)) (node (lf 134704470204565) (lf 8412616123096857378880) (lf 134704470204565) (lf 134704470204565)) (node (lf 8657952873) (lf 130857453863016) (lf 8657952873) (lf 8657952873))) (node (node (lf 51129505521677) (lf 3539327) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526453) (lf 1144037459983581280) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218715) (lf 14765416540) (lf 139103322218715) (lf 139103322218715)) (node (lf 2040055) (lf 127550328799244) (lf 2040055) (lf 2040055))) (node (node (lf 1335331) (lf 878296495940796446) (lf 1335331) (lf 1335331)) (node (lf 8657575985) (lf 7379535384781250838556) (lf 8657575985) (lf 8657575985)) (node (lf 57731139264581) (lf 135805256138832) (lf 57731139264581) (lf 57731139264581)) (node (lf 141304358887647) (lf 8191075026037589147668) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13221666949) (lf 3326235) (lf 891802891542118436) (lf 13221666949)) (node (lf 368677) (lf 1116999921649516590) (lf 368677) (lf 368677)) (node (lf 7315496973) (lf 8265042159511796252716) (lf 7315496973) (lf 7315496973)) (node (lf 1117020816129425576) (lf 108862657576996) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5838675991) (lf 3211615) (lf 1153051255569743952) (lf 5838675991)) (node (lf 417827) (lf 954873081494143048) (lf 417827) (lf 417827)) (node (lf 14430150857) (lf 8412724213885960978504) (lf 14430150857) (lf 14430150857)) (node (lf 13577380159482921549872) (lf 882786895388639244) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 52228882915343) (lf 954846693215076376) (lf 52228882915343) (lf 52228882915343)) (node (lf 137451705688242) (lf 1135043454868357240) (lf 137451705688242) (lf 137451705688242)) (node (lf 69825364418591) (lf 135800423710732) (lf 69825364418591) (lf 69825364418591)) (node (lf 141303956185273) (lf 7231790287708884205582) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 99517145063587) (lf 1035935127282958366) (lf 99517145063587) (lf 99517145063587)) (node (lf 1153027619828400288) (lf 9150485866255372320796) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 130307497681061) (lf 10737680396) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023808609) (lf 1044916484390387732) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 3154370575) (lf 3309867) (lf 1044931877553176624) (lf 3154370575)) (node (lf 11812577444) (lf 1008913530995081268) (lf 11812577444) (lf 11812577444)) (node (lf 794705) (lf 7084387492795500675124) (lf 794705) (lf 794705)) (node (lf 1126030764565946594) (lf 140749300564016) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1261038683667218452) (lf 3244397) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1098977826827436180) (lf 963886881576763476) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101141145) (lf 135805256138803) (lf 15101141145) (lf 15101141145)) (node (lf 2056419) (lf 792721498568917004) (lf 2056419) (lf 2056419))) (node (node (lf 35736342749213) (lf 756690508633669660) (lf 35736342749213) (lf 35736342749213)) (node (lf 8389140533) (lf 9371657643955939688476) (lf 8389140533) (lf 8389140533)) (node (lf 53332690051153) (lf 135799216144398) (lf 53332690051153) (lf 53332690051153)) (node (lf 17114816699) (lf 8707601871202370748430) (lf 17114816699) (lf 17114816699))) (node (node (lf 8412526040113757855906) (lf 900827139132686376) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1026930679425286276) (lf 9150611967044938924060) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074083391570215076) (lf 96766553096206) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304359002337) (lf 882795691481792538) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 286739) (lf 3482023) (lf 1153052355081388058) (lf 286739)) (node (lf 57727649128485) (lf 878307491996762156) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874309) (lf 7379472340983537303592) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274597) (lf 129752305074196) (lf 7047274597) (lf 7047274597))) (node (node (lf 10134659219) (lf 3195205) (lf 8781713136357328388164) (lf 10134659219)) (node (lf 1071961176731410574) (lf 1008913531397734458) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 121510330785989) (lf 9150485882748046737466) (lf 121510330785989) (lf 121510330785989)) (node (lf 131407411994799) (lf 15972810832) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2214830107) (lf 3506553) (lf 2214830107) (lf 2214830107)) (node (lf 2023575) (lf 1135024763170685014) (lf 2023575) (lf 2023575)) (node (lf 16846151899) (lf 16577232932) (lf 16846151899) (lf 16846151899)) (node (lf 16712114389) (lf 1062946276330831884) (lf 16712114389) (lf 16712114389))) (node (node (lf 123705863954585) (lf 1026906486276390940) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523341871) (lf 9297933718055750565916) (lf 8523341871) (lf 8523341871)) (node (lf 15101304993) (lf 1112516663121346608) (lf 15101304993) (lf 15101304993)) (node (lf 1153060609606975708) (lf 8707908115977032499214) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1335443) (lf 3277077) (lf 8560280130087163756576) (lf 1335443)) (node (lf 1044936280432255142) (lf 900815592314437678) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1794187) (lf 7084360466799689891884) (lf 1794187) (lf 1794187)) (node (lf 66527500509225) (lf 96767761055776) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117108525703317) (lf 3391829) (lf 1044956066809086032) (lf 117108525703317)) (node (lf 106114751783085) (lf 1008911878976176192) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104422856248672278) (lf 9371954901322555981888) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8657952817) (lf 140753461313646) (lf 8657952817) (lf 8657952817))) (node (node (lf 6241361941) (lf 756688309610414104) (lf 6241361941) (lf 6241361941)) (node (lf 12953526441) (lf 1117018061242564708) (lf 12953526441) (lf 12953526441)) (node (lf 123709890928797) (lf 15570722920) (lf 123709890928797) (lf 123709890928797)) (node (lf 2039929) (lf 999920069864292364) (lf 2039929) (lf 2039929))) (node (node (lf 1017911383462019235) (lf 837756401438113822) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 106115691323553) (lf 9150422815860589019164) (lf 106115691323553) (lf 106115691323553)) (node (lf 59930430971941) (lf 135805658841168) (lf 59930430971941) (lf 59930430971941)) (node (lf 140203773386943) (lf 8117306064141126238228) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 4764852231) (lf 3309861) (lf 1062939679261327396) (lf 4764852231)) (node (lf 892973) (lf 1144021519413788718) (lf 892973) (lf 892973)) (node (lf 5436465167) (lf 9371846803936382615596) (lf 5436465167) (lf 5436465167)) (node (lf 1925227) (lf 127554355527716) (lf 1925227) (lf 1925227))) (node (node (lf 10671562903) (lf 3473761) (lf 9445777921807710224476) (lf 10671562903)) (node (lf 1466531) (lf 1008916280780783688) (lf 1466531) (lf 1466531)) (node (lf 16711950551) (lf 9150611991234194735176) (lf 16711950551) (lf 16711950551)) (node (lf 1007733) (lf 1044916484389896204) (lf 1007733) (lf 1007733))) (node (node (lf 122606352326799) (lf 1008913529116033048) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362559541) (lf 1144052853146370172) (lf 4362559541) (lf 4362559541)) (node (lf 140202833862875) (lf 135802839924748) (lf 140202833862875) (lf 140202833862875)) (node (lf 2056315) (lf 720654007852548110) (lf 2056315) (lf 2056315))) (node (node (lf 125906229436579) (lf 1135014319085289502) (lf 125906229436579) (lf 125906229436579)) (node (lf 1614019) (lf 8412670146501176623132) (lf 1614019) (lf 1614019)) (node (lf 130307766132901) (lf 13288128524) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023611969) (lf 8707854076080038838292) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 95667109314694) (lf 3522863) (lf 8781695110963702595632) (lf 95667109314694)) (node (lf 129754184655012) (lf 1035935128759353396) (lf 129754184655012) (lf 129754184655012)) (node (lf 14698586323) (lf 9371783757939645825076) (lf 14698586323) (lf 14698586323)) (node (lf 8389500973) (lf 122058944790596) (lf 8389500973) (lf 8389500973))) (node (node (lf 10268893333) (lf 3375473) (lf 10268893333) (lf 10268893333)) (node (lf 516119) (lf 1026937276360065108) (lf 516119) (lf 516119)) (node (lf 1008923978503880856) (lf 1466380) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1859763) (lf 990879885126008844) (lf 1859763) (lf 1859763))) (node (node (lf 53328528793625) (lf 783712106397941788) (lf 53328528793625) (lf 53328528793625)) (node (lf 3557138461) (lf 7379454319987958022172) (lf 3557138461) (lf 3557138461)) (node (lf 53332689952801) (lf 135805256138778) (lf 53332689952801) (lf 53332689952801)) (node (lf 2072701) (lf 8560081961807954444302) (lf 2072701) (lf 2072701))) (node (node (lf 8412526040113757855876) (lf 963877533915988008) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630687899719) (lf 9298194926834138529820) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 120955809267726) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358772929) (lf 990899676335603738) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 882793493264105504) (lf 1106053)) (node (lf 10920940896786848227366) (lf 1008913530458210348) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 15638012101) (lf 8486340035802906968104) (lf 15638012101) (lf 15638012101)) (node (lf 7047274569) (lf 11006148634) (lf 7047274569) (lf 7047274569))) (node (node (lf 29139004497941) (lf 3342661) (lf 1062958370958999622) (lf 29139004497941)) (node (lf 35737416622121) (lf 1116994971498381370) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443482325) (lf 9298167921729048674362) (lf 16443482325) (lf 16443482325)) (node (lf 131407344877742) (lf 129757136912476) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 51129237069845) (lf 3391869) (lf 51129237069845) (lf 51129237069845)) (node (lf 3825639449) (lf 1026943869671735392) (lf 3825639449) (lf 3825639449)) (node (lf 53332555767837) (lf 13154803780) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549813) (lf 1044942872669356044) (lf 16980549813) (lf 16980549813))) (node (node (lf 123708011454621) (lf 1116978478823964700) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114341567) (lf 9150368772665060474908) (lf 17114341567) (lf 17114341567)) (node (lf 6913040483) (lf 1112516664463523908) (lf 6913040483) (lf 6913040483)) (node (lf 2089087) (lf 882786895388688404) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1089541) (lf 3473689) (lf 7231916400593078714404) (lf 1089541)) (node (lf 1342104577880981538) (lf 963877534318641198) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6241787981) (lf 7379535393577343860780) (lf 6241787981) (lf 6241787981)) (node (lf 136904835915977) (lf 120957017227296) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 6641530511650192507012) (lf 3424599) (lf 1044957166320730192) (lf 6641530511650192507012)) (node (lf 864788446912544936) (lf 1035933476740448320) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14967038151) (lf 8265096218100487585864) (lf 14967038151) (lf 14967038151)) (node (lf 7315726385) (lf 891790796242665484) (lf 7315726385) (lf 7315726385))) (node (node (lf 120957017759892) (lf 810731505138958360) (lf 120957017759892) (lf 120957017759892)) (node (lf 16711622825) (lf 1144039659006836836) (lf 16711622825) (lf 16711622825)) (node (lf 1008927827197329564) (lf 15972810803) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 13872496543863466164280) (lf 1071978764487606284) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 29139809902597) (lf 954849991749959710) (lf 29139809902597) (lf 29139809902597)) (node (lf 141300197695665) (lf 9150449837458353291292) (lf 141300197695665) (lf 141300197695665)) (node (lf 64328208785445) (lf 1112516666208354398) (lf 64328208785445) (lf 64328208785445)) (node (lf 9445881518900173848766) (lf 882786896194338836) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13355835527) (lf 3424553) (lf 882802289357127728) (lf 13355835527)) (node (lf 59926672416805) (lf 878307492533633076) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449862223) (lf 9371954890327439704108) (lf 7449862223) (lf 7449862223)) (node (lf 909419) (lf 107763951239216) (lf 909419) (lf 909419))) (node (node (lf 14429642899) (lf 3375461) (lf 14429642899) (lf 14429642899)) (node (lf 3557072917) (lf 1035937878545055816) (lf 3557072917) (lf 3557072917)) (node (lf 16711868569) (lf 8486529217773582450784) (lf 16711868569) (lf 16711868569)) (node (lf 2023669) (lf 96760244682764) (lf 2023669) (lf 2023669))) (node (node (lf 855771900802154638) (lf 1116976279800709144) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 3959857197) (lf 9298059816646293913624) (lf 3959857197) (lf 3959857197)) (node (lf 140202699612319) (lf 135804450734092) (lf 140202699612319) (lf 140202699612319)) (node (lf 8523833451) (lf 7231844330904412749838) (lf 8523833451) (lf 8523833451))) (node (node (lf 99517145063557) (lf 878297596123529256) (lf 99517145063557) (lf 99517145063557)) (node (lf 1613893) (lf 8265105201110486532124) (lf 1613893) (lf 1613893)) (node (lf 134706081079493) (lf 15570108428) (lf 134706081079493) (lf 134706081079493)) (node (lf 8658067553) (lf 882793492458504218) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 3288457229) (lf 3359031) (lf 990899676335702084) (lf 3288457229)) (node (lf 7449468943) (lf 1135014320561684532) (lf 7449468943) (lf 7449468943)) (node (lf 8043744303020015894674) (lf 8265042163909842763828) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104127590573) (lf 140750642741316) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12416393365) (lf 3539313) (lf 12416393365) (lf 12416393365)) (node (lf 1564857) (lf 1117009268907638868) (lf 1564857) (lf 1564857)) (node (lf 1117015867118911640) (lf 12013649934) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8389599349) (lf 792723697592205324) (lf 8389599349) (lf 8389599349))) (node (node (lf 53328528777241) (lf 837755301926486044) (lf 53328528777241) (lf 53328528777241)) (node (lf 11658630516849915559964) (lf 8486258964412544385052) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 70925010313249) (lf 98417028759584) (lf 70925010313249) (lf 70925010313249)) (node (lf 8658067549) (lf 8560172033800502018062) (lf 8658067549) (lf 8658067549))) (node (node (lf 6912598055) (lf 1026927928699289640) (lf 6912598055) (lf 6912598055)) (node (lf 127008023060679) (lf 7379472335485979164702) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608643271) (lf 130851414065166) (lf 128108608643271) (lf 128108608643271)) (node (lf 141303956119745) (lf 108857020432410) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 8707745996286051516448) (lf 1597573)) (node (lf 128104984289447) (lf 1116999921515298860) (lf 128104984289447) (lf 128104984289447)) (node (lf 876623) (lf 8265042157312772997160) (lf 876623) (lf 876623)) (node (lf 8121032805) (lf 655386) (lf 8121032805) (lf 8121032805))) (node (node (lf 83417800140907063963435012) (lf 3260743) (lf 8560289158177139441734) (lf 83417800140907063963435012)) (node (lf 401455) (lf 1144016569262653498) (lf 401455) (lf 401455)) (node (lf 16443416725) (lf 9150620990736868098106) (lf 16443416725) (lf 16443416725)) (node (lf 7449976937) (lf 129757271130206) (lf 7449976937) (lf 7449976937))) (node (node (lf 18143888187405) (lf 3408255) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120705081) (lf 1117015862219309152) (lf 8120705081) (lf 8120705081)) (node (lf 105180088500219139439820828) (lf 655411) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 991351) (lf 1071965570347876364) (lf 991351) (lf 991351))) (node (node (lf 8265006124671624773784) (lf 1144000076588236828) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12819226783) (lf 7379508363183486566428) (lf 12819226783) (lf 12819226783)) (node (lf 15772475619) (lf 1153057307581481030) (lf 15772475619) (lf 15772475619)) (node (lf 115457138711701987074490430) (lf 6051252713483388846100) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 2483200005) (lf 3195163) (lf 8781442902787499622436) (lf 2483200005)) (node (lf 1417261) (lf 1026927929101942830) (lf 1417261) (lf 1417261)) (node (lf 7315497029) (lf 9298023798844391161900) (lf 7315497029) (lf 7315497029)) (node (lf 136904835899561) (lf 130852622024736) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7822230220957683957892) (lf 3244381) (lf 1062977062656868432) (lf 7822230220957683957892)) (node (lf 105564995944616) (lf 1135012668542779456) (lf 105564995944616) (lf 105564995944616)) (node (lf 118211661586583) (lf 9298113886230101524552) (lf 118211661586583) (lf 118211661586583)) (node (lf 8657903697) (lf 1062927584632881164) (lf 8657903697) (lf 8657903697))) (node (node (lf 1302559) (lf 864774700667502616) (lf 1302559) (lf 1302559)) (node (lf 4228341787) (lf 1135033559263707238) (lf 4228341787) (lf 4228341787)) (node (lf 1826911) (lf 17181892736) (lf 1826911) (lf 1826911)) (node (lf 16712114409) (lf 1153051255569743884) (lf 16712114409) (lf 16712114409))) (node (node (lf 88255274378863047984037892) (lf 1008913529518686238) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231119024) (lf 7896107269240841109532) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130307766132963) (lf 1153057310131617900) (lf 130307766132963) (lf 130307766132963)) (node (lf 8658083965) (lf 8781532965983954173972) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 1171595) (lf 3162411) (lf 891809488611885104) (lf 1171595)) (node (lf 3020201997) (lf 954870335466537012) (lf 3020201997) (lf 3020201997)) (node (lf 663629) (lf 9372062976718496792620) (lf 663629) (lf 663629)) (node (lf 15906726115) (lf 122057602613296) (lf 15906726115) (lf 15906726115))) (node (node (lf 7895918115861830975622) (lf 3408231) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 828761849185206420) (lf 1135017070347386952) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16711852233) (lf 9372081032898448162936) (lf 16711852233) (lf 16711852233)) (node (lf 2007219) (lf 120952453283852) (lf 2007219) (lf 2007219))) (node (node (lf 999903581552427150) (lf 1143997877564981272) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8389091373) (lf 8264852999531353325596) (lf 8389091373) (lf 8389091373)) (node (lf 1144037465621479582) (lf 135805524606988) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 16980599003) (lf 6493992582353198022670) (lf 16980599003) (lf 16980599003))) (node (node (lf 125906229502117) (lf 878304193193394216) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 9150593952646429409308) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074085041039229124) (lf 81373390077966) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 8658034753) (lf 999887084514967578) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 5436219407) (lf 3277117) (lf 1071964470836330564) (lf 5436219407)) (node (lf 105015240155279) (lf 878307492936286266) (lf 105015240155279) (lf 105015240155279)) (node (lf 64327672045637) (lf 9150593965840568942644) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135037413930598572) (lf 127556637229126) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10404224882845128286226) (lf 3473779) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1564851) (lf 1144030866671910996) (lf 1564851) (lf 1564851)) (node (lf 8255152219) (lf 417818) (lf 8255152219) (lf 8255152219)) (node (lf 8389566565) (lf 1062939679260966924) (lf 8389566565) (lf 8389566565))) (node (node (lf 4362346521) (lf 900805696709787676) (lf 4362346521) (lf 4362346521)) (node (lf 1564735) (lf 6641602571436743295004) (lf 1564735) (lf 1564735)) (node (lf 12987084341976316379168) (lf 891811143516471332) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 141304224768221) (lf 8560181040999756775438) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 15503532199) (lf 1116999921246863400) (lf 15503532199) (lf 15503532199)) (node (lf 963880284776317062) (lf 9371783745845017919518) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 131407143526599) (lf 90169885884436) (lf 131407143526599) (lf 131407143526599)) (node (lf 1157564759124213952) (lf 127550328799258) (lf 1157564759124213952) (lf 1157564759124213952)))))) (node (node (node (node (node (lf 548869) (lf 3293443) (lf 1153042459476590618) (lf 548869)) (node (lf 15503515783) (lf 810742500255236140) (lf 15503515783) (lf 15503515783)) (node (lf 44535120453701) (lf 9371954882630858309662) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 120956211920916) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1812111379) (lf 3522881) (lf 9445723865418042146884) (lf 1812111379)) (node (lf 855780697969049742) (lf 963872584167505978) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832804051) (lf 9371810782835944980538) (lf 14832804051) (lf 14832804051)) (node (lf 8523735143) (lf 14898937936) (lf 8523735143) (lf 8523735143))) (node (node (lf 1286173) (lf 3424633) (lf 1286173) (lf 1286173)) (node (lf 2023615) (lf 1035945571368353878) (lf 2023615) (lf 2023615)) (node (lf 14832853203) (lf 10738393120) (lf 14832853203) (lf 14832853203)) (node (lf 7852433461) (lf 96762392346636) (lf 7852433461) (lf 7852433461))) (node (node (lf 106113677910173) (lf 963877533110681628) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228341807) (lf 8264916049926136627228) (lf 4228341807) (lf 4228341807)) (node (lf 15101321377) (lf 882803945067020336) (lf 15101321377) (lf 15101321377)) (node (lf 139104664527069) (lf 1071934784022380558) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1204363) (lf 3326223) (lf 1062937480238071840) (lf 1204363)) (node (lf 828759099802173604) (lf 878300895061114926) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1794243) (lf 9150611973642008690728) (lf 1794243) (lf 1794243)) (node (lf 8121032777) (lf 15972810778) (lf 8121032777) (lf 8121032777))) (node (node (lf 117108525670547) (lf 3293515) (lf 8781713137456840015942) (lf 117108525670547)) (node (lf 401449) (lf 954870336271843392) (lf 401449) (lf 401449)) (node (lf 9003002017000365523092) (lf 8486403099391829803072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7449944145) (lf 140753058660456) (lf 7449944145) (lf 7449944145))) (node (node (lf 6241394717) (lf 702645114081869848) (lf 6241394717) (lf 6241394717)) (node (lf 12416622761) (lf 1144037463741677664) (lf 12416622761) (lf 12416622761)) (node (lf 139103053766869) (lf 16577691740) (lf 139103053766869) (lf 139103053766869)) (node (lf 2089207) (lf 129749620490252) (lf 2089207) (lf 2089207))) (node (node (lf 303139) (lf 878297595452440606) (lf 303139) (lf 303139)) (node (lf 8657575969) (lf 7822257242551085383708) (lf 8657575969) (lf 8657575969)) (node (lf 57731139264549) (lf 129754385449040) (lf 57731139264549) (lf 57731139264549)) (node (lf 141304358887615) (lf 8781370836397368541204) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13221798021) (lf 3178789) (lf 990882084149657636) (lf 13221798021)) (node (lf 3020201997) (lf 1135002772938129454) (lf 3020201997) (lf 3020201997)) (node (lf 5436465223) (lf 8412616112101741101100) (lf 5436465223) (lf 5436465223)) (node (lf 1049465172316979368) (lf 11006509092) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5838659603) (lf 3277151) (lf 1153052355081388112) (lf 5838659603)) (node (lf 417811) (lf 954873085252239432) (lf 417811) (lf 417811)) (node (lf 16711868629) (lf 8486511190180933402696) (lf 16711868629) (lf 16711868629)) (node (lf 13577299093589848621104) (lf 81369229328396) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 88521357582479) (lf 954870333587488792) (lf 88521357582479) (lf 88521357582479)) (node (lf 137451705688242) (lf 1135043458626453624) (lf 137451705688242) (lf 137451705688242)) (node (lf 105785658228184424664186958) (lf 98417296834572) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17249018041) (lf 666610815545278478) (lf 17249018041) (lf 17249018041))) (node (node (lf 125905424130211) (lf 1116979578335592478) (lf 125905424130211) (lf 125905424130211)) (node (lf 1597507) (lf 9298059818845317169180) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 11006148620) (lf 125909316706469) (lf 125909316706469)) (node (lf 70927023808577) (lf 1153002877057892372) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 9961593105864873598982) (lf 3326251) (lf 1062946276331094064) (lf 9961593105864873598982)) (node (lf 129754184655012) (lf 1026919680415924276) (lf 129754184655012) (lf 129754184655012)) (node (lf 1728595) (lf 8264979113515059462196) (lf 1728595) (lf 1728595)) (node (lf 1941613) (lf 108864805060676) (lf 1941613) (lf 1941613))) (node (node (lf 1261038684137005078) (lf 3309933) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 466983) (lf 1008922874092453972) (lf 466983) (lf 466983)) (node (lf 16711950489) (lf 135805658841139) (lf 16711950489) (lf 16711950489)) (node (lf 2056403) (lf 882793492458504204) (lf 2056403) (lf 2056403))) (node (node (lf 53328528793629) (lf 878294296783290396) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362444829) (lf 6346436651858344083484) (lf 4362444829) (lf 4362444829)) (node (lf 70925010329693) (lf 1153057303823384590) (lf 70925010329693) (lf 70925010329693)) (node (lf 16846250171) (lf 7305703364793423233038) (lf 16846250171) (lf 16846250171))) (node (node (lf 8412490009117514285188) (lf 954855489308098600) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670170696942895236) (lf 9298185919634883772444) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 107761669537806) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304359002305) (lf 90165322481690) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 738678305187987488) (lf 548883)) (node (lf 10920724719606218145828) (lf 900827139401121836) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 13490512069) (lf 8486276985408123666472) (lf 13490512069) (lf 13490512069)) (node (lf 66527500755045) (lf 130851816718356) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161191059) (lf 3227973) (lf 9445795923012080205892) (lf 14161191059)) (node (lf 8781505959783715618958) (lf 1026922978950807610) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510330785941) (lf 9371846811632964010042) (lf 121510330785941) (lf 121510330785941)) (node (lf 140203773485231) (lf 17180917840) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 51129505521691) (lf 3539321) (lf 51129505521691) (lf 51129505521691)) (node (lf 9076653869361316282518) (lf 1135024766928781398) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1126021967399051474) (lf 11811577904) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 16712114357) (lf 107757508788236) (lf 16712114357) (lf 16712114357))) (node (node (lf 123708011454623) (lf 1026927927893983260) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575611) (lf 7379481341585722294300) (lf 12953575611) (lf 12953575611)) (node (lf 141302345474209) (lf 107764152664132) (lf 141302345474209) (lf 141302345474209)) (node (lf 1153060609606910172) (lf 8781695092272004923406) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1597587) (lf 3375385) (lf 9445723845626832846880) (lf 1597587)) (node (lf 1044936280432255140) (lf 900827139535339566) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1925259) (lf 7379508371979579588652) (lf 1925259) (lf 1925259)) (node (lf 136904835916005) (lf 107762877497376) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 99516071190661) (lf 3539285) (lf 1062970465587003472) (lf 99516071190661)) (node (lf 106114751783081) (lf 1008913531800387648) (lf 106114751783081) (lf 106114751783081)) (node (lf 12618104419007622332438) (lf 9298276011418640646208) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7449747505) (lf 666610811518697484) (lf 7449747505) (lf 7449747505))) (node (node (lf 6241361933) (lf 878294296514854936) (lf 6241361933) (lf 6241361933)) (node (lf 12953526425) (lf 1117018065000661092) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218653) (lf 16577790056) (lf 139103322218653) (lf 139103322218653)) (node (lf 13872528070710259515496) (lf 1044956066809085964) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1351717) (lf 864777999202385950) (lf 1351717) (lf 1351717)) (node (lf 141300197744817) (lf 9297996768450533867548) (lf 141300197744817) (lf 141300197744817)) (node (lf 64328477483045) (lf 140749501890640) (lf 64328477483045) (lf 64328477483045)) (node (lf 9445881521099734106334) (lf 8560027921910960783380) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4764917767) (lf 3326245) (lf 8560280132286187012132) (lf 4764917767)) (node (lf 7315234829) (lf 837768496066019380) (lf 7315234829) (lf 7315234829)) (node (lf 6375989319) (lf 8265105209906579554348) (lf 6375989319) (lf 6375989319)) (node (lf 7449976939) (lf 129753378816036) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268893319) (lf 3490145) (lf 9445795936206219739228) (lf 10268893319)) (node (lf 1466515) (lf 1026930675532202056) (lf 1466515) (lf 1466515)) (node (lf 15101255833) (lf 9371972920119112007752) (lf 15101255833) (lf 15101255833)) (node (lf 958563) (lf 1071938082556772364) (lf 958563) (lf 958563))) (node (node (lf 122608365609119) (lf 1026904287253135384) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362559533) (lf 1144052856904466556) (lf 4362559533) (lf 4362559533)) (node (lf 140202833862871) (lf 108863664209932) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523849851) (lf 882783596853805070) (lf 8523849851) (lf 8523849851))) (node (node (lf 99517413531813) (lf 1144001176099864606) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 9150539909450900865052) (lf 1630403) (lf 1630403)) (node (lf 134705812644037) (lf 655372) (lf 134705812644037) (lf 134705812644037)) (node (lf 8658067577) (lf 9445723839029763080212) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 95668115988618) (lf 3375413) (lf 8191246189211708604484) (lf 95668115988618)) (node (lf 1433647) (lf 1116991672963498036) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 8265006135112823734324) (lf 14698602707) (lf 14698602707)) (node (lf 110016824868412175078228012) (lf 127556503011396) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10805780631) (lf 3441009) (lf 10805780631) (lf 10805780631)) (node (lf 319511) (lf 1035944471856726100) (lf 319511) (lf 319511)) (node (lf 1117015867253227672) (lf 974860) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1728691) (lf 999887084514967564) (lf 1728691) (lf 1728691))) (node (node (lf 4362346527) (lf 878297595318222876) (lf 4362346527) (lf 4362346527)) (node (lf 8389042221) (lf 7822176177757792567324) (lf 8389042221) (lf 8389042221)) (node (lf 70925010329633) (lf 135805658841114) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889607261) (lf 8707655914397899292686) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 1368103) (lf 1008898684836642856) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848834) (lf 9298275991627431346204) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108203214755541699262988326) (lf 122055320911886) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304224751841) (lf 999906875724562458) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1138821) (lf 3195149) (lf 8117450185926272122912) (lf 1138821)) (node (lf 10920940896786848227364) (lf 1026915282369413164) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 127556839325892) (lf 9150422822457658785832) (lf 127556839325892) (lf 127556839325892)) (node (lf 7047274537) (lf 11811553306) (lf 7047274537) (lf 7047274537))) (node (node (lf 46731190542357) (lf 3162439) (lf 1071965570347958342) (lf 46731190542357)) (node (lf 3288719401) (lf 1116999922454822970) (lf 3288719401) (lf 3288719401)) (node (lf 14832803989) (lf 9371954898024021098554) (lf 14832803989) (lf 14832803989)) (node (lf 139654017663150) (lf 130856648556636) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1946378253) (lf 3416479) (lf 1946378253) (lf 1946378253)) (node (lf 8120639541) (lf 1026943873429831776) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057693) (lf 16577495108) (lf 68725987057693) (lf 68725987057693)) (node (lf 16443547861) (lf 1153029265336860684) (lf 16443547861) (lf 16443547861))) (node (node (lf 123708011454617) (lf 1116999920441557020) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819325103) (lf 9297942725255005323292) (lf 12819325103) (lf 12819325103)) (node (lf 7181475939) (lf 1112518863486812228) (lf 7181475939) (lf 7181475939)) (node (lf 70927023726687) (lf 81369229377556) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1409392645) (lf 3490073) (lf 792723699739787300) (lf 1409392645)) (node (lf 1342130966160048162) (lf 1008901983371526190) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 7315529805) (lf 8264979109117012951084) (lf 7315529805) (lf 7315529805)) (node (lf 136904835915945) (lf 122056528871456) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7822122132367603810436) (lf 3473751) (lf 1062971565098647632) (lf 7822122132367603810436)) (node (lf 97318457409704) (lf 1035935129564659776) (lf 97318457409704) (lf 97318457409704)) (node (lf 14967038103) (lf 8412670170690432434248) (lf 14967038103) (lf 14967038103)) (node (lf 8657936465) (lf 78070694395916) (lf 8657936465) (lf 8657936465))) (node (node (lf 14765260957) (lf 878300893584719896) (lf 14765260957) (lf 14765260957)) (node (lf 16711622809) (lf 1144039662764933220) (lf 16711622809) (lf 16711622809)) (node (lf 1135030266232520860) (lf 15973376110) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 13872528070710259417144) (lf 1153043558988234764) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 55528894308389) (lf 954870333990141982) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197695649) (lf 9298023790048298139676) (lf 141300197695649) (lf 141300197695649)) (node (lf 107598678076773038304280644) (lf 1112519965414375528) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 9408965512754617893054) (lf 8117450179329202356244) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355901063) (lf 3457321) (lf 8560172052492199690288) (lf 13355901063)) (node (lf 3288702989) (lf 900818890849321012) (lf 3288702989) (lf 3288702989)) (node (lf 6375989263) (lf 8486529189186280128556) (lf 6375989263) (lf 6375989263)) (node (lf 876643) (lf 108863462883376) (lf 876643) (lf 876643))) (node (node (lf 10671546503) (lf 3391845) (lf 10671546503) (lf 10671546503)) (node (lf 93091568007182266614972436) (lf 1117002668079775816) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101239497) (lf 9372063005305799114848) (lf 15101239497) (lf 15101239497)) (node (lf 2056437) (lf 107756703137804) (lf 2056437) (lf 2056437))) (node (node (lf 999887088878010510) (lf 1116999920173121560) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 3959857181) (lf 6862900449926877265948) (lf 3959857181) (lf 3959857181)) (node (lf 140202699579551) (lf 135804584968204) (lf 140202699579551) (lf 140202699579551)) (node (lf 8523833403) (lf 720654011073822734) (lf 8523833403) (lf 8523833403))) (node (node (lf 125906229469349) (lf 810740301231980584) (lf 125906229469349) (lf 125906229469349)) (node (lf 55531042054213) (lf 9150548916650155622428) (lf 55531042054213) (lf 55531042054213)) (node (lf 134706081079461) (lf 15838576652) (lf 134706081079461) (lf 134706081079461)) (node (lf 8658067521) (lf 891800691847462938) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 5435940877) (lf 3424567) (lf 999906875724660804) (lf 5435940877)) (node (lf 91277957943850287122137102) (lf 1144013270727770164) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1744981) (lf 8412616116499787612212) (lf 1744981) (lf 1744981)) (node (lf 138554371817700) (lf 13288210502) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 12416458905) (lf 3359091) (lf 12416458905) (lf 12416458905)) (node (lf 1515687) (lf 1135023663659057236) (lf 1515687) (lf 1515687)) (node (lf 1794139) (lf 9530433550) (lf 1794139) (lf 1794139)) (node (lf 8121131109) (lf 882795691481792524) (lf 8121131109) (lf 8121131109))) (node (node (lf 4362346525) (lf 878304192388087836) (lf 4362346525) (lf 4362346525)) (node (lf 11658900736126495326236) (lf 9150341751067296202780) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 70925010214945) (lf 135800424103968) (lf 70925010214945) (lf 70925010214945)) (node (lf 8389501021) (lf 8707745986390446866446) (lf 8389501021) (lf 8389501021))) (node (node (lf 11342766243) (lf 1035920282600914984) (lf 11342766243) (lf 11342766243)) (node (lf 127007083520135) (lf 7895981169550786134046) (lf 127007083520135) (lf 127007083520135)) (node (lf 131407277777095) (lf 140747018862606) (lf 131407277777095) (lf 131407277777095)) (node (lf 1157564759124410592) (lf 1044943972181000218) (lf 1157564759124410592) (lf 1157564759124410592))))) (node (node (node (node (lf 1138823) (lf 3326221) (lf 8560181050895361425440) (lf 1138823)) (node (lf 101716705222821) (lf 1135001673426501676) (lf 101716705222821) (lf 101716705222821)) (node (lf 745539) (lf 8412616109902717845544) (lf 745539) (lf 745539)) (node (lf 7047258185) (lf 14764703770) (lf 7047258185) (lf 7047258185))) (node (node (lf 83418980732527781374738436) (lf 3162443) (lf 8707863110767084290118) (lf 83418980732527781374738436)) (node (lf 3288703017) (lf 1144021520219095098) (lf 3288703017) (lf 3288703017)) (node (lf 134705007206597) (lf 9372080998813587701818) (lf 134705007206597) (lf 134705007206597)) (node (lf 8657952877) (lf 130856782774366) (lf 8657952877) (lf 8657952877))) (node (node (lf 2214830101) (lf 3441023) (lf 2214830101) (lf 2214830101)) (node (lf 3825541145) (lf 1117015865977405536) (lf 3825541145) (lf 3825541145)) (node (lf 105181121531399715726917660) (lf 1466448) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1040503) (lf 1153030364848504844) (lf 1040503) (lf 1040503))) (node (node (lf 1008911880453079196) (lf 1144021518205829148) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 17114325167) (lf 8264952078723155656732) (lf 17114325167) (lf 17114325167)) (node (lf 15504007331) (lf 120958292295760) (lf 15504007331) (lf 15504007331)) (node (lf 141304358985967) (lf 7231844334202947633172) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 4630683653) (lf 3244315) (lf 882795692287361060) (lf 4630683653)) (node (lf 3288703013) (lf 1035923581135798318) (lf 3288703013) (lf 3288703013)) (node (lf 5167947789) (lf 9371810775139363586092) (lf 5167947789) (lf 5167947789)) (node (lf 128108474212521) (lf 140748226822176) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7822230220957885309060) (lf 3277149) (lf 1071984262045827152) (lf 7822230220957885309060)) (node (lf 1466419) (lf 1135014321366990912) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 8265105225299742343240) (lf 122609976533143) (lf 122609976533143)) (node (lf 8657903665) (lf 81365605449740) (lf 8657903665) (lf 8657903665))) (node (node (lf 18144022454287) (lf 878307490654584856) (lf 18144022454287) (lf 18144022454287)) (node (lf 483355) (lf 1135033563021803622) (lf 483355) (lf 483355)) (node (lf 69825498701911) (lf 135799215603724) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905641238713) (lf 1153052355081388044) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88255274414894044026257412) (lf 1026907585788018718) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231119008) (lf 8265042150715703230492) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 128108474425541) (lf 9529573388) (lf 128108474425541) (lf 128108474425541)) (node (lf 70927023841377) (lf 8781541973183208931348) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 3020136461) (lf 3195179) (lf 8191246178216592326704) (lf 3020136461)) (node (lf 59926403915789) (lf 963869285632622644) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223433) (lf 9150593962542034059310) (lf 6510223433) (lf 6510223433)) (node (lf 16846266603) (lf 127555160834096) (lf 16846266603) (lf 16846266603))) (node (node (lf 1253401) (lf 3424615) (lf 1253401) (lf 1253401)) (node (lf 1098979476296319140) (lf 1144024265844047944) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14295834777) (lf 2023475) (lf 14295834777) (lf 14295834777)) (node (lf 2056439) (lf 122052099129356) (lf 2056439) (lf 2056439))) (node (node (lf 1318945) (lf 1144021517937393688) (lf 1318945) (lf 1318945)) (node (lf 8389091357) (lf 8412426952121298173980) (lf 8389091357) (lf 8389091357)) (node (lf 1144037465621446814) (lf 135805658841100) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 16980598971) (lf 7231862345302922264590) (lf 16980598971) (lf 16980598971))) (node (node (lf 125905692565637) (lf 864783496760524840) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377215173) (lf 9298167905236374257692) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041039229092) (lf 9529671694) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70926620958785) (lf 1044923081459761178) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 3288604685) (lf 3309885) (lf 1153029265336959044) (lf 3288604685)) (node (lf 131404458762415) (lf 900822189384204346) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132995510293) (lf 9298167918430513791028) (lf 51132995510293) (lf 51132995510293)) (node (lf 138554371768492) (lf 129755660517446) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 10404368998033204142098) (lf 3539315) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1466535) (lf 1008923973604081750) (lf 1466535) (lf 1466535)) (node (lf 6241869851) (lf 1466394) (lf 6241869851) (lf 6241869851)) (node (lf 8389566549) (lf 1071946878649925644) (lf 8389566549) (lf 8389566549))) (node (node (lf 6509830169) (lf 900827138327379996) (lf 6509830169) (lf 6509830169)) (node (lf 4362592315) (lf 6862963500321660567580) (lf 4362592315) (lf 4362592315)) (node (lf 15101321437) (lf 98417297195044) (lf 15101321437) (lf 15101321437)) (node (lf 139105067180253) (lf 9445624756539425865742) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 11745419427) (lf 1134999474403246120) (lf 11745419427) (lf 11745419427)) (node (lf 1035937878814244998) (lf 8265042151815214858270) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407143297191) (lf 96766955749396) (lf 131407143297191) (lf 131407143297191)) (node (lf 1157564758855778496) (lf 140746078945306) (lf 1157564758855778496) (lf 1157564758855778496)))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 1153043558988234778) (lf 155655)) (node (lf 8486285992611741450374) (lf 878300894926897196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259987013) (lf 9372080983420424912926) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870067985174806694) (lf 122055723565076) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812127763) (lf 3547567) (lf 8560289157077627813956) (lf 1812127763)) (node (lf 1071961176731410598) (lf 963877535123947578) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295916741) (lf 8265042167208377647162) (lf 14295916741) (lf 14295916741)) (node (lf 7449927727) (lf 15570108496) (lf 7449927727) (lf 7449927727))) (node (node (lf 18143888236565) (lf 3449251) (lf 18143888236565) (lf 18143888236565)) (node (lf 1368215) (lf 1117010364661170262) (lf 1368215) (lf 1368215)) (node (lf 16846135515) (lf 16577200160) (lf 16846135515) (lf 16846135515)) (node (lf 16980582645) (lf 990888681219162124) (lf 16980582645) (lf 16980582645))) (node (node (lf 123705863954589) (lf 1008892087766876188) (lf 123705863954589) (lf 123705863954589)) (node (lf 4228341791) (lf 8412490002516081475612) (lf 4228341791) (lf 4228341791)) (node (lf 141302345490593) (lf 1112496871911751728) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445872513900345131228) (lf 1152999578523009038) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335435) (lf 3522835) (lf 1153009474127659040) (lf 1335435)) (node (lf 1044931881915957412) (lf 864786795295408174) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1925315) (lf 9150620980841263448104) (lf 1925315) (lf 1925315)) (node (lf 8121032745) (lf 17180917786) (lf 8121032745) (lf 8121032745))) (node (node (lf 117110136283283) (lf 3342667) (lf 9445795924111591833670) (lf 117110136283283)) (node (lf 532529) (lf 963875882702389312) (lf 532529) (lf 532529)) (node (lf 1761367) (lf 9150593972437638709312) (lf 1761367) (lf 1761367)) (node (lf 7449944113) (lf 130857722298476) (lf 7449944113) (lf 7449944113))) (node (node (lf 1946329101) (lf 878287699444989976) (lf 1946329101) (lf 1946329101)) (node (lf 12416622745) (lf 1035953267949748324) (lf 12416622745) (lf 12416622745)) (node (lf 139103053766813) (lf 14899634270) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023655) (lf 130849266335756) (lf 2023655) (lf 2023655))) (node (node (lf 11208532131) (lf 810734803673841694) (lf 11208532131) (lf 11208532131)) (node (lf 70922862469153) (lf 8264979100320919928860) (lf 70922862469153) (lf 70922862469153)) (node (lf 55531981545509) (lf 135805524607056) (lf 55531981545509) (lf 55531981545509)) (node (lf 141304358756543) (lf 7231862348601457147924) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 107763146588293) (lf 3195173) (lf 999889283538616356) (lf 107763146588293)) (node (lf 7315234853) (lf 1135014320159031342) (lf 7315234853) (lf 7315234853)) (node (lf 6376005711) (lf 8486403088396713525292) (lf 6376005711) (lf 6376005711)) (node (lf 1117020816129196200) (lf 120957285662756) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 5838725143) (lf 3318163) (lf 8781650099156684619868) (lf 5838725143)) (node (lf 1482931) (lf 963880280748900424) (lf 1482931) (lf 1482931)) (node (lf 14430150809) (lf 9371954905720602493000) (lf 14430150809) (lf 14430150809)) (node (lf 13577380159482652917808) (lf 990873288056143884) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 122606352326807) (lf 963853892469833752) (lf 122606352326807) (lf 122606352326807)) (node (lf 16778748082) (lf 1144050654123114616) (lf 16778748082) (lf 16778748082)) (node (lf 105784551419033653416149022) (lf 135801497583628) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16712016057) (lf 8117234003248553295886) (lf 16712016057) (lf 16712016057))) (node (node (lf 99517413499043) (lf 1116999920575774750) (lf 99517413499043) (lf 99517413499043)) (node (lf 565315) (lf 9371846795140289593372) (lf 565315) (lf 565315)) (node (lf 134706081112293) (lf 11811553292) (lf 134706081112293) (lf 134706081112293)) (node (lf 8658083937) (lf 8191345242015231868948) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 96217938911367) (lf 3359023) (lf 1071953475720052784) (lf 96217938911367)) (node (lf 15839133869) (lf 1026927929504596020) (lf 15839133869) (lf 15839133869)) (node (lf 5839167571) (lf 8486340042399976734772) (lf 5839167571) (lf 5839167571)) (node (lf 8389501029) (lf 13153992772) (lf 8389501029) (lf 8389501029))) (node (node (lf 1261038684137005076) (lf 3342701) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 466967) (lf 1008922877850550356) (lf 466967) (lf 466967)) (node (lf 16711753881) (lf 140754065293363) (lf 16711753881) (lf 16711753881)) (node (lf 2056371) (lf 891800691847462924) (lf 2056371) (lf 2056371))) (node (node (lf 2214846489) (lf 774704907143184412) (lf 2214846489) (lf 2214846489)) (node (lf 8389140525) (lf 6862945485923151052828) (lf 8389140525) (lf 8389140525)) (node (lf 53332690051105) (lf 12013142042) (lf 53332690051105) (lf 53332690051105)) (node (lf 16846119099) (lf 792711605111881742) (lf 16846119099) (lf 16846119099))) (node (node (lf 8412526037914533249156) (lf 954870334661230632) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026937276495052932) (lf 9371972895929856196636) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 108861181181966) (lf 1892455) (lf 1892455)) (node (lf 141304358969569) (lf 96762392346650) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 792721500716531744) (lf 548899)) (node (lf 89464347826477860678582308) (lf 954870334929666092) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 128106595147973) (lf 9150359772062875484200) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731273498665) (lf 140747421515796) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 945853788350218387) (lf 3260741) (lf 999907975236288582) (lf 945853788350218387)) (node (lf 1071961176664227982) (lf 1026927929907249210) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 117112149942421) (lf 8486511182484352008250) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203773452463) (lf 122060555403356) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 15944730714125) (lf 3187075) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362543157) (lf 1144031962425442390) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 12013928496) (lf 1810525) (lf 1810525)) (node (lf 16980549861) (lf 990899676335603724) (lf 16980549861) (lf 16980549861))) (node (node (lf 106113677893785) (lf 1035913685531148316) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575599) (lf 7822203199355556839452) (lf 12953575599) (lf 12953575599)) (node (lf 17248821409) (lf 135802840023108) (lf 17248821409) (lf 17248821409)) (node (lf 1139548161054703836) (lf 720657306387431444) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1597603) (lf 3408153) (lf 8781650066171335786528) (lf 1597603)) (node (lf 3959808045) (lf 954858787842981934) (lf 3959808045) (lf 3959808045)) (node (lf 128657491771530) (lf 9297969755648862617644) (lf 128657491771530) (lf 128657491771530)) (node (lf 128108608659657) (lf 108862389141536) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 117110136316053) (lf 3359063) (lf 1071977664975962192) (lf 117110136316053)) (node (lf 106114751766697) (lf 1026926277485690944) (lf 106114751766697) (lf 106114751766697)) (node (lf 14967038163) (lf 9372062987713613070400) (lf 14967038163) (lf 14967038163)) (node (lf 8657936489) (lf 78067070517260) (lf 8657936489) (lf 8657936489))) (node (node (lf 121506840682645) (lf 878296495538143256) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711688377) (lf 1135032459752079460) (lf 16711688377) (lf 16711688377)) (node (lf 139103053717661) (lf 15839158380) (lf 139103053717661) (lf 139103053717661)) (node (lf 113643749955258445950943288) (lf 1153042459476590604) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 29140078370853) (lf 878307491057238046) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744801) (lf 9371783744745506291740) (lf 141300197744801) (lf 141300197744801)) (node (lf 57731139018789) (lf 140754065293392) (lf 57731139018789) (lf 57731139018789)) (node (lf 9445881521099734106302) (lf 7231916391796985692180) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 10134610055) (lf 3375401) (lf 9445777891021384646692) (lf 10134610055)) (node (lf 3288703013) (lf 878304193998700596) (lf 3288703013) (lf 3288703013)) (node (lf 7449731143) (lf 9371909854331165917228) (lf 7449731143) (lf 7449731143)) (node (lf 893035) (lf 130852890460196) (lf 893035) (lf 893035))) (node (node (lf 14429659287) (lf 3514795) (lf 8781713156148537688168) (lf 14429659287)) (node (lf 1482805) (lf 1026930679290298440) (lf 1482805) (lf 1482805)) (node (lf 16711868617) (lf 9150620998433449492552) (lf 16711868617) (lf 16711868617)) (node (lf 1007715) (lf 1153002877057400844) (lf 1007715) (lf 1007715))) (node (node (lf 122606218043535) (lf 1035911486507892760) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362559517) (lf 6346382606463792283672) (lf 4362559517) (lf 4362559517)) (node (lf 140202833862815) (lf 12013142028) (lf 140202833862815) (lf 140202833862815)) (node (lf 8389615723) (lf 78070694494222) (lf 8389615723) (lf 8389615723))) (node (node (lf 95119098552453) (lf 1144021518340046878) (lf 95119098552453) (lf 95119098552453)) (node (lf 1728707) (lf 9298113862040845713436) (lf 1728707) (lf 1728707)) (node (lf 134705812644005) (lf 14764703756) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926889590881) (lf 8781650059574266019860) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 783713206178758790) (lf 3391797) (lf 8560181070686570725444) (lf 783713206178758790)) (node (lf 3288719375) (lf 1116999922052169780) (lf 3288719375) (lf 3288719375)) (node (lf 14430134419) (lf 9298023803242437673012) (lf 14430134419) (lf 14430134419)) (node (lf 139104127639781) (lf 129755526299716) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 101715631349909) (lf 3457393) (lf 101715631349909) (lf 101715631349909)) (node (lf 93696104730989123072213014) (lf 1035944475614822484) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1117010369560772760) (lf 2023436) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 9224480056518695862450) (lf 1044923081459761164) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6509830175) (lf 810733704162213916) (lf 6509830175) (lf 6509830175)) (node (lf 8389042205) (lf 8264898035527627112476) (lf 8389042205) (lf 8389042205)) (node (lf 70925010313297) (lf 1112485875721568288) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889492573) (lf 882783597659455502) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 3154452519) (lf 1008913530189774888) (lf 3154452519) (lf 3154452519)) (node (lf 98530627489893313900199942) (lf 9372062967922403770396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118569510) (lf 127552879132686) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 141304224751809) (lf 1044942872669356058) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 8191237162221244547104) (lf 1204357)) (node (lf 97318121824421) (lf 1026927928967725100) (lf 97318121824421) (lf 97318121824421)) (node (lf 876621) (lf 7379562412976084877352) (lf 876621) (lf 876621)) (node (lf 66527500754985) (lf 13153894426) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 46732801155093) (lf 3211591) (lf 1153030364848586822) (lf 46732801155093)) (node (lf 3288719401) (lf 1135009370007896122) (lf 3288719401) (lf 3288719401)) (node (lf 16443416773) (lf 8486529196882861523002) (lf 16443416773) (lf 16443416773)) (node (lf 139654017630382) (lf 140752253354076) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 51129237069837) (lf 3359103) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362543145) (lf 1035951068926492768) (lf 4362543145) (lf 4362543145)) (node (lf 68725718556701) (lf 13289021510) (lf 68725718556701) (lf 68725718556701)) (node (lf 16443547829) (lf 108857020432396) (lf 16443547829) (lf 16443547829))) (node (node (lf 864779649745649816) (lf 1134992877333479452) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12819325087) (lf 6862999529118679597084) (lf 12819325087) (lf 12819325087)) (node (lf 15504023779) (lf 1112519962998456388) (lf 15504023779) (lf 15504023779)) (node (lf 115457138711704186634747966) (lf 990873288056193044) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 2483134469) (lf 3522841) (lf 8117360116132747804708) (lf 2483134469)) (node (lf 1342130966965370924) (lf 1008913530592428078) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5436448781) (lf 9297996777246626889772) (lf 5436448781) (lf 5436448781)) (node (lf 128108608430249) (lf 127554087092256) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7822230220957885309074) (lf 3490135) (lf 1071978764487606352) (lf 7822230220957885309074)) (node (lf 105564995961004) (lf 1116998270033264704) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430036119) (lf 8486457146985404858440) (lf 14430036119) (lf 14430036119)) (node (lf 8657936433) (lf 999877188910170124) (lf 8657936433) (lf 8657936433))) (node (node (lf 14765236372) (lf 837753102903230488) (lf 14765236372) (lf 14765236372)) (node (lf 9150449853405299277976) (lf 1117019160754192486) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1135028616763703452) (lf 16577839214) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141303956283625) (lf 1062977062656868364) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 55528894341157) (lf 963857191004717086) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197630113) (lf 9371810766343270563868) (lf 141300197630113) (lf 141300197630113)) (node (lf 107598678076773038304280612) (lf 1153049059969204328) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 2105473) (lf 8191237155624174780436) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13356032135) (lf 3506473) (lf 8707746005082144538672) (lf 13356032135)) (node (lf 7315267629) (lf 900827139937992756) (lf 7315267629) (lf 7315267629)) (node (lf 7449731087) (lf 9150611975841031946284) (lf 7449731087) (lf 7449731087)) (node (lf 1007723) (lf 11811815472) (lf 1007723) (lf 1007723))) (node (node (lf 14429708439) (lf 3457381) (lf 14429708439) (lf 14429708439)) (node (lf 101716973625493) (lf 1117002671837872200) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950549) (lf 9150621013826612281444) (lf 16711950549) (lf 16711950549)) (node (lf 2007267) (lf 108856348983308) (lf 2007267) (lf 2007267))) (node (node (lf 999903581619609750) (lf 1134990678310223896) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8389091381) (lf 7379409283991684235292) (lf 8389091381) (lf 8389091381)) (node (lf 1144037465621479638) (lf 127555362160652) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 17114833147) (lf 8191075022739054264334) (lf 17114833147) (lf 17114833147))) (node (node (lf 125905424130181) (lf 878300894658461736) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926090784102505085681668) (lf 9371909845535072895004) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307497435301) (lf 15972810764) (lf 130307497435301) (lf 130307497435301)) (node (lf 70926889394241) (lf 87966299193370) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 3288604687) (lf 3473719) (lf 1044942872669454404) (lf 3288604687)) (node (lf 97318524477583) (lf 1144021519816441908) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132995625029) (lf 8486403092794760036404) (lf 51132995625029) (lf 51132995625029)) (node (lf 130307833233580) (lf 120959567364166) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 828750302635278484) (lf 3391859) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515671) (lf 1135023667417153620) (lf 1515671) (lf 1515671)) (node (lf 6376104027) (lf 16577052686) (lf 6376104027) (lf 6376104027)) (node (lf 8121131093) (lf 891802890870751244) (lf 8121131093) (lf 8121131093))) (node (node (lf 6509830173) (lf 864776899690758172) (lf 6509830173) (lf 6509830173)) (node (lf 11658900732827557789724) (lf 9297915703657241051164) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 12986944728738600452128) (lf 1071944679626792992) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 114852675792889672658419804) (lf 8781532962685419290638) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11745435815) (lf 1035935127954047016) (lf 11745435815) (lf 11745435815)) (node (lf 127008023044231) (lf 8264916051025648255006) (lf 127008023044231) (lf 127008023044231)) (node (lf 131407277777063) (lf 9932324884) (lf 131407277777063) (lf 131407277777063)) (node (lf 1157564759124410560) (lf 1071965570347876378) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 1204359) (lf 3211535) (lf 990879885126402080) (lf 1204359)) (node (lf 128104984289445) (lf 1135014320024813612) (lf 128104984289445) (lf 128104984289445)) (node (lf 876611) (lf 8486403086197690269736) (lf 876611) (lf 876611)) (node (lf 7047258153) (lf 14898937882) (lf 7047258153) (lf 7047258153))) (node (node (lf 83418980840616371454885892) (lf 3195211) (lf 8781650087062056714310) (lf 83418980840616371454885892)) (node (lf 401453) (lf 900825487919087680) (lf 401453) (lf 401453)) (node (lf 121510330671253) (lf 7822320312737077985344) (lf 121510330671253) (lf 121510330671253)) (node (lf 7449976913) (lf 140752387571806) (lf 7449976913) (lf 7449976913))) (node (node (lf 51129505521685) (lf 3473791) (lf 51129505521685) (lf 51129505521685)) (node (lf 8120639529) (lf 1135030260728823904) (lf 8120639529) (lf 8120639529)) (node (lf 105181121517887267174711324) (lf 974928) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 974951) (lf 120952453726220) (lf 974951) (lf 974951))) (node (node (lf 1008911880453079192) (lf 756691608145297438) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114325151) (lf 9297969746852769595420) (lf 17114325151) (lf 17114325151)) (node (lf 8634112179769926238370) (lf 135804450734160) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358985951) (lf 720657309608706068) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 4630814725) (lf 3277083) (lf 8117450188125295378468) (lf 4630814725)) (node (lf 401453) (lf 1035935128356700206) (lf 401453) (lf 401453)) (node (lf 7315628109) (lf 7822320301741961707564) (lf 7315628109) (lf 7315628109)) (node (lf 136904835670185) (lf 96768029491236) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1237015) (lf 3342685) (lf 1153049056546455632) (lf 1237015)) (node (lf 434227) (lf 1144019867797536832) (lf 434227) (lf 434227)) (node (lf 9076798001593970114710) (lf 8412679177889687191624) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7047094321) (lf 720657306387382284) (lf 7047094321) (lf 7047094321))) (node (node (lf 52229017165851) (lf 900803497686532120) (lf 52229017165851) (lf 52229017165851)) (node (lf 1007675) (lf 1144040758518464614) (lf 1007675) (lf 1007675)) (node (lf 53332690001951) (lf 12012699660) (lf 53332690001951) (lf 53332690001951)) (node (lf 16712114361) (lf 666610811921399822) (lf 16712114361) (lf 16712114361))) (node (node (lf 88255274414894044227608580) (lf 1026927928028200990) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1153027620231053472) (lf 8412616103305648078876) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 128108474425509) (lf 9932275724) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023841345) (lf 990873288056635412) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9887797121271134789636) (lf 3244331) (lf 990888681219424304) (lf 9887797121271134789636)) (node (lf 7315234829) (lf 963877534721294388) (lf 7315234829) (lf 7315234829)) (node (lf 6510223433) (lf 9298167915131978907694) (lf 6510223433) (lf 6510223433)) (node (lf 16040943843) (lf 129754184122416) (lf 16040943843) (lf 16040943843))) (node (node (lf 1261025489527685140) (lf 3457383) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1098979476296319124) (lf 1144024269602144328) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711852185) (lf 16576544819) (lf 16711852185) (lf 16711852185)) (node (lf 2023651) (lf 127550328356876) (lf 2023651) (lf 2023651))) (node (node (lf 18144022470681) (lf 711654512359882780) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362510381) (lf 9150296715071022415900) (lf 4362510381) (lf 4362510381)) (node (lf 1144036915530088606) (lf 140754065293324) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 17114816747) (lf 738668409583337486) (lf 17114816747) (lf 17114816747))) (node (node (lf 125906229436549) (lf 878307491728326696) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276696404162) (lf 9371954881531346681884) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8707908163813707907236) (lf 87970459942926) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 8657838145) (lf 1062937480237678618) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 5436088333) (lf 3350935) (lf 8560280149878373056580) (lf 5436088333)) (node (lf 131403519221903) (lf 900827140340645946) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308438262509879364) (lf 9371954894725486215220) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1957999) (lf 130855172161606) (lf 1957999) (lf 1957999))) (node (node (lf 10404369013426501156891) (lf 3252619) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1466519) (lf 1008923977362178134) (lf 1466519) (lf 1466519)) (node (lf 8255168603) (lf 2023450) (lf 8255168603) (lf 8255168603)) (node (lf 8389566517) (lf 1153011673150554124) (lf 8389566517) (lf 8389566517))) (node (node (lf 53330676293657) (lf 954848892238331932) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592303) (lf 7084324429206577840156) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490653) (lf 135800692539428) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224719085) (lf 999877188910710798) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15503515811) (lf 1135014319756378152) (lf 15503515811) (lf 15503515811)) (node (lf 8486466154191170060422) (lf 8412616104405159706654) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394310) (lf 107762072190996) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 1157563659344150720) (lf 999920069864292378) (lf 1157563659344150720) (lf 1157563659344150720)))))))
set_option maxRecDepth 524288 in
private def p37247 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10b43498d1d22a609e41869183233b009400e84b52339467e39283930f621ebc39d87470be217dc1de919f00b646866798ceb00ea34728cfc025003a1bbc18684af233b051c06d519b8e4a2c6c27884f30c8e192456a87d30e2a11a42cb845d168634748cac7570ddd464e8bf880b23260e4c39284e709a22c6c89187d30f621d5c5a15193901645fc19683930e4a10ac8c984d309be448c3d987b10eae14c437391950bee18b418680ed230610b433a801500520f8435a91991cde2b2457283d5162546568ca919908c22b228ccc7d308ba2b628cac01d00520fec73a8e851d06159457e8b1707d62b22891c42b00b600a4013801d002a1564891818902a5464e3928029004e007400a8b1b0c8e192456a87d30b2e11745a18d1d0eae1c3c3d887af0dde17dc2579123061945fe405917f09c60654272918ba3262b528bfc80b00b645fc8c5854f232a254c4e2918302ce370c8cbc0751bbd46568bf83930e8e0ef28c9c4612305462e02d917f072605648c5919180b6254c4e281671c6a377c0a18e10a2ff0e4c3928585031a064c3d887630eae45fc8c5899306ba2a4a8c5c7250f621b9c3d9842d004a00743a384cb01b60c342fb8693231a454a8bfc025002a2d0c4ab89c9132e135c05a8af522eb02548c7480b8e4a10b42158029004a45d48bf85851016138426484d5156e11cc3ea8b430eae1ec43d682fb073a0e6434985f115261bbc520c713069629b2405d17522fe462c2c2858b0c1200a400e801514821cec26b84cb07c20fec8a9880b153e1f548bc8ad890170a440ae8725228246443ea893b15462a9c18e87210186119c072882d1066204440588af10aa12b410983eb03de2acc513868f073a1eca8c8c72500b60ae41ce91790f662c2c347914707d62cea8c7c05b1bb6381c0a18df6a31b1c941ce87b10f661b9c13c830c94831c9455b86490faa2d0c3ab870f0f621e1c1ce83990ce62904549822f1431462e2c58029003a0054271819109ca13642668ad507f6264c1f084612282462670d81171d0545fe8bb917522a645fc15c5187802a00a41f18ae51626298456483d5036a39028bfd17b0eae1cec3a3872508560e743d787b104f20aec8bc917f09a6137c2ac81830a6545fe89f917b0342067c29781470f120c343398261058e45fc3ef893b15462abc5288463036a025c7d4517f858e25245728a61012e33e28bac72522fe0e748ba917722f61d5c3d7867f0d1e461c1518609230e1f7c18b8b170e3e07c48c1821308c2213c56488110c72236486a8b12a30f2aac8c2c4632307016c7188de900e237328bad17f22a6460c3a3873b09ca132c27091750a9e461449d8a9f135a11840b38e30a30b1f548c25175873a1c943d886e722e946162be854f22f227244ab8ad902d211847185183873a1c9455b87d516861d5c3d787b10d1e15f432191818e1e45e28bfc2b922a545f672b8e55080a394a8bdd17b0fbe1f4c55d517b95561f5458f51798eae1e2a8bbcab70fbe2c6a8bac05b004a00741ce87b302b209e48b9c0db061945c67c781231d7904368b88ebf021a3b1a8b8c11702123e828b6cdf722da37e28b7c3eb1f7945b60848dbea2d7203441a51699c8a10147205167968644f454951658aaa056a8a7cb2b13f2009c00a81e5229e28628b1c2c90e4a1d8c3774a05940a06c40d78a64940b28540da8a04a2c30b1c16e42e1858e0b828afc94912ae1f5c49d515d96020f54570515b848a091c7855157a0720934779515380b6454c8ad808122ad456e02d8de322b301d46e3515780f636f28aac0751bd9454e02d8de922a337340398e56a29f06c4145514d923222ba8a5c7570f5d450e1459143048e37528a4c24d1d11451e73a914580ea379a8a1c245051545066e68dc9080a372a145cdc5049a3932144c28906020a2a89fc58b01e204bc0d0482b834e081a3c8c8e910550b6e16382da8f1b1e4436a878ca27b0b243ae8346a2770b241a045e58e221e3a2efc72703fe167430043c38bbe1b5c2f243bf87860bcc1df513985e60c041145137825e127c29951358e2a176a899c7eb07261ec2898c331045544be1d983ad061944b625983faa257238c446c8ff111944a6195822b10eb0c041dd486984ea0bbc434890710e90ff61e683fca24f2d1c58d87cb156d44961958331033d08b60fd8604844f089c17a822ca247032c0648559085600c2890c05b00d5447e10185970c01447619890e8a237243c42d511986460ef288bc51d222b2064889c8e9117944461e385b107b1443e1e3843b0b6200fc1ec48638e1e1bba403c80710c5443632c842ea21700fc1e383d9037a4426448884b918e212a883c5090ddd44161cd830ca207196433b485d9222217240fc81f10b944063298271046943fe01f820b0b5e06ea87ec32d078143ee25586d11162245447b4895921e225287cc91910e543de42d890f102543d62f48c46a1d70e7c3ab90eaa1e7098433b50f1921e20e240fc911103d43be40b884991fe2122466c8cf119943b623384aaa1d71c942a787e30f6143a639381fb0619439e1cc90e58ec60d12871c1c503ae00c2870c7250d1e437e1018606a1bb182c30f8c26a1b707ec30050d9897e033c27945b78c16164c2db4cd38c36184466950d78446086c18650d58b2617aa869c1c1039e00c2396c71b0e592d46187831916a1) (ReplayFast.packedGroup 6 0x46e42cb840d0bc2176c0f0867322f52a1600a82cf004e079c5428afd0fbe2c4a57ec1b50c3e392a542c025002a0b3c05c8aa312762abc04b81b51bf524a619782f5059e24dc253872313ea0a2c0148027003a00541fd892909ae2a1430c91b5156646e40f38afd155d46d600e802907f60bd48da51b98b2e180a8dac029002a1f7c3148b171cf63a1c30184050b2e0f8c7364a85953e1f7c56446198c320fac73d4929926e129c00e802907f6005419a832f13ea0b3c391828b004a02e427583e1150a24ec4a1893f236646d449451b7922a21ba8dad1b5231e026449291b70b1604da8dbc05b228205b48a39183081238da8dac57d0b0a04cc492809922d946ce17b82f300b6054c2c2815a950b005401483e1094e00741fd82f505e60c4415f872101862a14551919f235a0394416881110e60bbc1c1837d07022be454089b30a9e46be3b187b0a35b0bdc179805b02ba05a40a989b2a33f07c40f78aed145e181434787c915f12a16253801d00520fec1888097234e2a128c3c81110e60bba542c0c305ee0bcc390805b01c6376c6fb882d102222bc876853b0286056c4d849f9812e469a49bc28b0e4627e449b874890a7241c42948d99232236252ecaf50fae2a8a4fcc9f5051610ac38487070e161c344fc8a5914ba299453884cf0996295453085310c46144474849f9804e1c3400a870903ce1c2c38389f5051610ac01289f9099e132c26985310172461c542904d95d22b0c57ec1b50c46392a542ca85036a253459780970a223812542c9c1129a255c49f85110c4641324fcc70713ea2c2c4fc87d315f927e63848b01036a1c2c57080270e1a00540f3802509ca02e44a389c1812e37ea49bc32f126e131426b8aa70fbe2bf249bc9c1065e24dc5708aa309961f7c57249c186520cbc5288a5d09961f7c5304937865e24dc553834b150924de14589f5233e025c012801506520cd405c832f099e24dc54f86291c1124de00a801d066a133c265828b13ea24dc8cf8097004a0ca405c82f705ea0bcc391805b005246b43718603225a056c3ef918f137124de49b8025002a0ca419a80b905ee0bcc02d89f902b627028d6c2f305e20d2426591ad235e46c63e48b22a35f1f2c1a58a9aa35b0bcc1788015099e132c194873f0e4627d401387b1095e1bbc2cb81e70fbe461a8cfc335065e24ec4a384cb160b1f7c4a44937804a0054194833501720cbc17982f1233e0d2c49b8a8585e60bc454283490ec61d7458787bf161527064a789c1012e463a4fcc025002a0ca419a80b9005227e44a78b05012e133c25983e115a2469e7048dff080e38024fcc025002a0ca419a80b9065e0bcc178919f0696469c49bc4cb13f224dc8af91ab8eba0d224fcc09713f1469e17b82f305e210ac02d8a8506921d8c2ab855f0b0a054a4fcc2f305e2133c26589f9159229f43e583490ec62b728cfc335065e2a9c49d84cf012e2a7c4fcc6191c1127d614589f513f1462e17790f9105946164188907110527d68c289f513d9461639187df0fa627744fe832f22eb1c1c3a449f5803a005401484d7099613841f089e107f6232e230880b9cce1cee73a84071d0d0a2e014801d002a182414589f90e461cec40591751256232c26b84cb09c227941f089e913c20fec2308e671cea0f541f589f10c5a27d2465c9ed22a61f7c3e9817d08c60a444ee89fd07261d5c3d887af0a7619fc3c587890a1e19942bb86c5119623be47888eea2eb1c8c27284d313da1f7c3e989dd13fa453e1c98757140b448c3d8480b94021f1c4f684e113c228043e4918513b90a2e0128015051628145a387c70f922c6c55b918b12a6454c8ba8ad509aa2bc48a7919f0b0a06340c989c51016264a8cfd1830d52466a8a7d153085a1a5434882ab0c5e19dc8a7519b9c7601fc6eb518b89c606548c54a05940a466c8cec7df0f8e2afa8cdc609005200548cd82a30f922c8c27284d7099613844ad83e115f22c3c56e817b018611848d28e6703e20f5459f862d1665466e014801d002a2aac26b84cb09c20f845518aa707f62a7c2308e671cea0f541f58aaf0c5a2aca502ca0509ca139c8cc87c7230a2b228cccadd230b45d48a94a05940a454a8bfc99b14420d6454d4a05940a256c3e3894909c245d449f4a0585221cec3a387230c1245d4502917f099613845638add01861eec56c918523061aa41de842d00b60e3c1c88695145626c48c9c0631be546161488025003a05741d5858b031a46943c580db03da46a2502c7c708c6460c1d5913b140a2a6a8bfc31d0c122b243198639099e2c5c589919b15f945d62308dcd1c36460c1d5913b022a0cf44b98a9b03261f1c8cf480b816a45d2145d1532332464c8bf880b07260a2c58d913b1526281623191a2851718243a3873b0c6618e426d84cf234e1f4c8c28393085a10ac0138025003a00548ce82ab0cee079414581850ab2036c8c6428b8856009400a8533016a1e341708a1d140a0a2a8cec725085a009c00e8693040e1ecc3d7919d23531b9c18651a78522252458b8b1315fa0c748cdc1f10186466c0ae91a5863a084c072883390aa23c4419519b83e21c7c8c182130d52216486a880f11c146668c9917f10160e4c8cd91991592467e2308e1b22760cf454451998fa6467c3b1875723322a5c8d1c33d1c35467e3a383930e4a1ec43d7919f08c6)) (q (ReplayFast.packedGroup 6 0x54a564c029003a136426a84c112a62b541fd8093234d05664c9842b00b614cc2be815502c227120aac15506060562442c34908ba05dc1458a6d132622147c781151d7d2216014801d0132024c57889530922131c26e83fb15aa22140878ee71dde101c77248859fba3f4c2038fd488bb0d240bb8a6d08ba2214582813313260434049895309b22c6c56489c1938204a40898ed0959315cc7d0410d821a2b22582c45d026a0d240bb845d110a2c145368993208344f41aa8a92a07f1c948a74b05804a00545a18135016613643e98b1a910b11741a4817714da009400a8af1110a2b6409a80ba95b304cc4c9809915b22b22442c34908ba27d41458ad50c52016c311ce371bde01c46e9445d82ee0d244fa828b0c462c6c4428b0509a22b54314845d1d0d2c16442834902ee188c8bb8b0701e22c6c215818f0312264c4e28559160a14fc8204885869205dc3118b1b085622144c9903f160e45dc0c289c50ab214fc74790418ade3a1281fc34902ee188c44289931636009400a8fff207e2adc3eb8b430eae04dc3c5849b017140fe1c98b1b004a005409b913b01722a4c2618ad508be468a7ffcb1b1f8f1f1c5a34fab830a449c49bc39f126d188e536862311bf264c442ca6d06de0d548b3462383262adc1a5836322cd05de1a481771326188c09b8623069205dc4c988df058e10ac098858b0a621c4c16f832322ed188e1a481771326188c56a88df15e227d404880a912a60c74442850f025e3eac264852d160e2d0c23380c30dfa12044558809105e038a7d5c42b0a6244f4549917702d72c6c2158323077a0e4c1c88b470ab627142a0816b1f4f0cf47ed488593ea0d240bb89930c462b5446f828b026a22147d381851f553eb6389878a9f572c6c1638fab16861ef43b98b471c3a439c19e8a929f57271458d842b0e2644f43c58a930eae2d1c2ad8541067a387a7d3cb1b156e449c3eb8b4315fb1c4c8bc488582ba02a44a9831d01222bc41638029002a13240c38193160e271455b872108ce030c073882d102222bc87684ad0a860fa45a3841521ce0f9c549871706a245e45a1480f901e22120bbc3490c462b5446f8af10856009400a810502ee02d407884e3163614cc2898e1d1b9e04247194177820a0d243118ad511be2bc4215805b02ee14cc2c584e312a6025457e81151d8a3afc03c8eac95fb3e3c0908ebc82ef0d243118ad511be2bc457e81769f43046c0838eda95fb0d243118ad511be2bc402d8afd0a262c6c2718953012a376c6df8f2b80ea380a57ec3490c462b5446f8af115fa254c27184d1160a06248bb4b05960e2c6c21589c50ab214fc7e38fff021e3caa57ec0951c0905de0bb8ad98a262c6c2718953012a0436086917082ef27040bb8b1b09c6254c04a8ac9821a3e5a4e0ceeb1f42043c7ec462386920a2c4fa88df1382254c19380150052100c1f08af1058e188c595871705be03c405489930c522a167108dd3021238da4e0c40301ba13bc27989c10c5238847488773067a459a418c9071061270602d858b0afa464406b815491bf0b1c1a489f505161c6446f84d515aa270419182df092a02c44c98629140929761c68340940b38846e981171d2127e6294878a93830d2446f8719156e27043e48b4693830d2455b87d5168614a48bc48df8692237a49bc05b01ae459246fcb1b0e320b1c3e987c722ee2d0c5a383230eae0b7c24a878a8c330244070434985161c8c1a485a30c321c2c26b87491382298230cc28b069224dc4fa86190b46298439188df0e92270619787df14a1237e38387d314e121b647888de8c33168c52c84a70052007400a84e107f60f8452a861914d21db43118a648edb1c8c38491b905ea1d22311c62307aa39b22d1c7230e1a0ca43a44349926e129c39189f5051600a40138025003a005416783490e921c2438583e703ce168c27284e101720fec826876d129a27e4566476d836a40fc4e0893e8b47009c167801505161c8c1a487490e12079c38587070de227d449b85a30eda1f4c57a476d851627d449b872306921d2437887090e0e1c2c01382cf002a079c2d18a5d00520f9c36a876d0fa62cba3b6c42b0a62129c39181b5207e1db42738ad90f7a2b741c98a048edb06d418882cf004a005405c876d0fa6255a3b6c2bf0e42030c04b82d51f5621b42b288111509168e2158531005200541f38311059e0afc390802515ca2c4c58f8467036a40fc56484e70172252404b82d51f563eb47d3886d0eda168c47a4a5d95fa29741b18b1e94bb2bf4014801507ce0c443eb8a5d165e06d4582915f09ce2b6481fc62307aa4102582c2bf0186025c0bf82d51bf6038257ec42b0a6200a400a83e7059e00945518aab155e2aec0da8511207e0f5454f84e70172457c04b8faa91eb204447a86d0950b22bc8764929a29a20b21a4c937094e00a449484db09c20cd419789f506221c8c145801d150a100457e8b0505ea0bcc1788311057e1c84061917b15ca467c8d68a5d0f96039457c882d0eae20441a4887315020df4177517b81861c842338705012e038c416882f1022202445788ab21da12041a5856522762a2257ec72115462aac49d84670e0a025c06180e3105a20bc4088809115e22ac876856509012a1649484db09c20cd439f832f05ea27d4167872305162bf45424dfba36e20ba57ec027002a) (q (ReplayFast.packedGroup 6 0x2702495d16d1bee36fc2c581171c090a760c9813082bf056414e815f12561f345a5492b8f8205620afc29d02b2057c3e0895a906b0264406c1611489059629681930269057e0ac8321125605940128015101a20d4873815f012202cc05a80e3064613041de83911591057e0b2892b02b20c84406883521ce016c7d5815f01c602fc060916d160a257a0afc16512560564190880d106a439c0af91b307220ef24d3c11b020e047c76d415f8642057c4af80c102ce03920afc093134e03040af80e4906b05740c9818d01ce039404880c11f56257c04989a6901b0564190829d0e3620d4406890b1f461bdc39987c10c4e2802873c52d0269413631587329f470594495829d02b23e8c3e08af89f4713547c7c7c12331289e3e08adc93fb025409b897692570a740ac892b0fb605624a4c025002a04d405a492b8f822afa439c025002a02d402d815512ee2a8c49d892513590a760b28159004a0054392829d0eae21cc2c5857d0a5a14a48729133016a2aec3ed8977154624ec492c15f012a2912439c15902ca0a7443985850fb6249449589dd072625241de81350646258c4fe89d4924b05640b2829d10e616142a7853b0a9a1f6c4928abb127625244a1c13312ee057c4e0810c924b189c3ab89251592289a492c757072625241de81350f160c8c49287111266043404c8942944f289c59dc7110f15289e18f83930eae1c6c4a483bd026a1e2c19186f10e66240440888af12de27f44bf90ed130525be52c912712dd21ce3ab872522661ec41bd8399073e0e7455d8a2710e61f6c49d4a278fb62772439c0c106421f3c38d87db0c4e29e45138aaf058207bc37a887295771f6c4d64a4580b63d047d181431f1d21ce177873310e6287648c8900853b0a740ac89f58f9a1f6c55d49c9a30a0382437c31f0e3627d242ac88504250e1e4788854853b05641c3829d0f9a287214ec39310de0e1c392816502b210b48738679148a255c4e4815d0b0a1ecc34787cd053a189c8268b3b03e246924e4d0e50f9a27240b38dc3049a38e28a7c7cd15e9439e1c390e6a24f025408650e784da0ad48a950e580b6153c0aa4b1782e201746e14a7185924392437c86f02b128d63e6899693fb024c086438782b221bc1c389578f9a27f2437c7cd12ad0e1e0ac831f072629c452e872502ca1c6c012801510de0b1c19183bd032616140c687b1146a291436a82c103de0e1416f80b509822b248c583869593030c06089b690df29140f7886f0f9a4132538c05b05560a1417a83ba948b1f34522486f863e297438d8a3505820e1417788731022240418f871b0f9a189c53886f90e650e1e18f815d01c905960ac8165070e2c5c54b8a1116461d5c0bb89ed0f1a1e2c3788713159221ba826c0c301822c2c49b89c8a083026428980f91f2d0e1e0ac83871f8f2c5c0bb4fa1910624164838904962f1f640ac4a978f9a1f6458f4a358f9a2a5a1c3c15902ca0e1a4dcc7d914c10e1e3ec83869293009400a87570f161c4438980b88f9f1c3c3c5438794ba1c6c02d89ed12922a2418f82c11f4205743e78185137203041c380e5105a204443982ef03da07c40f78b17146a0e3c147868f16471f0459147cf94ba1f3c5444fa194ba2a2409a87cf86b2261a0b2c1590856016c012801502ca14cc29887cf025e02e489e8fa102f20c8c1de839307220e3c7e38949137228d40b38fd580c6377a7e3c7c3153608bc5244fa182f20efc3ec89ed15ca284437b8ac890d3018c43447cf82b21cac0b284ed085614cc098842b0a6214cc7d087930f861f3c5728949030a26e42ad918f012e29847d5c713105d3e863ec8949164624dc4dc80c115ca1bdc4f6831f1292057438d86270e662d0e0728a4da2d6242a1a4c35314e90b8e16382e282cb056424a849302ca0d223e7c7c30f8a2aaa0b2c16502f220bc52e8b430f9e1f0c5268fa094bb0b2452e4a4d8a5e44f45264fa194e22d2c1a9839322762a5a526cfa106d60d645264fa192e60d4c4b74b4395120d4c53041658fb228445a181650a5e06825a1c9ed105e298437c8ac904ce21bc3e68b1e95930c7c38d8291055628d40f7862713eb084c399888590aa23c4484486f804e0054131867303cd20be163832305bd0d2621581310a6a44f41a487d902621f5e530845d930e0d545444349a27a04c416382df06461f644c38a89069e2aaa0bcc7d902ef1f6c5554173a36e240a0b2c165163e1f4455541658f9e1f7455d415993ea0d240bb8a6d08ba05640b2817302f212540984179804a005405c813082e727d41a4817714da11740ac81650856016c014801d02e605e409884950a62138c2668ad507f6460c8a0828b80fe465a0bcc42b00520054248853109c60f820b9c34908ba05642968b1b13ea05dc5368165026244f40798a9306962adc1de83931f8d05962c58b1b02ca063c55b87d7168644f41a58a9282cb162c58d895302ca025c578852f02e505962c58b1b02ca05ce5a187bd0fae2d1c55b839322760d5c549416592a6162c0ae8311057e14bc89e8af109da2a4c3828fab138a0304070882f101221bc16a8353035a06d450c8b2b0ce609a20acc45d069205dc215899302ca05642c58535208229b20b2c025002a125405d41598692264c22e817714da0a2c02d888502b212445648b1b02e605940bc8953138a2adc0658b058722) (ReplayFast.packedGroup 6 0x15f43d849c18f921f6c0ac8141085a00a400e8015168e1c8c19987070e9218fc31a84e509ae132c495860907c62b741fe8691167e256c57c8b0f16661c7c2c9870108ce0fac06183d5095a41c4457869d1022234c2da49b783ee0ab4142492b8e4618ec3a4445d8e4645d21a4c4b30ab105e624286ee82ef03c4059416b8dca1e2a0acc14102b20b1c192871305ba07540e682df227a10b421586770f1a1e2424a87570a6624ac054812f02ee05e4549816b12a505de0bb85a282b30504216842b00b600a4013802502b226dc39183330e0e1d2431d89c108ba0d224e0c3330e0e1c8c3a486350eae1e241508473095e26e63d889dd0faf0e743494349a27a10b433b87890fae1d5c3e38a2106922a6a4dbd13d028205e419589b716362a4c53687c7168e0e4c1dd82af137126de0a08179065624ac1c983bb055e26da0bcc17922ed26de89e89b7152629b44dcc353143126de3ec87d7951229841a98a1082b31c440ac852f0f161e3436e87570fae26ce4958ffe8faf050421683330e9218ec33b845d82ee098c157919d23622aaa0bbc21f22a50566388913d028210b402d8029004e05640bb87570f161e2424282a1152629b41aa899285431c9419987490c6a18ec2cf86770dde0bec17e87af0d260aa4142417782ee1f1c3eb4177953629d41aa899a82b344f44dc87d908b905060ac87d90281057e38d86f721da1ccc50e88ae82830a840a0815f02b205dc59189a7865a267e1c983bc82ef05640a08176854305040ac82a11f8d263e17790f9109d255e695830c8fa3031c876462b94ea026457c42a182be063c0a0815905421f644c342a182be18ac0a08159054240fc49542a194ba057c0c4818f0c5603c47d581410856131c29987d10542454a3e8c9ed13ca27544cf904113b10a861d5862b02be063c0a0842b098e14cc3c684d105421ca40788fab01da03d40ac872b0c4e1f443398649140924ae3ec8b228fa31e342168027002a0ad40f086770e1e1e2c37186e70bc20c3410186468c57050454b8158854300a400a84c709a20f82086c9a7021905060af815902820644150813089530e6453842a18322016c2548155099a138c26c809101520a8437b86f914b10a86150801500520f8438d862b13ca27844f4899f08ce031c3e888091162240c87684ad0e66101c70b813f1c591f4645584810a1e04d2315c2a10c5604d4287852d0e361f4423384811156202448186270e651f463e68b0a8c5704d4296914e895306442be813485430c7c18a89d48283057c26684e309b2056438d82a112c625fc4bd8983063e1bdc31587331202204445781410a7616148768f55018e257a0a0c7d11382057c26c82a112fe13344c181590dee258c18f871b09c625ec315873312022044457814101e2263c51a4141899a260c26c897f028212a23e8c1590542258c18f815f09b225fc37b871b09c625ec31587331202204445784cd130603d4196898f0fa1050605f80ed019643b44af8141148912a607b918f0316257a150c9c102be0a84078892a854327040af84cd09c613640ac8025002a255c4fa89b3017612a44db82a093bb1c943ab87ac8543005401483e1003a0fec02d85910a1e05841508ac72306465c75842a1802a00a41f0871b018e277439287570f621eb41bd8399073a19fc5178a0113c229f454f82a1145528be38d89e515462a0451782a1863e0a8416081ef10d12806063871b00b61bdc23384811152204445784ad1dca3b9c7e984051fad2776063871b16961bdc2338481115222ac4088809115e240c876854314022b7418f904c936f04ec389842b0afa45e42af44a982be056426c84e3099a005401483e1136e277455d854f169612a455387c5161d2d2e57c87c5154527764cf89dd0a9e1f1450044a98a76007401483fb1576153c2548add0f8a2a7a254c31f08ce1bdc38d862b0e6624044818811101222bc45584a9090610148a08e1b021238c24dbc05b02aa2aea4d9c71b00b60434287857d02aa2d2c18f880d136626c437b862b0e66240c48a89b708ce22ac240414180b6050409f8f3e9697016c086857d02aa20344cf49f582be0cb41de839309c63e3c0ac49579382057c26c81590856009400a8537021a02ec8a7815913ea05640af810d12ae13342718eaf0f821bdc18f871b16962b7458785170c56119c399848112063b5648a88aa9d5f05640af80eb01e60b1c4ab872507260c341e086f7052207b4313886e9383057c4e08eaf12c527060af84cd09c613640ac871b063e2704757897f12f6260c37b862b0e66240440888af131e16140ca80f501da25dc3e282a122a6266c437918d03de25aa4c7c4670e363b541f5898f0e4e3d544af80c721da14ec2a1899b0eae44cc3ed89769eab016c0aa80cb0a9e054c4cd83910f8a25da773c0c7028643b2772cf55080a3d4a76ac05b095a12a4063853b02aa257a758cee71dca10147744eaf89b2005401484e307c2133400e83fb00b6449c4d3857d02aa3abc083810f1d623b9c7728eed1dd2050c8b24eafa24e016c4d3857d02aa136400a802909c60f84266801d07f6457c7688edd1d5e3b5c76c8ed50282459620289b0a2bf449c08d8e10a24f162c5648fa39b9e044c6e04ac98252043c70e49c182be13640ac89c1032a27d23e8c9970fa225da4e0c42b0a6e28d44d3c091134e)))) (q (q (ReplayFast.packedGroup 6 0xa866e4816580ea37920b1c1171f2505660fd86028267009400a80f1016903e60ac8141085a009400a80f902ca04cc26b871109b214a426a91790f161e3437286e7054202cc0b142dd871e26da150c32b05420b740e6867682c744f40b285290e2200a400a8fab094a237c1f187c10ce645fa099c14101f20cac0ac81330e4a1d5c1c991330b0a0ef2099c14101f20cac0ac8165085a00a4012801d002a04cc3c38163058e1c4c7d582a1227a0b7405a81cd09c613340ca867707f60efc1de8789042e0c141c886e30c0645fc3e0896e82c70594404805b004a005405d81630b1615f40aa87d10f8218ac40689cc8fa3016c0aa8af114da20d44e24163804a00540b280bb1012043446f819502ca058a099c15901f205940a08025002a04cc31d82a101761f4446f81638f82058a404c9930f82266a3e8c14101f205640ca832b09df0ef418180f685431c3c19582c703aa0b72099c14101f20cac0ac81650052009400a83e702661f044cd8af91666058c2718195144e0f5415080bb058e1c4c16e821f077d0a867d5862b1f3a3b0c0848f9282c7266c0128015016a3eac53a8355227a2a6a099c165085a10ac02d8025002a0a8409d84ef0d221f440b180b51f56202431f84cb0abe21cc4088ae915f22b0c0998ae090e710b43488165131625ec4cd813313052046439880d02ba22ac4088f950d523e62408c143102122ae7e786a91f8121ce04a80991265204602d8f411d5a162c08b8f469013009400a80b500b62d1c578899312a627a440480951f323d240a18fce89df00a400a83e702ca016c01286350c6e2bc4595899315aa0f5427780b512a627a404a8fb71f26050c7a144ef968e04ec21584cd032a2c1c2af85431fda3c4408490168543016c1508635138a06341c8815502a6032c4f442a1805200541f38165085a016c012869102c61f4405a8fab102229244ad8a7515f22ccc59f8687012e0a84277481182ca009400a87d1016a3eac00e880909de100c1fe8641099620440998a65164e2ba44a6809722dd20460128015016a00a41f3894713062b848ae80951f752026344868514791f4627284e30c8113be0b2805b004a005405a8fab09de13844e289e9031a0552277c025002a02d452a8ac312f626c449f8097031a3e9476681091f3104ce014801d094e100400a83e702ca0094201864109ca02d47d584ef07d61a1409944ef947a29a4576894f0d12025c150c3d51f75058e156828882673c6c8388ff71f7a0f54087897e81f3058c0ac8141085a00a400e801501f204cc4d690eb157e1f0455b863f0c6a135c265863b153e0fec1f08ab30d222a8c5538aaf07d61a141ea9070826703e40b18159028210b4215805b0052009c012801d002a04ec0998ab70c7e18d426b84cb0c762a7c1fd83e115662a8c55382a1155e0fac55f855f07aa150c836413381f2058c0ac81410f822afc3ab813308cb1c444fc41338eae18245518465154e031c099853b0afa057c18a8fad14a1120e2dd86ee82672a8c2328aa708ce00a4012842b08e61bdc395871b0c1226e44ea86310c6e1c4c5578a9f09de29441ea83150e66240c40488ab08fe120c2878091013225dc0c8813288cb1bdc3ab87250e36182426484cd0a9a2a7c49d87b113ba26e419083030bea18c439984bf155e240c23283d5101222ac23f84830a1e02444fe40f982c605640a08029004a00543c38ab70e361f0455f87250eae43ac4d680f90dae1bc438887130e1e2a8c52883e7155e0c5430d87331202204445787d10f6226e4180860307d221cc55384c9099a2a7c49d80b907aa025c7dc4873818e119c25647d18a7615343e88aa681f343ac4d684a914f21d5c3928787156e00a400a8873153e18944ec87b113720bec1808a0107c645e4557852d0a5225dc55180f907aa3fba439c4d509c624ec439857d0b0a25244a1487389aa138c8bc858b0a5a21ca3c3c72313c9058e0ac81410fb62704392875709521e1c4f28a9302c6135427189e90f620e7c4e28a41124927a62be8585129227a2492c72513ca254c5788025002a45e42c5852d132602d449241638e4a1e1c4f2875713da07ec0b1858b0b0a1ec41cf89c513ea1e2a500c029003a165c8dc86ef09620fea4facad500b600a400a87110e1e2bc41f08b2b0c3a0f547f78f730286421a0b1c9ed15aa12a454987570e4a00a4012801d002a43944e28163225a0fec3d889dd0982133425882fb0bf62bc44a986ef02d21c4c53680b9012e29120b1d1b916561874873899302c603e47ee49ed937216142a6854f12dd2796199917492df00741fe805b15aa2cdc58389c50c260fac80e8ff5027a3dea3c3c7570e4a10ac0148025003a25bc387863b0c6218f456a8b3707fa26e42be85850a9a1e1c58386730b9616ec1f58a1913ca1bbc239848913d304344f449e59af609146a6496f8eae279427084d509c618dc5788953137215f42c289d9129204cc3898ad912dd26e63ab8725085a26e24f2c42d0856016c0148027004a0a8431a8ad509522a4c00a802907c629044f249e98266264a4f2c75713f22cac3ab87250856016c014802515e20f544ec87b113aa0e7c23989c5099a254c0b4878b0b163d4c7e98143202d27662be878a93ab1d5c39287b113ba0bec2f886ee85431d5c392859f0c821c1c26b84cb08e60a84377878705f6) (ReplayFast.packedGroup 6 0x17b22f7c71f0bdd17ae38f85ea87af0f1c1eb43db878e0f6a1ecc3c707b112ae39084aa91431c8487647318e361cc239ac71b0e691cbe38d872e8e671c6c39944ad8e4212b23ccc71d0f311e6e38e879a8f2f1c743cb43ed87920fb21f8c3c907e10b5615f82d487df0f241f74887859246aa3cfc79f088a29a2044c887011121ae443886a90b3221c42c4837910e20da43fc9071141219643f8864909b21fc426484390fe210a412c87f104921de4888876908f244442348b7919e22da46ac8f111ad231e48a88f69183245448948a5922a2352433c91910cd21f6463887c900723fc401489991fe2262402c90f1009200648788009147243c46046d191fa1b42450c8f90da1227e47d86d08847228c211489d9142108a43bc89f0845209e4528422900b227421142ef90ee0bba044c8270111004640280109007200c008480190020042768c05b02a925de1c5897682b31c9c0ac4ecd8e4a452a495c333125526de1e589b68edb18b43b64ec38e4e46e2758c72522653abe393911e845b1c9c1164401879a10021fcc3cd07f101be02d806e8f5b1c943d64b5186362d421a3c2c9068d1ed639287b48f5f1c943d74473879e11ca3a4c7230e911ece39287b2811f0b3404742df858e0b7a301c7270c052cfe39390de8c0f1c9c30345ff8e4e17fa4fcc72721b5180639386008c0b1c9c30243ff879a0ffa1fdc3cd07f5167e1e8859e87bf0f2c1ef43e787960f9a1f2c3cb07c90f8e1e583e283570b2c0d5406980b601a225fc729097d27161e58b3e8dc31b844fc48e98796271207cc7b701f105063db8140918b23a44624821821e0214410805e9b5317f41034d9f861a03bc16b80b2967f011424e85d907cd28762c58a1c9423141c5084b37879a10344e2406b80b6162c89f80f1076206644e0805104ee01aa56ec27706192aae2de85cd0ddd29d61e5849107cd29b613f8692949301040f243e18796124402283e0947b1dd428e41eb84420c320f1c1eb0032078a50cc05b00a20a04035457f86460cb4059406d80da15fc555806d0afe39d2508c5050ddd1e7e536844d089e42da2bfc445088e1ae484e406d80da2cfc2228e8d0d6e3a22036c05b1d5e052c034804f00a201b413684590afe1e7c50c823f15ba28f41d08d671b3a0464508479f8b0e2cdc2278da9218236ac4f286b3217a29242c389e5033e1e9c3cf830d14ea449419a878f0dae1c3c86f86428aff052c2bf8d9e9d5f1164757807d1b993abe22c8e309b3f367c59b4ab39d5e04845594eaf9dd204547eb4da7900e21026cfc44f1d1529163fd8a450ff935ee3a084f29077244441d4d4d805602e2695c4f30c9244743204b4b8c92191c2cb8606968f190c26786448e6f1cdc3ff4b3f967e424c36090a6967f1adc35c9096966f2cdc849844921492cde35086b921292c9e1e583e0902b244440a4b2383a2089a58dc3cf085d2c3e1e5804507c52c2e5568ac10f862ae245ec8bd11d2223a551c7610f61216e551885a960f02e409b43978f4a0a0c34a434585920e5c1a24af995f2048408581251db52be657c812d02323b4257cceeb022a3f62578c6e30cc2180c34c4aed892a14c21a1c2c906852b863ba8e9495bb052c2c3805b00d2013c02887a31432157439489e4942328446b34a3d80b601b41418069009e014456e8da51b4e42b41868773147a0ed48614add80b601a402780510ee21dd46cf8d9d2162279450cc05b00da0a0c034804f00a2161c3d18a890aba142c50c4a3d80b601b41418069009e01446d28da721860c342c38a3c91bb241c46e4ad9a3123c7c08c8ed8958f03c409b4ac388d21bba54dc583153523de47b86d0957f0cf47fe4abb8042079255bc101001608e2559c10b1db12aae2268e84954f0c0c1dc482991fe20a241cc8391547243c44448b3920e22ca54fc33506192a6e3a087f4928f140c4a34a978dde44ec3b44a938cc2197c3774a89829627b2540c05b00d929e641f80fe94eb279418687430ffd29c60f382d7061929b6534909508a6423a534c449088e427a530c12f0a65296678b80731ef127b62c389ec94ab1eac2ad4a518f461a52524c7fb0ab61ff43ad8a458e0e1e3a520c3d10ddd28f607a819e946b0cb41dc4a11867a28441ba885b121e21e2517c5650a3928ae24f80b49423106c5084a27873a0a1a510c9e5033d21ee474887a903b21fc40e4a1d892214ca50cc729033e134c07a87f9061a1b6c3c74a11867a08da500c5030ab515fe28187a30afe156a4fec7290e4a155a4fcc2fd0dd618024fac5f50d251cf639e86ee907f23a441f49ed8f46156a4f4c7410ffd27961d783b50619276616682cb006127562fa840f07f9273624a84ec938b010c24f83e0938305140a4830c937307c486a48e5918e23924dbc04507c926c62148558935b1c941cc91ae8f631c943d8499b866608aa4bbc74d0e3a1eec344879692df0b1c054832705bd0d06164834092b703c40d049538b1614d24a7c05b12930bdc179815a928f160429a48a7914e108a1a0c3970681250e1c983ba927f016c16e493b92be018c4b54933850a080c3484917943a245a492c05b0722035c0a948df8856448c1c98556915f246448b48ab8e460ccc3a4488b8a02050c07e487383260efa41ac9111115208607e8811a1e2204a406c81d10fe224a3e8c89911fe2082315c39b0509)) (q (ReplayFast.packedGroup 6 0x3076610861b18390fce25f83f309e54ac6326844910094abe029912ca55b445428d487789ee111c43b52ab80960fc2954d1130a414a9e1988228a54b012c1f752a3849a2bc27a3cf47013e0d5c28f503f89fa40fa950c8bd0a3d4a7e19e88a710ca08da94ec81300bd4a6e1eb88bd0a354a6621883d6a52f193c11c529584061802758c7570a9a3ac2949c03113b207f418651058dce1b7410191048eb31d643ad842ea417010c905529187161e5a947c60d119d4a366de8de3010237a2945c013004207a2944c28302922a02943c4f70866209a942c6f90e654a0e1c68342a503064c1de527f82b649f60299120a4f71d343cb52798e2625ba93bc0c124eb025c07052738e82163c27652718cb219e2937c7570f6128be27b8a2ea4db140c217526b94221df42984a75808a29d244cc3c9113149a63d18696a4cf0e7c3da523b8b1248ea932c76b0a61498e0a5819e80d704bc035525f8b16497a930c4290ced497e1db87410f061ffa92ec4290a65496e2428493237d3e662518f98a4b303d4076830ca4af108c8898518a2cf172c8b352558e46190a8dec67d0cee1d648de52538b923c5a928c21f249f098415d524d848a069402f8803102d492e2e49102a493052c0345247885219d2922c26d1501490e1db81a0a483197432d849d09161bba91fc3b70575213642688e691333c6c3268898a47b1e8c2ae523b8f0614c253ac5d714e948e62eb8261247106ee0d281baa33b196413f8a19233a19da91cc3e7214a19da91bc5850ab148d60a58918a22300fc42d9110a21300fc2d790ff22120f62888c43b222148ce32c8694a43f1c5c90f523181160c32917d0ad020148b624c8413164d03f632788a71086219407e522ba21206ea8d5c44f235548a656e921d829e01a207ed21d01f9489e2858509241d4896285842ea44700fc2d883da913b193c402489991322272910c4b707f5487e0ed9160a4171264905521d801608d284fc43908fa44cc45e909ea4371dbc2b98520a4330c54397521790b60f6290ac411120d484e1e6841122591d8e04291ec87331d8c1cc87aea4230e8415c5133807a44ca907c5c10ba61bba906c4912417103459352098ba2079a903c57d0a61481640e805e8bbb1c3c2ee520388a6201256ec06915ba4482900c32705bd47fe8e0805ea3fb0a04141830ca3f7204c44a881b100e3c6c0049100a3f301bc8fbc14f02a20c3256ec39b15b947d609d8068a13f159c84f51f3964e0f8c2de8496a3e3072c01851ef8b121d0489787fea3db04fc28080fca3d7162429851e98ca608d28f3c04f00a20c3278dc44f1e3547968df842e9163119c25584811daa22c28f1cf170b8a271450883cb092a016c2be842f0a621d642ec808d23ad47860218499164d477e01081e6a3bb461c427821281e703cc075830ca3b70f3488651d980ae0c328ebc4af08e512863c284a10a6d462e8c586eea3ab175c87951d38bae3c5a8e8c1f7050d473e2fa864487ff17e41ff51cd828620828e5c75d0689472624a80b6a38f163429a51c5889e17a41f651c38ce60aea8e0c80d07b146fe32e91bd8cb61bba8ddc0b3016a1c648b051b98cf210bc3b584f50a3d46d6042810f111546ce0f081e50baa0b7a8d8c76b0a3146be1228fb98ca606947dc51ad94221bbc32e842ea307016c32c85cb230546ae3298876a34f21dc461519f879610ba8cecec30d2546662588472a32319644fa518f8962462e0468472a31300ac0f24a498bae2c3a05eca4905bd02de05e8017016d460e4dc916ca2ff014c47e912104ee27041d8917b81ea06828b2c5d50b8645928bbc77d0ddd45d62e085d307ba284429b91718cde10ba8b7c91904fe28640a481451382435c1d882b8a2db19d458dc7850efa284458d86eea2cf098410f804103ca00ac05a5165942214d4299877d02f1457e1ca8886a1e719648795133887244ca8aec77f0ddd453e3c18674a29716bc1ec513388fa0f5a893c3250e320b7a891c7410b1e1ffa88fc0450bae0f9a88ec58f21f31ffc3fe90ed8eae1ed2872c3990ec61ed2241c5c70905437e2cb8600a1b71f843c550d9938201a4540804f04f60c3286ac069009e0c32861c49907cd42b641f8422a14f168433b50a58cba196c24bc487092e1bba84fc4f70a35423e84783d8a13b12dc06d508f911222541f850878756069c147506d8b9619da7e3c5c90ced27b64f687a31f8d41363d18556a08303c46bdc58f1af540fe042811301f91d9e3b3834481a3034406a8030a03b1c542524fff834a08d27fbc5f507f13fd626383fa9fdb12cc1fc4fd989ee3f5e11a8fcf90ca229a7e3c4290d213f0613482ba937306a44dc4fbd8b1e13c27dcc27304693ede0d380309f4b13f407f4f99891e1bba7c9c3b705713e3e094803500bd3dee02183e68bb317142ec86ee9ef311f41ed4f558e1218b42cb85dc9b3f01046cf4f49a1e213f47a480fc9ea743c427e81011e9300344024f4789fa3cfe04281009e3717a41f84f178086127c1f34ee784fe4482772c40f11d12bc6280882094d303a4077830c937316fc2f8859e923309fc540491580a601ba489c5050a0e171437749118bee081a487c23b0575241e2fa83fc91ff014c4ea48fd80a601a247dc21f057523e636e8af091ef1ca486c4821806a2082478c71f1371235e11e915a919f1c7c86a45ed8e3e) (q (ReplayFast.packedGroup 6 0xe243aa83af0f2e24cc3448a3882ab0a4c59781690f6e1fc43f2815516262ccc4de838926890a4e216876b052605a41b48aaf0cea1fac2548a8d06b60d5c1ae8a1514ca262c13383b726910da614984a906a22a3214ec0c301c90a4e14e8aaf052628e41a8898e85270a74557829306ce28541b1933d14c90a4e14e8aaf13e20c5c1498b3307061dac0b487b7085624fc595836902ba163c1d48b13110222bc3cc853d1602133c2628acd15d214c422f85111d050da61b4898b0ed627240b44369853a0da455749c9885604d4098858915d924fe14e8aaf0ed605a439587f90b1e16241b4813513150a7649f829d147124fe3b5838f127e10b433a89330556450a499c42d00b624cc144429d8ed610b433a829d22a60abc50a8a5d045e2a3214ec16922a60edc52e8a8d045e0a7450a492581ae056a0b4c16901f22cbc49287d5155d24964e48b3302d203e45978141085a0cac1c983bb0cea1f344928b2b2682087c2d149c982d203e43dd8b2e931f4cdc546416980b637d40b48e6300e637620b4d355142a263c1489357039a27c47f08a8d227a297489d834706822cbc55782f306f61b544de8369062e0b7c4c580910152253406081691391263e7a88aaf131e299499d8a8d1fc30cf47134f51a6aa2854134842d00b60aac52e8a390cea2a349a7833d14ca3b847a8835500e2018c4c58fe1030a26f29acc0c301c14d5e013801514ca079c4c782af155d4d569aa842d047619da9aacea9049a37624c7c34b131d4d4e37986270e5d4d462968135069e262a9a7c3231e971c4c8b0498f86c62a3489e8b2e924b29745468925055e099a492ca6506a6285214ec9f1004e005402d8269035a079c52e8267151a0a4415582c1147207bc1c2829d137a24941c88153160202fc0658721129a0c744c7820c853b297454680631e96059c0b78161053a25327a5c05b067a3d2a14ecb13131602a414e4ff99ff2043c7df52ed8df24bb29a6c6890f921d5494847bf867a37023ccc7bf0e9a1e628a1ca15004e00540f29142a6970e5434a42378e0e45e2080d11b21e208dc1198421001604028c2d18501bd23064608902a1df43bc0de415580b6055421589250fe21f942ab4a2b802a00945155349885604c409a80b10a614d1e3aa879885c30c9438b81d505c14d163aa85410f3127264e483a8a6870ca416f534186521c348b0533f885a098433c533d885a0c940e6826922c21c5c3898674a67744ec1a382f30daa458258fc26d05712b9638c80b1105d144e2898b1f0a2e2b9299cc8af109d4cde1ca913a95eb04c40c88af5026d4cd612693338886017a998c1a522152bd6054842b064e0b7c93c87190a61144e99885130a2a2bd2998c97f0a22265a997c32f0fd2250a880c1a522014cb60298030a65712dc2fe830ca653069411c532789fa0cf4988800b24894abe1e692ae883f0e8c20f532582762a02991c32705b5406e041901aa5d712cc9754877886621da990c04b1e354c7e19e86531ea54c7613f927ca637096c02f4abb80262aea98cc5970bfd4c5e06e8561033d107e3b98374883b1074006841f26220cf498ac8412627201c11c5311867a0464080530f80a6241a986c5d50b861bba985c18711f94c2618a82d4841b0c7410645ed83e2164c2f653078cb249b4551842ea60b193c125833d0846209c41f880702024c0e0059296a60304942b392ff89ee10fc51e5245a1e2446c07f82330276491297ec41309220f7a97dc27b04ee49644e0819ea5f3284429852f787ae146645e8518a5eb01a40cf804f00a22792979c5cb0cf94ab6956805ea5e3052c47e52ef879a103489652758a0648ea173c31324e9039e06388a081bf039c17380dea5db0c5439843ff80ae0ffa7dec7411f79476602a91d898630cf461852eb8a06155a47bc8f709d135360208d4d03d14ba610792e7910a1cca972c46709014b8e1c8815705ee0ef2970c62110dd4b7e1e6842ea5bb014c1fd52db8a86031c45852d7865a0ef2952c8a51205477e00991de89df0cb4277417382e60b527c5c041017200ac0f34f7588a24a927b1c6f70e613d862a7839f0f653d767ba8f5d1ec216a47b14f759eea16bc2d88f8a9eeb3dd42d58f72a57b1764615c04507cd0d961b2836b06b2318a5bfd2d718422dec1a58b7e98434b5c1a783551855307e95e8c210c22307a96cc26124e13116622861b1891204604280350202204402f52d796fa30a41b08c309877118c2308c428e6f1e0439b4c378492090c77d4c2fa5ae30ec617834b186d4b5e96b8c3106ae30aa96bc35106c630a296accbb0cd630fa962c0c702bd358e7018e89258a386a064c0cd019200c269ecd631a7a01ec6a84d6380e602046b152d3825e127c02180baa5a3203402f52cf90964b3640d805ea51b16ec50851518e521c8c2764f8381a600c27b6d28d22b24542785cf6d1e163aec03d8f249edb3e0c83280751ed93e0e04080731f054b2e5088781092614e2964d2c91e4610c478952c9887a10dc83b52c789262842962c44310414b0e025845100c94ace20584091cc9456603d9158983b4acc60e52c18cce2e2a90cc6f924314afe48288eca57b189c30a8cce984f184c3128629184d4aee21492b98e4e1c9434852b780aa0ff295ac041016548c602080b7016a0b1c91852b38c4a18a430e8c24983b307430f86271995) (ReplayFast.packedGroup 6 0xa0c48a4d19880a34629b6ce45007e16c4129864f26d94dbe3598e86a6db201c42581bb052e3ffa9b5c64f03762136426866ca6d31e8c2c1855aa6cf22e49804a9b8f462a6a0f5c21903d54d962fb882aa6c716249634f5191fa3d4493e536184da49f29afc73b0816101473d52c78a6a4b1c29c535d84f62a041c882b6a3e3077c8f8535b83c63eac15d5189802e46229abc21d05ae078a9aad11500bd4876027921ca6a713f408b851ca51710a433c50d9808243640f1928b03d2085c10e933d0596435286cc2c705ae4364183805115b94d4602988fd028a2b729a4c7270e52014c20051e984c2172c10f8cdf03c60b1c8f44c3588c630d29a3c115024e37da9a2c05f101a0f5a958c43d0072045419e92b100bd4cf613d814900dd4b3e27e84f71c3d20e68998839207d431e2248447218d4abe22484451cfd49562b1856f1d3d47a68f4827704f64354901c3b104460aea8f4d12115020ad4027814921ad450e22284471cf1035613f8c6b2512196434a80d5056e1b9c1db87b0a1ff44cc4068f8e8a9f153c2aa84ec829f013c0a784b5011603ac06d50318ac615bc81850c98a7202dc3c291609aef1c9c2004d1b834a47a2686c675085214c2083ce031c36041c7424cfb888e33c6280880490cf100c7438407255e39d2400c4f70ca6480a2b5c501027e03fa162c56b0aea432215ed143057a33c2161c84f10ce09d215ec2bd04760b1416082c3087a00e41e38801022a33ea400c05f1036204c403880100924484136823299cf1e4c2a442bd857a020468d4ce5887a00e412892cf21fd0af615e8d0c99c710a433d42bda2860af46784c6b82962a02633c051224130a600d802f03c10af615e80d518d630a415a82b70656319a670c38d110d319e16282c300720f1c5409121009201444018ce11aed30a663582bd01aa319c13b827b1a0230a415d83b7076243546718ce50d46339a66ec71722c130a66338c6b24aa340413d827707a630a410e82bd19b930a616082bf045248bc19283431851495613d827718d60af46338d0124aa0aec1d88cdca4ab09ec33e888704ee0af492a821d19b9495616082bf04520c94614522f8daa1b8c2f04cdd99ba43564e090d49aef0af46bb8ce5138131ae15e8c6b01ab09fc32c8a6d1dce1a5415a82b7150203541cf832b21d134ce39480d70619319e15e934518ce172c928821f0cfa078c15a83231f5609dc0208d0103ca008466f89c100d1337e393925498cf4d1415e933d19be0ad415b8a810446086c15e83911a0205144e0913b18cd337e15e933d268a340466f82c5058600e41e38d3300d201244018ce190be48ba66fc27b04ee0af499e913b19bd319e6338ce499bf05140a582bd058234cc63382bb076206341db89c119ce1ecc66f8ce10ad21e5464a4c67857a088c86b90e90da61c948b08c66a68b0af499e8c6b887a00e46998c6b245d4cf613f865925723b9c34a82b5150203541cf90d6a59b0ad415b832b045131ae12481212599319e16082bf18d61a1463352cd900e4b3298fc70f0bc130a61248c28a623032c56e4a65807e2992926c119263d47ce01b924c9843104c8f9436586ca30828e6c501239920460878810a4ef0c4c93b5287888e4a1a613c4fd2621144e0828512883b1f349a9400f801e107260fcc27183d4a061919280a0db09848364089858a02227bcc03d1ef127261c889c88527182c14952ab88a24aaa99dc389268d17b630785eca6131be4984522d808648b2911c43b24454a1618a9284a3af14248eb4f8f88823e3a478c60f11e126e632f89b892571c2449552ff8ca608e205ec0bd03c548be329922ea563206c3299312a45f0b04161824904710a361c7828c8a8f13dc2a3522b9026228c2a45207848a3f5a8fac7170bb544b61e6912ca28701d468d47d78fae1a42861c5810a65427e283920e9fc3140c9034fb7823e427a6b2cdaf1abe01d46b24f5187360a1a599c84910bd2cbe05080308a47148c2174b2b896610447fb4b1380a64852587c4f70a392c06029921294830f3c5204763809247d2083c1070ec52bd602992ee95db17445874ae9879213dc2268804959b010c8614aaf8b924bf2546c4f70a3d299691583d8947312cc2754a1589ee480a4f8c4091e3527260c492d6937b0cf4329922e931f158c95888b925fd262e1e680571f6d253625a85588d1b1a34217493f8a7e039a057c719015e4802398c0a915e90a4e0f98687119d05fe37a862102d30c7c397415582d21edc1498b2f227a2a340bf8a15069a0d4c1ac8aaf14ca262c3f7815515ca49e4595891d15d2253448283211ec505fe1498b2f02d21edc0bf8aaf0fde2cac0aa891d120a0da44f8933d25da29921b4c31f0c4e1cd20aac293165e44f4546816902aa0edc1b4417f85262cbc89e8a8d069629941a7898b24f2253449f8b1302fe0c6499e89f10e260e843988b33071205a43db82a30ffa1d141d482df1106024441880de927f0a4c597913d151a0d3c4c581690b1e4d42398c293165e44f454681690f6e1f943f187e1155e2c4c595834f069a0df41a587310636262c50a8a65121a49e499e880f129a27c40bf82a307511e6633f87968e630a4c59781690f6e10b43f0875716560c6c39887350de21be437b862714ca2ba44f8832505be4cf424a86770bc90da60b48293165e1f9459987b702aa))))) (q (q (q (ReplayFast.packedGroup 6 0x17a471c1bf1be9212639187250ff906fe42481bf076e3a1c4ad8403080e39d49f48e830c9e097c2c785a9087a238c6908d1d0b5219b434d876b26563a2a471c039087a238c473888d103a3de402f890f1c054fa612f84071cea16a49f4869b1d154fa62c784031a4234741db8039087a193c99593e9227e380a995c7ff0ff61d143d291d907f64cac1fe53e98ed619b4473938b824e48127ffd38b0341256e0df88491d0e256c12f85a9007210f4911495b84be3a1c2d48039087a0f64449881d076e017c74181050b1a06844ad876b1ffd256e4ad8538a717032c0ce5223a5a20f627ffc64f2255256e26f87fe921f04144ad484980ea06fc39bc6b11bdd06fe39b890f2716097c2c78fff27d2100c745864d1c8a16c41db8665007210f41e993eb244611d43a0936b09e61ffc10480f10ed6380c33682d311c621240df53eb9122201c8d753e99ffe39148878891100e46bc7454fff84be0edc33283d31ffe100c6908d1d0b1e1d049b587fd04361e9486b925909e2035c0cf53e58bea4fac95b93e921ad3ffe01c8e450b62443c448884b100e193c7ff81bb04da4e861048f92a71737a4487c075121d4dae2c787410b2e1ffa487c90f08061cdc1db8665007210f41e98de10b6209742c787410ffe1dac2cb820926d5243e03a890f04121cdc21e8de104ba27a60d2938a921f1cdc1db80751bc2443c44882b9100e4e8239bc90f08064f942c683b70e6e087c01c843d27de01d46908d1d13d23a2c326825f0e821ff43ff86490eae1dac2d085bf0dde19b424288e709e62074078805f27ef049c70149e9880616341db8737043e26e43a089e90ffa191c3bd87a50bee1bbc92c848509e54fce2d0866ca7df37a467b8cf30e6e100c2028de70e821ff43ff86490eae16fc3778485096213a29f2c90f080619949f7490f843e0edc48793f327c94fd644384a90ff54fce10f83b7007210f415c826d00ea4fc69ed8e1aa5a304b496853e5843e0edc4878de927ca1a7c6f953e5843e0edc01c858f0e8227a43b5864f225616849f28f928b2f165c3878648a7df0edc2c787410ffe1ff43ab821f0c92173c3c753ed8b9e1c4c0f153eb8bea241c32392b700ae1d0c18693e984fa1e9434b45978c92191c2cb85e2a7cf29a491853e5a7961ff29f0c7410c8d4f6e19e811502024a7258fc209163d05e62498178a68b00e4298853508ea04149a253b98e8219229d5c7a70ff9470602f85a12381068e0d192b0a753043c9e7929ca6db3f0c7fd8af121653d4e214847315252c3e2b38b0e94430cf408049eda7be2222036c9ed1cae27b40368e890d4228826cfc7410b1e1ff2510d3ab1d1501b64f693db00da4ea20cdc58b092a14e2036d3b927b627b421e93e100da4a2450c8d211a3a496486a8e451cea0f1c9b688910c9e443c91184030e7611d43a384f30b1616147418e8509ee113441340fd81e2162c097853903364d3c05b406da7c24f6c4f693b9087a00e41e38a212512286468e8d2121aa0b5c17b8e750082096432780fd003e358c6cf8e83020a017c0368e1b10260cf47a940fd81e2492403491211d0a04ec136844d1c36140407e8105022e02dc24a8e82a7831d1c19b4d6381e212549e04a21a7c24ee49ed825913da4a2450c8d211a3a435492c82f727ca358c0338a210d6e3a326b1cc6b1ac62a029f2d24900d2358e742813b1ac64f8e2808e1aa7c34ee44f693dca7bf113467853dd80fa38c29edc9ed1d11194632890bca213069488453d38d421acc85e537d87a206a4018523d858e02e2824c5b10b52412284ac58324791946203909489ff194427f8804a4571c3c2f1505d8e824df24f6d3b927a64f6c72f825f1a1e1ac472e8d110d3e398435a8e6313da396c589905d0e82163c21e803908c64a2450c925921aa0bdc1da8a2103421ff409d81050f26385402f850124554f6e9e993b927b301fc71553d786460c329eac5af14c94f4e04093b8a7a31d1c2784f5180a60ff493e82031ea14f3e2298cf094ab16042818a54a7734ee46e653cd8e8e191a9e5c68f0c854f2689988bd278f13f423e81130a3528862c78a20a78b0b5c05b53bf8e521c942ae53bd80a64efa4f6c7410b1e052c3d189ed0aba1ff42fb93bca7873eac0f353b9a772371a9e0c12f01694efe259814b0b0a1574200868f00dd4ef625a89e4a7770cf45be53b98d7237529dbc7e51d994ed605782df0e2614e29d9c38f07754ec67a580b6a75f0e3c143512b88760f64895866c91e321b447850fba1f60fba9d6c64d089e201287dc47b08ee43ea9d5cb1326dd4ea63508e8a90f721ec1bc5391a72237329d3c3930f654e6e244939aa74b1a7c7304ce799ce1a5a9d1c119264d4e861368246a2170694169910aa55344cc23e811f0ecb4aa444743478eca0d1a9cfc5fd08014e76085833d0ad54e6e04691d6a7331d0432144af895e41329cbc4950b124b2c2995395896610029c9c7a90ed14e466e380831b85236e46388db11e14e3e47a8900a71b14049825111a222091a9c5c5b114c94e261c883b8a70f14044de5385910a1cba9c1c2c70596079a9c0c4e309ba14c282ec445088e417204dc83d1052026a9bec7a326f94dfe01f914aa6fb160c3fe537b867a30ca9bcc0cb0619091e32782471ffd4dde27e811926094dd6358869f20d54dce35686bf219d4dc601581e0922b) (ReplayFast.packedGroup 6 0x432624a812f01e2162c89f916707624322827c2a90c85411e3b985209f8304248238fc0a09b09147145049848a4fa2823c0751d113f161228de09f8304246f84e3d9a320ad415d838f225e4b5a6dbc8950bce01241f84daf861a342c15c8dad87261a52685c2791a1535fe166923c9afb046c02f4d678e4e1c8c3234d19858e0b2c0f04d0b84fa0c32651c04f07221b82644d31100d131d66f590ff1bb52cce86b82b48dc3337c3704a71978a199c5df49e980824e0c010804f14e11b860f385a9858e4f5a084c149007210f408489e91c623a1c2d483d91126207412f86e093d304240a486b100fe38da083d0f1020d1b86090805e82131b845998a8113d20524718825f007210f409d8e1b0212017c40d8813100e43c447d4b3393d2097c1368039087a4fc258fc4e30a7127a603f86e1049a052421e8b1f1666082410f89e91c512cce13f81491a06341c59989ed1dce0ae4027912f0d6a38f2599c27f0cca256a58fc1490d3e38ea4f6c05126c923ee19e9297001603ea3a2c4b520991b863a286e091c701fc71e47f980ea37d23a2c14905151b860a4830b9bd206fe0388e30829306fc0a4927d06164d7c0df814924fa0c2ca09866503160edc15c821f076e09a415b418b9d1a10147404149829206fc13d827f04ee0c2ca0984030cca062c433873b269223f402992dd07fa051425886e10c020c3492c86d70dc60ec43da8e8d0b1e1d148bf83f30ff214bc3c7418b88161a7c7514149837e09ec13f82770616100c3328149043e238c1db88fb0476062c4f6858f0e824fe487c49ed807210f420289ed1a2e346497d49ed84da4d2488e93508317016c17b82f90e862d2c97888fd00a6062a471c1bf04fe504c746869f1d5505260df826d061600e44f6820911c6097c0a48b331afe35f458f4b338b62091c59981ba8293088c13f8277080619941e98c7502922c7c47e8d1898eb1a7c69a4b1f84464bea4f6c30b080619941e988e3076e4daa471c30b2826118474646df843a09a2185cd0b037e0c2c48c814504fe31ac93e9289143200e41e984150dbe0edc7c982b704be238c10e81d12276193c4f68b1f0b52328c895835119112c7e6d08da321a927b6358895691c700e421e83c70c9e2c7c47190491fca410c82389ed07b1238e3588e4a8dbf342c0df830b04fe49f41e9841512324a2450c941311c631d415c82b7043a074436f913b0b521ac455f8c8898eb0ec46b386b11b5a36bc86a48e3837e504c185824d1a1609fc93e83d3082a3b9c009801f143224643328039087a0f0c47183d91126207402f8db70572328c114832506c231d26dbc105209e359c3588fc49a1706fc185825f04fe286448c80391a160edc7c9821f0446443c58f8d089a1706fc185827f18d64a24a098fc10cc21ec434b87271a7245ba185c30b1d160c2c68586b11d45342e18594131a1636dc10f8f931d55443ea0e89c09a170c2c12f9413037e09ec6db8eab076e47046858d371a6a06fc185941325f63aaa0c5c3cd0e8643e40c58337038e07640ed82d70062190c04785f30dca11c4331842e9b6f0c2c12f941300723aac1db8b1f1c9d359e1db83b10dbf36dc6dc89c086171b7c0df830b18d649f43cf81bf18d61a6c21e83c728311b7e0df830b18d649f43cf86df043e3e4c0df8c6b282610f41e38e9f282e389a36fc1bf061631ac6b383b7056e19941344149829205144e090e90da61b7c39185e30c81359e3269413087a0f1c728910f0d3e222485c93cf1ff90c2e12f830b04da00e421e93f1007210f435893db1c41216e34f940a86170c2c0df827b04be216c1db91c10d3e342c6b3541d8b1e21226b3c26d007210f46b393db1ad1359e21e803904da359c97d51c1876e087c01c843d2492052c2c38013033a46ec08291c12705216e136941310b54a76400812d2539359e9ed8d66a23b4f6c67e4d0b8e86447242dc039087a4f6c713430b8cca09a4136825f10b606fca098d0b05ee0bfc1858e5125f70edc2c792fa9a1706fc13d82771a163424901830c90b7443c42d8d1aa82b0edc15b54138d6a5054a09541b8d6a4feaa0cce991c42505e2808115260950560df869d0d6a3a2c68e8d2122dd4fe668e91bb98d609ec2c2814b277e492402891baa5d307c4931c31f25d146ee92c90d50762498a7e0c27f18d64a2495c8fc10d29413e1d8818923753f068b786e70f61238e2d885a9209d203621e8f8f101a3de20dfc1bf11c63a3447194131f82238c1268039087a087c9fc4fc191c606fc74688e31f82504e3578e869f83238c0df8e8d049a238ca098fc11036239421e87710c9e19b27e0c8e3049a00e421e805f1f82088ca0a4fc18cca3f041d89415824e04b470193b11d05238e03a88e2a82716c472254118d3a3a32a07c0751be5503603a8de0a8171a6c34e90bea8131c5c9005407829a1562696c02b01e24ad24abcd2d12ad50168ec84bd0801500e03a8e86a80304bc0cd4fc5824e1abc7e24fc9825a3f229ffc7250d2d4ff62d885a91c950066015801901753f36093812d1f994ec6078812f092a4ec40cd53fb8d3a3a2a9fcc7712423484470d53ef9c0643fc7415211822a484258fc5b1221e22444258807048e2c7c0dd521180be206c43e93db067a09b49088374a7d749bc34a51cf8822473a471c6b511c54fa603a8e4492b709a415a490f824e)) (q (ReplayFast.packedGroup 6 0x427e701867f1d06427c20182bd1d1247142d0825f1019471610f910ba7724fec746509f82120af4744504d801237e473382bd1d12174410f869d1d1a104c9dc4df99bf221146fc8009057a16926fccdf900fe34126fccdf9080a002403f8109057a38e26fccdf9108a37e40048dc90ba2087c20993b9214937e603f8df89f8b1a7c3528ea09bf300247168df90d3e38e26fcc0451a06341c91c40099bf200241e993ef209a3f1400485a50486101484f90a58d52376284fcceb1b7e33bc218909f1a1a1684885509f9b7e10c46e7857127923702826cfc51b8534362c487831a1a496c33a4fc580fe002478dd04d19ea3842004c0091bf33914714807f1b8920a608390a51f8d16b624885890f0648ec686811f8a0a427a067c7830cf9013650885890e8214c427984e90ef6033c37780f723ae0bcc19690f880134fe40268009023e16b46fc8dc31c6604a41f4867f02720b4c4148d058d4a38da08fc5ad00fe047a680c3c9235613f46e0411f9b9e36fc08f83e90cfe04e416988451053104c2e4882908c22e6a43dc01723ad00269fc804d0b5a00242488107108b1a946e94829a6820b8c16d83250c861b5c17a86068013143c9fc804d0b5a10dc03f8491020e38dc2048d011a0a37e47e280088b5b13fc2d2c69f1ba913fe34f807f1c7101369fc8dcd280601346e68e83088238c4701811b0957096c23fd3171036201ca0f41078826027e2e483de809b3a24718941d09223a24701811b04b60b4ca108413009a3a14281857d2476507c2988e8d10c21dac1d2887a809b096c01b8e871c060b4c0d2804d108a06e40de404d8a76041a004c2d304b600dc22783c9262e204c40b889510523c6c8e28009000e0134851809f0b4a16b4233847f1152453447a84ff095550861f4867f07be17242e993191d0e0b8c2f48c76a83f468c968541d9a3a3484201849107be17242e985c11d0e5066508923b28271a8c74654039c62373470183c9088609746be8813275a504ca01869b08263a1aa09ce83281713f470d540388860f247018e3104ba35f440993ad09ea206c472864d09220f7c2d0866d0d3a1dac8f58e8ca7f3399c71688c580fe372244dc89b118a15129f8c085067a200c42f92d0a7af090c9eb53ef9cce37349f4c25b034a4ac470d53d7867a4b429e3c5b11b9a3a0c12e880ca71709b468d536b863e083a587c80111722c3a9b2c71305c535f601a8d7ca6b716840dd531b822a4c5e01b931aa62310dc22090aa98ff0b4c63f52ff888610d478652078ca6069490348c9908623227a4cf49117106e630f81b8a5f7281c0da8a16a5a3069497f52558a02044419e81a50ca6090c98a8f3ea47b0b4c0de50ef8de621ba851c12705a643bc02f50a180b609ec94948fb849623ea849c4050816428a6a0cd412176101c8494d41880a102c8504d3f9a8234fc186521787a2109c33c931f0ced484601f92171a350f6e44683daa38310c421c8f1e9e6711242238f328837049c20d416b8db205aa8d4c3b70b1a06827cbc115025a3e5a887c65d0f5d42a666e8f4b0cf9400e24a923a858b15c41624fdf8ae642a27e5c6dd23513f1609081271bf1347e246808d016931d602f93db067a206c4098063100e43c407dc0fb01fe002c11cc421047123c60318fa4913f04540969002907304540908fde88f3140c1a443d7843a085c186409da266223c889879108fa20e404293c702764c5c04e408787ae021ca0143d7810e37ba19fc07500e23e7a15ec2611f95021e7e08087087a00e47e28c752422380c8e093ef00e238c468f8e03057a10f401c812700be206c40988170b16212c403887d112a22341ec83d70e0211d423c8d0d0ed648f4130867127d246bc2d382d3034a3a2c1bb81b9221e0cfc73a889f11e24aaa91ed1031f963a2c7dc93e8a42337a463ac43d007201d46ed8c75238316841ec938b112531d603a8c751bb60a2c21e8039024e017c40d881724be162c43e888d1bea0f5c23a8d0d0ed647041308de105a60ddc19e8ddca383440c8c5c6a91be541263c1858d1a193f167e0808704763f147e590489f8b08ec7e28fcb843e172c9ad92f2883704b47e540878836500c043516780e238da7bacb3f0c85379e8d78e248837021c0df8de71f82021c124843d0072106c7418f750b42488a7bace83087a00e47ba867d04c23914096805f1036201c8d78e8b228f196433a510fa39e0aa44fa4f759d06443c0788475087a00e43b59167228e04b402f8813112a3dd425392731d1a1d3c742858509d613b431f9210a2cf03c420890c91af63a143a78e8ca21f10f401c92d107ad43ee383878aa193104451c50c3a4aa3a3c2b48e969bcf021c6f381bf80ea06fa6f3d0c91f81128625085370efa462a20dc075010d106620c841b156d33d60d292b0810f021c6f7487f8a0604bc8614087a21e021c6f4474f887a00e42cac12d26aa28ba043c2491f82459c15e843d00720f1c67a8deb025a017c409881721e2225444683d907ae1c0423b887f0e9e379c2228ddd09fa20142ca8657184e001c04390fa90ff10441248fc122ce37ac078843d007211d423b847b147237b4911874f89ee158c2238cf51f820af41248109087a00e41e38291025a017c4098819100a444c2ca851d0e9e21fc476929d22ff1b0c517c773145d28e62c28a38a2cf4324887c28b1bd1) (q (ReplayFast.packedGroup 6 0x1736022821f0b992c06675807519e633ac0408d0f1602344c675803908621d0c6818d09048a069488e8cfd022a0cf498d826d102631ac69385012489340e697874305fa0bec17882ff058e2854130895701aa1a9469a4d0180a60ff2613c12f01e24722580cceb16021d0c16382cd086e020403a8d2f1a1e33cc67c92d30086348c124812d0b9e342498b881319fa43c49934b0199d601d46798249006a10dc3a18cfd223a0cf4136881118d6140469348f1a1e223c40804177858e0b340bb4a65912a4aaa50ac261043e172c0f149d9882217d432342cb85960b1c02081e6918b016c16582cd079a4cb245fc65924d922662e4840f07c5219e301869890bf172433a480b8ce6178a3d0c357252d1d0e681807f19d51b462028fc08b9f098416582c70bae07a22e6c2cb058e482204fc40f013d16ce13f86590d2513ee5da83571741002e01c843d0492017c9588813001643c461344f984924a72255c441087a41ca251d1bd0f0a19f2044c5c72359003610f82610b964bcc0f186490f0a4d0a004c0010111001634f80011cea00246e68053000a00349778e66801b014c90984a2800b3a140068005166e3a0a002c25f0242110c3269301117222fc50a881d000a017a006ce8504be0484221864d1cce00e402f88131c3643c49e7800d23d9128e4338108808f103c57640098d3e00240234235894614d2026c59b0c01002600480011c06373473a8053046a2064889804d1d064c049778e84809b000473a8053081e0ff42f98d1d1a4219fc02694108947130429b448d8e2e1bba23fd0b10ace42e21f7c743066d0136207920d25fa124400b85cd0099002634f8008811301fc6e540098012011e34d8e868013000473a8009008e0224326805b079a4d2402989d91c0637347338e45046a04249e3825d0b62206c201869d11ca4b741fe8e8d0cda17e43b584b723dd0026044864d0002380c6e68e751cce0f1c11a881300123a0c50a8b011d0900260008e750012399a11ac11b006a4cd2004c10908063474690867f2822014c1fe85f30bf24b7458084b709620022044c43b25fd002610f912f27721d042c485cf0ffa43e43d086ee800300047188d05001248b40008dc31c5a022478d8e28811300046e18e2d0072022471c8e31086e340c683800907920fa433f805b00820984246821f0b9607941248e33005e4a748fc8e348113000434f8e308003002404480010347100c8f0400181120024000928d00fe113c9e480430792016c6778ceb1b9e15c4219869f1baa17241f38475091e128c32991bf0cea1dac92b80c589ea467a000c089001237340628e8703463a0c09180011d123dd472282451b9a3a0c220847e8003097c220904d0246113c02f8001281622620d1ce871a3a348424f8f170d363a242e085d3283103166e680890012031474184410246068c2558e44834717449fc40c5a7de022604480c52216202a062c089251a0fa40448415001219fc6e68df91cce3a1c020925a81130fa4044914100fe0fa404491410346399c01c82491d06048c220805f103a3a0c22783c90ca6502c45340898346400c46281a3200601fc0d1900300124fec8c481a3200600249fd8dcf024a37146e79003086200240488089282616849088687280502260d28653007e373c6768ce90862113c1e48209044629942d985a71a02225c7ec804907e20fbc3438fd7046a13e427d84fd10be1b4440180c501113f663298ceb19de113c1e4940324521a1c7ec8dd09a0334046e754138d5237649cc85e72807113c1e48d01112e0fc40038dc109fa26f29fdc8c5079201fc2188dcf0b4a33ac677821f008209842e592f303ca1dac092802f161e47e46e8500380120f246e68d211a3a3a0c6fc8e67087a042401c8041043e3a2413085cb03ca092494e802f23f23a120d1d00303464a3603f8844a313090c6e25003834601fc0d190a5001233ac0d193fb19de34348018b478b8e4a32246c041043e098483685cb19be4bcc68c84270852196c0f2918927da46b40d3848d08e6181c5a353fb8d3e01fc6ea473b880a04220d1c00907d219fc6e68df91cce01040d1873b082a3a1c92dc1090bd23a24130925b0bbf08b498c85df03c9068e020821f27f63a2413085cb03ca09240d18e1aa7f710f401c810908061254326821f0792048412f805f1036204c47293ad0d3a13d47468589277249962d092650cd94fe6021849908260f929f8c5d715994fbe00493c9882623a29dac21f0ba24ee29abc7730a39470621e91c0a3f34874020935703ca2aec8c481a7214247e2856c501215a15aa91ec6a51c11471601d81a52479442e20284091cd9427e0d293f09bf34fbc722480b87d2202a004cdf9001237326bec327276900266fc800907d219fc6be8e311d0e17a484f8e67082a1cec0848e8904c2194c88591c52632496e1248c46a38b098406794131d0d442e21e8e03089e0f2474191331112502c402509f9c063a1c84f8e8314ea1a6c744509f9eea3a2401a844102364cd4826c3c91026502c9d64f75808a347469092389afb37e400483e90cfe087c8268d211c62380c84f8f751d12442c2d094110212100c21e80390e8216245a5830705ea03dc12f84f31afa11d41edc3db102d442e0848403043e19fc8854f75843e09842e592f303c619dc3898fab05be196c15983291ee9) (ReplayFast.packedGroup 6 0x1c9c612895b03f243741fa85a900b20e445404c258b42186c612495b92b64fe289ccf2500f23aea854c95b035642a402093f8a15306ac2d081e5034e256c85492d7060a38f2854c5a1058e44bc39383769f47168460e4ebd9f2e3e8c75e81191d8d3e5e0938f969ebb06ac19381c703b20ddc39385a9040a437466b803096cf2d9c5bb835b16c9335e16f86d9011d256e0d585a106ee0eac39385a904060ad40ec8c1d015e30ac2898609064e03c466b82df0db21b5c2ff808f131524ee35186bb216d144e2d081ab0c1202bc1938015004e10ac398895b03ca30ac1308c1d06ee1c9c49d82df1f561b5429b8af9032a0eac1db85130b52335c3d789b31f9a3cba66bc5fd082924ee3938731085a10ac0d58609015e0c9c16382d901e22be429985370fe24b5c3c483010dc636bc30041ab864e33749a08cd706ee02bc9a781ab264602a42158537064e33747bd815500b6182415682af21523d7489c80f100b62be40a9893aa273182489c4cd7815e4d3c0d59323015210ac29b832719ba055421691610dae4d0430482c719ae0ab48748dad13f1335e054895b199703c457c495b932618844b141ab92b606aa664ccc90c26189466b4cc99996184466441ab864e18241149323064e458436b934119ba18241bb8603079a30741fa81ab03f1256e19391610da64c8c05480a1015a4d3c9a08cdd14ba02bc163895b03ea43741bb460f97d2183c5ba47c3974e2eac3e18bae970f2f945d4835b170d43760ff941892b70c040118425084e14dc4ad82ad055e19d456e80f102a643745478a1706b2263286ec3cb0c123d7457c896100c625b24adc3770406109c33a895a984b27ec30f8b2c86ef0ddc86e8c2519ad507619382c7079a47640fc45158a2e14545735419840a07e2a09d35f1cd935767e08e6c9ab701e47914bd7a2ce37ba442d36b0de62212368d0ab1e5a4264368907e910b22143964bd39a86356c0028d5c96b7097c3ba8b8a96b32d645ad8bd30a862f7a5adc5410a7e2f5a5accb5b16b214f45b1541180a209dc037540ba816416434f9052a8171ae4350907aa80f014403754038eea04ac23e8bcea7f72e145c5851117054fe619380f6965f47c466e41f9815a2cba0fac1f903e9151e2538546a43710fc90d43ff8cc210ba1a4c4b3225a0d240a683fe90ff125443f53ef887a0f6204ec43901390ffe1ff91d927a349649e853df876e4172911c1cd18d107d60fa80308f5b1bd430d872e8ebf1d7c3d6510d8072488a089c05b22190276089809ca7bb14b43c6481fa586207c1194fe3867a3fba654c33d1fc531f663e834b19511ba637486e30a194d661909358a7b31b5437185e2a2af1bdc4374c258c2a30927abc61b1847455c39743778c4e184430d8c2282033d5c7ed8fa700c6040443c8376a7a718d40ac53cf923e4f1e33f8b3ea75b1a2431391571ee94e263aa91e58d12247e3cb86c711de247a804d11310c1167619e9008835707fc2ce81aaa1930f2c91391e4893712cc07885852736104490990c91fda13c424d85f30e8e1bbc8ec850b280d4dd632c919ea6e7080c301536789ee205c9b3503f956e229a464c5a309e5151e81f88c90a8d4d4e2498fe0a44b0f2c9128c20a6a30a0c03752bf9f4a369c119515b91ba23b28abd2bf0d8d43b60f78295042531a61928f4a98c70b1c192830c989f0e748764c4d839a4d024c3c98706a60db41b58bac930f261c5cb837118d1261e1ad8359173d260e1b6835b18c5257e4c1895f0a7e261a5fbd15b22ad2fd65fa8c4d17ee150c6294bf5989e2fd429e8bf8989f14fc2a08c4ea65b0d341b3835f18d14c9e1e585c1235945ee2c7917a87b710f41ed45cf808a173a90bc3cb242d27b610c89eca6030f249ef52ff8d724f4a979c08127b94ac604093d881fb125407e52ab8d724dca94ec6b926e940c60c293888ae315c4818528da6924d428d5c3c92355440611e9100a3f3170c8fc4df98e0a37e2255c437095529560a68a54a4b70984979441d863e10727bcc4391ef135ce3a18d729b4b2c046d2498f8866263a8bac3cb22e9495e3af842ea453103407884991471157e266855e8fa31f44955520994324a2486a517b876a45ea40bc3c9275916ee4098817112a2234955860b07b102262dd8088917b0f6445e851ca3f306a48f7c5fb1a6947b61368694a3c31d042098646a393198461051c788224f92599cee7009e09fc9ae8b32a33b3b9c029919c9133275400988988a4311f4290409d807a027288bc129222e3e3a8d8c38f0736067a66dc7db19b532b63e087c90f7632b266dc7d519b54496156832b27650f6e01c83db00bd1a2e4a49124809b1a2c101804ca3131e0c8e3419ba27e04bc613934f0335447623a91b0a21709fc7c950f9893e21fa86fc01300ae437c1f150b1a5de004c906504d88824d4a801c1ff0b3a180a7ecc09326113dd631392189e37065496b83bf071e0ad26fcc313012e0b5246dc71f0b26236a5d0c25504b640ca5bfc30505f646f21b2cb7f06ca2e845cb834d17312e861af8353174133566fc8b9c994f3c6c7ba8ca70f9233527bac7c70fbe32ba78dc7db0fb21f0465540cd819603340344df986a60dac5d34d358cb6167a697c4c509b60fea682d121073601a22a5c54b085d11be3c1927081a711bc069808e956f210c4328ab69a070e4c679c38d0ed1)))) (q (q (ReplayFast.packedGroup 6 0x50441eb83b7045a26dc36a83f709420764155867d08362f7c5fe8c0c8837184c6e98149083507660d382b503b209844c580310b3a1b444be851515b512863d78279056a0764130885a87ef0b1c19381010da61c5c16c87130e1a08b4057815517820b3c07b8189075616a41eb83b70dae004c10083f71576098442d84a097fb3f44868940321952f06193822d1afa23a60ca80f682030c9c16f80f10201216e163872507ea0f5c4c594110b3a0ad40ed89b71aba1b4476f811917ad12863c682cf0d2e12842ce85a91b7236c46b5811917bd167610b898b056a504c0ed83e489430b1c250859d07ae16a415a941103b626dc6ae459d9b7236d43548da289433cdc42d8f3882030c9c8b0859d09422f0416784d309ca0402167c21f0c92191c0ed8b7e82030c9c8b080af12de497429c821f1ace0b7c474850f015a024416782c709d21d044e492d70f120c041c9838f0a0e38f46d78557150208ec0ed810116ae2ff4607c46315652ff66618cb317fa32f4663870125b52d5e2308ab282031dac5ac810116ae117c74690b50d3a42da5abcbc917b211841ea907482032d5c5de816f02012f06057896f0b3a0c9c16f88e90a1e02440aa8bc109ca13342c489c925ae0e4c5428c0f17862eec5ab8bc717721bdc96d4c0fa8262ffe96e8622978325bc2ce832705be23a405080ad02aa2f04a0983cd0c464d2493e805321412f065428bbd08c63a1a09ecfef20323dcc7f1813c96ff305415a44a1864e0b7c2ce80a112de458405782c704c2128433e92610f0614cc96b84cd08e62dfa250c5c317824b5c1828a1122ca13342504bc1a72e1e0c2c48baf8e461c943fa4b8d8b9619222cecb8d0b3a4b5c1c7832722c22ebc5e0864903b60ad25adc78d16b62fc43b9877121012fc65f687c117e12d6e3c69085211a2d6c78a4bdf97fe1f4c3dd8bde97ff2fb43ec8bdc978325bc5c692d7064e0b7c1c9838f0b3a315c4e480a1015a458405784d309ca2d642ae8bc104c20ad25e0c78d071e0e4c18282c717823d4c34a4bd797722f142888bbc97832c9c7478bc11fb6405c817800b1dd92f0674f87730ae62f720d5c1ab1fba04648154baf864e1d2496b839314ba25bc0aa8c571d4a2ebc19e8e20975f2eac3e08bae97533f74777833d1781167696b838f07260dec52e832712de45840aa8291015e0abc0ea821f185622ac62b8c0d17522f445d18bc30b3a2f1a5e8c3d5179a2e3c5e88ba508c21f049c44ba997fe2ea45f3859d8f8216725c6c32722c2055416383ad171a087c5eb83d6971b0eb41938155171a359c5ebc30912ad2e36163912f171a09dc6334b8d864e0b7c050896f160a2be48b080ad058e44bc4c58155015e303c0ed82ab136e4ee4a098b8d16ae2f5c0318eb8981f262c0d382b503ca30541008b2f079625f49f0941296ab0cf409ec13d16a930367898fe3178309245be46139fde046483f41ab824a042c8004155815e0c9c163860903560554391870d0b46139c27282df12de0eb41db912f0fde14e41eb8c0d15f2184c5b5897d0c2a43745e046138c52184c4b290dd16e5303657c897b0c52258a5c0cbc517460d6c5c0451385be3eac38b867c89df13bc313861116e513be5ba861517d10fde102860307ee13a21fac725072616a2116c18f01ed05561168513181e06ac60682b503b60ddc0e381d902aa30741fa84ef06023d72277c62713e50fd639381ab0c120b1c2d4912f07220eac1fa84ef01424df40fc83cd0c050fd61fa8c1395020162606cc0f0a2629741558c1506ee1c5c4b786270c222dcc60683591825303e2898c55182a0ddc38b896f181d30561c78727040616a2607cc550556144c3048a5d064e0b1c6318c1518b218546074c15982a185464d8be8982b2dd41ac8c1498c71c9c6858eae98ab144c62a8c630569315e1d58af897ff32645ff8c5698c7144c11681ab0c120c9c16381c703b605545968be3183a0ddc3938c6321ba07e41fa86030c0a197c6d74c63845a297464c8fab06ba336262ac32718a9144e11681ab14ba0c9c15781d50a26326462b8bff18ab063c05480f697ff0d645f145138356085c0ea82af045a0c9c163851301ee02a45ff89c9072244bc8748cc909c631546694bff83560c9c28980af03aa30ac0e18217045a0b1c631872721d244bc1c9832701ee02a40488609015e189464584e3099a2efc65a8cbf17fe333457c86f7018e150c28788b099170c9c07b815519162c5466181f907ea1052645c7d908c63a32631ca5d03560c9c28980f701520b6405080af03aa0ab41578c2b042e08b430482c71992138c20a8cd324fa31541eb912f0726333c3088c8b0fb22afc64b4c558c22118c62a8be100ba3542289c1ab042e0754157822d064e0b1c0ca83ab031e0edc8748c6319a618443ec8c5517c201746af422d83560c9c2898217045a0eac631893b8da6187607882de845b144c1578a5d055a06ac2d080af064e0b1c07b80a101520b64615822d0c3a138c268893b21d2186c3058be918b2326e1ac8c9a927749f4182839107260eb4667855d19162acc5ac893b2171322e35286bb05163cf2622c16f1f4d187630d85a10c3a31145e183591915333e34a842923322a4a116c327055a1824163841512b643a411681590726197c34a495b8c16187430d8cce8a273e8c28985a1035642a40e382ab06ee) (q (ReplayFast.packedGroup 6 0x76436684d109c61b841c782ab01ee028405686d100b2055419381ab071e0c24949895f11be3a62370c0af0522055402c86d1035a0b3c52e8101080603dc078813d03b21b3426884e30e561cc40fc81c7034e1d441fa8b590aba092479841d9855a0abc0ea821f00de3dec5d481d9181904f607b80f10da20164080840302aa2974057813d055e075410f8f7b1752303420a8053160a076604381d8827b008c010801d01ee03c408084d1059e1cac05680af0eee3dec55d813d13920e44582854300a21b8420a413d81ee02bc7bd80f10da20164080840302aa297442d83f500a20814321813d010e0764777485b8556008c00e84d109c62d642ae8e990822190c86e8c128eef03dc078810109a2138c05686d100b20c9c90f8777040238f41fa885b00ce2c1242dd3bf16b234a23bbc327243e0ad2366c96513021b3437b8c1524c607c44c8475196ca2e0c1858b788d9b25b44b2830b13010b3e07b86d100b204040aa8a5d015e138c26880f109ce2f6c5ea8bcd17560b3c1fa8bef0a7a1d44366870117c607545ba877725ae16a43db872726762fa448e868503e223742f5477797b62f545f7853d17560e445af855d18891d4636880590202139c2718bdb09a22f5416783f517de14f452e8bab015e2f3407880910ea20e445af855d018e24fc7d388b1116e15cc490933a8ea3016452e86d10202139c5d582cf07ea2fbc3aa84e317b613445ea853d058202bc5e684670e4226544c980f101420c9c96b85a90f6e1c9c99d8be91236247446388b30b2624fc5f18b5f243e2cbc0ea8b0500ce0ad2167c05914ba1b4408084e7175626544c980af179a13445ea84e317b603c40488301034e4b5c0fc87b700a22c145af80c7127e14fc45b892126762fbc3f28bed0dfa144445840f78da201640808155052229740578327058e4c8c16f8fab059e06b436986f10e1a1c5c27180f7075606241db925907ae07b4a0887510eee20e65f68b8906b62eaa3bbd26316cd1d460d68291055609843a88bcd171e106c5b647518ea22e4c5f68b5f17c62f6c03186670a223e223a8c75108362e543e688848ea32dc45bb8b6f0cce1f3428890cc8e6325fc4c98963061625aa368c18f015204c22a1c2c72692014c2a184008b4f169c8b38d5a8b4f3d648b38eee80b301640aa8a85032a03c42cec1051afa3af228ac121022a3f4a167c4e31af901663688101064e169c38b8cdd0c72172c2e8859d060a1b74392851500b21e3c3fa92d7059e1cc40a4889e8e6304b46c842cf86120c146a981191a7d016619386d10b4e337438b82df0b3a145436e8309014217442e582cf020a040420180af0a7249743c492b9076e16fc8f8841100b22f4c41c8109024235c22dfc4250a65167619386d10b4e1c5c16f8cdd0b7e072c2ce82cf020a02bc163873114220ad41c785a9040207e452085330a6e1dec78d4731864e1b442d3871719960b7a368c105020202bc19382c7043e31a48b084e30da614e462b90d68b4f04042d384e70c85169e5bf859d820a16740ca85a701e235f2309c0f12645169e266859d95f216740828101015e2c7a2cec105064e3d2c0e3851504c2076c7d58713055e0b3c0aa80af058e2a1457c8cdf0a664974212875b14221e242cf8543a1ba44ba28ac4e302010b3e08084e3085602bc0828514820304043988a5d059e25ec23091a312e50b3e0808731085605540578327059e10ac28ac53315f213360788ebc859f065457c8a850a6e3d2c27282ce883707bc931430b83de4dac18f86f725cd0a2e145830a87ef000471743e59b7a373403c8dc283b33ae45aa8ede83570fd42d48729277e36cc6ac824917e904060aa8a5d015e0b1c08086d30de21c4c386871703b24c8c04880ad01520f940d583f708360abc33e8b81170e12841ea8461207a3c3483c825b258112865c18ba506b62f3a20dc50f0c92106c2308e8688372dac5e18ba3178a29c420e87cd0ea223043bb43f78a7206542878a850c9208b4157839107260eb433e84cd16ae0fdc250841b19724b5465d87b910723cea250c37119a1106e20d83711981106e97288a91daa4534481841b1802300c3dc872c8837150c07343f797e630fc62592db188106ae0ec932301e206aa116d0d70c9106ae11681d9264602a405681010e2e1c34389815514ba02bc16383f7075a34ac0d581010e2e1c3405782c714ba0554369871303b24c8c05680a9045a0fdc1d68d2b225e0f942509413283a07fc20d84a1977a2f5c23190aa8837504c680862287ef4b5c1fb82af0c924b5c1c98c5717be3a921fbc38f07260dec1f282910cfa0fda116c1010e2e02bc0ec9323015a0f94054870d0e261b4c0aa829114ba0b1c1168649055a0abc86b867d06f60e4c1d683f798ae2d6c5c38bd1170108b60ec815502021c5c0579323015a0f9473681d902aa392c0ca81010e2e02bc99180ad07ca02a438687130de21b4c116838f0b5207f4100941d03f2504c542897c845b06540578a5d02aa02a457c84cd032a08b496b87b70fd60fdc5dd8bc717862efc5dc8ba3178a1c84233874d0e5a169c160938e87ef2ffc9af422d85220dec1c983ad1d4a2fc41168bd117c61f045f3422d978e1ee45e141d982020c9c16c88e902020b6436c808f058e0c9c0578a5d02aa040436987130e1a1c5c16c8bc1059e03dc0c483ab0b52) (ReplayFast.packedGroup 6 0xff24cbc1d10c81264e34b86950b36180a4bfc039022e13f494d497d84fe27b410f8ee715020ae40098021194525ee890804f056a4d741eb496b854a0a9c5b44967949a4bb24afc7e124dd255e197874892770e4c551492987364de2173cdf91bf60b9a463c7e507752306386934281b303647c1475f855e0efa375c0c308ce025c256892901c517363af89dd0cf1113e12192d0818b031412e8d12859b194c22788a684bb237468e8d0f0e86052467540c592760bf417d82f105fe255c6878d1d160233ac2e680c504ba231a062cd0f19d6468468e85cd12be2c0467e82cd1036201c0628d1700a63b9c34f88c0859b2c0421a8743058e0b3402f811712ce4b4c69140c5888a0f2458086650e8610d402d86eb0dce204c4b592350cc6193c062880492d7204c1e48b01086a193c67d8d2692cf33f40878cf892c7104c6bd495f806e34224adc61115a124ee68e86b11601248609d92a2923732b466d8cb091d3063403448df8cca23765808d1c918f09346a248c58b02052c50048c1918a49f4022826d048e360245bd301102522ce42c890d02d11ef63dc87bd18b922c644189050e6922a66a7807d1ae520e668787c39a3a0204675473193aa004c2078ff70cc22c9c1f1846915551b862e990c88da315bc2b990128aa3154455145438d261eba0e9c5431cb102b60e980ac8c3b18745ba862917851876313862516d510b621687d90fa62fb219fc61d1d7e0cfc7a0461d8c3a3ab403c8ec48c3b0cfc03f8f448c271da4520460f879619e42f1460d83e2084a2cec3930f610f9614583e48af71d84883451380da3db2216cbdd0f9a2f6a170c0811bb1074e0e98d6f010235d2041c0831e19095e12b8bf682370b847da811b20290b8609181291f390a560c4806884ab4ac49798e56840306c472541fd9b1e02046a541f580da3c2a0e9c07d00fe36220aac42b084a00c2057c25517ed02b66a18d4701063542050cec71f7e02047d84059864e02bc52e805902aa0c041dc81950312063c0fe81f703f6501c10080f126460b7c1708219039a1c3414a8b870142144c9fd86e1015a128441c85110c1a2faa050c059064e055418083b9032a06240c781fd03ee501c10080f105c24c8c0e681d3052a02bc29c80a10b3a07d433d857a83eb10b421381f48b3b259c4b481f48af7092478382571ba90a56057853903b108060aa832700b20c0436883b883fb07f402c832702aa0c041dc80f100b20c9c0aa8301077206542ce41fd864e01640aa830107761edc1dc818f032a2974057860f0c3a07f43b5820117922f345b686f302d2242447782a508c61b242508667243e2f2a100c32700b2055418083b9031e065405781fd0ed614e430e860f07761edc0ae87c30402144414a8b75054a118c82f42958a221cb448588cd08c615ea100c1ed17b62dbc3bb82a512120e1c9b581ad0c2507f630e860f064e01640aa83010772063c14a86d103da02bc4cc8b95179e265c5f68b77040207f43e181f9054a4c8c0d69262852b0c9c18083b9031e06240ca826d280e1b445b08b7717ba018c14a84631ecd1876193805902aa0c0430e83b88c1f0c9c02c815506020ee4307861d8e1a1872307c8a9064e01640aa83010772063c0c48195015e070c60a94070c1e1b460788faa8c1f1b4429c87310c1e186c5b848a9864e01640aa830107721c5c30e485b92f625f4018460f8c422f945c88b5d17961444031860e8e632f345f68b930e622dd4288860f852a3da20e1c1c30c1e2f8a0e1c1c316e218345b941c38c2e18845f0415580b205541c881c310b5227e3449290910b370c97992b1201d216e5408f6c8f871bdc37e8bec8eef189c0b4475180da01da056cba7015a2f72398cb5f00c62e4a370c2491e6e095c78440778dc21cc403b807b20451cc67c080831eb11b868088f6b00f2418a368cbdb17b218845b746cd92b633222d4d21f0cf1157621585328a8704ac08c8f9087eb04647ca41d987ea076472c43f5825a04ac6df42cf9c3a04546e741d99bd601ec74141c7825a04647694155864e01640aa41c380b20c9c1c78155877224ec2d4413d80d20a12080c24927b503de0c4839102ad028619380a119ad02b61ad8b8480b30c9c05691610da60b1c09e912f075a1b5407b80af19ba3dec9a793410202138c26887f500b205543da84150357015c9cf415581ee0c9c05691610da61b5c09e83ad058e44bc02c934f2682040427187f50f46134446f8155015e33747bd81ab283a10520d5c021080210520aac1ff283a17fa02cc13d015a4d3c9a0810109c61fd4268832722c21b4c163912f075a1b5466e80f70da201640aa8291015e435c9cc85f70f6a237c86e8427131a265436689650cea06c41348968827b03dc056934f26821b4402c81011392138c26880f125ae0e4c5ef8b590aba3a7a056c1ad0da201640808155052202bc16780ad079a0f2c366821f082902b605689c901ee03c40508b050202016c09e84d1015e0c9c163854303f22cbc0e181a71ef644bc66f8414815b04f407b80f10202134427182cf0e5606b405086d100b2100c0aa829114ba02bc16381d90d9a02b40d5873103f2071c0d3875107ea2d642ae82491dba355419e912f0f863cd20d5c2ab182a190c8f8805b12ce09241f240ad81ee04f4057829102aa016436881ad059e2974080840301e2))) (q (ReplayFast.packedGroup 6 0x14862e185cb252a080c5ea8ec28a3715843b5851b00ea02046f28b811ca5146e219840b27de223c88986a50a36381c09485208a37111c28d8075010238346fe8ee71bb52fbe3b284330a322a342b080410066175c3b58dd11b7e372427b847d08164bda5c0c2b504fe0aec94a87f112ae307a3b2cbd91b9e14645ec81d700fe1aec3528e331d2e01d40408e951bd6442c72c4519951a15845ec80410bae172c339876b0b421d945c085191d2239b47048e99088e146a5c0c7650026172c6014765951a010400d80150bae172c337876b0b422e0460987651aae35645f747658ac211047e19077025211f43b28f7898272f642e590aa97032a342b08bd90082175c2e5876b0b42304c28c4a5d802a004c3378a5d25bd14667968ecb1e263cc427b843908fa14647bc451b89ee1104094851a951b172c5468b811d0d304e8558fc320ee42cc606c12908fa13dc5fa4b81951a2f6402080130bae172c3398b811807374c03f80751c6e49246f74b81a59230ec7488dd31cda382474c805d09ee158c223851a951b01040eb80330bae19bc339876b0cca2a345808c03170230345ea92b31876304c6e4807f00ea020435d8e2d1bca394c8858e72982710cc6098dbf1ba211f427b856325ed304e02e80750102304c27b85631179304e72d8ded04fe0ad2608c7270e46307a5eac0150cde4b7c95d8bd4981b1e9c3378bf10d212e0654685d71702102c5f9c6a51ce12e0654681df03ae170c2e586730e1e2fcc98c846317012fce5f9929524fa0ad47b64c03951a2f646018c0c97e7307c5fb8bf2981b1a9474a4c038cca2a3458087a70b86172c33786910e4e2f545c18602980301d46f54bd5802a19bc5ea92df0eb64c32546ca8d17b23a0a546ca8d17ff01047014a8d97b2010400d80150bae19bc3878a8d094a11ac2174bf588724a847bc4bf397e618546238c7706be32925f9cc0b18220d7c60b4bed996e185460c4a8d83be075c00985d70b9619cc3b585a117ea11f47bc888f22262a3446f8c1917da185465b8bff0eda1fbc5f94bff8e46006c00a8bfd0eb24c32546c47d0872232c8968dcd1d0a04a45464bfd802612c41fd4bf78fde255a5fac5d71ccd2fce61f8c7106be327a5f8c727003600543378bef885e1d64284930c94bb29741fd4bed9832189c65c4beb82f2475a5f4cb011b412f6e5ed8c530f823142137d05904de3dda239c47326192f665ec801b002a19bc217852311be14942e1870f14ba2844274c72309d12f9e124805e97cb3dac0438f7297b31c3c339866f0b96175c00a801b17b2004c2e1842f14ba28446bb841497b71f1c3ec8c5a97b31e0c16482f105f60314148823f077634e467e83a318612f4e68987ab808209746758cf91a46090440647a78cca23743d381df03ae170c33786730e1e2f623d3c5c30cde1c3c33287a70f561e8c46e8bd28f4f19bc00d80150eae1c943d38ecd05f629c498647a78f4e1f943c1866f003600542a593f517b52f8615d8f6c97b7077c020867317b52f660208bd913ba43943c187e517b52f660208bd90f061e943f2888717b704dc1b24bd98eae004c5e9859d073e0e749a882b31ed92f5e18086030fad2f5600a801307f611b48ed4bd3a4de006c00a87250af610ba52ec7290eb62972302cb6107c5166e30186050b362f463d5869486330c648c283a8979f4d0405c4bcd8bc209842ed48a7878e10c44534929866224a21c5c38b053647925e5c52f16752f2618a87ac8f1f1d743c74bc7849a40925e2d38504292f0e3179318978305f407243c1871e0ab41e04b0588c6395a456c8ad106e037a419c2ad1609083606f883304192efe725826121752ef68d38548977705ec06f429985320dfc1d44bb986560abc1dd4a35831e28d25d5c32b055e0ee25d4c32307712e9e1c782ab07712e9618d83a91f421eb25cac6870526456c3634b93a3b210025c8c025002a02ca5a1cb430e652e3e8f3806e9713026404a893481d325944b881b5131901660748058970f1c9c101830c97071a4410186949703306c30a8cc496ff400c30183d1006120ae18683d7105607fc0f047458f4641742c18a510d2e0eb41d984290bee1d141864b798cb21a4207bc0cb01ed235e3c182611a1a19e494585d5237e121491d425784ae02be05788d71df52dde1ab8b7a96e7196495c8a411422044a5b7c42b022501ae0358e1a925307dc49449139e2e44dc4e2891296db141c3ac853680d701ac03f8e1080d701ac0968e1c92c703c424c896280d733fc67e8b6b1bee01d40408ddd00d638525b5c091268d0fe6394872707f1047e08f8ce295572aac97e459f8a0a141c55583df093a167a1a4c58b0a060d222cfc429142217cc2cf802107f92da602289c50ba226e41f38a939422122c549919e96cf032c1cf90e896cb35fc5088d1f22ee14da215c505085602225b0d22726e92d7e191832b03cd2d763bc877f14812d6e2708aa096b31c4c16f4791810a13f423e91331112223c878879122263d1a5aac30105e608aa45ec4390cf219dc3b585a111790a5e0f7829726d522ee37a92e0911b02a49914805a3f2463c377451b88fa0f1c28d88b911762014446864b214e3de258fc7e90f5d2c1619581f704492aee12a8dc6950b12c496e4a718a1210ba52ec46d2619293668282869403103452449d59a0a055a4dbc0570bfa) (q (ReplayFast.packedGroup 6 0x399c21b81a5214637fc6b18427084a1da41e58e69025a1dcc2b78c0315321ea4354833d1fe10ce63e987d9168904161e58339020a04b428d8e6886730ce412d837310f221f488d881b262e105c994437387b212a4618833904b600dc1e5802306ea0dcc3b982d3089e50047d984372276017c99e839510363d0c91988071f723eea227c25b006e109c1e584ab00be069440d8807089e08cc8f690828c3b0a4406283d1084e00a458d906d227a096c01b83cb09562ffc02f88192226206c43e83d9004618744ba833d1fd21aa47f88ee700ea3d3230ec76b07b20f2c00d802d026e311c1bc823706ea0cf47f48feb0c3a11d407880b8846f0f641a587c90fb62a7411b8a9486f31dac1ec83790f921f6c53b823714dd311e1ec8fad269e4d043ab8c1a988b298c3e58a769883288c3e08a1a8ae715cc5564c1b98361f243ed8b48987f1f045254c318f921f545a64c2b879604d44ba897919520abc0744c1b95821f0455c4c1998322af43e68ab898331f6c3ea8b44982f1f6c58e4c1387961452606cc0d0f9a1f544ca8193157130364cc8b4503261f6c55e4c039cd6390473484f7006e11049aa851c97ff0f2c09681151fd52fd609a896891f7485c3ab930c90bb20ec42e88fa81f70cf407d43c186560f022afc4250abe156a5f8c99107d626125f3c60907a20f2c5f889f70c3e189c5948be716712fc61e883cb0c22185430589fb17ce27ca5f7c6110c2a27ea5f6c62713ed2f9e3848bcc97b307ec30343d987b2238c7464bd38e26079a471c8e31bb1219e53d897910ce0d549118a52975b1c641714b8794a60d5c53d4b8593e6189c5964b81869a0d2c5034b6596ca28241b68a9896cb0d4c1ab8a1e951b1c9c18283090e4a0a1434c43d9879639cc6ec83d9151a2d9475283cd07a217fc1e5841515a63a042f48eaa96cb3a345388e6300463b9c3fc46d3863e2f121ecc3d90c1229c47318a8d010e37621ecc3d9004644841368a711cc601a40a28a8d018a1b4c5b28b811b7644446c14b818046448413b83d1079a3b9c3038d0515ba435c3a3864296cb008c890827707a20f347738607005e006c10f8cdf03ce190c1948adc8da70f647468a71018a398c1e883cb079a1b4c2f18b651abe366c39d8dba96cb008c034821f224209dc0a28d0515ba0ec490181db159349649e046d38046448413b8069028a341436987170e122b7486b83b124b20cda1ecca711cc6008c77383cd249201a40a28e8d08622a34062842720da2b24728803f16ca16845c083d91dc23c7479a8f3d1112194c9804b81807e10c412d93ef1126207402f8b6b1c1d2d96011912104ee0f441e68ee70c0e109c33b82a919be190c3a38adc959329c4731842720da39445388e63004644841368ee71d1a10c401f8ac91e7a402c12d93da959329c47318023224209b477383cd24921e7c03481451d1a10c406283c515923b846af8f35034a194c56e8501240608ec7eb4ac9803600b412d8d63078a194c68d8cf5100e401494390068a37109428d4a7194e23762546c3cb079a062c7394a7181023a324b5c6f70e591e46088879092a7017c28fd1150a3d1e4621c803d0f2122f621e934490cf25e453d835d15790ffe02d850b07fd1eae9448a1918d62a8c374886689f713ec1a5836317591e9e09393168cdf124420683de8c3b15bc823451b8efa254a28cc531016214d2277c5cb1ba511ce0788495025e2d92038c5a10ce6175c5ec8519080601c43d5861d0ef21e9c02081d7002e1dac28d82bb08e615842c7810d027225ac7808ec11e0e3b8c8e092a888e71ff4277884909b6133c239451b8c3a006c00a866f0fe210bc277c5a10ce619bc2eb8bd90a32100c03881df0082006c019801509ea146c75e8137227a13bc8e083d91112223c8789113117a3b1c76d833d1e7d22f645e91b908fa3b142b18ec889df3c347888f0f0ac6058e66a8b8480e329c430e877917b2077c02081d70036005400985d70cde19cc5468071085e2b2489080691a0a1d9c0b1813906ca0ee417b851b02ad058e3b39249028a14340b181370dda0d943f783b5170e13ba564c5cb00e229c430e8bd90082075c00985c30ce644848ce923f05764a5408681390fde13ba038ca8d0c3a075c2eb86731bca01cc0388e53247e38b2546c5a10066146420193ef11262074546844117ce04b4546cbd9008238145ec85d71cd21684019851908064fbc449881d087a049c5f34a7197b2172c74880410b96382453885d70b961dac2d0851b1cda04a423e8bf509ee3a62538c61d0ef22f64020801b002a175c2e5866f0ed616846ab8f2d1ab23b2c789930d08fa04ac5fa84f714e23cc252ec6bb1cc5237e3938f6d24fa23f410189c1031a0cda0b1cac902c63ed230ecbd90c39148626484008a3714645ec80130bae172c2d08bd317e24e5420a451983ae01045ec8a8d0a32146c290861d8036005438787590f1514862c387ed0272043430e451b8a320104290851b11be101c67c8a5d1c01237e02085d71bfd146e28d8bd90bae1dac2d08e851b9a399c6068e828f571eac6a445218a42146c5ff45218a3614645468bd903ae175c46f852117023a0a290c1d7002619cc29082b517ab44847b64b81983e135c5f6847d1ccd1d965c18ec30d21146e28c8a8d0082075c01980130b86175c2e586730e1e16843b2851b17dd) (ReplayFast.packedGroup 6 0x1db45858b3c8ed3135c163876898af1eec1ec4c458f762bda618c7bb0f8e2c82585c3eb0dd51da63918427084a006c01684e50e1a29043b4838d25022c2a38fc2a307b21eec55e42a387b20a8c3c98c3085470e841ec8c1918ae2d341ec83d1079e0f3463b892b0e121db44ff9163167a311418b82a303e22a6438f861509961394160837d161a256406191dc98ef315c07383d9166231142708adb07aa135c57b4c7195be2cd41ea8afa98d30f5458a4c678e3212925c4ca6301322b9a049cb8914b6024c4a24c5598b631525ffc01b005a13945ff4c638fa62ab2622c7d518892c2e05a88c08f971f2c5854c5d87a20f2c8fa4c5b8fbe1f2459246d1805e006c36881e898b30a9c55d47dd8fbe305a3e5c7cb164a1f1458e47cb8fba1f2c5a44c578faa0f6262ac7c71581314660c83d8989b0f441e581af036229cc59887170bc531163ef8b20984b0f441e585db0bc618ec6144c0382da3f52488c725084a00bc011802d0ab2036c8c6830d21ae24425ffc4d701692f4e017801b0e1e2f4a5c2cee707c9039e1ec80e70d6a0f2c7334a87884e23ee1c78dac81cf039c474c3cb1cdd234e3338a1690eb44841f24703803600b405984d9017518d66128b848b6b008c47442e5865e109c212932f19e60eea10acb350f822cb2082ca6f0f8229da073c105054a039a108c21505ca0842137d2fb035e06c4533423d957a0f641e68c190eda1f4c55a8aad07d6132c5544105820a0f2c729411b805e006c2e581e681cf041433283d9079623ec5ff823d01ce1c8c38385b50236135c26284db180629046288757188a09bc3ef89ee84df18d4137411b8b6a315c08d89e70c7e18d45628aef0fbe0fac57384cb15c516d63838723058e29043ab85b50f92280a2dacc4d179d046e39187070796046c31a85b514821d5c5bc83cb0746414c35490588b6b0e8c6c2426f8696315c53f8a9107d62a1a08dc3cb003600b44eb87df13de139449680b9012e0e8c7d740e7847a2ffc43a88fb023619941ec842707a20f3462a826f21c20e7433b86430c8249bc91187db0a762cb459c8a6f0fbe164c3818b1d0b6a43ac2a688d3138e2c248a684d501ce2bca137c26f18360f6262ac26f07b2306c5ff88fb0cca0f2c1e787250eae300c241423d97fe09bc47d810507b2109c1e583cf13be31545e78a0b18361c943ab86770b96120c6bc823d1b09315613789df11f60f641e583cd18aa306c560863f0c6a1f1c5508b79156a2ab434284cb20e20fac5544c5584de2ffc4ef922314a619cc558870310ea046c33283d107960f3439290e10eae2ad42c985b5114a240c9428ab90e0e300c5204bff84de23ec1ec8c5517fe306262bc3cb079a0e8c8284c5584de0f644ef87d513fd3146391842707a200a43ae8b1b21f5311e1cf8ecc97ff109c31d867492870a9c5144875820a21d47b6426f84de0cac0828943077507f60fe8d86979f109c31d867692870414011838f072201bc7b6426f9286280c5e781050796008c5ff838f072248cc4e9806f0d1209ba601cb011b19250e5e7810512852f3e5e7810507b20bcc19789fb077e1f043ec8a0313de16149374bcf820a0f644ff87cd0f7627ec9978a0291f7046c1e58e6c90eb008c890473f873a474236dc2f510e9146e1e883cd156a05644ef411b979e182408283d9084e0f441e583cd0db61af43518d8520b2046c28d82f5065e1cfc3018a410d222ad43ab87d51679046e1e5810507b21af46c286090db62f3c1e883cd1806306460d811b1856056461288fb156130ae59c861b1651300e304810507960f6435e86a320b22f5c5e783d1079a2ffc17a832b0c062fb65f68b3897af109c1e883cd17ad2ffe08283ba979f0f645ff8c0317de179c08284270d7a18445e78ab90fae304e19583ba8db7109c95c86da9807182428d8c03065e18544ef4bff8c120f645ff87230b46113c28d8c030e7e171c30586150faa27cc33989fe97ff182c47dc3a1020a0f645ff88fa98070ccc28d48fb8c120f2c1e78c19165a1af460d86731b0a361c47d4bff8fb60f625fac7250eae29025d0cba11e02093c77a4bcf87960f3482c85e920a121f638485e08e9310544f146db8796364c3518d968da324ac0f0423796721f045a04105820a0f2c11b8e6c8c3b109c33c82ab1831171e1e883cb079e30a42f091bc8a37109c22e87490e1219d2227c2f10db61d221bccad70c4e278a11bc3d907961aec733411b884e0f440148b1b230104161ec8427079604146c792b90d52365a082c3cb1b920414213906d07963902082c1050236096c11b83d907a2008c1e6828b1dce34148908ecd167e3104339904e846f0f2c0828291018a0f44213802902362c6c255825b006e41b49a0870714821d74609805f103621f41bc823717ea19cc615411b820a109c83683d90cf219d42e3811b0a36113c30e842509ae04c429b461d884a04c429a451b87b2113c212801b005a12545e784e50a6114562138425065e340c1de444f87ca30641bac0230556448208dc3d90796046c2278515026a0dd2227c3d9003600b422784d709ca2f3a227c3cb089e1dcc3688b20889f0f2c734437386722c743e68b2082370f2c08d813905c626644b8877305a63ed2082c291018a109c83683d9079e187433a8483020a0dca1bac9990f9a26521b9c5a104b600dc1e5801b005a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35c56e420183622d1438483d10796006c01683cd0bc218e4316934115b62cf453984611cea39141f582d3161a380c26984c5017106c64ff8291063e08040d887b705de291c0f782b9056a189c1d9921f14e621547ba42ef836227fc18f872b05220f441e6862705de0aac3fb90e1167a07c442a89ff0c4e1edc18f873485df27fc31381b10f6e080418f8291084e0f4450f867905de0e1430786f117890e160d882bb13fe109c33c8a1f05de48fc31387b704020c7c395829118521c5c1c287f507322bdc37b8bc4873313641b68959162e26621c2c6270f6e0c7c1e883cf079a43848b18b3d153207c49b5835910b226644868ae51ec62bda0d8c20113fe0c7c395829107a20f3c1e683d905461c7c55e8b4d072606c415590e106e6187450f8b3d0c4e07c4177936b10b224341c28c290e2e4a048b1899906b22a621c2c42707a2183c378873285df06b462641b1948e1c7c5a681b107322a641c282c105462af41c987b313fe07bc1ec831f0e361cac1b98f610a9a189c4e58b0d018e1eec177420193fe0a445988201148e07bc45d420193fe2cc4310872b05220f441e682010f6e05fc48488ef0dfa07b40f88b3d0c0e438433f87f70d860aac3348a1e8dfb2cc44ff872b0c4208043db817f12120e1c18f82910425080659889ff07a200bc00d83cd05461c7c55e8b4d055643843218a1f03ca0802368c03b0ee10bfe17f86fc8b9f173c36846138726184a5a5c56118a9260e3848c2486630cc45b342978c4e0a5a463c393118d0b361e482cc8af71c942bd436786ce260a59ac7c919b524462c28910963f00e49f744798afa11e2577c7f127b927b614089ec94831c1c5fb49e987264eda4cfc25d1b0902563b58094931f2124995494d8486427a45ac035275122b6229938690db13dc4c747d3a1e24e8a2ddc4070b751dc612d90a28ed310e494d44f9888213e2385c05113d11bf617b94048da3011491c46c59ace2d2a328c441222d002e08a800a800b057400245ef849233d22acd0930ca106c604a89ff05462af433f842707960f340d886650cf219d41558a470d261db45a2831f0c4e15642308adb0c5e10522acc2910d8a23b442990ec836306c474480e70362008c773833987ca05246e641b1812a0ce452380231dce06c41518abd01ce0f6435a84611f823aec89c80631de206344e5433980463b9c04a82a3157a039c1ec82ab06721ad4230852b9f82375219cc095143e039c2ac84031f82092c79241b1812a0a8c55e83d9084e2c8419c852b055a0aac50f867908c606c438485590c72255a2acc3cb079a2b6c8a491408363287c4ff802f00362cc40f286690362412a295c29107b202545908339084e1a4c29b83cd0eda19d42958a468a6f0f441e693d28a57025423183cd0eda2cc41518abd065e039c12e871f169a0e4c39289ff03de187c29586330bee2b6c18683d5017e2bdc26f895902fa4692295c0e7005e006c2d190bb03ce4ff228ac06d0509120604b8aee840f06d459a4095812a1f341ec409587b21204103871f0a2a0e4c04a83bd09520c8c54a835714dd145e011832d191114563e68b488903120426b8207065e1c8c04a871f01ce14541de82fb0726290438484ad89c231c2137c26f13e6275c0db89d08903081c19780950e3e0f644cf8770847b07bc0f88a3e840f0a8c1ec8c6318a20a8c1038a5316b60a8c2658aa909ae2a9407383d5156224ac11e89df09ca0c44375893c840f081c628436d87960f3c058852b18cd081e15180e707b20f342d186090fa62ab426b84cb09ca13845528aa9127a2a841ea846701862ac4495876d047a277c55a84ad063a07c445a886d070e17bc355821283230f54552409585460f641038c630546081c3b484cb155202542c58023030e01a40c884d707b2109c00d802d06da02e42d193411eda41b42ac436d89ae2a940c8893d08ce1bf40ae83d91182294c04b877306d9025610382a30ed2135c55286fd09962aa40ae89790a2e13944bc8aa508ce24f404a836d915a1202103c7690e3e109410384d7032614dc0c9802d0036065405a8ebd118226744b884a906ae25d2103c7690e3e081c17d8393071a184c54e870d06ae29da103c2070ed20cbc1dd420787b21c7c3b880e7052209741d58769065e1c8c3688b1f0f661b544ab891121ae3f2c1b6894d065e0f64212802f0036008c1e682ab04d2081c3b6870b03cd2536213802f00460f3433c867505561db41034911884a051c4a646d18ed2109c1e686d105561a4c3b686750ed20f3421386d105561a4c3b6802f055e0cbc212801b04d2079c38682df0a322442368c769065e0db6368836c922315641ec47718fa62c92368c4270cf21da41ec84250da21c34385c2df0a3215663b987711d250db6073829104ba0eac3b4832f0e3e10949a0836d188a063c0c28c310e1613144ab855912224e9a618c425003600b46184c458e3e1da49a0836d09520dc2618c0b90a6204da1b6ca2306da29da585cebd12d11da61ec87cd0ed10dc61b8896906ba28221b8c37106b625d2112c1cd04491da61518ab907b21da438f8b49132a12a41ae8a948ed3064c1b9471f87b21c7c3b44613884e1094182838d0c251eee1c390ec8ed31f043dd8b448e3f1e4c1ec871f1862135c622876918ae29cc07383cd099613842728b0d15b625641ea83131662) (ReplayFast.packedGroup 6 0x86c19c8201055e0aa41b883c3084e0f2c3338abd148e1074349854316790f0e07387b7084e19d45988ab11476188c33f86930a6e18dc28b8b2d07862b3a311c3d107960f343038b290a871a1c738437181c606c419c820105520abc13b821b043e0a441b8842716622af452385b1083a1a4c59e86871c9d0dc60d88339040209dc07182af0cce025455887410fee12a41b8433981c609dc10f8427036219d40118339055e0ab489083e5076e025461b8a1e8673150c13b8427036219d4311864106721d04151462381c609dc21381b10cea18fc60c83d90ffe163c71c8dd500fe3a222a1c0e304ee086c1e88023079a14dc3038c191dce0f6489183e4883b0a8c3db83d1079a14dc3038637168a19fc56d86f507870c6c1ccc46118450ce61cc8aa084ef109c0d886751d42109c1e683d101c6056413b82a90d26008c89082af036219d419c8b3116522ac451d86871f1a018c4df834106e30d445474339879a0f4407181590cce2cf419c8a4684ef06c421386751d42080610088d3143d08063358669166106c6071842707a20f2c1e681b10f6e0a8c04a871f157a2d3415782ad072619e410081590bb61a4c36a87ae8403109c1e5821f0c624f642a141b187b2008c0d88371040209dc43a439988c23a2213bc0e3084e0aa433c827686e3109c1b886791d410dc6071802303a20abc15482030ffe44842c7862283630f6433280e307960f340d882a904ee10544658adb0cd6283213bc0e3055a0f2c10f863b04024f643fb87ff07ca0e742c1827f0f6906c633280e3004644840d883e504030edc89141b1804644841e583c303a2505431140e58cfe49ea071c1b1012a0804072839907660edc1d6874101c6107413b83708c43118c30ec17d1c6114d618e82ed03de28dc521817d1685145e1e883cb0de21bec37985e3165909de14880c500460f94890806904ee34cc09889cd02690dc604a83b700460f94034837506820dc220ec201036202543a080e50732038c3fa8725052203141db841c81c70a440628095076e038c2718d67083b145c1f240e3812a1fac3a083b707661824148861d090202543a0860907a20f340718b4921de07b40f886071681038e18e80950b121d0430480e3083912060118b84883b0f441e6841d0c0e2cfc0f68a4304264ce44bb441d812a1edc59c85350d0a23b457086c281c71d3418e80950e8218243db83d1079a1bcc20e8bc521de240448581ad03da0ba417681f1115e45ac3cb80e30cfe0244362860705b613542408a6a8c3b02541db87b705220f441e6895512ba10744808909115e23bc4bb8931055624bc1f2866b04fe1b0c59f868512a1184e4988b3f12a117b61558a368b4f1a1c5a04559835a19942f1454d8e462bca28cc36306a2293a061c0c323490e661cc8201036202541e683d105721fdc87086470ffe039430483cd07a2438414884e309aa12a428c8ab9156a2a940f891568a330c5c29a88830a320ba41be90ef152914d64828853083a084c0f88b388a330c5c04a87b7075205ec1a88938873306c404a8741040103960d8809504020e6428c80e50a6a1ffa072c1b1012a08041cc851905721d044ef8609012a1edc1e883cd13f61fdc379831b21c21cbc323890b099245ac27189eb125a030c0bd80e48a6b1d0404a4519812a14643f58a03076e0f4401183cd07ca448413f8375167e27444fb866b0d0a3a9a28cc9ef08c614644e8866b1d1114ae1ba83e4873306c410084270cf241b428c839913bd146604a8375076e0f921ccc09507420d8c1a889d713b64d0425487f6870b275c1b189de84030804106c3cb079a232c3a44201836202543db8291084e0f441e583cd041a06b41c28665040219d42f082030de2232c20a8ad7063e05a4484838711de1b0c33f85ff0c1a2b4a1c2c20d035a06c410083cb035a0f0c1e688cb082a2b3c3338ea0841b109c017801b041a0e140f281e10cf231721c2c20d03620a441e883cb00460f341c2912104fe0dd44658415167e2a845698be7062e07c41078851114a0d8c52b81db159e1bec33385b6870b09840d8809507960e6421283d1079600bc00d8589070a14d489a81e70a322b9446087fe87330e643ba852b1e1e41cc03a8f708a570f2c1e688cb1f82373a1ccc3cb079a39bc6a0852a870b10948f5420d9c96080630f84270796080410683c317ce19e2106c6151651080e1e883cb10f908060d88095084e10941e883cf079a1c9c30185ff05fa080c34a8f9305721fac3ce87e90dde18d438a8531026a2be43138994836308341008b3103622d144ff8385036a4d045394385841a06c45a2838509c22c842318e44870b08341e583cd15b645a4721420d840206c45a289ff005e006c0d681e703ca4e0c194870d05be0e1404882910e820a8c55e82ab0c260ef4523815d01e207bc1068958870b06c45a2802f0402006c0f383290e1a079416f81ad166227fc1e883cd0b46187c1cc8abd05720e149b98b3c87331fcc1db83751642169c2318f80870b07c40488291062e083c427885711b245ac2f688cf17762564078800107c90ce61e58023079a09b43439121211215647e08f38840306c45a2842707a20f2c3848201179a0bbe33c85da840308040d88b450e460a4421383cb00460f3431c906d0c5a2b6c59e80c508c239d47338e8907d60ce4586874700d2)) (q (ReplayFast.packedGroup 6 0x240c4b289db11de46dc1c686c9261228d42308463125a278c4f7809709aa279a311c11b0de60de410082a30c1e188c18880950f6e182456b862f167207c4107885911e61b0c1ab8685152a12a45a44623812a1edc30486d28c1f038c305c3cb079a45f22dcce55080a395a2c9c9d70da629ba1bcc3790cca164a2dbc03923fd164e101802f00360784071826686f3038c71f42018406038c213802f003619d40f382008547080c15183788a6f080c15289fe85370a9414d89d28a330a944b2437981c639741bc811b0c4a14621bcc203023627ec31483788a33080c1bcc21b06f10e161c289fe83632fbc5f6411b8362046a172c87d1cad06c610180e3044a4cbc0d8874105470a94106411b85461c2439180e307a20f2c1e7899f0dde0b9491785db035a046a172c0e305461c2439183d1079e0f2c4cf86ef0e820b9413b411b81c60f2c01183cd023610544658adb14ae3db41ab8069068229fa08dc20301c6046c71f42a38406038c213802f003619d40f382a3040309ac100826f2071145633389fe8547080c017801b03ce109c33a80e304ca0a8a1b8ce8900f637c2151c203005e006c0f384270cea0804137904b01023bea146c427003600a4011802d079a2e0c5bf8690844b0a9415389de8407038c3a681f706e20a3411282a30a2a0e3c10181d10cce008c5338357151e0d0409e42038e9a14541c7832b054608941468371012a038c10082030a321fd404a802d077219ac0c981950b1a4ad458545198cd612a437f4515844a0a341b885150cd614da28ac2a3051a0dc40e885148a2f008c28b42a38e9a0dc441980e3044a0a3433283cb04d63db40368ba10a6d0896146874d03ee038c1928225084e0f4410081d50e2e183a146c0e306e2109c151867504060a3428c874d012a1fdc1ce86790c7a0f3c8e8879d0b25146616382c90a3112361e883cf058e12322c9c48316450a8e151828d06e2025419983250fee12a428c453794160d8c50342a38e9a07dc07182a28a3314645c3428d851a20cc3a642a38796182c785428d884e0a340e8867901c63c2c03688e8851b0dc404a828d0c7a164c2138675035a1d340fb80e30c4616e40e682a30a6e0ccc3eb85b705090a8e04a83d1079a1fdc87083c1054518f639187250fed188e1e5828900da422c83c86ad117516e6017801b03d23c2c19285b6851b109c33a874d03ee038c1e5832b0b720a34305c06d1b2a16da2dcc32b084e19d43a681f701c64ae416e85b79b4a0f2c011806900da270482b901b20f1164e21386750e9a038c01185930b6e01a478545b79b4a188a2c9c371012a164c3a08023084e19d46d2874d0b261c8c494806903ee038c1428bd70511164e21386751b4a0dc404a874d03ee038c01187f70e4a0e74494813c85470a8c37d80950f6e164c55a8ab914a616dc9528bc88b272d442c9836314dd164e37d80950f6e1cbc1b1890914d623542db45158402073433382a2878330ac305861116590dc639683cd07a21d341e090e1167a0dc41538abd071e0a7c50f81f701c6109c1e58739168a184420a88330c7a06b40e68675166229cc94285930dea242446a85150b711ce61e583cd0c7e1052396c3cd07a21d341e090e106e20a9c55e829f143e038c56d932f07960f34465899710650f063a68371054e2af41c784270e7e07dc07183d107960f3434886030f7618c456d867508c2399c0fb851486e31cfc3a681f701c6109c1b886910f760f021b8c0e306e20f0656d84611cad0dc61e683d10e9a438459e80e30796267c213873f257219fc1e086090c7a18fc33a8b31168a1bd439687b70e722af43f58b2108c641941b88c23040240d418a88ce8e730c6c3d6890111b24a3c1748ba502f605b44ac892913951cb61ce83d906e6132446943c1879a0f443a690e1167a0e7407183cb133e109c39f92b903ee1cb413b83c106564354142472d8796267c33f83d1079e1edc3ce86ef0de21ce45a286110e5a4154831890908c623bc59086c30b1e19943a847bb87a20f343dd48d383ee008c016827707820cac0ca818d22e522ee036940b20ad1cfe071874d07a20f3459f8b3d11761a1439f8b4c91771d340fb80e311760a9c9d78abc919f073453948bb81c63982452c611122e4862101c63b040509c67f390671ece41840a18271134921f62308463159521560718e5684e309cc1388f6690a70f441e68bd8909f01e46f147f383f61eee31b86028ee30a6c4a1474d80461d2689080e31ed91cce94e90688e3f295c1b18aa08dfb0bdc37e470d955a28dc60189ba82e70c540b992ec8dff2d9450340d7879e0f3406b84be8dfb0c1c11546f38dfe1bcc5374623831202b449445438a8605ec0be8aac8a8724f40c0894a8a2f2934144441da24234148e84371a0a616c483242a396622ac41b18a6684ef0a8c04a8abc8363025438f8b4c81c7038c1e883cd036218240ac827706e218241e183390c22086c56b43c3879a4d7a1b8c277079a0f4407181b10c120564101935f0c120ce4305821b159d0ce610d8ad285df18241e583cd0436232c569860b159d080e21383d10796080c38481d105dd0aa62318b1884ef0f341e880e3036218240ac84270796086c4658ad30c22182c56b8acf04ee1c2415482ee84ef2b4c21383cb0d26150c516421b87960f3420a41b181c60a440d88277043e) (q (ReplayFast.packedGroup 6 0x1fbc52080ad0d221c8c1e883cf0dde1d743a58b2516322a2c34282c101ca18e443e8e8a81cb2c6452082090c8a2c54267870111b6119c57f40ad81ce0f6423a83cd0eda18cc63887c718d22b2a03bc095084e008c03b87b701ce02b419580e5150e07d414882ad1dce097434a869321d249bc48883e483eb2a1c60940e58f6e02544f480e503ea086c61f87b701ca07d4011826d17a907d6395809513d20abc1568c4119c230fc11787c11539039604a81f5055e039467082ad10a627a41388a43149628fc3c38685043e0992138c85313d209c413bc6890b4d03960738a1b0f0e18fc31d80e484e3099410f8a41045e2a52132c24904863bf210dc38f23a107d6195802327662f52072ca1707aa2832056c077015a280c07289ef07261edc04a87d913f60cbc3838bf5018a0a441dd40e5812a02b450190eb13423ac44f580c7072601dc3db926f0a760394106860909c6138449689fb0642057a072c095015a280c1c980770f6e49bc3ab80e713c60f542be87cf13e502b603b87b701ce02541e687c713de1f044fd8a41099613844f589e308c20f5473a89f307d618b44fb4077812a0f643f287f10fde01dc30480ad140627bc4fd846312d6242c46680e502ba15e4066c0cd0a822682072c09507b21fc403b80ad13de182423187e51406109c072869113ee1a1474540e587b21fc44f787ef13f625ac48488ef08c61f9450183d1079a039414886c70cfe1a2459f89d281cb0f643f889ef08c61f9450183d1079a039459f89d305361a2483340e587b21fc44f787ef13f625ac48488ef08c61f9423a8427003600b433f8a870d2a1b1c14f89d1174e2ea419680e5125a02e40be80971f3d02b604a83d90fe21fbc3f28427065602b40fa81fb10a618dc54386950772008c14280692492062406b84f083eb0f64056847503ea3db401180692492062406b927283eb02541ec87e5084e1a4405681f507c9084e5ae826483eb008c20e4169962a2c7453186f502e502b601183b702d101de04a83d90fe21fbc3f2802300ee0edc0568169855a21d2056c3cd07a20a342ff8a0313de06c44fb868508c642f203bc09507b21fbc3f28077075e08341e683d1051a17fc1ec80ad078205a40fa906325fe42ea0fad2ab0e6505a604a866502d22fa45ae41699b16368c0408d58815b02541e883cb0e1e176c41c8b5d015a34f46b08d4700ea3622056c02323a2448203bc3cd07a202543f2828d0bfe1fbc1e583cf00ee06c41e0832b0e1e176c2f08779015a4c3417d83b880ef008c03b8d0507720cac10640e3863e07c430b88b30425033629d853d01ae27aa04ac16904ee033407180950ffe1d0410d82e4812b05a413b80cd012a038c13887f706521d040fa828d1cae4a7472f4271819a038c0b482770b1e0a8c04880950b061624144863d084e008c25482a91cbe19d40fa848d05ee0bd4179879d02ae145c0348271109e38aa154c2770f6e39643ba8abd12b22a640bd837d06310a8e0b482770b0616242c780cd01c60f2c3078e531c56396472d8fb71bf90a260b48277019a038c144858f15750a2613b842507960f343ff874109ce137c465887d159647ac56d8ac50a22417a11ecaa502ea2602101c94502f62a920b4c02302d21d22100cb1d083628da0b4c095064607d406682c701c60e3c1dc8f6d0796008c034814502d107d621385a90ce905a603688bb1b0e47f208dc1f520ad033604a820301c6109c01182250a6e0c8c152829f053627441c7921f0cea27cc89d851513b60d7428c903100d20dc204ac095054a080c04a853701ca0d5c11280e3084e008c4ed829b071a0332072c2a513ad0336254834100d204f45c18288812b0dcc0d682010546182408d820301c602544ff89d713f61bcc3e683150e5e242448588ef22d603341b7835705a625944ed838d146a24b4072816706822682072c3d107964d644f580e50d9219942f193d90e2a0d144f3927713410396230846313c613244f740cd84060e1404ac11b019a2d14537809506c62ae204ac11b019a0a8c100860f15ae18bc59c80e3084e02545a486910d0a398204ac11b019a2d1404a87eb163a118c42a40cd8c1e080415186090236038c1e883cd063e164c1ec86230de605a44808909115e0e1c066821303de07c417480e50fd614d472b90e1055103960f682010546046c10180e3084e039431786910a2e08f2174c3d1079a1fdc333862f21c228b2066c60f0c46033430682e90c51199e55a836314d50ba61518609063e046c100860f0b26188c379816912120e1c109860d019a240445783d904061fac27180e585d207b41e68adf01ca1b12314c4e30e3d183615186090236080430785930c461bcc0b48909070e0c7c4a0862f0c1a2542066c2a301c6046c100860f0b26188c37983d90ffe1fd43928393019a2c144a540cd8c1205a44848387063e038c1e5899f065a084c0f6830d019a3db2311c2a30402183c2c9831f0c1229cc56d8f750c5e242459e83870c19164e30487b7012a29cc56d86f90c5e2cf40f8886e86f3065487e437384020a8c304811b0406038c1bc89ff14e62d143078adb0c5e2cf40f8936b10a221648db890d24321edc60c8373077e06546068fd912b10de615186090236080c04a86f30f6e164c04a87b706f20a8c304811b0406038c31189fb24320dbc1ab83851212) (ReplayFast.packedGroup 6 0x26ec57287110a5e02b40608a6301220afc18980e1105a20dc48681b10f161d743ab8a8b164a0e2438e80e903da461a0d8c7b70fde4bb458e40e9812a01dc5738711004601a401683d90f161f0436e86e7163a0cbc26280db1eda0eac18640c3830a030c07481058f8e0f62074c02300d20edc7b640e3936a118c3e3854107b23c847bf83b700e64182061c077012a030c1638ae50e262fd457d40c3812a06140c7815d00ee030c3db87e50fde29dc07189671691030e04a80770186296c53b87571795030e1ec8185031e057404a807708c61f64061883701c61d5c5e58945136a03041898bc081c72bec4e7895d0e2202b406083130c31030e0c2819302ba01dc04a842511a2030c2ad8afb1692273c2628b110a7e3a12061c757072649bc5e5853b15e615dc383850f0f1502b61e583cf0a5e129204cc0751bb501de03b8475012a006c01680ad0186038c27284e10996041405c8099036203a404993471b7d03a6104802f0036008c01680e9130a25c442d89270c5a0c445f886ea836302540c9852d027104163f884271f564d3c5ff887320da2bba04cc09500ee02b43f880e70186182407184e509c20264152821110ae45ac2658475003600b405c893514ae297c18e84610c160a7472282bd02e22bbc4b84099854a084442891b706221c140fa82d51282026423e8461124e14b474140e38186182403b82a5012a02b43f880e704ba038c08281b114de0c440f881f512aa065496b41f59bf221c41c3821083e30f441e6830106f60e3c54383910726290c30389c703de09dc03182c3041d06c60828077054a025405687f101ce097423a83d100460f343898bf5035e0c041c78d05150e0e445218607138e09dc8c941af9f561fc400d802d250244640ca80b4820b025403b80ad054a1fc4073825d0186182407183d908ea0c7c37b87c1020a06bc3898fab269e0c8c5fa830b24c630fc0f681f1071e08dc94091190e4e4f9a0d7c7f114ee0e4c93790eb1d6214ec0fa4105812a02b43f883d90f8201dc15280e704ba030c30480e30412109c1e883cd020a1c3c5e98643035e08ec33b8aef036243841b5899c836308ec15a8256835f18243f88209035e0e4c4f4926f1d624f2c29d86f7250a0c2c931890114660bb48a688a0835f0f6451192850616240c0d78c3e820b1fc41ec87c10dee039c12e80e317ea4a141858105120630fc51181afa36e0e3c1558df906f22572082cbf50f820f441e7926303e20d4c11b8a9d0e4e1d7437740e38fe20f641e883cb035a4d3c07181b10e1e178c5fa8673020a06bc62040e3835a0f441e58a6f036a06bc5968a1b0e1e202a061c077054a025405687f101ce09741ec8209148203ac06181ad269e038c38781b114de06d459641b1835a4d3c3f883d9063e1f040d8839324de43ac758853b03ea06d44df92c5160507d64d492c514bd06c6103810481c706b41e883cb17ea178408281b50429030e04a807704120a9405687f101ce097452080eb07b2030c07140eb87a20f3c0d886350e4e054c387919481c702543f880e70786290412e83d91c962f4c5fa8b49051a054c11b868520d63ce404a8bf5051a36d43f880e70046042404390cf1a0a16d41ba91190b8d030e15282090c4e1bdc7258bd317ea054c9748236815b01dc1528095018a02b40618627063e1bdc07581f5178a025403b82a50796031405680c301d608040a981f50dee0f440d6934f263e0a940718b29036a29aa100c07701861bdc04a82a50796031405680eb03ea1ddc48488ef0c4e0f4410084630d92199410d81ad245602b404a80770186189c15280c501d607d437b820108c6082418f8c230cfe0f441e686430c0e07b4437421b854a189c37b86d2840301dc06186f7012a0a941e580c5015a03ac0fa8777121223bc1c38901115e0c7c313820907a22c94100821b045e099458c81f10d0a083c2ac86c284cb0f441e783cd0e4e2f0c59f86ef10fa28dc3a5838a845f109c33f86910d8e18bc43e421b87a20f3c1e68cdf0c861bbc3a5875d113e2a2c51b83890f322cfa100c07701861bdc04a82a5018a02b407581f50eee240c8db8909070e0c7c104847507a20f343878713162a190c53181b51bf20b5414b894b171228dc4c4838f167e063c2408a3483eb1f043ec8b2481d71bdc31382090fca27a45fa83d90e1e1c4c5e987d9162a298c0da8e4b27960802061c0ad00ee0a94062820908ea02540118b1d08c6030c3f2839313d249bc5fa870f0e262f4c31a8b2d14de06d4725903527963b9c5218f5f00c6271c4e4854e818702b458e846300ee0a940628209012a0f441e78b490f8e0f64061872702a6182407580e510c619220a9c3d1079a0a342ff40eb80ee0a941e580c5015a2c745a487c707b20254104846301861c9c5ae847507a2006c1e7802d0c1218bc59680e50dde1e043898bd314de06d481a904b208a40f41db83ad0cd211f48068a1b1f5205bc1ba80b9138e03ac0a940e587a20f343a5875d07162a545218389279d030e5a483cb018a0254213869103622ce434290671b5642f483d8b5d0c8e430420181091e4d02b603b82a5018a02543f7870714820f645fa8609015a03943e38463168207c40fa8adf099e139c588895d02fa030a0fac4270d2201dc152860b1d1609dc52582ab144609246e640e5884e0a94062870717ea)))) (q (q (ReplayFast.packedGroup 6 0x23bc46686c9015e14ec2bc815d000a0f92057c3cf079a1ed49338303135e12fc49f8aa88143017404a80cd01820282041c05d012a21245ae407780ba025404183d9109201dc41c8b5c80ef01dc13380e880ef017404183d9109202541e5807716ba0a9c4cf407784ce017404183d9109202541e582a7133e2d7403b87130f1e02bc5098a0908c6041619e8fe6815f0d341248a8b08c63c1203bc2a700ba020c1ec8849012a0f2c4cf8b5d00ee0574017801b1702041438389830f1e07a40578a08820b0a9c02e83d9109202541e5899f17022d74017801b0ffa2fd438781e9020a02bc50b811b07022e92057c35f015e19a4533411b9412472c4d1410594de0d7c50d40e38dee296a056c38306fa2a72041c05d010602863ee80a11559020e3db805d012a1c1c8bc80cc80ef01dc041805d012a02b45fa80cd9696316c55640ad8796267c3a18d731b3a0e9c2b9408387b202b402e80951092038c5ae80cd010603a602e83cb14160a7c125811a81c70f2c4cf87431151033602e83d9109207b404a40c38cfe1a1459f8ab4815b017462c8aac81571cac3ec80aa80ef01dc02e80950de21c3c3838713110a030c05687b70efe04e404880cd03022c545318169035a06dc1358a12819b2ac45298173035a06dc1358a0a8187017455c8181163902b602e83d9110a1f641d28aac80ef017403b81a10a862212055c05d182e2ab2050c7d91571024e39187250f9501de02e807715f225e44c480838302221203bc4cd012a01740ce91cb12ea01744bc8095069603c407a8b5912e1017603b805d004634147b6407780ba025403b87f1077e16d47b6407780ba02541e5807707720efc05682f116ba2aec12a88850a26020a03bc05d015601dc04a802301862b9c4c085bf019a2bec23180930312157c03480e28127006c01680b51f56024c1fa80a0819b02ac06185bf00ee260402e809500461f9493783bb249203a40ec40c380ba025438880c30fca2fd417883ba8187008c0618295004603340619121012a017405580e90776109c00d802d016606641638145182a1a440828b5d06120a1a082c05d079601b4a0588e881d3006c016857e819b01747b683cb079e025438884a5012a1c4402e80ab084e0f440148839019a039c1dd806d05f22c6a066c839084a0f441e583cf0ef64624377851303f9030e02e8f6c815b0be418283b880bb02b41db852b0522025405687f1018a0edc3f280ab00ee1094061898915ce284c388805d019a05c40b0894b01d226ea066c3d1079e350c1ac86ef0eba2a2a061c291012a02b406283b70156303c4b48463020a030c12f80cc820b01dc0558981015a02543f887e5084a05f40b7892712c203a6263855701ed03366ba8b5d2049030e2318ee8815b02b41ec810501861f1c07440c3820a02b406183d909b61f1c055898910fa0332082c0ad0522039c12e809501861c445fa80ab164a267423180cd9b9a045470d40c3815a0a44073825d07b201dc04a8ae70f8e1f6457d8af301831c1c5fa40ad815601dc04a80c1015a2bec4c08393035e296c6708355150502b6060829101ce09740558095084e0f2c1e785290e2212945fa870309aa4d3c0568ade81830f643e08095018603043c640c3815601dc04a852915e62604270858b16ae2b12060c29101ce097403b8095084e0f4401480c10a52153458d40c1803602ac03b802d01822bcc4c084e5016a3af2060c0e70156025421383cb079e135c38884a509aa1c0c56b934f20da0f0a056c3c320da1e32055c0950182439c0558291015a039c12e83d90186030404a807715ce1c442978bf50f1a2c9406683bd065e03a63e08b1c815b02ac061809500ee1edc3f287f10fde0eb45928ae7163a2b9453192ed120222bc0568887151502b63aa8353113e17b450940ab8186030404a80770ed60f2c1df87b70fca1fc43f78b2515ce2c745728711015a02ac531809112964bb437c8901121605cc457916b01be059c4dd91cb20622a2c17c832b0eaa0e241a989ef0f2e06d40d9868305e22d741528e5f0c1644ac72940cd884e0f440148305163604d2061c0c3019a06c2061c0c1012a030c297813481c301a41f240c3820a01dc066894502fa030c50780c1012a35cc2318d751dd22d745e340cd8182025403b92790156296c0668afb03e21edc3f78af308c64bb40748901115e03820f8cafb0ac210944e492d70ab626d41c6816f0a823e9c54140cd8fca269a061c0c1012a01dc0fa80cd065a49e45d381f10f6e1f943f780ab08c60a6c1008afa815702ac061420193ce296c51893ad15e507c60668095018201dc4e492d7072604d42978afb08c603a2066c0c1019a14ac1df40cd818214ac04a80c103ea06c41e883cf03e20ee45d482f905e22d741358bd30dde1d743bd8139012203320fac75f055e2eac0f8c30505f607b65ae82668363008c060809503621f944f48b85077d06c6310895c819b02543e383d90fde1f1c23181ed123a23b40f881b1121645ac0fa89db019a4cea0fac4630f8e0f441e682a50c4e1b1c33f86850d1207d40be861283eb403c06f82ab126107c630e895483db241441881b112aa05f406f41b1a5da0da44eb40e98f26158421289b50ab605bc2a0902081c3472c541933b0a7614f406b8ae281871c4405640c1812a06140c7819302ba01dc0618ae71296) (ReplayFast.packedGroup 6 0x20e03b8383012600bc01487b70eaa0d2c041831b123a248c482880f06960ea40bd8611126a1cbc26c80e2812701dc01480950fda024c53780af00ee00a404a87ed012629bc18787e316920e0c0178685054e179c3db83d1079e0b243ae915f148607cc05086ef0e1e0f045968b9505262384407886b075201e413a4093805202543f187ed169200bc3428077054e1edc1e883cf058e1c4c0498a950eba1bbc050c3050685024e1c187550f2e248c40780d7062e27ec911834d143500be03b8029012a1f8c3f687b707a20f340178b4916720a9c1c181530c1202843a5875d01ca2a54230834b15ae29bc31b89fb062e024c06bc3a9069e05ec4ca927912a9028601480950fda00bc59c872707a20f3c0508a6f058e1c4c37740a1805202543f6802f16721c9c03b83d1079e0d2c54a82c90dde457c0178029012a1fb43878b2d00ee0a9c59c87e31692017421386951486214c3448bd3057227ec0da903a81272204457934d0f2e4f1c521402f80ee00a404a87e30f6e024c06b80a1023605140b3802f14ee275c1c1816914ce05fc5d2890102da22bc4d4809123961d54527416980ee00a404a87e314ee0e0c39387b707a20f2c1e783cd0e1e18bc52b80c508c22d743778e751cce3a242c785890b061d2c21d8e311d063a149b3891e805f1c9c0b3814500ee0c6c04a87b707a20f2c1e786f9069600bc38780c516ba1bbc2f1875d035a2f144ed402f8f6e486448191b702ce046c0a28077005202543f6805d079600bc00d81e70c92100c0b482bb04de4c248198ef306be0d8487f89690a5a40da0b4c14500ee1edc1a586f9063602540b4915f13b62a3c0da8bc482d300bc00d81e70e4e025402e83cb0572267c10941678236051401480950fc6109c42986370c6219fc34a807706361edc04a915f02c2299c52b86f50731058618d86f90696308c2308a7e828b0a9c03b411b80ee0a9c01480950fc601dc393871307a20f3c16386ef0eba02b418d87b70186240448688af101e0ea4393871307a20f3c16386ef0eba02b43a583cd02ea05ec0b6811b24f2257444f8797278e24c208dc74b133a249c4b0889f064e032c882896c81d30db426c892681c3017404a823d24f2080a061c07701570c6c05540a1812601dc18d8029012a1f8c3db8b41054e0e0c0508a6b018622c41d440d7812601dc18d8029012a1f8c3db815316820a9c1c180a114d602ac486880f0752030e0ba817b132249e44a840ab8f6e1cd2050c31b243224341a5880f15220ea48e5816d1385024e01480950fc618243128153067101de01480950fda017455c80770c121844313851a80ef01743db809500521f8c56080770fda2ae405083d1079e02ac377875d14f6024c48e89050ef64864529896b154a0db44bc858f15f102ae02e8029012a1f8c56087ed15721edc38787131562294c5e4890111b222bc0498a7b01562ad4149915f145102ae3db805d005202543f68ab90e26294c3878ab11792240c8db8711154a01dc3f18ac101422d741e5815301562f4c4ef8597036a37e4271893c8157025401487e300ba1edc56087ed15721c4c529870f15622f2448088af012629ec213885322be1a52050c2c70592294c53d83150df2024c48e89050eee1cbc30486110a35024e3aa838907a20f3444f8797018628a203bc05d005202543f18ac1084e1c9c95c8ab50d0a34da014c09500ee00a41ec877b0f02017406b8aad07a20f2c1e7884908c61bbc6c687c304b900a63db80e7005202846d286b704b900a606b807700ba025421383d100521e0c3be83d901ce02ac0498ab91636113c164825d044a24ac31f8bcf15622a844338bcb0321035e06b83a3018a028206bc077012a0f441e783d90f021dec07080d70ddd038615380c481af017442483d8819b1d5c38390da818307dc28b40af86962a52048ca7701070f441e6889f0f2e289433f8685167e29aa03bc0770522031405083d900ba02bc04a8083148a1d740488463012a01743fe870707a20f2c3a081530bb60bbc7434091812a0a4406280a107b201743fe8aad151602b4060834b14c62304048834f131249e418c894a8183017455680950a8605d44c492790696298a057c0770522031405083d900ba025401187e117ea1c3c38980af01822c745318b1506362f24480890d11b2203c1a58a8b22be448415c8a3705320a4c0ae854316320cc438640c1815e025403b8291018a2fd438780a107b2020c3ab85e50fc2060406680c115e62bac5d2837f06fa28c48af8a82819b02bc0c080cd00ba035c563819e81af008c07040cd815e025403b8291018a2fd4389870f01420f6402e80830eae17943f0801b005a02ec0ce810d095238444ca898d12ea0cec5d240c1815e060404a8077052203145fa87130e1e1bc405083d901061d5c2f287e10036008c016839f01821ed433f8ee7019a02ec06b810d067e26544c6897105a2118c7ab40d7804602543ab839f0f6a3b9c02e8fff02b5033606b83e5030613b2060c0af012a01dc14880c517ea1c4c38780a107b2020c3ab85e50fc215540608135003600b40c18b06818314ec00d802d01763af44ca898d130a0c6c30d8ba505d6057a057c09500ee0a440628bf50e261c3c37880a107b2017404187570bca1f845568ab9154a2ac452984630c360c545e48c2312022424485867f229a)) (q (ReplayFast.packedGroup 6 0xa4406283b72092453c4249240853b09fc0a2916e8537016c59383e3093a16f45494299825a28ba14bc65914a10a562e4885f223a0f7a149c497020d0a366f885c91bdd0a2625f8fbc850f10cc2188e6884ef012c13880118022108498942759a4a3a548b78dea84e3044404281a5067a200c41e8f3e836f192c0db426f90fe03f44a493b084cf4f1491842658232288212ec50b0361095e2028de4847b142c33081b0846f1b6424988f682af196407192b902ad08be32c914e844b12fc275421b8076253210ac78526a5084e95d89fc842306e40bf420d8be234d20bfd2b9220e06c208dc40b2295030e71780c3041a38dc3588e38818722141068e370812030c6e18075086e046c2228ddf0cb247543328a6d022628647738e291d86004c1f386750a4a05fa106c0c3110a046c10685d1041f25f41f2420d9a0e2214061811b0e86104c1f28b33143209fc7738a810026013c8e48695073e435c18687470c92172413440c3910a030c1f2420783721432102c037006a3e6a00dc01b07fd080e00d91708403006c5b641ff8036148a068c01b01a1036600d80d88193006c06441f9803607e20fec01b165d044e00d811283eb006c2a541f3803622fa044c01b011107c600d91f083df006c8d641ed80361a320ecc01b260d06e600d8758836f006c93641b580364a4a0d9c01b21c506c600d842e835f006c8694031803600c208dc11b1b8638b439d80811c55057e2b8902c8237046c6e188851c721d0c68381af07ca09fc0af41af8186465a0cec26d0201064612490fe82af006c089842b04c6498208dc11b110a38e400d83e500b6030c45f827f1dce48cc540804f073e055a08dce2d0236221422284051b8638a40bfce391c660f9409680c3262e19647738a6d1b6e204a0bed37f27aa222430a8a6482f716bc8864175837247120b0c64f048605820b9cab7114d05c69b192cb0ef605e4299416f85c64d04446849309e505b689e8c3282d313dc2b1851c82cf003c9bb4161909a47120afc26112f5054e55b82cc828b1c9c9ff40e38cb216cc95c85f101c5046e21984371dd503ae9f882bc81d347dc5c740c18182496a073d10300b609fc2d98b611d860c1c17a830100ed03960968a3c81c7006c32c805b16de45b2070c66d0f4206f206bc6d90a19031e3bc915c815713cc05584f081870fdc71d40c18cb2285413f8261043e1a5415987570fca3eb205dc68f189d02be0fd86311d8502b638c882e81571c5456140a1864a075466e4097871e0bd4191832b23be04f204ac01b03fe0814018409380362a8c92b87b0812330747618c1e810700d4487407782ae2e3a031c0751ec9017605d84dd016500be39484e8805b07dc349402985ee2a9a011ce7d080a3a2200dc0230036182401780e707b2017404a83d1079a1af460d825d17ea03ac38781590781008e00d8609005e039c01480950e0e138422788ab17ea0f0c10681530c2a2b4a00dc02f01ce00a402e801b00462ac401684d7154a0f545ad402d80ba01dc0118a53057e006c558802f01ce0f640148095084e306c55c875721d61c6c18a8083135e2a941ea8aa109922aa4063815f0a764a144ee87b112020dec1ce8bd70fae461c514863703de277a011c01b00ee00bc07383d9005202543ed82a704ba00b43ab90eb17ea020c3838af314de2cb44e383d5057e0c3c1c08ad709922c2439080c70046018c59c80911486457c057409183e61a1c434406387a20f343f94023805e0f643ed8095005201dc00d802d21d6039c153825d17ea1c1c4e38b2d14de008c034805d07a20f345e989fb036a392c32190e114860ae40318f5a805b00bc1ec87c901ce00a402e8c1b09ae12b200dc077005e039c1ec802900ba025421383d1079e0f34387809104ba2fd460d872309ae13943b686ef0d221d7400d87c914ee0d2c54e401b803600b405c8ac114a62a9449e8ab5012e1a147064091812a1c3c02e83d107960894153829f141607444054083805e00a4232809480ef025438982c717ea00bc07383d9005201741e68c1b09ae132c27080770f9231c45888adf0eda11845a083eb1ce901de014802f09ae039c02e83cd154a2aa4550846107aa39d455883eb0eda2ad2017c09500521fb401780830e2602ac0a282c700ee024c18d84270fc6179c34887b707a20f141e78091070602841d4817502f603a407086f70e5e240445786850f2e1e6c611874b0eaa1d4c22c845b0dde42b46b640ab8bce0f441e5860917de0f040ea85e08143220c48280770156024a048c08300ee024c18d8029012a1f8c3db82a701220284486880f075205d40bd899d24f22572050c093005e18440614091812a01dc01487e306fe02b48af8a4a8107024c0178077005202543f187b7010629dc30882a706962a7405083810121028690c890d101e0d2c54e831b075205b4048d1cb139d020e04a8029010601741128291084e1f8c01785e70d2203043b8408380ee0e0c049802f0f6e020c04888a5012601dc1c1831b005e1edc34286110f2e48643678901121a236440785eb075207cc0bd816d00ee024c3db802f0c2200a404a80a102c2138c49c40a1a396457c4d2409180ee024c18d802f005202543f187b7149e184405080910d961cbc486880f075205b48e589a881430c6c48e8923120a203c39783a90dee05ec52d84d91269) (q (ReplayFast.packedGroup 6 0xcf46e282431811047e1318d111c2a371c08f81150a4e0dca152c0811c7d0a3667780811a2105f60938a1901c60fa42d9923506d6180c3748112824f3db414680e3024e0fa44658e451bd23a1c6e68e67048a069421e817c824f038c146812703360fa44658291054a37846de8be5048a37ac6f28343825a095a152c28707d2232c03a8dc51ba6372412181a502f909c635d8dd8824f038c146812706fe09c2093c0e307d20a344658291054a01d41248de11bb62f946f2812704ad0a9622d82759b8a36fc6e982751b910a361c1828d033637341248e1b022a39146f483751d050a3607183e907062b342d08291018a0d0c332819b054a01d421b8249062237841468ddd262e00dc40d81010d76212c1368df5274206ea152c19b1b8a11141f48dd11b7a374c6e78dc1259e158c12181a5054a0cf40a186bb1f4a207c6ec883b04da3e4c46180af19cd0e0e1c1837f1bd10e0e1c1838980ea0e161248386870737146de83c9009636fc0088dc086ff0f240258e031c8a004470d437d807204020bac659076e161c52887a3033e09b45bc813b0bce1f44961403b834a090c169803b02e909c675a8f6f1f023d7c7a28249024e09c213ac5af05a6090c9984271880e095e2d7820f887a16da071c0e30b96095c107825484af038c32c825723d24ae441c8361058209c450c9289050e09d41be8e53010237221bed0d5080a088417b837b1b8e370411f833d02321f4c3c888791b7e107c07782d71bb227941f7437b8102092401c83111c2a0cb61bd805e84eb39640408dce84e319640718257257247a441c836105823a0c7338dcd025a11048f48e57048200e41bf425781c609c43048f6d23aa095c6f440e384ea0df414880c507920fa41f2827f1dce28640718145150248cc00f80130092013c1cf830d21ae0ae4191832d0706030c03f8dc5026a370405980111b7d0e0e1f2827f052203140a28b330476038c7188dcd1c8a3a0c090803708820dfe02f88130fa6386a13ac37f0cb20df414880c506e209c433f838507063f1c42f823b0ed6172413a8dbd1bba37841c38311088213f401b8f7b00be11d428f4383852203141b88382870b0df41bf8659052203141b88271070a3f1c929823b070f36f46ee8de1268e376c21b81a5006e017c87b8238870b0df41bf8659052203141b882710707182412bc257070336f40438de486ff19641be8291018a0dc41388de886fb0df412ac25527210df67b688392512055c89d826324960dfc1c08e151c7e371c72c8287048a0df21c0c0811b8a3704127833d186a1b042c78dd886ff3db41c090351e0a3f9c82f825b06fd0e0611f8dcd1c8a386c741837f89560df698d837b8fa6204a1bccdfd010236fa1bbcdcd1d062034733427784ee47ca1b9c2492776385213bc763104108e619e8239102109c613880610cb241b47b6427184ee01d402583c904e237146e08dc9002248b46df401180760042138c3e906e609dc03c80c300ea01ec02584510c120f24332867f080a10c46e28ced19d2370401f8243067a00446df82711b9e13f408c88f102e6222445c86570caa4a6423d847711ea23ac8bf8dd127be0ddc6ec427184ee0fa403c819b018500460d2833d048609c4042801086ef15bc9ab4373a2b209da19fc06107c909de0308373067e3c349168276867f0cfc1248e451d06386c188837588820cf498b88f110250dce6e6833f238200e47418e45025a096c02f8813025a386c19e88f0867f01841f2819b067e2abc733433f809601841e48277087a386c08a8e03067e391213bc2771db1030607180c086e34ae48b7427787923be47628eb50076021419e81a5048609da1b7c037006a3ea21b6c27f2466044c02d865900ee08bc33a80930a4a0e7c1f3801300dd0dae02d827f0b66286494492331d8608bc0ec436992761a521b0d18302ad0d7e0898507045e170c2ea8b7286b3162c613812f01e20d6424a82c722a210542ae91751ef50d76089824109ea0d3c70d43598b16500461380f1092a1e0c464434f867a204211ecf7b03723e620bfc23d02fd0d162b28f2886872b3432c92b90eca1ea49cd920e867f02148f94307810e41da03bc27f2466196495c81130b66016c5b08315015e3b0c551830705ea442c03b433b9676447a19cc7570aa2033459d84ec8417082c6e24331811a1432194c7570fc61e2a193c7e324dd0c8634987d705090c7618a8aa281af06e406b878a84cf0c7474341f9811a483a053c1a90082016c385937d03ce07e405180a704cd07d602d81b91f5a2cec3c586d70e0e0c845aa81590d261a44140855124de44c40fa84ec8643079c8018376863f2dc430d8b74863b395c1058e44863700c418cc471011d0c5e17882fd04563462073c5b301aa1c9c073431586023b0c3eb4201825e03c4022849f1a3e28ac2c5915104024af2189c41327690c460358117059d0c3e08b806a861719740bc42ef824e3f22176c77b23d50bae242927485d32fac98642e58f5223e216aca4909aa447a168ca1912320edc2c78849221608744e042c9a48e1dfc10842c38916447a12ec65d04b90b062098a48857f02545bf42af8f0608bc2c685d30b820f7497c42a98b1e490a13dc50300b648d463588c5233e09ec887429f8b1a0a7a153c41309e50a9608c8dc084271d142c1821285470eb49d5429f8b92) (ReplayFast.packedGroup 6 0x7e43be9392821f01dc3328b012692044c98e85070a0a043c04082711ca5043e03b811309ea4c741e380811576043c0cd8378852f19bc90685d30b8200545fe81ee84e3483c33741d98cb24ae40d881d9168e08ba132c1f3004a196495c92330d261ea42fd821503f108360f98027004a196495c86750f0a1df48f781f997d61bba03cc659257246442fa827d16f20bfc20087a921ae342c25c84830c86083439e4077807601dc7218dc5054a371498e940c80ef01e403a80768237067470b407784ca07e403c8077023637949058384823700dc21b811b1126207498d8ddc84cb07e47b681f900f201dc03a8659257219945808def232222642fa827d0702100c48392b723b2435c9e642298b421b420fcc079006e10dc03b931d010249f413681011c29037e0408e5c818f12c425b80c680f3373c03b807901be2c4c6e940df80ee01e40298ee704aa4bc46e88563088e23f46e08dc702760b546e4840d24164b742a3837880f301e47b64055a42a015406f407980ee01e46e881f91b9208a45958dd2845300fc219811b11121aec6ec829704da3704121826483f3196495c8665160206f6977840d00260074302407980ee1994580865903f2372403c81bba572100c2058dd313ea17d4483827d256e037e8ec90d70e8e276203cc3e51b7a01e46e484f70ac614ec2258659257210cc33281bb1ba627d42fa826d04fa2de40de87b724de1ec43a581a5007e0f1c6748ced04861dcc7eb92f70caa11ec23b847d11ea36fc0788411105a037c5a941bd9ba62c048e38dd88377372401f8433023616bc448888f1096201c88986bb1bb206942198243037606f41048f9304da08cc1ab835502d107e66de83e508c2090c03b88991ba609c42b1866516020edc0d281f91b7e0b4c206858f18e64d944c741f983f209b46e0814302320dca0fcc0431132196495c86930d2a3e4c2fe85fb0f3a08a495383251f3202e40fc83e680ef00ec73b838b070601dc01d83718102395203bc03b00ee39e491a834280ef19643328b01007601dc73d8371068701fc061407789ee158c3328b010076182412280771cca4acc1a140778076196403b8675159a1dac3288e00871700ec6e5438380760dfe8a28dca86e70cf495f435d822e0694672435993aa01a216ac40b049d095e3b98bdc840b00ec03141758486092477b410da15642fc3a790b281cf1afc52e40c787f226dc2c789e5018e263a033cec30d2d018e0318a5920b5018e0318eb300f63c0a031c08100c500ee32c806702ea00ec12a829104c209fc06280e3a57225ea01dc06704aa00ec03380e307d2039c4658e311b9a04841248e451d0e095c73340e781c605d450c83e90b660a440628ee700263b0c13f92331502196401d805b00ce467c0738acd07ce19d427a8553047611d43b58525021a08146e68e031d0a3a0c2b38650840b407c77482050882254a01dc03b00ce095201dc06707d2030c03f844502ea286407185b31dce37142f38ec30092374c20483f1112e211c41a803b1b9210c49bf403b9ba63714566803b1b7d05d603383e4823f096c12b406781c60fa408f817507060dcc0338a751b9a0d647338e031cae10f41ae406786fe0e0c0ba8067057f12ac7338e830492386c18880390659070e0c88e6680cf05d41bf8383023e0dcc41c8a192512071c86a82f700b6038c1f48659223e01142eb8a4927e2467c881846b04760b5492c828d09b61eac04b813b0296019c9fb8137011e0afc0d781c326224db21c1c0e307d20e0c1ac811f1eda43cc2d080e307d2475446581751cce0e2c58f8893103a10f4701824901050e2e08f8f6d070609841ba92d908de038c1f491d5082a232c0ba83591e52221c7628ed9067a044453e8ba303e614b49378c870f8e32321c1c37f023e3db407183e923aa232c0ba8e67010e12ac01c8de91d06092409685bb00bd064674181911c050dfe0ba8dcc86eb09f41d582b682eb047c0718665160205d41b98375010239741bf835f14b90dfe1ba811f02ea0dcc040837f1ca60dee0408e59086e0dea1bfc375023e05d41b9808101c639740e3866516024fc41468a5c86eb038c08f817506e6374c35f8dc686e7098406a4097812e067a146ca192512435409b917a82eb047c07183e91eda0a448ea8261119605d4237828d00ea2f9435d8df4851b047c7b6817521e613bc130846f04e105d607183e9023e3db48ea841511960984148817500ea2f9403a824918761aec2c78df482eb3db46de811f23aa038c1f48415119637246e98dcf051a36fc6e0833d01e209c41db858f02ea067c6e883410ac6321a146c7911b81049e08a812682fb159427b803c824f092463a403d88fa00f43b4411f823e05f4093928901c60fa420a88cb044e098c14682671816092411f8f04851b0dcc0408dc51ba63724127c24f05190dce131913b1b8e09249bd8e1486d7414c7828fe7007210f4080428d8862442213bc11504ad071e1468d20821f38546e38e3f021e021421b824504ed047e0be81272512038c131913b023e089c13381c7047e082e8d18c08838f098c78290351fce096c1b5411f824e4a2489d817d0cb2016c8cf80e3044e1994580826309ea047c10581c686d70cf460441c79c7e38546e38e59038e069419e8243086e4c5c9228812823f098c113811f041702046e9820b1b82))))) (q (q (q (ReplayFast.packedGroup 6 0x13ec5cc8b9f06a22e5a064c255014700fc13081b30192028c0d1824f041503260d9803f0376098406a81d9019107f60fe8f1f02563b120fec12d1ff1032613082670cf9028e0d9803f0376196495c8291018a098411980f105ae4764051827703aa07f406482b483fb061415d40a38522031432c92b9007e06cc16b91d9037603c413082330082028c05a913b1a5e2b6413b81f102824cfc4b987790eae202455f41cb860e3c8a0d9c1bb007e09841ba81bb0366072c09b803f04c203540fe8887041a0d9416e83b7230248ca132cebd055d07f675e81fc841b098444382b3076e0d920fec26122760aba0e5c1b3007e06ec13080d50cb24ae414880c50cfa49840f18887026e0f5c1b283b705ba48cc138926e836700fc0dd82610146196495c8291018a0104119829704ee03c405c81cb043a0f5c0d991d9267e34bc0a0909d0ef21d5c0c389b31d19072e0208291018a078415d82b500420ec40c280c8817f3c7c1a28f208147196495c8291018a00fc13081bb04ee175405f81370082083405180b1039607544b782d7034647640fe8155267e20143bc87570b462e0c186909d096e061c276420d807e06ec1308375007e02fc09b80410376196495c8291018a0984119820d076206140c791d9213a342c415420d807e098414880c50cb24ae405f81370466010413b81bb263a0aec10b81b314d24cfc05c81410ef203e4131414189124c32064d09d1a1502fe0dd803f019202fc13e83ab041a48cc2548264817f032401f82770baa4c741308141007e44ec05f80c91d7a09dc2ea81bb0cb24ae414880c523f209941db82c507ae449425e8147246615ec91b4265807e09841b240bf819200fc13b85d5263a098405f814183aa20bc5f040c9807e010413b81bb054a072c1308291018a196495c81d5034608cc16b91d900624c7406483b70282098a064c03f04ee06ec152826103aa0aea05fc03f037609841ba81bb04ee0a9475e803f02ba196495c8291018a09848ea81ad227609941b282c5038a075c1eb9125017e48cc937859d267e1b94064901d130e12845bd82e7169d0b1613082af056701c43e781b9004e0782157c98717162ddc5be4265807e06ec98e865925720a4406283b7055e09941eb42af84c22f82152c03f0cb24ae41308375052f010414880c5046602cc02e89b714d109de879803e84eb1e8c2c387fc84e312f40a3923684cf1c4c4178b59043a2f82132c3b70b1e3ffa131c7f91bb1093e13e92330f4a2bf211ec31f0c4e187c5f142338082007c015808b07ae078416b830d1a1636a206dc04113160c348ec84b701e6036a114cfcd1d9e04ac79741bd837a30bc1b38c6f06a6320a113ccad12362cd43e68cae841b098417981a316b2082e0ea867c836708748ec81b283b309842ea81d5105e0aea0d1c27d034506f61d0932d185d06ee98e83e4834748cc1c982b282f734cc8ec83fa82bf0b140af4175899e10020b4c4032259055e02985211a0103fe729840b1cb9031e8bd920880ef10cc0b4403f80ee391401f8077007639d201fc0ff1eda031c03b803f1a9e19642fa87d72572015207fcb13007d031e01f8b131eda2c4c14880c50cb217d43eb8b792572226430480771cce021c20189071fee4f9400e855125bd00fe03b803f1b9901e69ad8674807f031c7b680c700ee096c01b80790cb20a4406292b9007e083470d81151bd23a148d185010286069463a80ff082e4c52063c07704b64c74133931d044e044c03b88fd0ece098c105407980ee373403c80c71ed9043e11e8674818f01dc1228e83088200dc03b8e1b022e0cb201fc077007e399a03cc0771b9a196495c8291018a00fc03b80371cce4c741228079037a3a1203ccde91d06110470d8143022e017c40990f123463e9201fc0771b9a01e403b843d1c3600fc72b82511eda454c97988fd03e604ec7428af10336380a01fce1b087a00fc98e8de904b6045463a407980ee373403b8e871d0601e472b835d1c3501e603b8e870b5e3a0c8e083d3263a0f94122837702f6380c20180f100f228e423a8e1b022e0f6a03cc077263a0f9474280f11a3a04b43a783db1d1a11d403c858f076e09f42758925033d01e632c86930bf648cc4db92b90b1e1e941db80c724b2263c3f084f080ef00ec03b8e4300ee043c6e2407780ee1994580803b00f2372c0ba8157228905d601d80791b960dc401d80791b9610dc03b8175034a06ec20188cb03461244700822907bd06ee3328b010376451473d836d1c3209dc73241bb83e6016c8a2407980ee1994580810f0376055c6de8f6d0cb217d434887d703b200742008937004e12a46e080790f7e37440a189aa8377043c67780770cca2c046e981bb0806102c13241bb83763db408780770376371c6e9824f1b9233bc3328b010226141c28282708377043c67780770cca2c0432c8233080606ec132c2971b9108ce0878665160201dc98e8dbd0896374c6e08cef04ea37240d28243067a08346e881430a020994136823310c2201c41f882300cb040c003806484cb37043328b01067a33bc32c8693246617ec2548265135629f476886bb055e3762132c65923b645b42e98a10841b19640f98503041a099401285d30b824cdc1524275821e01dc98e83d308620f941378274821f0b540878f6c85ab01dc98e824900ea0f940cd8386854b) (ReplayFast.packedGroup 6 0x28c00c80310cb223ec51a8021003e00fc0208317005a023c02e81e1004e00a2047c02124e100c600c81370042006432c92b9007e028c020831700620b5c105813480630084051803f00820c5c00c801f006204d47b6915300a601a40c180288063008432c8271037900a601f80410cb24ae42ea91f9040608440dc8331028202e2010c019014604d41578659007e007c2eb8271003204dc09a867303ba076c0e480a31eda454c02992f12616044c01880cd06621d843fd80be8033196495c803f003e175405191f90052006441c9153011e20bc01688fb002e02940388a410406084415981b903c2262c3f287f1261a008434a846b08da04f407b84ec814b00fc0148019003e1754047882f0cb209c41324017802e4dc2047c0a30032454c01f88390cb2007c2ea91f9011e0b7c05282030422035c8bd8254814b006400f808f281200fc46080a30bae3db412a927d034209b42c780a9049e055a02ec2d70cb223ec1dc8059257248248ec85d524e2231c15f80b2803300fc00c82d70052028c02083170cb24ae41058254803300a4051803f00820c5c32c808f005a07840158021003201747fa92b4805b2d54195802c811f00a432c827106c900a632c803f003e028c33281c903b6077433988dd04e202c475e915323b6068c01481b3006100a632c92b908e2034c047930d03560bdc18180290ec2482405240b1807e47e400f85d50cb2199446e80a30162031c36d915323b605fc065836900a60e3c14240cb816200fc00f85d5018e255c05186db0ce647e432c86650bae237412a91db02fe0da449d826d071e04f40c680a917be036c50240c7814606cc051801f007e07440ed866511ba095432c92b901e206840cb80b709aa08cc0bd40b18cca028c32c92b911ba09540638f6c803f032c05180b116aa062489486fd007e007c41c8659005a0c947b68053110e04dc0d783648197028c0588b55031244a400f88390cb200b419281371d7a09c40d140b1814602c411480a304aa20e432c80cb01ea0a92114c0a304aa0a5c1578297014609541148a4104fa3db2114c2970146007c0c4865901620954119818d07760cbc1148ebd08590a9695c8233061a0a9426881aa852f007c09b8296857f2e0c3158694852f028c12a86590342065c119829721d61a5449980a3031209542c280d723b50a5e051801f031209540d08297118208a41138f6d24fa1a3c0ab42978cca196446e803f014609540cb823303424ae48ef818702f6138446f417b830e17f41fd817b09960cda0c4c0a3052e095415f818901610afe051829704aa0afc0c180b0857f028c15f8f6d0cb21de400f80a304aa4ae497881130a1a1bb414642bf8cca028c14b82550cb24ae446e858f0ffe3ffc13384d303550a5e00f8137052d0abe0c280b0852f0a5c05182550cb24ae433281a1075e0ed446e80c91ed90a964db817a852f028c2c7825484cf1fec3ff87a5153d04ae1778ecb02563cb20d7c05b04ce06ba13ec05b0372196496f803f23f24ae413e93bd01ad09f6332877f11ba1bbc2c7846d08d613b213bcbb7176a1ee45d9427189524d2c89d42678632044a114c229047a3a92127c68f044d039e32c80e7041748247b641b380a63db20c3c40109920ff20bbcc5f0f7a3182087c39f012502fe86182bf017d02a673182e1015104363948d7681cf4d2454640db81ce0dac35e80a8819b033463e8c92819b03341b1835719010336632835118d9007e32c80a3003e08cc08740b381662e0c09e86948167231c194819e803f028c00f80b191fa3db2054d07d23823ff483e837d1e51007e01f80a3011602cc32c92b9003e0b6416b80b1015204d40c380c901b606ac27682850b4648cc3ce80cd248e201206dcd33124a15545c140c99432435200fc03f0146022c06480f1003d022e17e820a803f028c01f801f011613140d5817681170324051808b02963db2052c2850d29022e059801f014a00fc05180db019206140c38659257247e404586fd005a056c93f894f00a609b40d7867d021a1ff40d9836b1d1a08fc5ed41b38ffa093a086c68f036611a4200408b807e010432c92b903ce0cdc0d389c11ed9007e01f80a301b602cc06480410cb202e47c58d4d003e022c046802d04760bd4199810d050a056c2a79232821b06140c3912125e209b408683f309d9043632c92b9014600fc8fc8691041a093c1b5810d0d7a3a32086cf23021a41da127c0e701bf037c6e9420d8ffe1e748ae420b85e208ac16541779336477c69740b38cb202cc11980a3021f24547b640db8cb24ae48fc911f021e19d424781b312661a52059c0a301660b1c01f82d701923db432c92b9007e036c045830d23fa17f434940db80b601044c589c101b500b637e802d045502ce32c803f014602cc119820c8167028c01f86592572032412786fd016601048fc817701e22e4495a80b715b200ac046913b03d2082c0d1871103721bba127c03f008234b40f3420d85e60c0411591df26a23db2059c20d05e60c0401f80a3016508ce1cf839b0d2902ce020822b23be079c0158019016601747fa420d807e028c3328b010cb24ae4020820d03d200ac0d380b314d20952106c0c9007e19945808659008203c495a80b7003e00ac04581e70416068426084d507f5082e95c8bb9076a2794016d0e9005906ce38891948347)) (q (ReplayFast.packedGroup 6 0x39d200fc6650076006409a808b007e007c88f81570076006401f801f23aa018a00fc0190cca00ec09a808b004a007c02d81f30195009600f8093007e019c0f98015004e0094879808e804b07cc01286650076006409a808b0efa00fc32c85c325720ba2048cc110122307c98682f5034e039c04a401f807e199401d8019026a022c00f805b019a02bc05840cd8032199401d81350116007c065c155007e02c604980b114821964063c415017e00b460e40b18cb2098413f80e2803f00ec00c801f00c502be32c85c30baa05fa00fc0670cca00ec00c81350116024c520803f0166105400f80af183a1b34156821702b20b9436b878a815f19642e185d502fe2b54313861113c202bc568406780760064031803f04c2024c332803b003204d404586590166105400f8067019a23ec15693ea80cf024c332803b003204d4045806724de02c405782ad0d2d02c600c8665007604d40458093007e02cc00f841504c229040658090812702c4332803b003204d4045803f0126031c02d801b03e60cea049c0b10cca00ec00c81350116024c0f9805b01f2034a049c0d50076006420a8063012602fa06bc2f9061208aa049c6650076006409a808b012602c406b81411839035e383801b0f1503560588659257200fc13086650076006409a80d504fe16cc15d81fb0b36087407440d5803200ec0698019007e024c1308415007602cc00f80cd0cca04d40458787016203542c283e481ab1b34653868f056d03360f185a3183902c601f80b114ea00fc058911f23aa199401d8019026a022c59d875b01ed02c6332803b003204d40458139012600fc32c80b121e6031c02d81ff019a1e1c5aa926f194d031e049803f21e6036a058c6650076006409a808b0272024c01f86590162035411d81cf019a031c03181f50225035605886650076006409a808b027200fc06680d70f0e02cc20a8b55189230e493787c5189502c600c803f0cb20984059841502be035413f859101621a546218ca1135a0d34643415f803204e401f84150166024c332803b026a022c3c3801f02831b340ac86d70dc61e2a09cc1410272199401d8019026a022c01f911f00c6055e02d81130372149419d4141812600ec00c8141082a307473d41418272199401d8019026a022c32c845d0e0e0bdc19a80cd01f2036c08981b9082a1e2c0ff85050a4a089209cd24f007d024e332803b003204d4045803f0cb2170c2eb85d5012605fc02d81390f0e02bc34981f7064202cc20a8ad512b6007a09cc6590cca00ec00c8135007e170c2ea809302fe016c09c403181ae00c2049c0190076050404941558cb2044c18e8764828300640a08155015e16cc1f241558032199401d81352386022a0a0c6650076006409a808b0ce605041ba926e8283006409ec6590ec904e63328135011619cc5f0413596023662065c2790569022e32c8675007e17542e1808b0196016c32c817e819700fc00c803b019649c2033c30107260e3c03340cb84c2018a045c03f24e2098432c808b164619d2045c08b228d032647d92b9076a0322045c0cb007e00649388261011600ec32c85d703ba1054031805b06be044c3b28e7b0ec2143423887e9183e025404840cb8196451a086cc1d017d032e01f927104c2095400c803f0bae105493881dd0392022c31e8261007619643b2879d261a043423880cb1cf6018c0aa87e700a20242086c019007603de0898062819700fc045863d003219643b2879d261a49c40ee81db0392098401d850508d611c40318155009e014413380b90195039e04691b281b7006410240d7847e092478140d3a12e3c7403a8f7c819b425c78e80811cc5022e32c808b0ce9032e09b81a0818f3c6484c909b0e9e41ba05fc0df212102ce2018a491195022e01d80190116024e32c806300b60c54049876481174b6401f401f9e32021c8374019807e199400c801f11ba2cac32c85f50fae2de495c85cb232247e4937832712be1f949e5820d044207ac25d8b92803f006432c803f0b96496c2fa8b13064208648e740198032007c0f9808b22a5023e5af83bf14aa0eea045c019003e07cc00e810d004a00fc8fc829121e64b6406285d50efa07e200fc08b003e0952045c1bb003f006401f80bf045e43cc00f808b05e20bec1dd408b807e006432c80cd23f2022c3c2877d1636284405986ee811700642c580bf007e43cc00f80cd23f20abc963401f807e02fc879801f05e60bec073401f807e02fc00c90f3045e1964332801f05e20bf45808d4f0116113c11586751b424fdc06585270479007e01f80bf22060064879822f0cb2162c06981cd0dfa073c0e08c27003e1a2c0ad808f018e067c9378aa32701034e00c80bf0cb2034c3c2867481a7162c01f80cd23f228448ed8015004e11cc0f382df2402253c0cf40bf817e033632c92b8817f006433288dd017e00fc2ea91f91422032e8a991da817f00fc2ea91f90cb20a4496c80c50efa2c6c508930d016705e40129198816302fc05880b31fbe4082063c9b707f2017205fc15f08fe409a059c56d0aca407a058c5750ae215a481440a59cce3a14741817d1c05028e1318e8c811f2d5437e822b21d207dc34c405da3b248841864031987230b41a58c328053323c1a98c78804332441a98c7a803f016c029831b0225006605180190062007c1578138803f) (q (ReplayFast.packedGroup 6 0x44ec19e9203190a1f543ef8c9d192a19c40ff40a18d460314050843d078e114c32982490146204c6788fe6814700e421e805f022a3f9a050c039087a014c22987b700324a3499e927d07621ecc13680a323d2480c01c843d00b604047f280a109ea06c43388747044d028e0808ffa814310f41e39361240d01c602c8dcd00b201a4124874f1d0501a673380598d5200c201dc11b24f900c601d8031003200fe0408dd6806300647458019006200fc73880191bae10c40d68019049201640cd8e0c80b306943d3881b100e08e4712403f807e0064730403f8042006472791e90d763a8a018c0191ce2375c0168e94804300fc35580310042395a01fc03b00631aa401080191be6006403d8e6080530214456402180423734010802580320092010c0210f6e0a440628017005200c4722803f1e9e00642f78f84807f1edc14880c5002e00ec137843d1c06096c3d3881b100e3ee201dc0191d1500c67338029804245543db8291018a005c35484370032393c00c8df304de096c70691cd1c49009e01b825b0b2900860138dcd004e3a1474180271cce1edc14880c5002e00847224027803600a46e48dcf1ba213dc1e387b70522031400b8dc5003236f40138dd680531edc14880c5002e01d46f08de51bda00846f5402788ae0694329827304863f5a010c25b0e9d005e00b8f6c803f33bc03a8cf6802f006400b801f04c2172c10f920324a24fb415a90870179007e00c80a30042007c7434021804200963548dd6804301d48c54017802e496c7b6401b895647041438f0c802f3db400b82610cf21974945867d0b86006c2c585311aca05e200dc01904c2006c1d5867d002e17544ab93a704c219f433c83470cba170c94580190b1650045ed853103b205e4184828f004234842b48d2880373db400b82610cf2197433e85d50b864a2c2c594010a620d1c0bc81bd05f20b7a00bcf6d0032005c3cf82610cfa16842eb80250036098c86290bf1f0e3ca483e85e9009612ac01c8407211d006e00b82610cfa175c00d80270166072a013c019003f1a8c745401b84c219f435d84ef00ea37ba00bc0310032009c00f867d002e1b741fc801b014244949418d3b274e00a40c9819509aa02dc132402997b600848618d2080431c9c0bb802900421a1c3088db480370be418283bb0612006414782b4802f19f42e180270032005c894933f0756006a00bcf6d004e0ec41d591d9267e19f42ea85c3251600649d3801703be20bc02c8071237e2a5a00bc02707620eac8ec933f0cfa170c2eb8019003e4e9c00b82b5252a2e4c0c383fd096e100c0da80410076098c73381911e5100ee33e8bdb007604ac35d81fc8077175c05286bb049213ba00fc5a312ae1b5c2ea867d04c21b6c894860123be007a013c0270e461c941138d64804f009c018c2611ed9009e7b6867d0b86006499f82bb0142006c0de8395056d007e20084cf07f9006e0e2821d13f20f5c0eb80d917250066332803f0032007c01d85cb137204d401380c10062006c0348254812f160c257406980b619641648a888037007c01f80190cca00ec09a80270182006c1df80ae803702a432c80190cca00ec09a8031004e016c00f803f137205fc38392b906c2006c59d811300d2052c06089ed0b96161492c833909da48cc25a8097061902a601f801f0cb2172c33a406985062f42018c01f007e0064332803b026a009c06082550cb200c400c8665007604d401380c9015d00c600f8659004e02bc47d803f0032199401d813500b64ae41b080c10b960eec1958323065e477c89093cb006205ac10381128063007c32c8027015e23ec01f80190cca00ec09a92b906c203041df83bb0646172c19591df065e0b04919826d015201a40c6818517be00c416740af807e007c01380190cca00ec09a86592572030412a920904424a246e58361058227b43a38ac9171a0b5c20181c306f63992053c43f01c9025621f8166812710fc9bb409188820a62047c50705d9023620883488117103c2cf4067888225fa031c0d102b500c6096808c805b09243a7401f8cca00ec00c8135007e1964045801f00ce00c43f28063008a175c34893f1200600b49e140638032007c332803b026a022c01887e50cb21d945208067018d00c6031803f003e019c332803b003204d4045878301ae023c048806300ce199401d8019026a007c0458093006209d412a40318032018c0338665007604d400f808f011600c40498783022602fc20a86cd0dd20562049cb550dfa1f84199899b21d207dc34b40638076006433281350116007c32c803f00ce023c95c878300c602469f8828d04a9018e01d80190062019c03184150219023608c8ed680c7199401d8019026a022c00f87e10e46196401f803100ce1e0c0598063072e2e0c34888872006180c05388c103ce011420a81371d7a2e8c5cd834b176101c6046848903e202e2018c6590032007c332803b026a022c339803f0bae019c03881d5011e0e5c44380b3082a00c2047c0190076019c03140718cb2006400f803f0cca00ec09a808b00e219cc2eb80670ef2105473d806300b602443f0876480cf00fc13086650076006409a808b003e1dfc32c80670fca0ecc04786912466400c15680bc811f007c03386650076006409a808b0fca04f2033c03f04c2009c13f82b6804f00ec00c802586fe) (ReplayFast.packedGroup 6 0x24e0498dc0816308cc0314093803237542228092814f02c4053401f81d200c400f80750d3e37c200fc0e9255e10cc00f80751bba173c06b8de081db0b341228037240903a66eb85a519de375c95784330b9e037a05bc2491f1d015601d8055263a00ec02a80c5016d039e6ea80051b85039671184fd01c502de05b840d01a9037e06f8dc081b3374403f8e34816f4a3447e813b25e210cc05b8dd71d3a38941248af12416383205bc3b125e24b3c219850f0892482c09b80b70d3e038a05bc50f24fa036493e840d01ea34040d084c1016d038e2878dd51c460c44007c65304920cf4007903e812316ac0b040579d4e0204712405580ae0314048803100aa038c03a87371be1038e6eb8055013f375404ac6b11ba5024600c803080ef3a6c04a8e1e80af031433f920b07ca01dc03a8ddd09fa024402b8dec812301d46ed80350d3e37c42198563013e1a946f74077803e0f9433f84331b7a370403b84fd1baa103402b8a491ba237142b180911089027e2878f97013e092423a92ac812320a4048823b052a40247dc40df81ae371203bc7750c9a112433f84331b7a370408c80571ba2050c7a4807681b737c403a8dd481b3014c02d92dd0802103c94a804d0dd206c205bc1071d5e0f7a02eceaf0801015e02b840d25de437c7f64057881e4bbc259858507f2015c05b814d27a2017205bc58525de12cc009801d13624892055c58f076e212420987411b3e1e943ce80b70b7a02ac076925921ae17dc8f040b7876e367c3ce87a50e82104c2c78849045a190407685f1016d015620683f90bea1cc43eb805481ab035496e40d789fa194c9eb8243100e003c41340d580a612dc259835881a710441fc40818496025201dcdc900760314720808102c9034620892130966015c0684081806e0204738812d08664c5c40d880704b64e2c03f927d1c5a399463583c909f239aa040c165010201a2068c5850e823ef415192588103345400c916f1cde1ac4736403b818a372403f80751c5a34546f28249007637fc02080d31ce20204737826123d239b406888cb082a39942ef90f481031124124808081a7006498e92351cde450c040403b849210cc01a8f8f0076204c7328895079211140698e710d3e20047378e6b23d24924736804913e1034e00c92351cde4b3c44e40d184c2014c94690d924fa0ec410e80ef05ae3abc19b81751a01033601a803a80cb14040a18064819743dc7c740c98896111c75b40c7a4ca0f9a05fc03704a2017a038c3c909ee21dc44b88c307da1a142a2406f80de01c472f40b1913a22e2054ce6111fe3972038c06f1cc602a428982551cae02fc7298dc704be385406080b100e1030608a8501086a111c1e493048163163420683e1016102fe12a8dc7017e395c12f8e531cb213dc3ba85630ca2258c1bc40bf9cae1ac406f4081812a385a037c0bf00de02042898dc8817f01bc2898e668173103c9068bfd09221624047802f155501be03780b9017b02046ea40938792024a05dce771c3a0f249c640b98d7201ba058c26b187502be3ff80bb0ff901be744936f00de103c7b688ff1ea101be12a806f12c629c2037c41315da104c12a80a91eda20e453881c70e82163c057849125fa08dc5938d7b0b7a004c07a8a1102e248248f58183031e01bc6278d9e815f29c40e388391eda380c05784130172121c05882f701ea0a2205cc1c710723db40578d7b01ea02c69048dcd1cea3a0c0588e8a816f125c6bd40b189ee10fc40b88131f1d02be12982591df102a672d8e9b0d723a12052c40d24fa19bc7578d008147104482040a1882203b425b8fbc804f110401340918cb61974149407186e2372a01fc03f1cc100b601680190d821aa4730402d8d52006c00c86bb08b63a8c016823b00e2494c6eb8e0d01133894280834e80e30064016845b047609846eb8e951c9e04b4048803726a900c6a078dd6805b006c00c86bb1d463f1c32e8aaf0036172433e87b71676041a012c24901f5006e00d80251d09006e00d802104a9006e00d8021004a0284051803100323a2c00084530f2a15b4559802d0476098403880891db23be49ce8da727ad022621e803900be204c45193e30a9101c609d813f11fa3fca016cab300323a2c2298795074a15b43db85cd00e200b476c8501027e152405288c325c620ec5db8c3d0ad614b41ad8cb0805b1edc00084530f2a0e941e38291018a15b400c843d01121a8c01640898b9a04fc04480a50c964b8c33c852d176d00b602d8d691fe63fec029841107f600b425884a280e300642e6807119564b8c602813f04923b62052c5cd17f22d8c2968679180e0d1c1ad8bfa8113140409f8bbc805b35a47fd8ff301121044542401b81460284012801b1d0600b41e381250ee62c3a016c019215e00b479340a3804a399a050c021004a38c2038c5cd18a500c601083e4804b00c4012406980fe38b2018c6a90061016603f8dde8063008400c807f1c7500860108e85003200843548e9c804300c435580591b9a0084018805900d201c4050843d0146416c12486531fce041428080a48147008402c80310d461e543db80a323d210f49f482490ca6410c7f28501067a029608a81528147092400c8665082a232c0518bbf0bde3fea051c5cd1895028635180c50f2a028472b805300b61edc00c928d267a0ec476c8f230f66)))) (q (q (ReplayFast.packedGroup 6 0x10c41e388ac80a349244628c6b00a2289a01ec0191cc201dc00c8e611cb201a47b68d11000e0f4c062803d080616e407f8d0124fa1d04050858f0bf22794057403d9cb2006473080691cb613dc2b18dc7000e019c0e9803d06f1019e00c8e6101e201e470a8e550ac60064730800700ce11d427b856308921a9472e9273094e01c4340868311360fb203cc563000e3854033847501461a9472e406980d201de3548e6280d33db49248051000e0f4c978917d243a052c68880c50b0e279497a80f106f2027470a405981a6126a023c783019e162433c928b175e14c42cc830a806700648f4801b24be3cd479e8eff0ca603ac770402d867a092c20c40138a024a7a004c0f123620a3a003c00904aa004c0038e59005a385400f8e5b0032397c6e3803301823952019c009005a006472f867f0026394c35880a8805b002472980071cb200b40198a751cbd00ce00493a4805b00247308dc7086e38fc0238e1480531d1c153401f80b6140c63581ed1189004e7b68009800e00247348d15018a372421b801f00fe01d47168de50026006448c9235241239bc09d8e6b1c2e0ec41268af1227e37fa009ce6500262fcc736401380ea379403f8e2d088a0f2468a916f1ce2004c8f48e6f237639ac21b94171c2d004e21b80131c81007e00480071cd203146e48437054201a494683b1227e03346ff4013808e385a008c0111c410026003801f0066031400480190052030c03b802d04fe0514773801308260a6a016c3e500530064071801901b600a401680750e6d00b60148019013d00a600c80ab01b50026003801f0066016401480c30012466a014c01f000e00cc02c80c5011600a46eb8ea714ea46ec7278e9d015a38341228437011100a6003801f011600cc02c80c500f2026c01480ad1f8a29d48dd80a5247a194c21b83c90d4a392c7108245116900a621b80c5005229d48dd829f014a00b472880471c4d029621b8e49008e387a014c0c523763a6c0528e0b086e0f245b580291c45029606280ac81373754422829f04f637640168dd080f3372c73e843714ea01e4721408b80660164062843523761a7c6eb8e7f1d3a193c126808b015a3832045ce25116e020a03cc0471c310166018805901b629d45578845086e01d46f080471bb9016634f803080ab01d46f84033806600be00c8e93086a39dc2228dcf00ea01fc6f58e33246a00ba019ce951b9e00cc749843700ea37ac03f8e3300aa1a947484055a3d2391c70e804780f24c6a019ce771b9e01fc71980751bd610dc22280c5237600be74782cf0175007e003801f263a0f9400c80ef005e36f46f8840d24160f841268386805f03bc03a8019081a482c90684910cde42c42c583e11b7e004c0198bfd1ba237046e283fb07fa021425b8f5507e60b4c08880dd0136222a00fc0c5000e03bc023802f003e016402d934900a9016602c808a803f007c017c08b005e0f9405280b909fe3a9c35a8eaa805f00bc0528df31bde1a6c6f8402f805e02e46f98df10d3a37d207ac25f0105022e6778dbd00b6022c02a8dd48117375c33280e7005e0252023c0c5000e03bc030804707ca01d400f8dd4808f018400380ef07ca01d404a80c5216237446eb8b371b7e33bc2078047011637149068491017228742c58bfd0a6237640b78aab0eae15a43ca8c7e81df03d4077931d1bd503d66e7843701ea3a4c9058e0501de37ac03f88fd1c6604ec0a58e8f1c3a2bc41228a011c8d03d674a8dcf086e482c70280751bd6001471992f11d1e23f44908e1c81df01d46e740eba7ae14047e740e98922308443d8aaa81c73b9c0098a19053a12442c583e71d8629b421486610cbe14c42ee870f05a21e22055c0ab0d6a098a056c2010335029e02d8503042a11e4049825d036246fc0a882eb0f5d024e2be92ea80f343dc9eb4055a41a10343378bfd0ba64c9a017c40f1a0217cc2fc805b2692022c8cf92dd1dca011c029928d267a0ec41118663037208d42c5816f1591007e906840d0cde162c5fe85c10ba61244017926b241d001e00380550032397c2198dc71c2a13f408b8f6d04aa007c9788c6b1caa09b41e48445049a193c44e8fd71026000e0019332803f001c02a8019003e397a02ac0071b8e39842248433001e385201dc045257a176426183e2803f1ad403740078076015400f80c5014e1114003804f00ad01de03f809e80af030c03f8019004d013e14e827f143201dc14e8445009e1ac4049404fa5120a74773804f003234c402b83d7221501de00c82692599015e75086bb1d51009e6e080811ba9001e053801f000e00048cd4007814e007c0628007088a0f24013805723764b3c28783110866038c12f886d00ed009e00391bb0a1e0c4421980ad049203a47278e9d1c4a00dc98b8563004e040440d881310323aac136884b15d2444c1db864b209a0ae43b5820900f103a6222843301d203aa056c2611492447c9f884dd09aa04dc15481990342430c1a080ad02c503a62228433262e204c074924d1c3d03ae0078e1281d30f2401b84f8800f11141e484331bae370408c84fd01be02044de91ab1baa001c44b80eb13e2374a053c01f1b96029c1a180d7803239f491a914301023862053cdcb255e39fc70c8433001f045c27e800e81270204710401f803e0dfc231844507920064219809300ea37746f884fd014d) (q (ReplayFast.packedGroup 6 0x184042804301e244dc0978d631afe28ac8a884290056244c05880fc810b006c221825f0106204c878803d010a0152041c0831e5502168da8f2a80f3006403c408187aa486a03cc055006200f403c8056805b00b4040407f807a017c327824b156e239c33640478032011a03dcb2b0ed61dbc54d818a808f014c023851280cf1acc01a40478036019c0df404180820244023406f8d6e01ba03cc455010101de033801a80771ca401d400f8882003a012c115004901d60f2912703d101ce3fe8c4f0ffd01c6039802280d7091406591ae80d317bc01e406780ae05240294065888603d2003c00715b1018e003836e80bf001c8d1405d800e347202cc0071a41015e0038e8880ab001c7424053800e399a027c0071c0501260038e8a808f001c7fd4041800e3e5201fc0071fc900f60038e1a806b001c7434033800e39d2018c0071d0500be0038e8c804f001c7184023800e395a010c0071c8900760038de88037001c6e6400d835207ba004c0350201001e00480070d720032008c509012d00360068009017a001a004c011001a0024148806d0d7237c200bc58b025e44fc24a80f10336010409980b5033200ac1c88062802301ec004400d80120a4400c803f0d5a002601080070012003421883d3078e030c03f83e51b82372c8a0810b088a00048cd801904fe3b9c6ea8049150204ec19e864f10ba42b444b80d907e2179c93486b511c5003606280070042002400683e5263a466c224927d04da4d2421883c7002201fc6e080e702160cf432990ad014e0362008cdc306fa3842006c0090042001c00b83e500222be400680d9263a111c02b400da3360004006401780120f940048021000e005c00c801d1b9e3a4c00d802e803b001c0108009002e007400c807f263a009c2228dca803b00646e18e390186006e084805302d1005e57c919b00020034008ce3300fe373a006c44908620f1c006807f1b82372c27e833d0ca623f4211813b14f100366e18e3b00163842004c00d0012008400380c5002237046e8833d088e140400b8dbd0286006c6eb80191baa092c32788a710862194981810280371404223865304e6229c412884300c9005e6e08dd10a02111c21883c7002e3754982801d00b1005e6e8844708620f4c1e38019006621146eb40118292004400d80550022006c205804b02920064011803d24b61e0c00b4023809600e42188249009e017c40d88070046379c6ee40238bde00c200dc40b029200e4218801b1c46019c011401b8096052400c801b009e47a401ecea300ba3882008c04b007a3f0400882610492083c2d080cf002d00f60258149007210c401e804f008e388c74d84470a02040419e824900f1011e025826123d201ac0348e21008e1aec713406b84c200641248ea3041e168406786bb1d5501a68f482610096162c224803908620f4c080833d0492021413684f524fa22f420a816c80bb11240448e98809f012c7268e491c2600642238501010a393a01ec04b0292047c00d8e231d4217bc14e8ea68037006400d803c80970454035403d9d4617bc710401b80320f4c92f801b1d5617bc7134011810e047ca06400d800e00840068149012a1a7c6eb93df0021007609780f10552004635a8dd8801b00240108007086203140068e231baa00e4080826d18d637c47e08273081601c2006c5810a060f4c00c887f23760044130801d0062003401e82bd10890036201800d119500f61e98087049201d430488bd1bba105489e937a803b098400c85810a0627f446b809308f20234259814d028e311c1eb87af128e197412e81850cf6007402e82b0802346ec43f801107123712008c019237621fc1e38243070e0044018804f06fe01d4025821b1b8100462c0850313fa00648dd887f00b210c41e38387011a00f420581691c120124008403d807a047c2d78dd704e6484202cd3471b8204446df404f813236fa004c0070042002403480c500b2013c03b814900a901de0648026809f001c0108009018a01a402c804f1ba2111c013404f800e008400480c500d201640a480771d4e4c7402780d680ef001c01081491d36111c21880e480d3373c0a48e9280b346ec2c280770816101402c8069026e3af43c6845f04ae098a03bcfc11b7a112c01340719d4e008c5958ea080d301a40a48cef1b9603446e94069804634c40688ea080b3102c02c814900d2372a02cc02300b23a82004c007018a0084230800880cf067493e4009803210c403880771b9e375c6e080671e66022c3548dd90012098406f4009876e163c15d82b703ee0022045c0191bae037c8f4884480ef01c400c831100ee3a547478e1d218e02262808085867a0924329817280ef00e40388019078e01dc03a803109f237b203bc071259e0c4401c8019086201dc7128e9d02020cf4124844700f3017c0b988130462491203bc039078e01dc27c8e1e80ef1124218800e80e3006421880771b9e375c6e08067089242940788585076e067c0a6814700e2037a03bc431007201dc70e8c01033a31aa03bc01900ee46ec01840778862112403a91bb001e3772038c261076e161c91f884907ad01a620580591ba5019e6e787911b7d00f60438dd2804309540038513003200f47b68051000e0f4c03380211cc5019e00c803d1eda014472d8dc70f063854a00837916d6021400c8e61000e) (ReplayFast.packedGroup 5 0x4400d8077021200e4126802708060014091827f261e4ccc019881b1026206457488e522260154109807b005e02043364011800e015c029801d00da0044084801a8023001c008801d080603544654011800e0074029807700d9002e00c8049006200240058052801f01f400d40098012015c00c801100aa01242298031007e006a004c0310012013c00d812900ca206c409880721e200b401e4009802200c400380550012006c187844109ee007401e801500664c740248453001d005600a8057007a0f242269304802b00649f8920b0092008407680328013008c004801900de015a004c049004648b40044011800e007402d805900ba00440248af5002e005424c939b0052015c3708f7a80531a840114015800e017400e801115ea005c0118049002a1a8402b4015800e013c02e801d00222bd400b801b0062008c0248129088200cc12080151f1e008416080b323f600d200bd1bb00010046018801900ae005c01180110d6e00ba008c0070032015c01e801b0046096400e805900ba160c020826d05020a0c008804f0932053c07991fd0052008c00c806700ad004600884fd0032015c21f805d1f1e208440d813b100e4da484a82470a1600ec0104041800e006c187803d0046007400c805700be096400193251f49000e420883f100e20640019296802f001c018803d09fa006c00e9235004e048c00c8057049a10fc3ba833d00fe20442d08acd009d001e003801a80131a9c01a4007802e001c00480310a0615f424a8a61037d00260048f2a802f0184004804f0516005c0188007800e115c01fc00f007900260048053007e006402480411492447c1608403081a124401a803300624c8444b8815016d010601f800900a6010455780350032012402e80590b5a1a8c017404180420064024806b006100fe0038057008e0024003807100ae014c0208031007a124402c844305220314047825f239a0154074803e8083001c0208009000e01c402b805300860c4c023c69d005d010e0038057007f1a6c01a4007800e0122004c03f04e610f4004404180d6008201fc3d3008e0122002c057000a0122000c049000200ca015c04f0013002401e400b8036002c01e4015a20243dc05f400d801a01d2003c01900ae011c015833f007e48a400d8015000e00f42218031006613f41e48451260900fe01e801b0886097c041881b100e0054003881321e200b4018402b80f2005600d8443067e011c2c58491005643e47f0876b04be020c40d88e5002a010c0318127008200fa021c25f0a06110c022864f018d00562488fe10ed6104c97e8b270b4200540db866c8057011c248833f0b16))) (q (ReplayFast.packedGroup 4 0x10f401c8121001a000402b800504be042499a931d10364d7c472864f27e625f2000c053000e006c21e80390032000493e826d020200f2006c007001600840078023003604840ae800300a6016402e876b001a015c00c826124b6000433c867d12f6013412485a11a02100c107400d8006014c003801b007204843329335002a206c4098a81100e43c409d80250079000e02c805d0012002c01089c5008a001c006849107ce1714508805b16d200d400c80570036048412f864f002e013c8f1803d00be0154001856a802f110c00486af00ca00bc40d858911ca031a006c00b0042011400489c5000e016c02c805d002e001488f82c323a6175c130800c8017057400e80070036005c005801900920004905806900a5002e004801d0036048401b8057266a206c403884b11ca110c12d8029006a16ac0054029806e4cd440d880710962394221825b2792014c2d8800a803b057409880170036096c02782d3023a001c00481ad003a2dec0148b99074a00bc2c48181173900a60d6815d055649f4000801904d10076027811d26824d9416d82e306462eb417986d50a7215f42c4802f0f620e9413b401782ba095200ac06d04fe001403640118cca01ba003c0070039002e32781a501c10026003800b00ae193c00e800900a601b4018843900ba) (q (ReplayFast.packedGroup 3 0x9c002858d076e00f400680490c9a114c007826d00e609340098335235204bc01540138002009c01e805d251a00cc1e48012801f0004013801b24fa0adc019823b079222d489f804e801b0edc904827f22161b7c15b40058002009c003805d00b6000c002829d263a246413f8a19021e264a002d41b005d000e00280028017000c00c80490ca6001402a84530012002c0108a7500360924002805500a60f1c21e803d0096017c280903e8017000c00280550032012400481ad0336013c92a803c800b001c004800b000a0142005c291018a46ea002c01f0011000e013800182ba000c02980070016008400780230036) (ReplayFast.packedGroup 1 0x800b0046015c00180108003002c02b8009000e000c005801b00b2000402e80550886)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37247 : (runProg 6 (evenMask 217) (s37247,get4 s37247 0) p37247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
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
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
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
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h56 h68 h70 h77 h85 h94 h102 h103 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s37247 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3317,(R Z7384 u77 77),(R u1 Z3 1)⟩,⟨(R u91 Z979 91),Z4310,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1817 u103 103),Z5274,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2642,(R (R Z6755 u4 4) u68 68),Z2642,Z2642⟩⟩,⟨⟨(R u8 Z369 8),Z3614,Z7756,(R u8 Z369 8)⟩,⟨Z1193,Z4478,Z1193,Z1193⟩,⟨(R Z2140 u44 44),Z5656,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u56 Z2807 56),(R (R Z6855 u4 4) u68 68),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R Z643 u5 5),Z3858,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1387 91),Z4626,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2291 37),(R (R Z5969 u4 4) u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2954 57),(R Z6972 u70 70),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u8 Z797 8),Z4156,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u27 Z1559 27),Z5092,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2465,Z6394,Z2465,Z2465⟩,⟨Z3196,(R Z7148 u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3385,(R Z7463 u104 104),(R u65 Z26 65)⟩,⟨Z1030,Z4366,Z1030,Z1030⟩,⟨(R u37 Z1885 37),Z5379,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2662,(R (R (R Z6775 u4 4) u68 68) u77 77),Z2662,Z2662⟩⟩,⟨⟨Z488,Z3665,Z7791,Z488⟩,⟨(R u8 Z1218 8),Z4516,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2162,Z5710,Z2162,Z2162⟩,⟨(R u56 Z2863 56),(R (R Z6878 u4 4) u68 68),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u30 Z685 30),Z3885,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u27 Z1404 27),Z4668,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2355,(R (R (R Z6000 u4 4) u68 68) u104 104),Z2355,Z2355⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7011 u70 70) u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z829 u72 72),Z4192,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1606,Z5127,Z1606,Z1606⟩,⟨Z2541,(R Z6614 u104 104),Z2541,Z2541⟩,⟨Z3241,Z7196,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3447,Z7527,(R u65 Z69 65)⟩,⟨(R u21 Z1098 21),Z4410,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1914 37),Z5465,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R Z2694 u120 120),(R (R Z6796 u4 4) u68 68),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3750,(R Z7815 u104 104),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4552,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2250 108),Z5766,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u56 Z2879 56),(R Z6905 u70 70),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z733,Z4084,Z733,Z733⟩,⟨(R (R (R Z1494 u77 77) u85 85) u94 94),Z4708,(R (R (R Z1494 u77 77) u85 85) u94 94),(R (R (R Z1494 u77 77) u85 85) u94 94)⟩,⟨Z2392,(R (R Z6040 u70 70) u77 77),Z2392,Z2392⟩,⟨(R u108 Z3095 108),Z7038,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z910,Z4234,Z910,Z910⟩,⟨Z1657,Z5152,Z1657,Z1657⟩,⟨Z2573,(R (R (R (R Z6715 u4 4) u68 68) u70 70) u77 77),Z2573,Z2573⟩,⟨(R u56 Z3269 56),(R Z7267 u104 104),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨Z300,Z3522,(R Z7662 u104 104),Z300⟩,⟨Z1134,Z4442,Z1134,Z1134⟩,⟨(R u56 (R u8 Z2030 8) 56),Z5571,(R u56 (R u8 Z2030 8) 56),(R u56 (R u8 Z2030 8) 56)⟩,⟨(R u101 Z2740 101),(R (R Z6827 u4 4) u68 68),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z588 u44 44),Z3792,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1357,Z4590,Z1357,Z1357⟩,⟨(R u108 Z2266 108),Z5934,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2938 121),(R (R Z6931 u70 70) u77 77),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u8 Z779 8),Z4124,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u30 Z1512 30),Z5071,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2435,Z6124,Z2435,Z2435⟩,⟨(R u121 Z3143 121),Z7091,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z930,Z4274,Z930,Z930⟩,⟨(R Z1760 u102 102),Z5178,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2591,(R (R Z6734 u4 4) u68 68),Z2591,Z2591⟩,⟨Z3291,(R Z7306 u77 77),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3331,(R Z7394 u77 77),(R u1 Z10 1)⟩,⟨Z989,Z4324,Z989,Z989⟩,⟨Z1824,Z5315,Z1824,Z1824⟩,⟨Z2647,(R (R Z6760 u4 4) u68 68),Z2647,Z2647⟩⟩,⟨⟨Z429,Z3632,Z7764,Z429⟩,⟨(R Z1197 u85 85),Z4486,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2147 108),Z5666,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u56 Z2815 56),(R (R (R Z6860 u4 4) u68 68) u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z673,Z3862,Z673,Z673⟩,⟨(R u91 Z1391 91),Z4640,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2313 101),(R (R Z5974 u4 4) u68 68),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2974 121),(R Z6978 u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z809,Z4164,Z809,Z809⟩,⟨(R u27 Z1566 27),Z5099,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u108 Z2473 108),(R Z6464 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨(R Z3206 u94 94),Z7160,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3415,Z7474,(R u65 Z30 65)⟩,⟨(R Z1039 u68 68),Z4380,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u101 Z1901 101),Z5431,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2666 56),(R (R Z6779 u4 4) u68 68),(R u56 Z2666 56),(R u56 Z2666 56)⟩⟩,⟨⟨Z497,Z3707,(R Z7803 u104 104),Z497⟩,⟨Z1228,Z4524,Z1228,Z1228⟩,⟨(R Z2191 u44 44),Z5736,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u56 Z2867 56),(R (R Z6882 u4 4) u68 68),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z689,Z4054,Z689,Z689⟩,⟨(R u91 Z1424 91),Z4676,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2367,(R (R Z6012 u4 4) u68 68),Z2367,Z2367⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7015 u70 70) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4204,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1631,Z5132,Z1631,Z1631⟩,⟨Z2553,(R Z6622 u104 104),Z2553,Z2553⟩,⟨Z3251,(R Z7207 u104 104),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z88,Z3491,(R Z7542 u104 104),Z88⟩,⟨(R u30 (R u21 Z1103 21) 30),Z4418,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R u37 Z1961 37),Z5470,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2699 u120 120),(R (R Z6801 u4 4) u68 68),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3757,Z7836,(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4562,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2254 108),Z5774,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u56 Z2885 56),(R Z6912 u70 70),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z758,Z4094,Z758,Z758⟩,⟨(R (R Z1499 u77 77) u85 85),Z4728,(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨Z2406,(R Z6062 u70 70),Z2406,Z2406⟩,⟨Z3100,Z7051,Z3100,Z3100⟩⟩,⟨⟨Z916,Z4246,Z916,Z916⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5158,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2579,(R (R (R Z6721 u4 4) u68 68) u70 70),Z2579,Z2579⟩,⟨(R u56 Z3273 56),Z7279,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u103 103),Z3539,Z7682,(R (R Z348 u72 72) u103 103)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u94 94),Z4450,(R (R (R Z1146 u70 70) u85 85) u94 94),(R (R (R Z1146 u70 70) u85 85) u94 94)⟩,⟨(R u121 Z2093 121),Z5596,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2766 56),(R (R Z6842 u4 4) u68 68),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z592,Z3823,Z592,Z592⟩,⟨(R u27 Z1371 27),Z4598,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2270 108),(R (R (R Z5953 u4 4) u68 68) u70 70),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2942 121),(R (R Z6938 u70 70) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z783,Z4132,Z783,Z783⟩,⟨(R u30 Z1516 30),Z5077,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2443,(R (R Z6264 u77 77) u104 104),Z2443,Z2443⟩,⟨Z3155,Z7112,Z3155,Z3155⟩⟩,⟨⟨Z934,Z4282,Z934,Z934⟩,⟨Z1765,Z5184,Z1765,Z1765⟩,⟨Z2600,(R (R (R Z6740 u4 4) u68 68) u104 104),Z2600,Z2600⟩,⟨Z3297,(R (R Z7354 u77 77) u104 104),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3341,Z7430,(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1012 u4 4),Z4342,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u108 Z1852 108),Z5342,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u56 Z2652 56),(R (R (R Z6764 u4 4) u68 68) u77 77),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨Z459,Z3639,(R Z7772 u104 104),Z459⟩,⟨Z1201,Z4496,Z1201,Z1201⟩,⟨(R u108 Z2154 108),Z5690,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z6870 u4 4) u68 68),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R u30 Z677 30),Z3868,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u27 Z1396 27),Z4648,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2341,(R (R Z5984 u4 4) u68 68),Z2341,Z2341⟩,⟨(R u121 Z2978 121),(R Z6996 u70 70),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z816,Z4172,Z816,Z816⟩,⟨(R u91 Z1585 91),Z5109,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2485 u104 104),Z6548,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨(R Z3210 u94 94),(R Z7176 u77 77),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3434,Z7482,(R u65 Z34 65)⟩,⟨(R u21 Z1055 21),Z4388,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u37 Z1906 37),Z5443,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2677,(R (R (R Z6785 u4 4) u68 68) u104 104),Z2677,Z2677⟩⟩,⟨⟨Z504,Z3718,(R Z7807 u104 104),Z504⟩,⟨(R Z1248 u72 72),Z4532,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2198 108),Z5752,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u56 Z2871 56),(R Z6886 u70 70),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R (R (R Z718 u70 70) u77 77) u94 94),Z4068,(R (R (R Z718 u70 70) u77 77) u94 94),(R (R (R Z718 u70 70) u77 77) u94 94)⟩,⟨(R u91 Z1428 91),Z4688,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2376 u102 102),(R (R Z6020 u4 4) u68 68),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R Z3075 u44 44),(R Z7027 u70 70),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z896,Z4214,Z896,Z896⟩,⟨Z1649,Z5138,Z1649,Z1649⟩,⟨Z2560,Z6660,Z2560,Z2560⟩,⟨Z3260,Z7232,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3509,Z7643,(R u65 Z126 65)⟩,⟨Z1107,Z4426,Z1107,Z1107⟩,⟨(R u37 Z1971 37),Z5491,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u37 Z2714 37),(R (R Z6805 u4 4) u68 68),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z550 91),Z3764,Z7850,(R u91 Z550 91)⟩,⟨(R u30 Z1319 30),Z4570,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u108 Z2258 108),Z5788,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2929 57),(R (R Z6917 u70 70) u77 77),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z770,Z4104,Z770,Z770⟩,⟨(R u30 Z1504 30),Z4988,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2420,(R (R Z6072 u70 70) u104 104),Z2420,Z2420⟩,⟨(R u57 Z3112 57),(R Z7067 u77 77),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z922,Z4256,Z922,Z922⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5164,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2583,(R (R (R Z6726 u4 4) u68 68) u70 70),Z2583,Z2583⟩,⟨Z3277,Z7289,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3568,Z7739,(R u8 Z355 8)⟩,⟨(R u21 Z1152 21),Z4462,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u121 Z2109 121),Z5608,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2788,(R (R Z6846 u4 4) u68 68),Z2788,Z2788⟩⟩,⟨⟨(R u108 Z604 108),Z3830,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1378 91),Z4610,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2274 108),(R (R Z5957 u4 4) u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2946,(R Z6943 u70 70),Z2946,Z2946⟩⟩,⟨⟨(R u8 Z788 8),Z4140,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u30 Z1520 30),Z5082,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2450,Z6312,Z2450,Z2450⟩,⟨(R u30 Z3173 30),Z7131,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R u27 Z945 27),Z4290,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1788,Z5192,Z1788,Z1788⟩,⟨Z2621,(R (R Z6745 u4 4) u68 68),Z2621,Z2621⟩,⟨Z3306,(R Z7360 u77 77),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3376,Z7449,(R u65 Z22 65)⟩,⟨Z1019,Z4358,Z1019,Z1019⟩,⟨(R u37 Z1879 37),Z5373,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2657,(R (R (R Z6770 u4 4) u68 68) u77 77),Z2657,Z2657⟩⟩,⟨⟨Z478,Z3645,Z7783,Z478⟩,⟨(R u8 Z1209 8),Z4508,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2158 108),Z5695,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R Z2858 u103 103),(R (R Z6874 u4 4) u68 68),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u30 Z681 30),Z3881,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u27 Z1400 27),Z4656,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2350,(R (R Z5996 u4 4) u68 68),Z2350,Z2350⟩,⟨(R u121 Z2982 121),(R Z7005 u70 70),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z825 u72 72),Z4184,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1592 91),Z5116,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2519 121),(R Z6570 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3234,(R Z7186 u77 77),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3441,Z7509,(R u1 Z42 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4398,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1910 37),Z5454,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2687,(R (R Z6790 u4 4) u68 68),Z2687,Z2687⟩⟩,⟨⟨Z509,Z3742,(R Z7811 u104 104),Z509⟩,⟨(R (R Z1252 u72 72) u120 120),Z4544,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2207,Z5758,Z2207,Z2207⟩,⟨(R u56 Z2875 56),(R Z6897 u70 70),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4076,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1447,Z4700,Z1447,Z1447⟩,⟨(R Z2381 u102 102),(R (R Z6026 u4 4) u68 68),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u108 Z3090 108),(R Z7032 u70 70),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z904,Z4226,Z904,Z904⟩,⟨(R Z1653 u94 94),Z5148,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2565,Z6700,Z2565,Z2565⟩,⟨Z3265,Z7253,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3515,Z7650,(R Z139 u68 68)⟩,⟨Z1111,Z4434,Z1111,Z1111⟩,⟨(R u56 (R u8 Z2021 8) 56),Z5500,(R u56 (R u8 Z2021 8) 56),(R u56 (R u8 Z2021 8) 56)⟩,⟨(R u101 Z2729 101),(R (R Z6823 u4 4) u68 68),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3784,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1353,Z4582,Z1353,Z1353⟩,⟨(R u108 Z2262 108),Z5860,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2933 121),(R (R (R Z6924 u70 70) u77 77) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z774 u77 77),Z4116,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u30 Z1508 30),Z5065,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R Z2430 u103 103),(R Z6088 u70 70),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u121 Z3136 121),Z7078,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z926,Z4266,Z926,Z926⟩,⟨Z1735,Z5172,Z1735,Z1735⟩,⟨Z2587,(R (R (R Z6730 u4 4) u68 68) u70 70),Z2587,Z2587⟩,⟨(R u56 Z3281 56),(R Z7301 u77 77),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3598,(R Z7745 u104 104),(R u8 Z362 8)⟩,⟨Z1181,Z4470,Z1181,Z1181⟩,⟨Z2126,Z5633,Z2126,Z2126⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z6851 u4 4) u68 68),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z621,Z3837,Z621,Z621⟩,⟨(R u91 Z1382 91),Z4618,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2281 37),(R (R Z5962 u4 4) u68 68),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2950 57),(R (R Z6951 u70 70) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z793,Z4148,Z793,Z793⟩,⟨(R u30 Z1526 30),Z5088,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R Z2460 u44 44),Z6362,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3186,(R Z7137 u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u91 Z970 91),Z4302,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1812 u103 103),Z5221,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2630,(R (R Z6749 u4 4) u68 68),Z2630,Z2630⟩,⟨Z3313,(R (R Z7371 u77 77) u104 104),Z3313,Z3313⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3321,(R Z7385 u77 77),(R u1 Z6 1)⟩,⟨(R u91 Z980 91),Z4312,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1818,Z5275,Z1818,Z1818⟩,⟨Z2644,(R (R (R Z6756 u4 4) u68 68) u104 104),Z2644,Z2644⟩⟩,⟨⟨(R u8 Z373 8),Z3616,Z7757,(R u8 Z373 8)⟩,⟨Z1194,Z4480,Z1194,Z1194⟩,⟨(R Z2141 u44 44),Z5661,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u56 Z2808 56),(R (R (R Z6857 u4 4) u68 68) u104 104),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R Z644 u5 5),Z3859,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1388 91),Z4628,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2304 101),(R (R Z5970 u4 4) u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2955 57),(R Z6973 u70 70),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z804,Z4158,Z804,Z804⟩,⟨(R u27 Z1560 27),Z5093,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2467 108),Z6400,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3198,(R Z7149 u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3388,(R Z7464 u104 104),(R u65 Z27 65)⟩,⟨Z1033,Z4368,Z1033,Z1033⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5403,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2663,(R (R (R Z6776 u4 4) u68 68) u77 77),Z2663,Z2663⟩⟩,⟨⟨Z491,Z3666,Z7792,Z491⟩,⟨(R u56 Z1219 56),Z4518,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2163,Z5711,Z2163,Z2163⟩,⟨(R u56 Z2864 56),(R (R Z6879 u4 4) u68 68),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z686,Z3886,Z686,Z686⟩,⟨(R u91 Z1421 91),Z4670,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2358,(R (R Z6006 u4 4) u68 68),Z2358,Z2358⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7012 u70 70) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z830,Z4196,Z830,Z830⟩,⟨(R u30 Z1621 30),Z5128,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2544,(R Z6616 u104 104),Z2544,Z2544⟩,⟨Z3245,Z7197,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3449,(R Z7531 u104 104),(R u65 Z70 65)⟩,⟨(R u30 (R u21 Z1100 21) 30),Z4412,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u37 Z1915 37),Z5466,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2695 u120 120),(R (R Z6797 u4 4) u68 68),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3752,(R Z7816 u104 104),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4554,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2251 108),Z5768,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u56 Z2881 56),(R Z6907 u70 70),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z739,Z4086,Z739,Z739⟩,⟨(R (R Z1495 u85 85) u94 94),Z4722,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2401,(R Z6044 u70 70),Z2401,Z2401⟩,⟨Z3096,Z7043,Z3096,Z3096⟩⟩,⟨⟨Z911,Z4236,Z911,Z911⟩,⟨(R Z1658 u94 94),Z5154,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2574,(R (R (R Z6716 u4 4) u68 68) u70 70),Z2574,Z2574⟩,⟨Z3270,(R Z7268 u104 104),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3524,(R Z7663 u104 104),(R u8 Z308 8)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u94 94),Z4444,(R (R (R Z1142 u70 70) u85 85) u94 94),(R (R (R Z1142 u70 70) u85 85) u94 94)⟩,⟨(R u56 (R u8 Z2031 8) 56),Z5587,(R u56 (R u8 Z2031 8) 56),(R u56 (R u8 Z2031 8) 56)⟩,⟨(R Z2748 u85 85),(R (R Z6828 u4 4) u68 68),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3813,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R Z1358 u94 94),Z4592,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 Z2267 108),Z5938,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2939 121),(R Z6934 u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z780,Z4126,Z780,Z780⟩,⟨(R u30 Z1513 30),Z5072,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2437,(R Z6140 u104 104),Z2437,Z2437⟩,⟨(R u121 Z3144 121),Z7092,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z931,Z4276,Z931,Z931⟩,⟨(R Z1761 u102 102),Z5180,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2592,(R (R Z6736 u4 4) u68 68),Z2592,Z2592⟩,⟨Z3293,(R Z7310 u77 77),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3335,(R Z7397 u77 77),(R u1 Z15 1)⟩,⟨Z1002,Z4328,Z1002,Z1002⟩,⟨Z1830,Z5317,Z1830,Z1830⟩,⟨(R u56 Z2648 56),(R (R Z6761 u4 4) u68 68),(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3633,Z7766,(R u65 Z434 65)⟩,⟨(R Z1198 u85 85),Z4488,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2148,Z5669,Z2148,Z2148⟩,⟨Z2845,(R (R (R Z6861 u4 4) u68 68) u104 104),Z2845,Z2845⟩⟩,⟨⟨(R u30 Z674 30),Z3863,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1392 91),Z4642,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2316 101),(R (R Z5976 u4 4) u68 68),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2975 121),(R Z6979 u70 70),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z810,Z4166,Z810,Z810⟩,⟨(R u27 Z1571 27),Z5100,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2474 108),Z6480,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨(R Z3207 u94 94),Z7167,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3417,Z7475,(R u65 Z31 65)⟩,⟨(R Z1040 u68 68),Z4382,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u101 Z1902 101),Z5432,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2667,(R (R Z6781 u4 4) u68 68),Z2667,Z2667⟩⟩,⟨⟨Z498,Z3708,(R Z7804 u104 104),Z498⟩,⟨Z1229,Z4526,Z1229,Z1229⟩,⟨(R Z2193 u44 44),Z5737,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u56 Z2868 56),(R (R Z6883 u4 4) u68 68),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u30 Z690 30),Z4058,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1425 91),Z4682,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2368,(R (R Z6014 u4 4) u68 68),Z2368,Z2368⟩,⟨Z3052,(R Z7022 u70 70),Z3052,Z3052⟩⟩,⟨⟨(R Z878 u85 85),Z4206,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1640,Z5135,Z1640,Z1640⟩,⟨Z2554,(R Z6624 u104 104),Z2554,Z2554⟩,⟨Z3257,Z7209,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3495,(R Z7543 u104 104),(R u1 Z101 1)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z4420,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u37 Z1962 37),Z5472,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2700,(R (R Z6802 u4 4) u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z544 91),Z3761,Z7839,(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4564,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2255 108),Z5776,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2915 57),(R Z6913 u70 70),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z759,Z4096,Z759,Z759⟩,⟨(R u30 Z1501 30),Z4730,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2411,(R Z6064 u70 70),Z2411,Z2411⟩,⟨Z3105,(R Z7053 u77 77),Z3105,Z3105⟩⟩,⟨⟨Z918,Z4248,Z918,Z918⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5159,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2580,(R (R (R Z6722 u4 4) u68 68) u70 70),Z2580,Z2580⟩,⟨Z3274,Z7280,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),Z3543,Z7683,(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1147 u70 70) u94 94),Z4452,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R u121 Z2096 121),Z5597,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2768 56),(R (R Z6843 u4 4) u68 68),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u108 Z595 108),Z3826,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1372 27),Z4600,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2271 108),(R (R (R Z5954 u4 4) u68 68) u70 70),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2943 121),(R Z6940 u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z784,Z4134,Z784,Z784⟩,⟨(R u30 Z1517 30),Z5078,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2444,(R Z6280 u77 77),Z2444,Z2444⟩,⟨Z3158,Z7114,Z3158,Z3158⟩⟩,⟨⟨Z935,Z4284,Z935,Z935⟩,⟨Z1773,Z5185,Z1773,Z1773⟩,⟨Z2616,(R (R Z6742 u4 4) u68 68),Z2616,Z2616⟩,⟨Z3300,(R Z7356 u77 77),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,(R Z7445 u104 104),(R u65 Z19 65)⟩,⟨(R Z1014 u4 4),Z4344,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u108 Z1858 108),Z5358,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u56 Z2653 56),(R (R (R Z6765 u4 4) u68 68) u77 77),(R u56 Z2653 56),(R u56 Z2653 56)⟩⟩,⟨⟨Z471,Z3641,(R Z7773 u104 104),Z471⟩,⟨Z1206,Z4502,Z1206,Z1206⟩,⟨(R u108 Z2155 108),Z5691,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z6871 u4 4) u68 68),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z678,Z3874,Z678,Z678⟩,⟨(R u27 Z1397 27),Z4650,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2342,(R (R Z5990 u4 4) u68 68),Z2342,Z2342⟩,⟨(R u121 Z2979 121),(R Z6997 u70 70),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z819,Z4178,Z819,Z819⟩,⟨(R u91 Z1586 91),Z5112,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2490 57),Z6556,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3211,(R Z7178 u77 77),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z35,Z3436,Z7502,Z35⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4392,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1907 37),Z5444,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2681,(R (R Z6787 u4 4) u68 68),Z2681,Z2681⟩⟩,⟨⟨Z506,Z3719,(R Z7808 u104 104),Z506⟩,⟨(R Z1249 u120 120),Z4534,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2201 108),Z5754,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u56 Z2872 56),(R Z6892 u70 70),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R (R Z719 u70 70) u77 77),Z4070,(R (R Z719 u70 70) u77 77),(R (R Z719 u70 70) u77 77)⟩,⟨(R u91 Z1429 91),Z4690,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2377 u102 102),(R (R Z6021 u4 4) u68 68),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R Z3076 u44 44),(R Z7029 u70 70),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z897,Z4218,Z897,Z897⟩,⟨Z1650,Z5145,Z1650,Z1650⟩,⟨Z2561,Z6676,Z2561,Z2561⟩,⟨Z3262,(R Z7249 u104 104),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3510,(R Z7644 u104 104),(R u65 Z127 65)⟩,⟨Z1108,Z4428,Z1108,Z1108⟩,⟨(R u37 Z1972 37),Z5493,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6819 u4 4) u68 68),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u91 Z554 91),Z3775,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u30 Z1324 30),Z4572,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u108 Z2259 108),Z5838,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2930 121),(R (R Z6920 u70 70) u77 77),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z771 u77 77),Z4110,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u30 Z1505 30),Z5019,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2424,(R Z6080 u70 70),Z2424,Z2424⟩,⟨(R u57 Z3116 57),Z7072,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z923,Z4260,Z923,Z923⟩,⟨Z1712,Z5165,Z1712,Z1712⟩,⟨Z2584,(R (R (R Z6727 u4 4) u68 68) u70 70),Z2584,Z2584⟩,⟨(R u56 Z3278 56),(R Z7297 u77 77),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3572,(R Z7742 u104 104),(R u8 Z356 8)⟩,⟨(R u21 Z1164 21),Z4464,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2112,Z5610,Z2112,Z2112⟩,⟨Z2797,(R (R Z6847 u4 4) u68 68),Z2797,Z2797⟩⟩,⟨⟨(R u108 Z607 108),Z3832,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1379 91),Z4612,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2275 108),(R (R Z5958 u4 4) u68 68),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z2947 57),(R Z6947 u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z790,Z4142,Z790,Z790⟩,⟨(R u30 Z1521 30),Z5083,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2451,(R Z6318 u104 104),Z2451,Z2451⟩,⟨(R u30 Z3174 30),Z7133,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨(R u27 Z954 27),Z4292,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1799,Z5212,Z1799,Z1799⟩,⟨Z2623,(R (R Z6746 u4 4) u68 68),Z2623,Z2623⟩,⟨Z3309,(R (R Z7362 u77 77) u104 104),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,Z7450,(R u65 Z23 65)⟩,⟨Z1022,Z4360,Z1022,Z1022⟩,⟨(R u37 Z1880 37),Z5375,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2658 56),(R (R (R (R Z6771 u4 4) u68 68) u77 77) u104 104),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨Z480,Z3647,Z7787,Z480⟩,⟨(R u56 (R u8 Z1211 8) 56),Z4510,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u108 Z2159 108),Z5699,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u56 Z2860 56),(R (R Z6875 u4 4) u68 68),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z682,Z3882,Z682,Z682⟩,⟨(R u27 Z1401 27),Z4662,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2351,(R (R (R Z5997 u4 4) u68 68) u104 104),Z2351,Z2351⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7007 u70 70),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z826,Z4186,Z826,Z826⟩,⟨(R u91 Z1596 91),Z5117,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2525 121),Z6600,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3236,Z7188,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3443,Z7510,(R u1 Z43 1)⟩,⟨Z1095,Z4400,Z1095,Z1095⟩,⟨(R u37 Z1911 37),Z5462,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2688,(R (R Z6791 u4 4) u68 68),Z2688,Z2688⟩⟩,⟨⟨Z510,Z3745,(R Z7812 u104 104),Z510⟩,⟨(R (R Z1253 u72 72) u120 120),Z4546,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2211,Z5759,Z2211,Z2211⟩,⟨(R u56 Z2876 56),(R Z6898 u70 70),(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z724,Z4078,Z724,Z724⟩,⟨(R u30 Z1450 30),Z4702,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2382,(R (R Z6028 u4 4) u68 68),Z2382,Z2382⟩,⟨(R u108 Z3092 108),(R Z7035 u70 70),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z906,Z4228,Z906,Z906⟩,⟨(R Z1654 u94 94),Z5149,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2568,Z6708,Z2568,Z2568⟩,⟨(R u56 Z3266 56),Z7255,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3517,(R Z7652 u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u30 Z1112 30),Z4436,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u56 (R u8 Z2027 8) 56),Z5507,(R u56 (R u8 Z2027 8) 56),(R u56 (R u8 Z2027 8) 56)⟩,⟨(R u101 Z2732 101),(R (R Z6824 u4 4) u68 68),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z560,Z3786,Z560,Z560⟩,⟨(R Z1354 u94 94),Z4584,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u108 Z2263 108),Z5872,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2934 121),(R (R Z6926 u70 70) u77 77),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z776 u77 77),Z4118,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u30 Z1509 30),Z5066,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R Z2432 u103 103),(R Z6092 u70 70),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u121 Z3137 121),Z7083,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z927,Z4268,Z927,Z927⟩,⟨Z1737,Z5175,Z1737,Z1737⟩,⟨Z2588,(R (R Z6731 u4 4) u68 68),Z2588,Z2588⟩,⟨(R u56 Z3282 56),(R Z7302 u77 77),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u8 Z363 8),Z3602,(R Z7746 u104 104),(R u8 Z363 8)⟩,⟨Z1182,Z4472,Z1182,Z1182⟩,⟨Z2134,Z5635,Z2134,Z2134⟩,⟨(R Z2804 u102 102),(R (R Z6852 u4 4) u68 68),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z639 u5 5),Z3839,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1383 91),Z4620,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2284 37),(R (R (R Z5965 u4 4) u68 68) u77 77),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2951 57),(R Z6956 u70 70),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u8 Z794 8),Z4150,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1553,Z5089,Z1553,Z1553⟩,⟨(R Z2461 u44 44),Z6366,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3187,Z7141,Z3187,Z3187⟩⟩,⟨⟨(R u91 Z971 91),Z4304,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1813 u103 103),Z5257,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2632,(R (R Z6750 u4 4) u68 68),Z2632,Z2632⟩,⟨(R Z3314 u120 120),(R (R Z7373 u77 77) u104 104),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3325,(R Z7387 u77 77),(R u1 Z7 1)⟩,⟨(R u91 Z982 91),Z4318,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1819,Z5297,Z1819,Z1819⟩,⟨Z2645,(R (R Z6758 u4 4) u68 68),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z411 1),Z3619,Z7758,(R u1 Z411 1)⟩,⟨(R Z1195 u85 85),Z4482,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2144 108),Z5662,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u56 Z2811 56),(R (R (R Z6858 u4 4) u68 68) u104 104),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z671,Z3860,Z671,Z671⟩,⟨(R u91 Z1389 91),Z4630,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2307 101),(R (R Z5971 u4 4) u68 68),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2956 57),(R (R Z6974 u70 70) u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z806,Z4160,Z806,Z806⟩,⟨(R u27 Z1564 27),Z5095,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2468 108),Z6454,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3201,(R Z7150 u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3390,(R Z7465 u104 104),(R u65 Z28 65)⟩,⟨(R Z1036 u68 68),Z4372,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 Z1898 101),Z5405,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2664 56),(R (R (R Z6777 u4 4) u68 68) u77 77),(R u56 Z2664 56),(R u56 Z2664 56)⟩⟩,⟨⟨Z492,Z3668,Z7794,Z492⟩,⟨(R u56 (R u8 Z1220 8) 56),Z4520,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2168,Z5712,Z2168,Z2168⟩,⟨(R u56 Z2865 56),(R (R Z6880 u4 4) u68 68),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u30 Z687 30),Z4050,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1422 91),Z4672,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2361,(R (R Z6008 u4 4) u68 68),Z2361,Z2361⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7013 u70 70) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4200,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u30 Z1622 30),Z5129,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2545,(R Z6618 u104 104),Z2545,Z2545⟩,⟨Z3246,Z7200,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,(R Z7540 u104 104),(R u65 Z71 65)⟩,⟨(R u21 Z1101 21),Z4414,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1959 37),Z5467,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2696 u120 120),(R (R (R Z6798 u4 4) u68 68) u104 104),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u27 Z528 27),Z3754,(R Z7817 u104 104),(R u27 Z528 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4556,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2252 108),Z5769,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u56 Z2882 56),(R (R Z6909 u70 70) u104 104),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z755,Z4088,Z755,Z755⟩,⟨(R (R Z1496 u77 77) u94 94),Z4724,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2403,(R Z6046 u70 70),Z2403,Z2403⟩,⟨(R u108 Z3097 108),(R Z7045 u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z913,Z4242,Z913,Z913⟩,⟨Z1659,Z5155,Z1659,Z1659⟩,⟨Z2577,(R (R (R Z6717 u4 4) u68 68) u70 70),Z2577,Z2577⟩,⟨Z3271,(R Z7271 u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3525,(R Z7664 u104 104),(R Z326 u5 5)⟩,⟨(R (R Z1143 u85 85) u94 94),Z4446,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2064,Z5591,Z2064,Z2064⟩,⟨Z2753,(R (R Z6839 u4 4) u68 68),Z2753,Z2753⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3816,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u27 Z1364 27),Z4594,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2268 108),Z5946,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2940 121),(R Z6936 u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z781,Z4128,Z781,Z781⟩,⟨(R u30 Z1514 30),Z5073,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2438,Z6168,Z2438,Z2438⟩,⟨(R u121 Z3149 121),Z7109,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z932,Z4278,Z932,Z932⟩,⟨Z1762,Z5181,Z1762,Z1762⟩,⟨Z2593,(R (R Z6738 u4 4) u68 68),Z2593,Z2593⟩,⟨Z3294,(R (R Z7312 u77 77) u104 104),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3337,(R Z7403 u104 104),(R u1 Z16 1)⟩,⟨(R Z1010 u4 4),Z4332,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u108 Z1846 108),Z5322,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2649,(R (R Z6762 u4 4) u68 68),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z441 65),Z3635,Z7767,(R u65 Z441 65)⟩,⟨Z1199,Z4490,Z1199,Z1199⟩,⟨Z2150,Z5671,Z2150,Z2150⟩,⟨Z2847,(R (R (R Z6862 u4 4) u68 68) u104 104),Z2847,Z2847⟩⟩,⟨⟨Z675,Z3864,Z675,Z675⟩,⟨(R u91 Z1393 91),Z4644,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2325 u77 77),(R (R Z5981 u4 4) u68 68),(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨(R u121 Z2976 121),(R (R Z6993 u70 70) u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z813,Z4168,Z813,Z813⟩,⟨(R u91 Z1580 91),Z5105,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2477,(R Z6538 u104 104),Z2477,Z2477⟩,⟨(R Z3208 u94 94),Z7168,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3432,Z7478,(R u65 Z32 65)⟩,⟨(R Z1041 u68 68),Z4384,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u101 Z1903 101),Z5433,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2675,(R (R Z6783 u4 4) u68 68),Z2675,Z2675⟩⟩,⟨⟨Z499,Z3715,(R Z7805 u104 104),Z499⟩,⟨Z1232,Z4528,Z1232,Z1232⟩,⟨(R Z2194 u44 44),Z5750,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u56 Z2869 56),(R Z6884 u70 70),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u30 Z691 30),Z4060,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1426 91),Z4684,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2371,(R (R Z6016 u4 4) u68 68),Z2371,Z2371⟩,⟨(R Z3073 u44 44),(R Z7023 u70 70),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z883,Z4210,Z883,Z883⟩,⟨Z1641,Z5136,Z1641,Z1641⟩,⟨Z2556,(R Z6626 u104 104),Z2556,Z2556⟩,⟨Z3258,Z7211,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3496,Z7553,(R u1 Z103 1)⟩,⟨(R u21 Z1105 21),Z4422,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1969 37),Z5481,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u37 Z2703 37),(R (R Z6803 u4 4) u68 68),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z546 91),Z3762,Z7841,(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4566,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2256 108),Z5778,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2916 57),(R Z6915 u70 70),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z760,Z4098,Z760,Z760⟩,⟨(R u30 Z1502 30),Z4732,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2414,(R Z6066 u70 70),Z2414,Z2414⟩,⟨(R u57 Z3106 57),(R Z7058 u77 77),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z920,Z4250,Z920,Z920⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5162,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2581,(R (R (R (R Z6723 u4 4) u68 68) u70 70) u104 104),Z2581,Z2581⟩,⟨(R u56 Z3275 56),Z7282,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R (R Z350 u72 72) u103 103),Z3563,Z7736,(R (R Z350 u72 72) u103 103)⟩,⟨Z1148,Z4458,Z1148,Z1148⟩,⟨(R u121 Z2102 121),Z5601,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2778,(R (R Z6844 u4 4) u68 68),Z2778,Z2778⟩⟩,⟨⟨(R u108 Z598 108),Z3828,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1374 27),Z4602,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2272 108),(R (R (R Z5955 u4 4) u68 68) u70 70),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2944 121),(R Z6941 u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4136,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u30 Z1518 30),Z5079,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2445,(R Z6288 u77 77),Z2445,Z2445⟩,⟨Z3161,Z7115,Z3161,Z3161⟩⟩,⟨⟨Z936,Z4286,Z936,Z936⟩,⟨Z1786,Z5190,Z1786,Z1786⟩,⟨Z2618,(R (R Z6743 u4 4) u68 68),Z2618,Z2618⟩,⟨Z3302,(R Z7357 u77 77),Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3373,Z7447,(R u65 Z20 65)⟩,⟨(R Z1015 u4 4),Z4346,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5360,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u56 Z2654 56),(R (R (R Z6767 u4 4) u68 68) u77 77),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨Z472,Z3642,(R Z7774 u104 104),Z472⟩,⟨(R u8 Z1207 8),Z4504,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z2156 108),Z5692,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z6872 u4 4) u68 68),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R u30 Z679 30),Z3875,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u27 Z1398 27),Z4652,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2345,(R (R Z5992 u4 4) u68 68),Z2345,Z2345⟩,⟨(R u121 Z2980 121),(R Z7000 u70 70),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z822,Z4180,Z822,Z822⟩,⟨(R u91 Z1590 91),Z5113,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2493 57),Z6560,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3219,(R (R Z7180 u77 77) u104 104),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3437,(R Z7504 u104 104),(R u1 Z40 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4394,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1908 37),Z5447,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2682,(R (R Z6788 u4 4) u68 68),Z2682,Z2682⟩⟩,⟨⟨Z507,Z3721,(R Z7809 u104 104),Z507⟩,⟨(R (R Z1250 u72 72) u120 120),Z4536,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u108 Z2203 108),Z5755,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u56 Z2873 56),(R (R Z6893 u70 70) u104 104),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R (R (R Z721 u70 70) u77 77) u94 94),Z4072,(R (R (R Z721 u70 70) u77 77) u94 94),(R (R (R Z721 u70 70) u77 77) u94 94)⟩,⟨(R u91 Z1430 91),Z4692,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2379 u102 102),(R (R Z6022 u4 4) u68 68),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R Z3077 u44 44),(R Z7030 u70 70),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z898,Z4220,Z898,Z898⟩,⟨Z1651,Z5146,Z1651,Z1651⟩,⟨Z2562,Z6696,Z2562,Z2562⟩,⟨Z3263,Z7251,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3512,Z7648,(R u65 Z129 65)⟩,⟨(R u30 Z1109 30),Z4430,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u37 Z1973 37),Z5494,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6820 u4 4) u68 68),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u91 Z555 91),Z3776,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1331,Z4578,Z1331,Z1331⟩,⟨(R u108 Z2260 108),Z5851,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2931 121),(R (R Z6922 u70 70) u77 77),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z772 u77 77),Z4112,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u30 Z1506 30),Z5061,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2427,(R Z6084 u70 70),Z2427,Z2427⟩,⟨(R u57 Z3118 57),(R Z7074 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z924,Z4262,Z924,Z924⟩,⟨Z1726,Z5169,Z1726,Z1726⟩,⟨Z2585,(R (R (R Z6728 u4 4) u68 68) u70 70),Z2585,Z2585⟩,⟨(R u56 Z3279 56),(R Z7298 u77 77),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u8 Z357 8),Z3575,(R Z7743 u104 104),(R u8 Z357 8)⟩,⟨Z1173,Z4466,Z1173,Z1173⟩,⟨Z2117,Z5611,Z2117,Z2117⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R (R Z6848 u4 4) u68 68) u104 104),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u108 Z610 108),Z3833,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1380 91),Z4614,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2276,(R (R Z5959 u4 4) u68 68),Z2276,Z2276⟩,⟨(R u57 Z2948 57),(R Z6949 u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u8 Z791 8),Z4144,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u30 Z1524 30),Z5085,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2455,(R Z6320 u104 104),Z2455,Z2455⟩,⟨(R u30 Z3178 30),Z7134,(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨(R u91 Z964 91),Z4294,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1801,Z5214,Z1801,Z1801⟩,⟨Z2626,(R (R Z6747 u4 4) u68 68),Z2626,Z2626⟩,⟨(R Z3311 u120 120),(R Z7366 u77 77),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3380,Z7457,(R u65 Z24 65)⟩,⟨Z1026,Z4362,Z1026,Z1026⟩,⟨(R u37 Z1882 37),Z5376,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u56 Z2659 56),(R (R (R Z6773 u4 4) u68 68) u77 77),(R u56 Z2659 56),(R u56 Z2659 56)⟩⟩,⟨⟨Z481,Z3661,Z7788,Z481⟩,⟨(R u56 Z1214 56),Z4512,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2160,Z5707,Z2160,Z2160⟩,⟨(R u56 Z2861 56),(R (R Z6876 u4 4) u68 68),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u30 Z683 30),Z3883,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u27 Z1402 27),Z4664,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2353,(R (R (R Z5998 u4 4) u68 68) u104 104),Z2353,Z2353⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7008 u70 70),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z827 u72 72),Z4188,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1597 91),Z5120,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2529 121),(R Z6606 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3239,Z7192,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3445,(R Z7523 u104 104),(R u1 Z44 1)⟩,⟨(R u21 Z1096 21),Z4402,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1912 37),Z5463,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2689,(R (R Z6792 u4 4) u68 68),Z2689,Z2689⟩⟩,⟨⟨Z511,Z3746,(R Z7813 u104 104),Z511⟩,⟨Z1254,Z4548,Z1254,Z1254⟩,⟨Z2214,Z5761,Z2214,Z2214⟩,⟨(R u56 Z2877 56),(R (R Z6901 u70 70) u77 77),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z726,Z4080,Z726,Z726⟩,⟨(R u30 (R u21 Z1455 21) 30),Z4704,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨Z2388,(R Z6032 u70 70),Z2388,Z2388⟩,⟨Z3093,(R Z7036 u70 70),Z3093,Z3093⟩⟩,⟨⟨Z908,Z4230,Z908,Z908⟩,⟨(R Z1655 u94 94),Z5150,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2570,(R (R (R Z6713 u4 4) u68 68) u70 70),Z2570,Z2570⟩,⟨Z3267,Z7263,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3519,Z7655,(R u8 Z261 8)⟩,⟨Z1114,Z4438,Z1114,Z1114⟩,⟨(R u56 Z2028 56),Z5569,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u101 Z2734 101),(R (R Z6825 u4 4) u68 68),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z565,Z3787,Z565,Z565⟩,⟨(R Z1355 u94 94),Z4586,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2264 108),(R (R Z5874 u4 4) u68 68),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2935 121),(R (R Z6927 u70 70) u77 77),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z777,Z4120,Z777,Z777⟩,⟨(R u30 Z1510 30),Z5067,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R Z2433 u103 103),(R Z6096 u70 70),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u121 Z3138 121),Z7085,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z928,Z4270,Z928,Z928⟩,⟨Z1752,Z5176,Z1752,Z1752⟩,⟨Z2589,(R (R (R Z6732 u4 4) u68 68) u77 77),Z2589,Z2589⟩,⟨Z3283,(R Z7303 u77 77),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u8 Z367 8),Z3603,(R Z7747 u104 104),(R u8 Z367 8)⟩,⟨Z1183,Z4474,Z1183,Z1183⟩,⟨Z2135,Z5636,Z2135,Z2135⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z6853 u4 4) u68 68),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R Z640 u5 5),Z3841,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1384 91),Z4622,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2285 37),(R (R (R Z5966 u4 4) u68 68) u77 77),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2952 57),(R Z6957 u70 70),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u8 Z795 8),Z4152,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u27 Z1554 27),Z5090,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2462 108),(R Z6370 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3192,Z7144,Z3192,Z3192⟩⟩,⟨⟨(R u91 Z973 91),Z4306,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1814 u103 103),Z5270,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2639,(R (R Z6752 u4 4) u68 68),Z2639,Z2639⟩,⟨(R Z3315 u120 120),(R (R Z7376 u77 77) u104 104),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3326,(R Z7391 u77 77),(R u1 Z9 1)⟩,⟨Z985,Z4320,Z985,Z985⟩,⟨Z1821,Z5312,Z1821,Z1821⟩,⟨Z2646,(R (R Z6759 u4 4) u68 68),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z417 1),Z3620,Z7759,(R u1 Z417 1)⟩,⟨(R Z1196 u85 85),Z4484,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2145 108),Z5665,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u56 Z2813 56),(R (R (R Z6859 u4 4) u68 68) u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z672,Z3861,Z672,Z672⟩,⟨(R u91 Z1390 91),Z4638,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2310 101),(R (R Z5972 u4 4) u68 68),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2973 121),(R Z6976 u70 70),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z807,Z4162,Z807,Z807⟩,⟨(R u27 Z1565 27),Z5096,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2471,Z6456,Z2471,Z2471⟩,⟨Z3205,(R Z7151 u104 104),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3410,(R Z7467 u104 104),(R u65 Z29 65)⟩,⟨(R Z1038 u68 68),Z4378,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u101 Z1899 101),Z5409,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2665 56),(R (R (R Z6778 u4 4) u68 68) u77 77),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨Z495,Z3670,Z7795,Z495⟩,⟨(R u56 (R u8 Z1221 8) 56),Z4522,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2170,Z5735,Z2170,Z2170⟩,⟨(R u56 Z2866 56),(R (R Z6881 u4 4) u68 68),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u30 Z688 30),Z4052,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1423 91),Z4674,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2365,(R (R Z6010 u4 4) u68 68),Z2365,Z2365⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7014 u70 70) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4202,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1626,Z5131,Z1626,Z1626⟩,⟨Z2551,(R Z6620 u104 104),Z2551,Z2551⟩,⟨Z3247,Z7205,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3489,(R Z7541 u104 104),(R (R Z87 u68 68) u70 70)⟩,⟨(R u21 Z1102 21),Z4416,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1960 37),Z5468,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2698 u120 120),(R (R Z6800 u4 4) u68 68),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3756,Z7835,(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4558,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2253 108),Z5773,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u56 Z2884 56),(R Z6911 u70 70),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z757,Z4090,Z757,Z757⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z4726,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨Z2404,(R Z6056 u70 70),Z2404,Z2404⟩,⟨(R u108 Z3098 108),Z7047,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨Z914,Z4244,Z914,Z914⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5156,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2578,(R (R (R Z6719 u4 4) u68 68) u70 70),Z2578,Z2578⟩,⟨(R u56 Z3272 56),Z7278,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨Z343,Z3536,(R Z7665 u104 104),Z343⟩,⟨(R (R (R Z1145 u70 70) u85 85) u94 94),Z4448,(R (R (R Z1145 u70 70) u85 85) u94 94),(R (R (R Z1145 u70 70) u85 85) u94 94)⟩,⟨(R u57 Z2067 57),Z5593,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2764 56),(R (R (R Z6840 u4 4) u68 68) u104 104),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3817,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u27 Z1365 27),Z4596,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2269 108),Z5950,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2941 121),(R Z6937 u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u8 Z782 8),Z4130,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u30 Z1515 30),Z5076,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2439,(R (R Z6262 u77 77) u104 104),Z2439,Z2439⟩,⟨(R u121 Z3150 121),(R Z7110 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z933,Z4280,Z933,Z933⟩,⟨(R Z1763 u102 102),Z5182,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2594,(R (R Z6739 u4 4) u68 68),Z2594,Z2594⟩,⟨Z3296,(R (R Z7335 u77 77) u104 104),Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3339,(R Z7426 u104 104),(R u1 Z17 1)⟩,⟨Z1011,Z4336,Z1011,Z1011⟩,⟨Z1847,Z5324,Z1847,Z1847⟩,⟨Z2651,(R (R Z6763 u4 4) u68 68),Z2651,Z2651⟩⟩,⟨⟨(R Z455 u77 77),Z3637,(R Z7771 u104 104),(R Z455 u77 77)⟩,⟨(R Z1200 u85 85),Z4492,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2152,Z5688,Z2152,Z2152⟩,⟨Z2850,(R (R Z6869 u4 4) u68 68),Z2850,Z2850⟩⟩,⟨⟨Z676,Z3866,Z676,Z676⟩,⟨(R u27 Z1395 27),Z4646,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2329,(R (R Z5982 u4 4) u68 68),Z2329,Z2329⟩,⟨(R u121 Z2977 121),(R Z6995 u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z815,Z4170,Z815,Z815⟩,⟨(R u91 Z1584 91),Z5106,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2480 108),(R Z6540 u104 104),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨(R Z3209 u94 94),(R Z7173 u77 77),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3433,Z7481,(R u65 Z33 65)⟩,⟨(R u21 Z1044 21),Z4386,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5441,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨Z2676,(R (R Z6784 u4 4) u68 68),Z2676,Z2676⟩⟩,⟨⟨Z501,Z3716,(R Z7806 u104 104),Z501⟩,⟨Z1238,Z4530,Z1238,Z1238⟩,⟨(R u108 Z2197 108),Z5751,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u56 Z2870 56),(R (R Z6885 u70 70) u77 77),(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z710,Z4064,Z710,Z710⟩,⟨(R u91 Z1427 91),Z4686,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2374,(R (R Z6018 u4 4) u68 68),Z2374,Z2374⟩,⟨Z3074,(R Z7026 u70 70),Z3074,Z3074⟩⟩,⟨⟨Z894,Z4212,Z894,Z894⟩,⟨Z1642,Z5137,Z1642,Z1642⟩,⟨Z2557,(R Z6628 u104 104),Z2557,Z2557⟩,⟨Z3259,Z7228,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3508,Z7563,(R u65 Z125 65)⟩,⟨(R u30 Z1106 30),Z4424,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u37 Z1970 37),Z5487,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6804 u4 4) u68 68),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u91 Z548 91),Z3763,Z7849,(R u91 Z548 91)⟩,⟨Z1307,Z4568,Z1307,Z1307⟩,⟨(R u108 Z2257 108),Z5780,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2923 57),(R Z6916 u70 70),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z768,Z4102,Z768,Z768⟩,⟨(R u30 Z1503 30),Z4906,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2418,(R (R Z6070 u70 70) u104 104),Z2418,Z2418⟩,⟨(R u57 Z3110 57),(R (R Z7060 u77 77) u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z921,Z4252,Z921,Z921⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5163,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2582,(R (R (R Z6725 u4 4) u68 68) u70 70),Z2582,Z2582⟩,⟨Z3276,Z7285,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R Z352 u103 103),Z3564,Z7737,(R Z352 u103 103)⟩,⟨(R u21 Z1151 21),Z4460,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u121 Z2106 121),Z5606,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2784,(R (R Z6845 u4 4) u68 68),Z2784,Z2784⟩⟩,⟨⟨Z603,Z3829,Z603,Z603⟩,⟨(R u27 Z1377 27),Z4604,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2273 108),(R (R (R Z5956 u4 4) u68 68) u70 70),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2945 121),(R Z6942 u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u8 Z786 8),Z4138,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u30 Z1519 30),Z5081,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2449,Z6304,Z2449,Z2449⟩,⟨Z3172,(R Z7129 u104 104),Z3172,Z3172⟩⟩,⟨⟨(R u27 Z941 27),Z4288,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1787,Z5191,Z1787,Z1787⟩,⟨Z2619,(R (R Z6744 u4 4) u68 68),Z2619,Z2619⟩,⟨Z3303,(R Z7358 u77 77),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,Z7448,(R u65 Z21 65)⟩,⟨Z1016,Z4348,Z1016,Z1016⟩,⟨(R u37 Z1876 37),Z5363,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2656,(R (R (R Z6769 u4 4) u68 68) u77 77),Z2656,Z2656⟩⟩,⟨⟨Z475,Z3644,(R Z7775 u104 104),Z475⟩,⟨(R u56 Z1208 56),Z4506,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u108 Z2157 108),Z5693,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z6873 u4 4) u68 68),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z680,Z3880,Z680,Z680⟩,⟨(R u27 Z1399 27),Z4654,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2348,(R (R Z5994 u4 4) u68 68),Z2348,Z2348⟩,⟨(R u121 Z2981 121),(R (R Z7001 u70 70) u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4182,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1591 91),Z5115,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2516 121),Z6564,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3233,(R Z7182 u77 77),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3439,Z7506,(R u1 Z41 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4396,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1909 37),Z5452,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2683,(R (R Z6789 u4 4) u68 68),Z2683,Z2683⟩⟩,⟨⟨Z508,Z3722,(R Z7810 u104 104),Z508⟩,⟨(R (R Z1251 u72 72) u120 120),Z4542,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u108 Z2205 108),Z5756,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u56 Z2874 56),(R Z6896 u70 70),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R (R (R Z722 u70 70) u77 77) u94 94),Z4074,(R (R (R Z722 u70 70) u77 77) u94 94),(R (R (R Z722 u70 70) u77 77) u94 94)⟩,⟨Z1446,Z4698,Z1446,Z1446⟩,⟨(R Z2380 u102 102),(R (R Z6024 u4 4) u68 68),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3089,(R Z7031 u70 70),Z3089,Z3089⟩⟩,⟨⟨Z901,Z4222,Z901,Z901⟩,⟨Z1652,Z5147,Z1652,Z1652⟩,⟨Z2563,Z6698,Z2563,Z2563⟩,⟨Z3264,Z7252,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3514,Z7649,(R u65 Z130 65)⟩,⟨(R u30 Z1110 30),Z4432,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u37 Z1974 37),Z5496,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R (R Z6821 u4 4) u68 68) u104 104),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u91 Z557 91),Z3780,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1347,Z4580,Z1347,Z1347⟩,⟨(R u108 Z2261 108),Z5854,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2932 121),(R (R Z6923 u70 70) u77 77),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z773 u77 77),Z4114,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u30 Z1507 30),Z5063,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R Z2429 u103 103),(R Z6086 u70 70),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u121 Z3132 121),Z7077,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z925,Z4264,Z925,Z925⟩,⟨Z1734,Z5171,Z1734,Z1734⟩,⟨Z2586,(R (R (R Z6729 u4 4) u68 68) u70 70),Z2586,Z2586⟩,⟨Z3280,(R (R Z7299 u77 77) u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3577,(R Z7744 u104 104),(R u8 Z361 8)⟩,⟨Z1180,Z4468,Z1180,Z1180⟩,⟨Z2122,Z5612,Z2122,Z2122⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z6850 u4 4) u68 68),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R Z612 u68 68),Z3835,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1381 91),Z4616,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2278 37),(R (R Z5960 u4 4) u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2949 57),(R Z6950 u70 70),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u8 Z792 8),Z4146,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u30 Z1525 30),Z5086,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R Z2457 u44 44),Z6341,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3179,Z7135,Z3179,Z3179⟩⟩,⟨⟨(R u91 Z967 91),Z4296,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1811,Z5215,Z1811,Z1811⟩,⟨Z2627,(R (R (R Z6748 u4 4) u68 68) u77 77),Z2627,Z2627⟩,⟨(R Z3312 u120 120),(R Z7368 u77 77),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3384,(R Z7462 u104 104),(R u65 Z25 65)⟩,⟨Z1028,Z4364,Z1028,Z1028⟩,⟨(R u37 Z1883 37),Z5377,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u56 Z2660 56),(R (R (R Z6774 u4 4) u68 68) u77 77),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨Z484,Z3663,Z7789,Z484⟩,⟨(R u56 (R u8 Z1217 8) 56),Z4514,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2161,Z5708,Z2161,Z2161⟩,⟨(R u56 Z2862 56),(R (R Z6877 u4 4) u68 68),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z684,Z3884,Z684,Z684⟩,⟨(R u27 Z1403 27),Z4666,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2354,(R (R (R Z5999 u4 4) u68 68) u104 104),Z2354,Z2354⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7010 u70 70) u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z828 u72 72),Z4190,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1598 91),Z5125,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2537,(R Z6608 u104 104),Z2537,Z2537⟩,⟨Z3240,(R Z7194 u104 104),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3446,Z7525,(R u1 Z45 1)⟩,⟨(R u30 (R u21 Z1097 21) 30),Z4404,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u37 Z1913 37),Z5464,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2693,(R (R Z6794 u4 4) u68 68),Z2693,Z2693⟩⟩,⟨⟨Z512,Z3749,(R Z7814 u104 104),Z512⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4550,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2222,Z5762,Z2222,Z2222⟩,⟨(R u56 Z2878 56),(R Z6902 u70 70),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z728,Z4082,Z728,Z728⟩,⟨(R u30 (R u21 Z1456 21) 30),Z4706,(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨Z2389,(R (R Z6038 u70 70) u77 77),Z2389,Z2389⟩,⟨(R u108 Z3094 108),(R Z7037 u77 77),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z909,Z4232,Z909,Z909⟩,⟨(R Z1656 u94 94),Z5151,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2571,(R (R (R Z6714 u4 4) u68 68) u70 70),Z2571,Z2571⟩,⟨Z3268,(R Z7266 u104 104),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3521,(R Z7661 u104 104),(R Z272 u5 5)⟩,⟨(R u30 Z1115 30),Z4440,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u8 Z2029 8),Z5570,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u101 Z2738 101),(R (R Z6826 u4 4) u68 68),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3789,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R Z1356 u94 94),Z4588,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2265 108),(R Z5922 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2936 121),(R (R Z6928 u70 70) u77 77),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z778,Z4122,Z778,Z778⟩,⟨(R u30 Z1511 30),Z5070,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R Z2434 u103 103),(R Z6100 u70 70),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u121 Z3142 121),(R Z7087 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z929,Z4272,Z929,Z929⟩,⟨(R Z1759 u102 102),Z5177,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2590,(R (R Z6733 u4 4) u68 68),Z2590,Z2590⟩,⟨(R u56 Z3284 56),(R Z7304 u77 77),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u8 Z368 8),Z3613,Z7755,(R u8 Z368 8)⟩,⟨Z1184,Z4476,Z1184,Z1184⟩,⟨(R Z2138 u44 44),Z5637,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2806,(R (R Z6854 u4 4) u68 68),Z2806,Z2806⟩⟩,⟨⟨(R Z642 u5 5),Z3854,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1385 91),Z4624,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2290 37),(R (R (R Z5968 u4 4) u68 68) u77 77),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2953 57),(R Z6958 u70 70),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z796,Z4154,Z796,Z796⟩,⟨(R u27 Z1558 27),Z5091,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2464,(R Z6372 u104 104),Z2464,Z2464⟩,⟨Z3195,(R Z7147 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u91 Z977 91),Z4308,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1815,Z5271,Z1815,Z1815⟩,⟨Z2641,(R (R Z6754 u4 4) u68 68),Z2641,Z2641⟩,⟨(R Z3316 u120 120),(R Z7383 u77 77),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37247 ok37247)
