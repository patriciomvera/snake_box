import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s23695 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123158725681248) (lf 57349) (lf 57349)) (node (lf 1532083) (lf 6493947543058389352456) (lf 1532083) (lf 1532083)) (node (lf 140202833862875) (lf 8707854102468317904964) (lf 140202833862875) (lf 140202833862875)) (lf 9445881521099734106334)) (node (node (lf 14295441555) (lf 16107765904) (lf 14295441555) (lf 14295441555)) (node (lf 95509714816837451367415836) (lf 8707863076682223829000) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 61029942616135) (lf 3178785)) (node (node (lf 14832378013) (lf 1080987070233313366) (lf 14832378013) (lf 14832378013)) (node (lf 110514274869385) (lf 8560081971703559094304) (lf 110514274869385) (lf 110514274869385)) (lf 1957999) (lf 3342685)) (node (node (lf 15503532199) (lf 98418102337584) (lf 15503532199) (lf 15503532199)) (node (lf 16443416773) (lf 8191246178216592326704) (lf 16443416773) (lf 16443416773)) (lf 16980549845) (lf 963877532842246168))) (node (node (node (lf 319495) (lf 1144031966183538774) (lf 319495) (lf 319495)) (node (lf 1564839) (lf 8117288043145546956808) (lf 1564839) (lf 1564839)) (node (lf 8657838175) (lf 8707854103567829532742) (lf 8657838175) (lf 8657838175)) (lf 14167680481138641207360)) (node (node (lf 10268893331) (lf 9297915703657241051164) (lf 10268893331) (lf 10268893331)) (node (lf 12819325103) (lf 7305703371390492999706) (lf 12819325103) (lf 12819325103)) (lf 66527500755045) (lf 3391797)) (node (node (lf 855771900802187414) (lf 74772159815688) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1695939) (lf 8191237162221244547104) (lf 1695939) (lf 1695939)) (lf 140203773255855) (lf 3244397)) (node (node (lf 12416524425) (lf 1153019922709741616) (lf 12416524425) (lf 12416524425)) (node (lf 6510272537) (lf 8781650074967428808752) (lf 6510272537) (lf 6510272537)) (lf 9445854497302812360888) (lf 131954482855966))) (node (node (node (lf 110511187370119) (lf 1135043458626453624) (lf 110511187370119) (lf 110511187370119)) (node (lf 8120639513) (lf 891787497708158984) (lf 8120639513) (lf 8120639513)) (node (lf 141302345490593) (lf 1071978764487606352) (lf 141302345490593) (lf 141302345490593)) (lf 141303956250817)) (node (node (lf 10805780617) (lf 1080987066475216926) (lf 10805780617) (lf 10805780617)) (node (lf 141300197630113) (lf 7305793443383040573466) (lf 141300197630113) (lf 141300197630113)) (lf 136904835899593) (lf 3408193)) (node (node (lf 10625756967207516225564) (lf 98416625942554) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 663631) (lf 1153009474127659040) (lf 663631) (lf 663631)) (lf 1153054011731837104) (lf 3473785)) (node (node (lf 12819243183) (lf 1062957271447273523) (lf 12819243183) (lf 12819243183)) (node (lf 14832853147) (lf 1071965570347876412) (lf 14832853147) (lf 14832853147)) (lf 16846119099) (lf 1008913530592428078))) (node (node (node (lf 148437157003270) (lf 13422952492) (lf 148437157003270) (lf 148437157003270)) (node (lf 1126004372998078618) (lf 8191246156226359771144) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13134604257418583777378) (lf 8707908159957497610334) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3260681)) (node (node (lf 981886983818403986) (lf 9150422825756193669166) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1459221259480481796) (lf 1071941381092147226) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1958123) (lf 3195211)) (node (node (lf 123705863905425) (lf 98417028759584) (lf 123705863905425) (lf 123705863905425)) (node (lf 5839167571) (lf 891809487940714544) (lf 5839167571) (lf 5839167571)) (lf 1728691) (lf 107214464483380)) (node (node (lf 106114751783057) (lf 135805524607056) (lf 106114751783057) (lf 106114751783057)) (node (lf 139103322218701) (lf 1071986461069115452) (lf 139103322218701) (lf 139103322218701)) (lf 139105067180253) (lf 1116999922454822970)))) (node (node (node (node (lf 548871) (lf 136352865214584) (lf 548871) (lf 548871)) (node (lf 1387172460663054386) (lf 693629114774667272) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 140202833862815) (lf 8707863109667572662340) (lf 140202833862815) (lf 140202833862815)) (lf 9408965512754617893054)) (node (node (lf 14295474329) (lf 1117015862554853472) (lf 14295474329) (lf 14295474329)) (node (lf 4362592287) (lf 6493974574551758274586) (lf 4362592287) (lf 4362592287)) (lf 131407277777123) (lf 3326241)) (node (node (lf 52229017165851) (lf 1144046261780856928) (lf 52229017165851) (lf 52229017165851)) (node (lf 110514207752328) (lf 882793492458733600) (lf 110514207752328) (lf 110514207752328)) (lf 13503584176538450182222) (lf 3342687)) (node (node (lf 1384489) (lf 891809491229130800) (lf 1384489) (lf 1384489)) (node (lf 6376054855) (lf 999895880608383024) (lf 6376054855) (lf 6376054855)) (lf 16443416757) (lf 1135014318682636312))) (node (node (node (lf 13355786375) (lf 131956429316192) (lf 13355786375) (lf 13355786375)) (node (lf 2023575) (lf 8781370829800298774536) (lf 2023575) (lf 2023575)) (node (lf 6510321745) (lf 8707863110767084290118) (lf 6510321745) (lf 6510321745)) (lf 141304358969585)) (node (node (lf 10671546515) (lf 7084387479601361141788) (lf 10671546515) (lf 10671546515)) (node (lf 17114325167) (lf 8560081968405024210970) (lf 17114325167) (lf 17114325167)) (lf 1621353597059760168) (lf 3408183)) (node (node (lf 999903581619609750) (lf 990866690986631176) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1925315) (lf 9445615759235775758368) (lf 1925315) (lf 1925315)) (lf 9372026984762365821102) (lf 3162479)) (node (node (lf 8560118009301034123400) (lf 120958292295740) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8120868889) (lf 891820483057057852) (lf 8120868889) (lf 8120868889)) (lf 2056315) (lf 109964250382376))) (node (node (node (lf 110512261243017) (lf 1008889889079164952) (lf 110512261243017) (lf 110512261243017)) (node (lf 16711622837) (lf 1062924286098374664) (lf 16711622837) (lf 16711622837)) (node (lf 1153045214564941984) (lf 1071986461069115472) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 9482770506747171700928)) (node (node (lf 1269787) (lf 1008908577555300396) (lf 1269787) (lf 1269787)) (node (lf 1153027620231053472) (lf 8560172040397571784730) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 132506789159081) (lf 3178821)) (node (node (lf 123705863954589) (lf 135800021450778) (lf 123705863954589) (lf 123705863954589)) (node (lf 7449862223) (lf 8781641058972081029152) (lf 7449862223) (lf 7449862223)) (lf 2056437) (lf 3391869)) (node (node (lf 1071961176731410598) (lf 1071964470836232243) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14698569883) (lf 127550328799292) (lf 14698569883) (lf 14698569883)) (lf 68727732019293) (lf 1135014320159031342))) (node (node (node (lf 10805715081) (lf 864790094165835828) (lf 10805715081) (lf 10805715081)) (node (lf 33539064504365) (lf 990866690986868744) (lf 33539064504365) (lf 33539064504365)) (lf 15369789637) (lf 3244303)) (node (node (lf 51129505521691) (lf 8265006135112823734324) (lf 51129505521691) (lf 51129505521691)) (node (lf 1026932878649893058) (lf 8781641055673546145818) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 68726792478821) (lf 3178833)) (node (node (lf 8265006124671624741008) (lf 990879886938439712) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14295916691) (lf 1062946276330930224) (lf 14295916691) (lf 14295916691)) (lf 8121131061) (lf 123154966773827)) (node (node (lf 132504104607913) (lf 140749501890640) (lf 132504104607913) (lf 132504104607913)) (node (lf 9298167940976811278492) (lf 8117459212916736180292) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 1153060609606975724) (lf 954870336271843392)))) (node (node (node (node (lf 1597575) (lf 1008922877850550356) (lf 1597575) (lf 1597575)) (node (lf 93696104730989123072213014) (lf 8707556831907562078216) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9371954918371161129118) (lf 8781713136357328388164) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023841345)) (node (node (lf 116558702772370) (lf 7084360455804573614104) (lf 116558702772370) (lf 116558702772370)) (node (lf 8523341883) (lf 720660608143589402) (lf 8523341883) (lf 8523341883)) (lf 131407143526599) (lf 3522857)) (node (node (lf 6375596059) (lf 806232303356608520) (lf 6375596059) (lf 6375596059)) (node (lf 745551) (lf 999887084515196960) (lf 745551) (lf 745551)) (lf 140203907735787) (lf 3457381)) (node (node (lf 10920940896786378440712) (lf 990890336124108848) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1108007568553951382) (lf 1153018270220681264) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 974935) (lf 1116999920441557020))) (node (node (node (lf 1122313) (lf 131956697751652) (lf 1122313) (lf 1122313)) (node (lf 3825639465) (lf 7305703361494888349704) (lf 3825639465) (lf 3825639465)) (node (lf 53332555735073) (lf 8781713137456840015942) (lf 53332555735073) (lf 53332555735073)) (lf 141304358772929)) (node (node (lf 14429642887) (lf 131954818383900) (lf 14429642887) (lf 14429642887)) (node (lf 35738221944865) (lf 882790193923850266) (lf 35738221944865) (lf 35738221944865)) (lf 128108608659625) (lf 3391803)) (node (node (lf 35736342749213) (lf 1062947927477813256) (lf 35736342749213) (lf 35736342749213)) (node (lf 15906480325) (lf 8707755003485306273824) (lf 15906480325) (lf 15906480325)) (lf 132507192107185) (lf 3359091)) (node (node (lf 15704998062) (lf 129750358917180) (lf 15704998062) (lf 15704998062)) (node (lf 1794139) (lf 1062957271447273532) (lf 1794139) (lf 1794139)) (lf 8523833435) (lf 1135014319756378152))) (node (node (node (lf 900812294652502150) (lf 1134992877669023772) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12416524441) (lf 882780299124572168) (lf 12416524441) (lf 12416524441)) (node (lf 7181492323) (lf 8707863122861712195676) (lf 7181492323) (lf 7181492323)) (lf 3162371)) (node (node (lf 10404369013426501156891) (lf 16107765804) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 581699) (lf 891797393983979546) (lf 581699) (lf 581699)) (lf 8255283307) (lf 3293509)) (node (node (lf 123705863954577) (lf 1112518860668239898) (lf 123705863954577) (lf 123705863954577)) (node (lf 16040714439) (lf 8781650066171335786528) (lf 16040714439) (lf 16040714439)) (lf 2056439) (lf 3408255)) (node (node (lf 35737416622121) (lf 990900777659367494) (lf 35737416622121) (lf 35737416622121)) (node (lf 68725718556701) (lf 999920069864292412) (lf 68725718556701) (lf 68725718556701)) (lf 70926889361469) (lf 1026927929504596020))) (node (node (node (lf 1204243) (lf 131953476108340) (lf 1204243) (lf 1204243)) (node (lf 35738221977645) (lf 1071931485487497224) (lf 35738221977645) (lf 35738221977645)) (lf 15638241477) (lf 3162395)) (node (node (lf 10478164998020239958042) (lf 1008916280176803898) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12027736546106338197510) (lf 8781695098869074690074) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1639378441399517284) (lf 3293521)) (node (node (lf 15302295720) (lf 1112511164489383968) (lf 15302295720) (lf 15302295720)) (node (lf 5704933445) (lf 8117450194722365145136) (lf 5704933445) (lf 5704933445)) (lf 7852564565) (lf 16107724944)) (node (node (lf 1080969475564880040) (lf 1044956067815817308) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 69825498701911) (lf 990899676335702084) (lf 69825498701911) (lf 69825498701911)) (lf 1153060609204256988) (lf 1035935129564659776)))) (node (node (node (node (lf 1105927) (lf 1008923977362178134) (lf 1105927) (lf 1105927)) (node (lf 1515671) (lf 720650711196762120) (lf 1515671) (lf 1515671)) (node (lf 53332690051153) (lf 1071965570347958342) (lf 53332690051153) (lf 53332690051153)) (lf 70926889590881)) (node (node (lf 1237015) (lf 1035937875659374616) (lf 1237015) (lf 1237015)) (node (lf 12953575611) (lf 8707583863400931000346) (lf 12953575611) (lf 12953575611)) (lf 9076843046387410583718) (lf 3211569)) (node (node (lf 122606352326811) (lf 882780301741817864) (lf 122606352326811) (lf 122606352326811)) (node (lf 1695949) (lf 1153009474127495200) (lf 1695949) (lf 1695949)) (lf 140203907735727) (lf 3539303)) (node (node (lf 15637749927) (lf 1062947930162167856) (lf 15637749927) (lf 15637749927)) (node (lf 6510272597) (lf 8781641067768174051376) (lf 6510272597) (lf 6510272597)) (lf 2023639) (lf 109964250300446))) (node (node (node (lf 1188972293469052934) (lf 1135033563021803622) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 4362543129) (lf 8707655911099364409352) (lf 4362543129) (lf 4362543129)) (node (lf 8657838113) (lf 1071977664975962192) (lf 8657838113) (lf 8657838113)) (lf 141304224686305)) (node (node (lf 2214797321) (lf 900818892124225566) (lf 2214797321) (lf 2214797321)) (node (lf 96716463925156082222497824) (lf 1044919782925107226) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 136904835915977) (lf 3277117)) (node (node (lf 53330676293661) (lf 806232304564568090) (lf 53330676293661) (lf 53330676293661)) (node (lf 1695823) (lf 999887084515360800) (lf 1695823) (lf 1695823)) (lf 132507057856689) (lf 3375481)) (node (node (lf 61026184060967) (lf 891820483057057843) (lf 61026184060967) (lf 61026184060967)) (node (lf 6376087579) (lf 990900775847247932) (lf 6376087579) (lf 6376087579)) (lf 16980599003) (lf 16106676268))) (node (node (node (lf 13691486352) (lf 963857191340261406) (lf 13691486352) (lf 13691486352)) (node (lf 11585104751533025091634) (lf 8781532959386884407304) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1876069) (lf 8781695135152958406748) (lf 1876069) (lf 1876069)) (lf 3383707)) (node (node (lf 102815008776339) (lf 1135030259721961516) (lf 102815008776339) (lf 102815008776339)) (node (lf 1859779) (lf 990876586591518746) (lf 1859779) (lf 1859779)) (lf 16846266603) (lf 3227975)) (node (node (lf 106113677893777) (lf 135800423940128) (lf 106113677893777) (lf 106113677893777)) (node (lf 22549241934) (lf 9445777888822361391136) (lf 22549241934) (lf 22549241934)) (lf 2056419) (lf 107212585435160)) (node (node (lf 1369129474381430824) (lf 135804450734160) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12839492372788973043740) (lf 1071978764487606332) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 114852675792889672658419772) (lf 1144021519816441908))) (node (node (node (lf 10403111059) (lf 1008908580776837178) (lf 10403111059) (lf 10403111059)) (node (lf 68723570810925) (lf 8707854069482969071624) (lf 68723570810925) (lf 68723570810925)) (lf 16443547845) (lf 3440925)) (node (node (lf 14832345243) (lf 131955758268502) (lf 14832345243) (lf 14832345243)) (node (lf 8486430125394151096454) (lf 7305703374689027883040) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 139104127639781) (lf 3195229)) (node (node (lf 3154452519) (lf 1062947929088426016) (lf 3154452519) (lf 3154452519)) (node (lf 14295916741) (lf 8781532981377116962864) (lf 14295916741) (lf 14295916741)) (lf 16712114405) (lf 878300893584719896)) (node (node (lf 483379) (lf 1071986461069115443) (lf 483379) (lf 483379)) (node (lf 69825364418591) (lf 1071964470836330564) (lf 69825364418591) (lf 69825364418591)) (lf 115457138711704186634616894) (lf 1135014321366990912))))) (node (node (node (node (node (lf 155653) (lf 125357748936804) (lf 155653) (lf 155653)) (node (lf 1466515) (lf 693629113432489992) (lf 1466515) (lf 1466515)) (node (lf 140202833862871) (lf 8781641078763290329156) (lf 140202833862871) (lf 140202833862871)) (lf 9445881521099734106302)) (node (node (lf 12147990675) (lf 136352864796792) (lf 12147990675) (lf 12147990675)) (node (lf 95509714830349899516968988) (lf 8781650052977196253192) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 57731273252903) (lf 3211553)) (node (node (lf 1810589) (lf 9150621006130030886998) (lf 1810589) (lf 1810589)) (node (lf 128106595147913) (lf 8707655924293503942688) (lf 128106595147913) (lf 128106595147913)) (lf 61030076833839) (lf 3162463)) (node (node (lf 11745419399) (lf 882803945067020336) (lf 11745419399) (lf 11745419399)) (node (lf 1098999269653364932) (lf 8707755012281399296048) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980549813) (lf 1008913529116033048))) (node (node (node (lf 581639) (lf 1026943873429831776) (lf 581639) (lf 581639)) (node (lf 1564823) (lf 8191075019440519381000) (lf 1564823) (lf 1564823)) (node (lf 6510338081) (lf 8781641079862801956934) (lf 6510338081) (lf 6510338081)) (lf 141304359002361)) (node (node (lf 10671562903) (lf 864776894657429532) (lf 10671562903) (lf 10671562903)) (node (lf 12819325087) (lf 792718202181648410) (lf 12819325087) (lf 12819325087)) (lf 57731273498665) (lf 3424565)) (node (node (lf 999887088878043286) (lf 98415418146824) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1794255) (lf 8560172043696106668064) (lf 1794255) (lf 1794255)) (lf 9372026984762366017742) (lf 3260781)) (node (node (lf 15637881001) (lf 108856349261875) (lf 15637881001) (lf 15637881001)) (node (lf 8120885273) (lf 9445732861622180626480) (lf 8120885273) (lf 8120885273)) (lf 1153058410315284664) (lf 1116999920575774750))) (node (node (node (lf 110512261111943) (lf 1144050657881211000) (lf 110512261111943) (lf 110512261111943)) (node (lf 12953526453) (lf 74772159889416) (lf 12953526453) (lf 12953526453)) (node (lf 141302345474209) (lf 1153043558988234832) (lf 141302345474209) (lf 141302345474209)) (lf 141303956119745)) (node (node (lf 12416458905) (lf 131954818482216) (lf 12416458905) (lf 12416458905)) (node (lf 869299194036617376) (lf 882790194729222170) (lf 869299194036617376) (lf 869299194036617376)) (lf 136904835899561) (lf 3440961)) (node (node (lf 10625756967207516225560) (lf 135800021286938) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 6375989319) (lf 8191345248612301635616) (lf 6375989319) (lf 6375989319)) (lf 1153054011597586608) (lf 3539321)) (node (node (lf 16040468655) (lf 1062957276212330564) (lf 16040468655) (lf 16040468655)) (node (lf 14967070931) (lf 1153030364848504892) (lf 14967070931) (lf 14967070931)) (lf 9372081034554964132026) (lf 1026927929101942830))) (node (node (node (lf 148439304486918) (lf 123154966773804) (lf 148439304486918) (lf 148439304486918)) (node (lf 35738222026805) (lf 8707754990291166740488) (lf 35738222026805) (lf 35738222026805)) (node (lf 15638241507) (lf 8781695136252470034526) (lf 15638241507) (lf 15638241507)) (lf 3326217)) (node (node (lf 981886983952621714) (lf 1080987067548958766) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11953940565910645915652) (lf 8191345245313766752282) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1925347) (lf 3244363)) (node (node (lf 123708011454617) (lf 135800424103968) (lf 123708011454617) (lf 123708011454617)) (node (lf 6107603027) (lf 96762392444976) (lf 6107603027) (lf 6107603027)) (lf 9224480056518695862450) (lf 107214867136570)) (node (node (lf 132504104607919) (lf 130849266335795) (lf 132504104607919) (lf 132504104607919)) (node (lf 139103322218653) (lf 1153051255569743932) (lf 139103322218653) (lf 139103322218653)) (lf 141304224719085) (lf 1135014320964337722)))) (node (node (node (node (lf 548883) (lf 138551888470140) (lf 548883) (lf 548883)) (node (lf 1515701) (lf 8117261021547782684680) (lf 1515701) (lf 1515701)) (node (lf 140202699579551) (lf 8781650085962545086532) (lf 140202699579551) (lf 140202699579551)) (lf 2105473)) (node (node (lf 14295670937) (lf 131956697333860) (lf 14295670937) (lf 14295670937)) (node (lf 8523358271) (lf 720660606801412122) (lf 8523358271) (lf 8523358271)) (lf 128108608643271) (lf 3375401)) (node (node (lf 2214846487) (lf 693629112828510216) (lf 2214846487) (lf 2214846487)) (node (lf 1044945627757707400) (lf 891800691847692320) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 13503516619794991923246) (lf 3514795)) (node (node (lf 57727649128457) (lf 96762392371248) (lf 57727649128457) (lf 57727649128457)) (node (lf 122609976631495) (lf 1044931877553176624) (lf 122609976631495) (lf 122609976631495)) (lf 991351) (lf 878307490923020316))) (node (node (node (lf 13355901063) (lf 1117015865977405536) (lf 13355901063) (lf 13355901063)) (node (lf 9076653869361316282518) (lf 9445453616455050592264) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8657838173) (lf 8781650087062056714310) (lf 8657838173) (lf 8657838173)) (lf 141304358969537)) (node (node (lf 14429642899) (lf 900825489059872796) (lf 14429642899) (lf 14429642899)) (node (lf 17114325151) (lf 8707655920994969059354) (lf 17114325151) (lf 17114325151)) (lf 1621361843598295080) (lf 3424567)) (node (node (lf 999903581552459926) (lf 990890333439754248) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1925339) (lf 891800692518862880) (lf 1925339) (lf 1925339)) (lf 9372026984762097385646) (lf 3285391)) (node (node (lf 1523886) (lf 135805256138812) (lf 1523886) (lf 1523886)) (node (lf 8120967193) (lf 107757508788284) (lf 8120967193) (lf 8120967193)) (lf 8523849851) (lf 1026927928699289640))) (node (node (node (lf 756688309946753158) (lf 711654512695427100) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 12953526441) (lf 1071931485487333384) (lf 12953526441) (lf 12953526441)) (node (lf 140752589668512) (lf 1153051255569743952) (lf 140752589668512) (lf 140752589668512)) (lf 9482770506746634698944)) (node (node (lf 32437673631771) (lf 109964048203820) (lf 32437673631771) (lf 32437673631771)) (node (lf 9445602264933327044768) (lf 8707745992987516633114) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 136904835670185) (lf 3195205)) (node (node (lf 88521357598865) (lf 990890334647713818) (lf 88521357598865) (lf 88521357598865)) (node (lf 778319) (lf 9445723845626832846880) (lf 778319) (lf 778319)) (lf 2007267) (lf 3416479)) (node (node (lf 1450033) (lf 108863664291910) (lf 1450033) (lf 1450033)) (node (lf 16846119067) (lf 129749620490300) (lf 16846119067) (lf 16846119067)) (lf 70926889558109) (lf 878307492533633076))) (node (node (node (lf 11879456905) (lf 109963243552820) (lf 11879456905) (lf 11879456905)) (node (lf 33539064504349) (lf 999873890375827464) (lf 33539064504349) (lf 33539064504349)) (lf 130307766132933) (lf 3260687)) (node (node (lf 51131384569883) (lf 954873084245606452) (lf 51131384569883) (lf 51131384569883)) (node (lf 1026937276964839618) (lf 8560289133987883630618) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 59930565189677) (lf 3211601)) (node (node (lf 15369412777) (lf 1112510064977739808) (lf 15369412777) (lf 15369412777)) (node (lf 14430134419) (lf 1153018270220517424) (lf 14430134419) (lf 14430134419)) (lf 8389566565) (lf 123158389719136)) (node (node (lf 132503030800529) (lf 140754065293392) (lf 132503030800529) (lf 132503030800529)) (node (lf 9298154428528259072156) (lf 8191246189211708604484) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 1153060609606975708) (lf 963877535526600768)))) (node (node (node (node (lf 1597587) (lf 131955624009812) (lf 1597587) (lf 1597587)) (node (lf 1515699) (lf 8781343808202534502408) (lf 1515699) (lf 1515699)) (node (lf 9371950412022486253726) (lf 990900775847329862) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023808609)) (node (node (lf 116560313385106) (lf 7822230218754297856024) (lf 116560313385106) (lf 116560313385106)) (node (lf 4228243487) (lf 8117288053041151606810) (lf 4228243487) (lf 4228243487)) (lf 131407143297191) (lf 3408175)) (node (node (lf 86441664369572614550798358) (lf 1112477078017802248) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 876623) (lf 1044923081459990560) (lf 876623) (lf 876623)) (lf 140203907735783) (lf 3359079)) (node (node (lf 89464347826477860678582280) (lf 999897535378866224) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1108003719927611542) (lf 8191345257408394657840) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2040055) (lf 1135014318951071772))) (node (node (node (lf 9740061028098481635332) (lf 1135032463510175844) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3825639449) (lf 792708306576998408) (lf 3825639449) (lf 3825639449)) (node (lf 70925010313249) (lf 999920069864292432) (lf 70925010313249) (lf 70925010313249)) (lf 141304224751857)) (node (node (lf 7895918115861830975622) (lf 1008893184392396830) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 70922862567473) (lf 891797393312808986) (lf 70922862567473) (lf 70922862567473)) (lf 136905372803303) (lf 3440955)) (node (node (lf 35736342749209) (lf 1112518859460280328) (lf 35736342749209) (lf 35736342749209)) (node (lf 1679557) (lf 8781541979780278698016) (lf 1679557) (lf 1679557)) (lf 141303419363561) (lf 3391859)) (node (node (lf 59927477755949) (lf 135805524607036) (lf 59927477755949) (lf 59927477755949)) (node (lf 6376104027) (lf 1071964470836232252) (lf 6376104027) (lf 6376104027)) (lf 8523833403) (lf 107215269134380))) (node (node (node (lf 900812294652559497) (lf 86871082631198) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16711622825) (lf 8117450172732132589576) (lf 16711622825) (lf 16711622825)) (node (lf 15504023779) (lf 8781650099156684619868) (lf 15504023779) (lf 15504023779)) (lf 3318163)) (node (node (lf 10404369013426366930962) (lf 1135023662652096556) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1614019) (lf 8117459189826991996954) (lf 1614019) (lf 1614019)) (lf 8255299691) (lf 3342661)) (node (node (lf 123708011454623) (lf 1071941381091909658) (lf 123708011454623) (lf 123708011454623)) (node (lf 16040845519) (lf 9445732852826087604256) (lf 16040845519) (lf 16040845519)) (lf 2023651) (lf 3441023)) (node (node (lf 35737416605737) (lf 1153057307581481030) (lf 35737416605737) (lf 35737416605737)) (node (lf 12839492374438441861204) (lf 1062970465587003452) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 68727329366109) (lf 131954483036212))) (node (node (node (lf 1237139) (lf 1116991673299042356) (lf 1237139) (lf 1237139)) (node (lf 68723839311925) (lf 1152996279988125704) (lf 68723839311925) (lf 68723839311925)) (lf 134706081079493) (lf 3195163)) (node (node (lf 10805813403) (lf 8265096210403906191418) (lf 10805813403) (lf 10805813403)) (node (lf 118210990497927) (lf 8781713113267584204826) (lf 118210990497927) (lf 118210990497927)) (lf 1639370194860933164) (lf 3342673)) (node (node (lf 1867956) (lf 1044923081459916832) (lf 1867956) (lf 1867956)) (node (lf 6241820741) (lf 8191237171017337569328) (lf 6241820741) (lf 6241820741)) (lf 7852564533) (lf 136352529252472)) (node (node (lf 1080961229026295952) (lf 1112516666074136668) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 53332690001951) (lf 999906875724660804) (lf 53332690001951) (lf 53332690001951)) (lf 2089087) (lf 131954280783936)))) (node (node (node (node (lf 73735) (lf 131955758227542) (lf 73735) (lf 73735)) (node (lf 1564851) (lf 7231844327605877866504) (lf 1564851) (lf 1564851)) (node (lf 70925010329693) (lf 1153030364848586822) (lf 70925010329693) (lf 70925010329693)) (lf 70926889590849)) (node (node (lf 2080579607) (lf 711654505984540700) (lf 2080579607) (lf 2080579607)) (node (lf 12953575599) (lf 8781370839695903424538) (lf 12953575599) (lf 12953575599)) (lf 9076870068535266164902) (lf 3309873)) (node (node (lf 122608365609119) (lf 1112496869227397128) (lf 122608365609119) (lf 122608365609119)) (node (lf 1679555) (lf 7305793446681575456800) (lf 1679555) (lf 1679555)) (lf 132507191861423) (lf 3309929)) (node (node (lf 12416589993) (lf 1112518862144634928) (lf 12416589993) (lf 12416589993)) (node (lf 8120885333) (lf 9445723854422925869104) (lf 8120885333) (lf 8120885333)) (lf 2039929) (lf 963877533244899358))) (node (node (node (lf 1188972293469052932) (lf 136355549569144) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 8120705081) (lf 8781442887394336833544) (lf 8120705081) (lf 8120705081)) (node (lf 70925010214945) (lf 1153042459476590672) (lf 70925010214945) (lf 70925010214945)) (lf 141304224686273)) (node (node (lf 3825410057) (lf 963880282023968798) (lf 3825410057) (lf 3825410057)) (node (lf 96718788228421268288241712) (lf 1062934181703024666) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 136905372803301) (lf 3309885)) (node (node (lf 53330676293657) (lf 720660610760835098) (lf 53330676293657) (lf 53330676293657)) (node (lf 5436465223) (lf 1044923081460154400) (lf 5436465223) (lf 5436465223)) (lf 141303419347121) (lf 3408249)) (node (node (lf 7449485359) (lf 107764152664132) (lf 7449485359) (lf 7449485359)) (node (lf 14967087323) (lf 999907975236206652) (lf 14967087323) (lf 14967087323)) (lf 16980598971) (lf 136352529055788))) (node (node (node (lf 1671312) (lf 1008893187614048286) (lf 1671312) (lf 1671312)) (node (lf 94905178124558541550665754) (lf 9445615746041636225032) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 59930162520133) (lf 9445777921807710224476) (lf 59930162520133) (lf 59930162520133)) (lf 3178761)) (node (node (lf 837756402579759250) (lf 131956696973356) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1613893) (lf 999883785980477466) (lf 1613893) (lf 1613893)) (lf 1941739) (lf 3260743)) (node (node (lf 123705863938193) (lf 882803943993278496) (lf 123705863938193) (lf 123705863938193)) (node (lf 184724396580942) (lf 8781713116566119088160) (lf 184724396580942) (lf 184724396580942)) (lf 2056403) (lf 107212853870620)) (node (node (lf 1369129474381414440) (lf 122057803939920) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 12839492374438441811996) (lf 1153043558988234812) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 114852675792889672658288700) (lf 878307492936286266))) (node (node (node (lf 14161240211) (lf 109964048859200) (lf 14161240211) (lf 14161240211)) (node (lf 68723570745373) (lf 8781641045777941495816) (lf 68723570745373) (lf 68723570745373)) (lf 9003074085041039229124) (lf 3490077)) (node (node (lf 14832345243) (lf 131956429357152) (lf 14832345243) (lf 14832345243)) (node (lf 8486466154191170060422) (lf 792721500716531744) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1080994218402152652) (lf 3244381)) (node (node (lf 6912548903) (lf 1112518861070893088) (lf 6912548903) (lf 6912548903)) (node (lf 134705007206597) (lf 9445615768031868780592) (lf 134705007206597) (lf 134705007206597)) (lf 16712114389) (lf 878307490654584856)) (node (node (lf 417827) (lf 1071986465699643500) (lf 417827) (lf 417827)) (node (lf 105785658228184424664186958) (lf 1153029265336959044) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304358887647) (lf 1144021520621748288))))) (node (node (node (node (node (lf 548869) (lf 126457260564582) (lf 548869) (lf 548869)) (node (lf 1482805) (lf 7231817306008113594376) (lf 1482805) (lf 1482805)) (node (lf 123710025162911) (lf 9445723865418042146884) (lf 123710025162911) (lf 123710025162911)) (lf 9445881521099733975230)) (node (node (lf 14295474323) (lf 1135023663994601556) (lf 14295474323) (lf 14295474323)) (node (lf 4362592315) (lf 9445732839631948070920) (lf 4362592315) (lf 4362592315)) (lf 108203214782563847118798886) (lf 3244321)) (node (node (lf 1302559) (lf 1117024664016584800) (lf 1302559) (lf 1302559)) (node (lf 128106595131529) (lf 8781442900588476366880) (lf 128106595131529) (lf 128106595131529)) (lf 69826438324271) (lf 3277151)) (node (node (lf 15503581351) (lf 891809487940640816) (lf 15503581351) (lf 15503581351)) (node (lf 1761367) (lf 8781541988576371720240) (lf 1761367) (lf 1761367)) (lf 16443547861) (lf 131954482806808))) (node (node (node (lf 10134560903) (lf 1035951072684589152) (lf 10134560903) (lf 10134560903)) (node (lf 2023615) (lf 8560009900915381501960) (lf 2023615) (lf 2023615)) (node (lf 70925010329681) (lf 9445723866517553774662) (lf 70925010329681) (lf 70925010329681)) (lf 141304359002353)) (node (node (lf 10268893319) (lf 1134992876326191132) (lf 10268893319) (lf 10268893319)) (node (lf 17114325179) (lf 8117360110635189665818) (lf 17114325179) (lf 17114325179)) (lf 66527500754985) (lf 3473717)) (node (node (lf 8191210140627843104918) (lf 74774777298952) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1925327) (lf 8707745996286051516448) (lf 1925327) (lf 1925327)) (lf 9372026984762366017710) (lf 3309933)) (node (node (lf 15637749897) (lf 12013142076) (lf 15637749897) (lf 15637749897)) (node (lf 8120967253) (lf 8707908134668730171440) (lf 8120967253) (lf 8120967253)) (lf 1121531563521933496) (lf 1144021518340046878))) (node (node (node (lf 110511187435657) (lf 1144052856904466556) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416622761) (lf 990866690986704904) (lf 12416622761) (lf 12416622761)) (node (lf 140752589668572) (lf 1062977062656868432) (lf 140752589668572) (lf 140752589668572)) (lf 141303419248833)) (node (node (lf 12416393353) (lf 1080987067146305576) (lf 12416393353) (lf 12416393353)) (node (lf 1153027620231119024) (lf 8117450182627737239578) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 136905372803273) (lf 3522881)) (node (node (lf 10625756967207516209176) (lf 882803943590625306) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 7449731143) (lf 8560280130087163756576) (lf 7449731143) (lf 7449731143)) (lf 111830139851395718072385586) (lf 3187075)) (node (node (lf 16040452263) (lf 1062957272185798724) (lf 16040452263) (lf 16040452263)) (node (lf 16846151899) (lf 120952453726268) (lf 16846151899) (lf 16846151899)) (lf 2072701) (lf 131954482987054))) (node (node (node (lf 148439304617990) (lf 16107307052) (lf 148439304617990) (lf 148439304617990)) (node (lf 35738222026797) (lf 8781541966586139164680) (lf 35738222026797) (lf 35738222026797)) (node (lf 130307497681093) (lf 8781713150650979549278) (lf 130307497681093) (lf 130307497681093)) (lf 3162383)) (node (node (lf 1286173) (lf 8264979113515059462196) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 8560280126788628873242) (lf 125908377215173) (lf 125908377215173)) (lf 2056427) (lf 3260747)) (node (node (lf 123708011454609) (lf 990879885126164512) (lf 123708011454609) (lf 123708011454609)) (node (lf 14430150867) (lf 990888681219260464) (lf 14430150867) (lf 14430150867)) (lf 8389599349) (lf 107215269789760)) (node (node (lf 132503030849681) (lf 130853897093200) (lf 132503030849681) (lf 132503030849681)) (node (lf 8265136760400524181660) (lf 1153052355081388092) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304224719069) (lf 1144021520219095098)))) (node (node (node (node (lf 9518817198302440767492) (lf 139651400097918) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 16443187381) (lf 8191047997842755108872) (lf 16443187381) (lf 16443187381)) (node (lf 9371954918371161194702) (lf 8781695121958818873412) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023841401)) (node (node (lf 14295670941) (lf 138554572406908) (lf 14295670941) (lf 14295670941)) (node (lf 4228341807) (lf 7231844337501482516506) (lf 4228341807) (lf 4228341807)) (lf 131407277777095) (lf 3408169)) (node (node (lf 4228128799) (lf 806229004821676040) (lf 4228128799) (lf 4228128799)) (node (lf 127556839325832) (lf 87966299422752) (lf 127556839325832) (lf 127556839325832)) (lf 13503584176538449985582) (lf 3375461)) (node (node (lf 57728185999369) (lf 96765009854512) (lf 57728185999369) (lf 57728185999369)) (node (lf 122609976533143) (lf 1062946276331094064) (lf 122609976533143) (lf 122609976533143)) (lf 1040503) (lf 109964250284060))) (node (node (node (lf 13356032135) (lf 1135030264486920288) (lf 13356032135) (lf 13356032135)) (node (lf 1515577) (lf 792708305234821128) (lf 1515577) (lf 1515577)) (node (lf 6510321697) (lf 8707908146763358076998) (lf 6510321697) (lf 6510321697)) (lf 141304358904033)) (node (node (lf 10671546503) (lf 9298023790048298139676) (lf 10671546503) (lf 10671546503)) (node (lf 1581121) (lf 8781442897289941483546) (lf 1581121) (lf 1581121)) (lf 132506789404901) (lf 3473719)) (node (node (lf 1318945) (lf 1112510063367127048) (lf 1318945) (lf 1318945)) (node (lf 1053962173398220994) (lf 8117459193125526880288) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 9372022478413690945710) (lf 3309935)) (node (node (lf 1917102) (lf 129749620326451) (lf 1917102) (lf 1917102)) (node (lf 1549304248956272724) (lf 990899676335603772) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 8389615723) (lf 131954482937896))) (node (node (node (lf 900803498022609030) (lf 864776900026302492) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12953526425) (lf 1152996279987961864) (lf 12953526425) (lf 12953526425)) (node (lf 140752589652128) (lf 1153052355081388112) (lf 140752589652128) (lf 140752589652128)) (lf 9482770504547611443392)) (node (node (lf 50029859676187) (lf 1008911876090232876) (lf 50029859676187) (lf 50029859676187)) (node (lf 1153027619828400288) (lf 8781532969282489057306) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 1925227) (lf 3227973)) (node (node (lf 123705863954585) (lf 1112510064575086618) (lf 123705863954585) (lf 123705863954585)) (node (lf 909391) (lf 8560289137286418513952) (lf 909391) (lf 909391)) (lf 2007251) (lf 3359103)) (node (node (lf 26941189365801) (lf 135802974240838) (lf 26941189365801) (lf 26941189365801)) (node (lf 1810525) (lf 130849266335804) (lf 1810525) (lf 1810525)) (lf 70926889492573) (lf 109964250480692))) (node (node (node (lf 11879587985) (lf 954862086713409588) (lf 11879587985) (lf 11879587985)) (node (lf 68723570860085) (lf 1044909887320621064) (lf 68723570860085) (lf 68723570860085)) (lf 15906709733) (lf 3293455)) (node (node (lf 51131384602653) (lf 1008916279774150708) (lf 51131384602653) (lf 51131384602653)) (node (lf 1630279) (lf 8707863086577828479002) (lf 1630279) (lf 1630279)) (lf 68726792478765) (lf 3244369)) (node (node (lf 1474728) (lf 999887084515123232) (lf 1474728) (lf 1474728)) (node (lf 8043744303020015894674) (lf 7305793455477668479024) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389566549) (lf 126456924602470)) (node (node (lf 132504104607889) (lf 999920075568562268) (lf 132504104607889) (lf 132504104607889)) (node (lf 9298167940976408625308) (lf 8707755023276515573828) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 1153060609606910172) (lf 1008913531800387648)))) (node (node (node (node (lf 13020315782) (lf 1117009268907638868) (lf 13020315782) (lf 13020315782)) (node (lf 1564857) (lf 9445426594857286320136) (lf 1564857) (lf 1564857)) (node (lf 1843297) (lf 999907975236288582) (lf 1843297) (lf 1843297)) (lf 70927023808577)) (node (node (lf 116560313417874) (lf 7084387477402337886232) (lf 116560313417874) (lf 116560313417874)) (node (lf 8523341871) (lf 8191075029336124031002) (lf 8523341871) (lf 8523341871)) (lf 9076870068535266394310) (lf 3440943)) (node (node (lf 88521357615255) (lf 806241099449761800) (lf 88521357615255) (lf 88521357615255)) (node (lf 876635) (lf 1062937480237908000) (lf 876635) (lf 876635)) (lf 132507192058031) (lf 3408231)) (node (node (lf 11879653543) (lf 1112511165563125808) (lf 11879653543) (lf 11879653543)) (node (lf 1108007568553853078) (lf 8560280138883256778800) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2089207) (lf 878300893987373086))) (node (node (node (lf 1188963496369373188) (lf 131956831969382) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8120639541) (lf 8117360100739585015816) (lf 8120639541) (lf 8120639541)) (node (lf 8657838161) (lf 1044956066809086032) (lf 8657838161) (lf 8657838161)) (lf 141304224751841)) (node (node (lf 1253401) (lf 131951998894110) (lf 1253401) (lf 1253401)) (node (lf 70922862567457) (lf 84667764539418) (lf 70922862567457) (lf 70922862567457)) (lf 132506789404873) (lf 3506491)) (node (node (lf 53328528793625) (lf 1071931485487259656) (lf 53328528793625) (lf 53328528793625)) (node (lf 1810637) (lf 9445624766435030515744) (lf 1810637) (lf 1810637)) (lf 132507192074417) (lf 3424627)) (node (node (lf 1433647) (lf 130849266171955) (lf 1433647) (lf 1433647)) (node (lf 6241869907) (lf 1153029265336860732) (lf 6241869907) (lf 6241869907)) (lf 17114833147) (lf 13423370284))) (node (node (node (lf 13758603409) (lf 810734804009386014) (lf 13758603409) (lf 13758603409)) (node (lf 16711622809) (lf 8191237149027105013768) (lf 16711622809) (lf 16711622809)) (node (lf 15772459235) (lf 9445732885811436437596) (lf 15772459235) (lf 15772459235)) (lf 3326211)) (node (node (lf 10404369013426501148690) (lf 131955757334572) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1630403) (lf 8707755000186771390490) (lf 1630403) (lf 1630403)) (lf 16040960235) (lf 3162439)) (node (node (lf 106113677893785) (lf 806241101060374560) (lf 106113677893785) (lf 106113677893785)) (node (lf 184724396580942) (lf 8707908125872637149216) (lf 184724396580942) (lf 184724396580942)) (lf 2023635) (lf 3539327)) (node (node (lf 1369121227842879528) (lf 120952453726259) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12839366271999406669852) (lf 1153042459476590652) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 68726792364093) (lf 1116999922052169780))) (node (node (node (lf 1269907) (lf 1135006071808557108) (lf 1269907) (lf 1269907)) (node (lf 68723839311917) (lf 8191345235418162102280) (lf 68723839311917) (lf 68723839311917)) (lf 16443613413) (lf 3277083)) (node (node (lf 10805813403) (lf 8412724206189379584058) (lf 10805813403) (lf 10805813403)) (node (lf 8486466157489772093634) (lf 792721499374354464) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1639378441399517228) (lf 3227993)) (node (node (lf 15302295720) (lf 1044923082466983968) (lf 15302295720) (lf 15302295720)) (node (lf 121510330785989) (lf 8560172052492199690288) (lf 121510330785989) (lf 121510330785989)) (lf 7852433461) (lf 138551552508028)) (node (node (lf 1080969475564830864) (lf 1062970470351863900) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 69825498701855) (lf 1044942872669454404) (lf 69825498701855) (lf 69825498701855)) (lf 70927023726687) (lf 131954483134528)))) (node (node (node (node (lf 4764803079) (lf 1117010368419266646) (lf 4764803079) (lf 4764803079)) (node (lf 1466535) (lf 7305631303900850290696) (lf 1466535) (lf 1466535)) (node (lf 53332690051105) (lf 8191345269503022563398) (lf 53332690051105) (lf 53332690051105)) (lf 70926889394241)) (node (node (lf 5838675991) (lf 8264852999531353325596) (lf 5838675991) (lf 5838675991)) (node (lf 12953575583) (lf 792718200839471130) (lf 12953575583) (lf 12953575583)) (lf 9076870067985174806694) (lf 3326257)) (node (node (lf 122606218076311) (lf 891787497708085256) (lf 122606218076311) (lf 122606218076311)) (node (lf 1794253) (lf 882793493264105504) (lf 1794253) (lf 1794253)) (lf 140203773485231) (lf 3178861)) (node (node (lf 11879653513) (lf 1071953475719815216) (lf 11879653513) (lf 11879653513)) (node (lf 5839167513) (lf 8560289146082511536176) (lf 5839167513) (lf 5839167513)) (lf 113643749955258445950943288) (lf 1008893184392585246))) (node (node (node (lf 84122371432583) (lf 138554572824700) (lf 84122371432583) (lf 84122371432583)) (node (lf 3825541145) (lf 9445525674049088651272) (lf 3825541145) (lf 3825541145)) (node (lf 141302345490653) (lf 1044957166320730192) (lf 141302345490653) (lf 141302345490653)) (lf 141304224555201)) (node (node (lf 10805780631) (lf 1008916278297755678) (lf 10805780631) (lf 10805780631)) (node (lf 96718788228421268288241696) (lf 1071941381091983386) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 132506789388489) (lf 3350935)) (node (node (lf 10625612834976808796184) (lf 1112477079225761818) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 6376005711) (lf 1062937480238071840) (lf 6376005711) (lf 6376005711)) (lf 141303419314353) (lf 3424633)) (node (node (lf 11142328850567662002214) (lf 135802840023108) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14832853203) (lf 1044943972181000252) (lf 14832853203) (lf 14832853203)) (lf 17114816699) (lf 878307492130979886))) (node (node (node (lf 1671324) (lf 1134993977180651550) (lf 1671324) (lf 1671324)) (node (lf 12819325083) (lf 891787498379329544) (lf 12819325083) (lf 12819325083)) (node (lf 59930430971973) (lf 8781713149551467921500) (lf 59930430971973) (lf 59930430971973)) (lf 3211529)) (node (node (lf 981871590655615122) (lf 138554572242988) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1459221260487139394) (lf 1044919782925271066) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16040943843) (lf 3342663)) (node (node (lf 123708011454621) (lf 891800691847618592) (lf 123708011454621) (lf 123708011454621)) (node (lf 184724396580942) (lf 9445804910420125663264) (lf 184724396580942) (lf 184724396580942)) (lf 2056371) (lf 107212988088350)) (node (node (lf 97318524493969) (lf 135804584968272) (lf 97318524493969) (lf 97318524493969)) (node (lf 139103322218709) (lf 1071984262045827132) (lf 139103322218709) (lf 139103322218709)) (lf 141304224768237) (lf 109964250529850))) (node (node (node (lf 10537345171) (lf 1008911879311720512) (lf 10537345171) (lf 10537345171)) (node (lf 95509714830349899919687724) (lf 9445723832432693313544) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 1892455) (lf 3440927)) (node (node (lf 1319069) (lf 1135030264822464608) (lf 1319069) (lf 1319069)) (node (lf 8486466157489704943750) (lf 8117360113933724549152) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1135039063399416012) (lf 3277149)) (node (node (lf 6912598055) (lf 1071944679626792992) (lf 6912598055) (lf 6912598055)) (node (lf 14832804037) (lf 891809488611885104) (lf 14832804037) (lf 14832804037)) (lf 16712114357) (lf 109964250251288)) (node (node (lf 417811) (lf 1153051258992459884) (lf 417811) (lf 417811)) (node (lf 105784551419033653416149022) (lf 8191345268403510935620) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 140204578824415) (lf 116561655914580))))) (node (node (node (node (node (lf 155655) (lf 16107765955) (lf 155655) (lf 155655)) (node (lf 11363716799950966136882) (lf 7305604282303086018568) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 140202833862863) (lf 8560289157077627813956) (lf 140202833862863) (lf 140202833862863)) (lf 9445881518900173848766)) (node (node (lf 12147990681) (lf 131956428898400) (lf 12147990681) (lf 12147990681)) (node (lf 4362592303) (lf 8781713103371979554824) (lf 4362592303) (lf 4362592303)) (lf 108203214755541699262988326) (lf 3277089)) (node (node (lf 2214846491) (lf 1135039062526099552) (lf 2214846491) (lf 2214846491)) (node (lf 127556839325892) (lf 9445525687243228184608) (lf 127556839325892) (lf 127556839325892)) (lf 69826438291503) (lf 3318163)) (node (node (lf 1035923583082487942) (lf 891811144321777712) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5839151175) (lf 990888681219424304) (lf 5839151175) (lf 5839151175)) (lf 16443547829) (lf 1116999920173121560))) (node (node (node (lf 11208302727) (lf 131956428505155) (lf 11208302727) (lf 11208302727)) (node (lf 1368215) (lf 8707583853505326350344) (lf 1368215) (lf 1368215)) (node (lf 53332689952801) (lf 8560289158177139441734) (lf 53332689952801) (lf 53332689952801)) (lf 141304359002305)) (node (node (lf 14429659287) (lf 7822203199355556839452) (lf 14429659287) (lf 14429659287)) (node (lf 12819226783) (lf 8191147086930162090010) (lf 12819226783) (lf 12819226783)) (lf 66527500738601) (lf 3359031)) (node (node (lf 999903581619609754) (lf 135798813491208) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1794243) (lf 8781532972581023940640) (lf 1794243) (lf 1794243)) (lf 8855513644349823500462) (lf 3342701)) (node (node (lf 128104984289417) (lf 16576544828) (lf 128104984289417) (lf 128104984289417)) (node (lf 6510256153) (lf 9445795912016963928112) (lf 6510256153) (lf 6510256153)) (lf 1153058410315186360) (lf 878307491728326696))) (node (node (node (lf 110512261177481) (lf 810731505474502680) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416622745) (lf 999873890375663624) (lf 12416622745) (lf 12416622745)) (node (lf 123709958095008) (lf 1153049056546455632) (lf 123709958095008) (lf 123709958095008)) (lf 9482770506747171700960)) (node (node (lf 828750302635278472) (lf 1008905279020367916) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1153027620231119008) (lf 8191237158922709663770) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 136905372803241) (lf 3547567)) (node (node (lf 88521357631633) (lf 1112496870435356698) (lf 88521357631633) (lf 88521357631633)) (node (lf 647239) (lf 8707854082677108604960) (lf 647239) (lf 647239)) (lf 2023669) (lf 3219847)) (node (node (lf 16040583343) (lf 1112518863486812228) (lf 16040583343) (lf 16040583343)) (node (lf 14967070875) (lf 122052099571772) (lf 14967070875) (lf 14967070875)) (lf 70926889607277) (lf 1116999921649516590))) (node (node (node (lf 148439304618014) (lf 138548129792044) (lf 148439304618014) (lf 148439304618014)) (node (lf 68723839311931) (lf 9445624753240890982408) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906676963) (lf 8781713156148537688168) (lf 15906676963) (lf 15906676963)) (lf 3211535)) (node (node (lf 33537319477275) (lf 900825490670485556) (lf 33537319477275) (lf 33537319477275)) (node (lf 954875284611965122) (lf 8707854079378573721626) (lf 954875284611965122) (lf 954875284611965122)) (lf 1941613) (lf 3342667)) (node (node (lf 8264866511433774596240) (lf 990890335050367008) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14698586323) (lf 999895880608219184) (lf 14698586323) (lf 14698586323)) (lf 8121131109) (lf 13423370384)) (node (node (lf 106114751733905) (lf 135805658841168) (lf 106114751733905) (lf 106114751733905)) (node (lf 9298167940976811344028) (lf 891820483728162884) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224653533) (lf 109964250579008)))) (node (node (node (node (lf 1204359) (lf 963886881576763476) (lf 1204359) (lf 1204359)) (node (lf 2007221) (lf 8559982879317617229832) (lf 2007221) (lf 2007221)) (node (lf 8265145767599913156766) (lf 9445777908613570691140) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023841377)) (node (node (lf 98966516727954) (lf 7084252369413516525592) (lf 98966516727954) (lf 98966516727954)) (node (lf 4228341791) (lf 7305631313796454940698) (lf 4228341791) (lf 4228341791)) (lf 128108608413863) (lf 3457321)) (node (node (lf 6375612447) (lf 1112473779482869768) (lf 6375612447) (lf 6375612447)) (node (lf 127556839309448) (lf 990879885126238240) (lf 127556839309448) (lf 127556839309448)) (lf 13503584176538181550126) (lf 3391845)) (node (node (lf 10920940896786848227366) (lf 135801497845808) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1108007568553951430) (lf 1071953475720052784) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 974951) (lf 1008913529384468508))) (node (node (node (lf 891803995751907463) (lf 1144037463741677664) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 4362543157) (lf 7231916385199915925512) (lf 4362543157) (lf 4362543157)) (node (lf 70925010313297) (lf 8781695123058330501190) (lf 70925010313297) (lf 70925010313297)) (lf 141304358904001)) (node (node (lf 14429708439) (lf 1008916278163537948) (lf 14429708439) (lf 14429708439)) (node (lf 35738222010401) (lf 9445525683944693301274) (lf 35738222010401) (lf 35738222010401)) (lf 136904835916005) (lf 3359035)) (node (node (lf 18144022470681) (lf 999873890375589896) (lf 18144022470681) (lf 18144022470681)) (node (lf 14832738501) (lf 8560181050895361425440) (lf 14832738501) (lf 14832738501)) (lf 141303419363565) (lf 3482023)) (node (node (lf 1917114) (lf 129754385449020) (lf 1917114) (lf 1917114)) (node (lf 1549291054145634328) (lf 999906875724562492) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 8389615675) (lf 1116999921246863400))) (node (node (node (lf 900812294115631238) (lf 1008892088102420508) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 16711688377) (lf 7305793433487435923464) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 8560289170271767347292) (lf 6913040483) (lf 6913040483)) (lf 9482761497348356702400)) (node (node (lf 10404368998033204142098) (lf 123158724870188) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 565315) (lf 9445615755937240875034) (lf 565315) (lf 565315)) (lf 7449976939) (lf 3260741)) (node (node (lf 106113677910161) (lf 1062947928685772826) (lf 106113677910161) (lf 106113677910161)) (node (lf 14966972615) (lf 8707863089876363362336) (lf 14966972615) (lf 14966972615)) (lf 2007219) (lf 3383707)) (node (node (lf 35737416622125) (lf 990900775847247923) (lf 35737416622125) (lf 35737416622125)) (node (lf 68725987057749) (lf 140746078945340) (lf 68725987057749) (lf 68725987057749)) (lf 70926889492541) (lf 954870335466537012))) (node (node (node (lf 96767761850504) (lf 963869285968166964) (lf 96767761850504) (lf 96767761850504)) (node (lf 68723570860061) (lf 1062924286098538504) (lf 68723570860061) (lf 68723570860061)) (lf 16443580645) (lf 3326223)) (node (node (lf 1279055281669775386) (lf 8265006138411358617658) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 12027664488512300269574) (lf 8707908122574102265882) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 68726792429613) (lf 3260753)) (node (node (lf 1867944) (lf 999887086193197088) (lf 1867944) (lf 1867944)) (node (lf 1744981) (lf 882802289357127728) (lf 1744981) (lf 1744981)) (lf 8389566517) (lf 16107307075)) (node (node (lf 864788446912512144) (lf 1044956066809086003) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1826911) (lf 8781541999571487998020) (lf 1826911) (lf 1826911)) (lf 1139548161054703836) (lf 1026927930309902400)))) (node (node (node (node (lf 4630585349) (lf 1135023667417153620) (lf 4630585349) (lf 4630585349)) (node (lf 1515687) (lf 6493974564656153624584) (lf 1515687) (lf 1515687)) (node (lf 6510338141) (lf 1062958370958999622) (lf 6510338141) (lf 6510338141)) (lf 70927023611969)) (node (node (lf 116560313417880) (lf 9298023787849274884120) (lf 116560313417880) (lf 116560313417880)) (node (lf 8523341855) (lf 8560009910810986151962) (lf 8523341855) (lf 8523341855)) (lf 9076870068535266394278) (lf 3178801)) (node (node (lf 105014166282395) (lf 882780298319126536) (lf 105014166282395) (lf 105014166282395)) (node (lf 1486246157188972610) (lf 1071944679626866720) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 140203907735759) (lf 3457383)) (node (node (lf 11342766217) (lf 1112516663121346608) (lf 11342766217) (lf 11342766217)) (node (lf 9076798001593970114710) (lf 8707854091473201627184) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023655) (lf 878307491057238046))) (node (node (node (lf 1188972292462395396) (lf 1117019164512288870) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 4362543145) (lf 8191147077034557440008) (lf 4362543145) (lf 4362543145)) (node (lf 6510223393) (lf 1062970465587003472) (lf 6510223393) (lf 6510223393)) (lf 141304224751809)) (node (node (lf 1677910025) (lf 1134993975837818910) (lf 1677910025) (lf 1677910025)) (node (lf 70922862469153) (lf 999883785980313626) (lf 70922862469153) (lf 70922862469153)) (lf 132506789404841) (lf 3522875)) (node (node (lf 35736342732825) (lf 720660606197432346) (lf 35736342732825) (lf 35736342732825)) (node (lf 1941709) (lf 990879885126402080) (lf 1941709) (lf 1941709)) (lf 141303419363505) (lf 3252619)) (node (node (lf 3288719399) (lf 135805658841148) (lf 3288719399) (lf 3288719399)) (node (lf 6241869851) (lf 108857020432444) (lf 6241869851) (lf 6241869851)) (lf 16980599019) (lf 123158389325868))) (node (node (node (lf 1278096) (lf 837756401773658142) (lf 1278096) (lf 1278096)) (node (lf 1531963) (lf 8707745983091911983112) (lf 1531963) (lf 1531963)) (node (lf 1053968771944571074) (lf 8707908158857985982556) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 3547567)) (node (node (lf 120409073885339) (lf 131956428505132) (lf 120409073885339) (lf 120409073885339)) (node (lf 1728707) (lf 9445624763136495632410) (lf 1728707) (lf 1728707)) (lf 15906726115) (lf 3211591)) (node (node (lf 123705863938201) (lf 98417028595744) (lf 123705863938201) (lf 123705863938201)) (node (lf 184724396580942) (lf 8781695102167609573408) (lf 184724396580942) (lf 184724396580942)) (lf 2023603) (lf 3309953)) (node (node (lf 1369129474381430828) (lf 120954265763920) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12839492374438441861148) (lf 1062971565098647612) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 114852675792889672658419804) (lf 1135014320561684532))) (node (node (node (lf 1728659) (lf 1144013271063314484) (lf 1728659) (lf 1728659)) (node (lf 68723839311901) (lf 8560280116893024223240) (lf 68723839311901) (lf 68723839311901)) (lf 15906676933) (lf 3326235)) (node (node (lf 1286299) (lf 1080987068756918336) (lf 1286299) (lf 1286299)) (node (lf 7896134315035445444742) (lf 7231916398394055458848) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1639378441399468076) (lf 3178845)) (node (node (lf 1368103) (lf 1112516662047604768) (lf 1368103) (lf 1368103)) (node (lf 14832804051) (lf 8707746005082144538672) (lf 14832804051) (lf 14832804051)) (lf 16980582645) (lf 139651064135806)) (node (node (lf 434227) (lf 1071977664975962163) (lf 434227) (lf 434227)) (node (lf 69825364451359) (lf 1062957271447371844) (lf 69825364451359) (lf 69825364451359)) (lf 115457138711704186634747966) (lf 1116999922857476160)))) (node (node (node (node (lf 188423) (lf 1135024766928781398) (lf 188423) (lf 188423)) (node (lf 1466519) (lf 720650712538939400) (lf 1466519) (lf 1466519)) (node (lf 6510338129) (lf 8560280150977884684358) (lf 6510338129) (lf 6510338129)) (lf 70926620958785)) (node (node (lf 5838725143) (lf 1080950782456741916) (lf 5838725143) (lf 5838725143)) (node (lf 17114341567) (lf 7231916395095520575514) (lf 17114341567) (lf 17114341567)) (lf 1908841) (lf 3375413)) (node (node (lf 122608365592731) (lf 891787500996575240) (lf 122608365592731) (lf 122608365592731)) (node (lf 1925325) (lf 8117450185926272122912) (lf 1925325) (lf 1925325)) (lf 140203773452463) (lf 3195245)) (node (node (lf 15637815465) (lf 1071953476324278320) (lf 15637815465) (lf 15637815465)) (node (lf 8120967255) (lf 8707863098672456384560) (lf 8120967255) (lf 8120967255)) (lf 1153058410315284712) (lf 1008913529518686238))) (node (node (node (lf 110510650499207) (lf 139654084452478) (lf 110510650499207) (lf 110510650499207)) (node (lf 8120639529) (lf 882780298319200264) (lf 8120639529) (lf 8120639529)) (node (lf 123710025212065) (lf 1062971565098647632) (lf 123710025212065) (lf 123710025212065)) (lf 141303956250849)) (node (node (lf 10268893321) (lf 131954818400286) (lf 10268893321) (lf 10268893321)) (node (lf 106115691323553) (lf 1153006175592611866) (lf 106115691323553) (lf 106115691323553)) (lf 132506789388457) (lf 3375425)) (node (node (lf 10625756950164884652056) (lf 806241100657721370) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 7449747535) (lf 1071944679627030560) (lf 7449747535) (lf 7449747535)) (lf 1085498367919587504) (lf 3449251)) (node (node (lf 11879702695) (lf 1112511166905303108) (lf 11879702695) (lf 11879702695)) (node (lf 16846135515) (lf 1062958370958917692) (lf 16846135515) (lf 16846135515)) (lf 16846250171) (lf 109964250431534))) (node (node (node (lf 5301985311) (lf 105562780467244) (lf 5301985311) (lf 5301985311)) (node (lf 16845856923) (lf 8117459179931387346952) (lf 16845856923) (lf 16845856923)) (node (lf 64328745918533) (lf 9445795936206219739228) (lf 64328745918533) (lf 64328745918533)) (lf 3227913)) (node (node (lf 981886983952629915) (lf 139654083887148) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1459212463387459588) (lf 1062934181703188506) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 16846282987) (lf 3162443)) (node (node (lf 106113677861009) (lf 1112497970349654048) (lf 106113677861009) (lf 106113677861009)) (node (lf 22549364817) (lf 882802288551755824) (lf 22549364817) (lf 22549364817)) (lf 1859763) (lf 107214061830190)) (node (node (lf 132503030849705) (lf 129754385449040) (lf 132503030849705) (lf 132503030849705)) (node (lf 123709890928797) (lf 1153049056546455612) (lf 123709890928797) (lf 123709890928797)) (lf 141304224768221) (lf 1008913531397734458))) (node (node (node (lf 12147957907) (lf 123158725263456) (lf 12147957907) (lf 12147957907)) (node (lf 95509714830349899919622172) (lf 8560289124092278980616) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 61029942616163) (lf 3490079)) (node (node (lf 14832378013) (lf 1080987070099095636) (lf 14832378013) (lf 14832378013)) (node (lf 128106595147973) (lf 8191147090228696973344) (lf 128106595147973) (lf 128106595147973)) (lf 1135037413930598604) (lf 3293533)) (node (node (lf 11745435815) (lf 1112519960582537248) (lf 11745435815) (lf 11745435815)) (node (lf 16443482325) (lf 8117459201921619902512) (lf 16443482325) (lf 16443482325)) (lf 16980549861) (lf 954870333587488792)) (node (node (lf 1482931) (lf 5903651732698609958920) (lf 1482931) (lf 1482931)) (node (lf 105785658228184424664121374) (lf 8560280149878373056580) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 140203773386943) (lf 117661167542358))))))
set_option maxRecDepth 524288 in
private def p23695 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x353e21683d49a9b042421180b9027d00ce0198341176d351e1af8d4587aa1c7e69a86ea80771c7c3a386ea807300ec00080389a87088c1614d3f86fa341616982ea99b7166466d4891912209b444a4cf385b2138c196466589ca138c2b1403380660d0466c86648ce319c43a2868099b30cd40d84cb3877633ca4e6c6f30d131af434449cb8d720cb245bc59919b11ae626f84dd0ac5199660b85d518250ace15881408503090c161427d831205c2019c34100662eda0d8c10300b900ce1a08d4304fa0d041898c1709ea0d2c3918c150e561bf4019805f195e304c188831d06662f9c08d8ad101d60dcc1ec411b823201c607a8cb480bf0cd4659403386260d0460b84f50e461cac37e86b90e3e1d1c34c865d0e3a1d14338834b182a0d3460c827d067201a452e88b70236304c270803315a2046407a83c701ba004c1964033869a3064270801b062203ac1ec836f0362075402f80cf00e2000c01980fd016a02420d8c18902da08141408257035d037e1e380de823722dc1a0827d00d2297400d8313182e13d438f87470d321c743a28665069630541a68c19020210fc1dd83e907ca160408d8c1b0bd20acc26f81d7036a34fa08dc581069630541dd843f069a30644e589cd0672177c2fd8d25081a041408d811906ca01841308563036a13740d848b7868209f40348a5d00360c4c60b84f50e3e1d1c34c871d0e8a19c4332834b182a0d3460c8339063a0c7c19a8c131a8a110460d85ed056622dc02f81d6888311046824d458696305418881050232018456881b501d6353406845ff8bfe10422a5c54b0ab217ba69fc3bb07d20f942c085e90b7606c265bc32f196d09f61a08d431a9e34fc1a080e5056203b41a683390626273460b89cb1a8e351460c8c1309ea01d41e383350e46038439582570d7209f4102809509c2097c1bf8377065a354616c85629a9f0d046a183411a7e0ac41898c1709ea0d3438f872318321d1c39584e10d321ae40eb827f036a353612b81b09a9709341614d49818201326a2c0ed01ce03941898c15182e351c6098d4509ea01d41e0871f0e46041407087470e56095c34186b904fa081404780b50846050a6a3cb2b01ce2b426a2cad11a2e304a6a1c1b3182d35061e380e29a7f0d045954d3d8e561ae269dc36f012202d401a4d3981ca017269bc72b0d0d34d63a386f89a6713842944d31886e0d7a697c723191e0f5a696c4e1065934ae1158d29841605b2692c3bb0bf63492693c3bb1a4b10f42084d2389c206b2690c42f06bd17f621f85fc9a3f10ec1af45fd866a04041dd841107ca0fa42fe8d1d8b0217a268dc0ed07ad3466169833308e20ba268bc0750be1345627081b09a2701d4688c3c701b9343e1af81db08561bc2686c6eb06bd342e2cc8595082534262cc8595081919d639586749a0f10dc58f4d058bf61042681c02906020be2621c7250dfd1a6e1018014886b10a421b8b4288571c1c34d4421884210ac20f842918a910ae2108c3b082e310a210c421086a10ac6194d01866e017267fc32f06fa0b9a67ec17b090933ee218835e8e4b1c1c392451786660172288c5170a220cb267cc0ab072133262ca82a5199118162ca860499ef01d400a4cf58cca1d1432d4cf3887e0fa2373c6e7062d33c636586ea99df09240474ced853e0b12265c5930995197e39b865e8b4f164c12784c50b4d33ae2c985a699d31d1c38f4c858b263212673c255190933862638ce099cb0a7c31782ca84b707e4065825a99c707e412d474f84320854090474d8e9e1d32670c59304a6168266fc3b90222033a66ec1590591328e33386cb8e8e1b2a265c4cb1945336e0578cd986ca0e4a66bc6d90e6e19a266ac7030e8a1ba2351c73f0d451abe3a786ae830312dc0c084988987164c26185a099a70aa4293420783ee081a668c5950b6a1802347c72f0d1d1cf639f873c8e7712f42a141278d421cea091c1230446049a667c7470d051b162c185ea8caf195c36247178e5e1c5a666c5930af2332c10b85a08e63164c2be82490b41196632c87310a89332e22984988d431d2c3504cc98b7a1812353c6590d4e0842389c74f0e25126e0c285150935331e2ae822a998b16d42b14cc3840216542de856299830a3465fc5af04b307e412c4cbd8b6a180a65dc4db035917c61e080dc8bdb17c42a485ec9973166405383650721326e2c085ee859b164c64d42c9859a08541644cb781fe0df41f24cb580ea0372659c10100b132c62c2847a84a309440d44caf81fa016238dc0c7023608aa254cc9308ba1b4425486538ca61c6a656c33700b51b3639b86cc99570cd408180589953093c2d342f985aa0be2653c59319453296199805a9947094c2d34ca18a92156c1c14c9f8302126a64ec2530b49326e12a85a4993306142298496992f15e42cf4c95815e102c15583910ab61812649c2cf08ba005c1704c9188ba13ca647c72b0df932360118c8b83760192644c3c70659321e00e8036990b15dc2d14c83849a0b2a640c74b0e651b563a286d498ff084434f874f0d4d31f6011806498f706940274c798e8a199263bc7450ce131d633987470ccd0f3e1e7856d0bb501f603e801498e70a942de826098e30ccc174451f8b2a147c637c185093931b60c0849698d7029c1c849038b1e164448148e1850a0a1c4704c6980560bf2242c44f0909) (q (ReplayFast.packedGroup 6 0x13e41964d6d8792158a2f0c5e11aa635b42b14df78222018a171c4db05c537d619883011be711dc6b54df1803600da6f7c4771a0937b6327864d0b6a182224bc453092d37ae1b283909bd3135429884fa9b670d346d9465d831600dc32e82de81a70edc0694de787660f526f2c38d016537361d98dcc9bc705bc22c82e09bbf14e423684fa9bb7361c2f54db981120b9a6d8c1b51975365e150826098d30ff438286da979702340b9446b8b0217aa171c3310a7211ac27d411981fa04646dd834b178e0d1c5db834d179a01a4521801b1b6e2f1419c83131796017418e831f066606b45d581b5038e071463482e30da21b243928c7909e201842e681051bb50b8e5e58119067236ec1a68bcd068e2edc1a58bc701fa01741998bab063e06b40e381c518d201a45218db705c62f12634c9a5134e116422e816f1792068c246822b071a31a2275c1a50095013618080290099110629984410bf636c2206c5fb081904665e58d97020a36ec0348a4300da2d8c06186671b7204646ef8bab059e1ab40a384eb00b9378611580ad815202b400a4ddf9b2e36ec0a385169baf31e403146758cea19ac0314119876e0ecc55a8119178d365e6dc80fd1ba60c7465a8ab5076e365c6bb8b63063e375c1678bcb00ae01a45218ddf0d5a13ae18f8ddf0d96006c0d681b500ca19b421582e308b213ac0b7818903a90b8e00b82e29bbf006c3338d7900c937762e684f69bb711045e74dd980d232ba6ebcbab1bab0ccc6e9c0fd00b932261a98c889ba310ac0ea4dcf836a01926e6c41707a9372e01480149b930cd402e4dc78cba0b822fec3530bf9371637b83d49b8701b46524dc19afe012a6cbcbcd1b7e2d8c6dc8bcb1b7601a45218db30cce03f45e684cf00ba145c18e8bab059e365c3564dbf80da36ea6dec33300b136ee07e80569b732f146dbc3351b6b040402e4db38036322a6d8c32b0a4536be387871485c70dcc1714dad86e60b7a6d5c027002936a61bc85628d6f1adc3aa4da7811e00541058d7e9b4b124422b4da389ea0c541eb4cb781e632da6d0cd7f0029367e23484790ac5002e63b83b70016033a6cec6550ea5366e63b83b701a6002e00586aa9b3312041784d97876e32d455a4d3f865e34fa6cac2ff19fd34961a8848d0a4d030e00d8062817b02f4061822a99fb0d4417b448988c6122422b4cf9803600d265bc07501210efe1be832f196e0bac68283bd877a0efc234856299cf00040324ccd80461d5e1c482ee8e9706940284749899e06ec286806500ce0fdc00486aa8e8f06ec63e47458222337c39fc00700c5143626781bb0a191cde24682f88e6b008c177473380520b5400a472f98e61042394c34d17991c6e051871a8e170cec1ac444186a611022ffc3530bfd1b1e2c78cfc890b163c24244878b1e121a16fc2cf05bd0b8e16782e285bb0b3c16e42e1859e0b822cec58b0b3917e62c685f88bef16342fb42f185a20bc2104c1f704110bbe16882ee8d7b0d4c69246b78d8e1ada348c6c70d21151639f85448cab1cfc32a400d8d7a003233bc6bd0ced19be35e866e8d5b1d1c356467b8e1619ea388c72f0e211c3e3a587328e0f1d2c3a447038e961c3a358c74b0d611bd638387568d771c1c35d46e58e6e1bd236cc7370db11aae3a286aa8ca31d1432846e38e8a1ca2370c7450e05151639a8544862f1b9418b46df8dc60c5a356c6e1062d1aae36f831684231ab410846558d560842006c65500191946328800c98fb0d1c63e4ccb8b26339a2d3c6410b4d06062cb8180997b0dac67c44c38b2a32f2129c2530985126e2cb849a895f12bc6664ca98b2e332a64ac5951929325e2c98c96993f164c6544c9d8b26327264cc597193131c62cb8c9e85fb0b5417e42f585aa0bd2634c2d518d118062ca86008c13165430446038b2a180a1b6c2d706d916962c985a48b43164c2d0459f8b26167a173c2d305cd181e2ca86068b47164c2d144998b2e1262637c59718dd12762cb849c892b165c24a4c6d8b2e31b224bc597092d0bee16a82fa85ef0b5417b445785b2115a635c59918d50e3e2cc838e872f16641cb43918b320e421cac59907290bae16982ea9207162c481472b85a631c2382c72b0e09364e11580c31b23082c047465d8d9619721bdc19f02dd0bae197837b08f20baa6c7c3510659354e1df8d529b1b06740254d8b87120c5c17786e10e8e1b5a396c7070e590ba6169830d05d136262fa850c9b0f16ec0d74d7f804a35fa6c2c19d02dd360e22c816e9b0301a402f4d7f804e08aa6bec45909ed35ee10886ab0e7e1a540de4cff85a633fa331c6bd0cc535e60da81ac8bd316dc2bf85e89aef13840e181ac9aeb17541eb4d73817210b40a24c81803a358a354c2110a8a32043544d71834608aa6a9c3bd0ac519ce3a386728d0f354c3434d6f9ade03ac0768a909adf2cdc0738ad8999f1a1c6a980348df3333c37c4d6d85ae0cb26b5c2d305d131ce1008c729ad31fb43fd86130fed1bf637e872b0d9d359e2ea84f49a5f0c4c18885d51a5d09861008260872716641c94b4b8b9e17545a54d658562075a6b1c0b9006900ce1a380329ac3095c27081ae9abf06d469145fd9a4a17f234ec6bd0d39357612682c49ab70d942b14d2f9a5e13d2399c7330a89356607b8075012919fe385867e9aaf33cc2b14d5581f62b6a6a9c72b0cc1) (ReplayFast.packedGroup 6 0x33c416f4ec78e3e0d6a762c3371ca53b0e0bd84a3032112ee0b6816f09761cc2760c5490b4516e62db85b906593afe14a85f69d7b12842424737860600a439b4ebb85a60cbc1964eb9866a04041f24eb78c9a192c2bb8c9c8c4b0a6413045db8ada0f442ed44c38c4a0aa428c84c29d6b16ec13082a119750af6308828b05793ace2a4854d08060e4411186049d63144c3034eaf85120af2756c5110c053aae1a083591d060192754c4d509f9392608883b91c92018a753c3bb06a60cb2752c47106f53a8e19f83589d431c2c7418c7c9d3f007474ecd991d3739743854e99885e0d5274bc4cd0b8a13f274ac6ab0e3a13d2667c65f199d1a3e34786a49cd339a465a4e93831e1184381868c9d2310f42064e8f870236a2746c3c71d1703dc65a4c818cbe32026ebce6306ad10361a9840c8cb7375c32d4317862e323c1e94e659b9a0ecc7324e899bae1ba2743c431020e3a161a08e7f06ad3a0e33786f29d031aac3744caf80da32ba73fc6e918f2030a73dc10700c539ce21883569ccf1ba41aa4e638cc61bca5dbcbb705e1397636c86ec9ca31c7c1ed4dff8e4a321e3788358978b0edc3564bb78946321a34bcc790d2d2eae16a8453002a0bec17c834f1979272e16a89ca961b0d3c17c4ab598f234ea521cdff0ac513e61e3812882332eac52184f901ca0464586805d00ae0c6c18f8335035a06bc5e282a101d22ad403a8015007a2eda69cc06b00ad2eae27c80e502322c3469c8335178a0c740748ab5196a041403a831f063606b400a81b5003201846518d39066a2f141998bab1b5b005c6d64d399a7213e2724c66f0dcd38c600b83470186328c1704e2b99fe34fc238830c9b9701cc1154da785fe34626a7c30d0e5532262dd8260934f00540418172934b198c01b48bd878a39722f4c3c50786119227cc8bd191213e418e831b134a269c2f48ab500ea32d407082a3176e03146d04bb7934a269c6d348bd917a199c69a84f906662eac19a8bc502322c3407b8e50917b13e464488bd0bd22ad403a8d3b176e0c6c6e54d3b804634ea2f4c4f9066a2f141db88bd06662eac08c85e9161934ee1a380628dbf1b6436f4c8989f20ccc5d58119161a290c00b801b1c623222667c0171a75322652188bd003601840da84f9178f0c7c0d648bd82322c340838ab501ee04645868105021e32d41e38bc689f313e45d588bd156a2f3607b805c96c70e7416f48bd83622f141db8119161a041c2f4c3731c9e1bdc37d8c770d9a033c00182de89f30b4c27c8bc716c6290c45e80750bd22f141d98bcd1b962eda45ec119161a13e45e38b631486108c0878ab502460ee45e68bb70602393422388bc979b046458687098846043c1a5802307120ff43848bc98cde38825b1c119161a1ca605c8e2a89f30b4c66784f9156a01d46e58ccf02322c3427c8ab500ea17a45e2842d078e03dc65a81051cf62d8c16989a5134e2edc0118e730cd219ac36c8d37027e02d4048838106f232245e68e631ccd17a667f837d0206392465544f982322c3408382d3134a269c27c8bb700520c041a78e4d05f20bdc39582e7178a114c1c5858506de0edc216856307aa0f1437b832d099a137c394800a89f30464586810700460d1c03186670cd219ac69a86d91a6e13e45e4830519fe0b9c5e2836f076e353a27cc119161a26944d38d9905de2f341a984f9178a0edc2168e4307a913e61698cff06fa34fc1dd810307ca0fac27c832d087a17a2667c1191cf601bc02c8cab01ee2f1455a8119161a041c521801b199d39ee73d8e7d81ee145a73dce55156a290c00d8119161a041c73c8bc5199f10b405c8671027e000c6674e798206145a73bc3fd070a0bda4e5c351139539d60dd80669ce70d1c0118065191606d46918bcc99170d346454e71846a1672737c3e907ca16042db85629cdb16f415286029c6338c43344e6b820a030a734c2a301c1398e1828e629ccf2edc0118333179a394c5b181bb18fa19a436c8d191cc50bd61b282f488cb119423985629ccb323c18b4e639b322f22730cde71c42397e33787009cbb13941964e5b8a161cb43364e5987320bba72bc107018538ae00d8e2a9cab0ccc729c06b00b5394655a83b71c9f0dcc6a74e4d860233fa725c3b10d55392602280909c8f02bc1ca4e458a7613f26e2cc771b89390e1ce813e9bcf10746f34e4181f238fe03a80e09c7b01dc1c5836c9c7711c469f4e3982120ee40674e1d8662387271bcd9f1a0936661a28d989c6b135c1964671876e041c0678671027d38ce12e822a9c63197c6b14e2f86f2367a33ac3b7020e19d406741938d4e1a2c0c94c898d723222716c10f027d38ae08784231c4238a609f8e279a6e19aa712c65b18f23882711c02d045538861a5810f00c5387e26784f29c3b11dc6f44e1b8032005270cc0b919f1385e2708c889c2b06b40d7817f0542072239bc3510e6d106e20d83d282330464709c0fd1a01384667a8036849315f41244e0f869604440334e0d811e16240484e0b80ea1cca26bc4d909ae158a704c2f1036a11f42934e078db21bea6e8c66d037637426ffc0751bfd381604780911c07083c1c14e0185a60cc41964d3b9a760b7a6ffc3cb04be03826f9c3311be537de1a58df6849309242d14dfd9b6201926fdcc791b6231f26fcc2f119ae31f227cc33108ca11cc1728d5307d6))) (q (ReplayFast.packedGroup 6 0x133c0dd8c8b191a142c00c8bc308fa2c327d0cc791f1e293468089a51f42015c0358543089a23ea7d0c4e11f1e293439b8bc31f3f35e463e43fd88620d040878e731f3a0ecc1a086eb0dd231e4370806300ce0ff41ff80190012008c1c28ee51786141417b835117c93e761a08f8f149a0d5c3748c7900c600040118bc306023b2c5da4f8f9f1e3e427cdc07f00291ade19e86b69f1f3e3c5da81191f33005c77f4f97803638827cac3b307ad354616b8d509c4b006c7128d628a57062c2958c929f27005c7654f8f9f263e3c73e8abe9f270d0408c4f8f9f1e3e467ba8b189f1f3e3c3748c791cad39c658c81011ce13e3e1ac81188b3f15ec2cf45259abe31f226fc5270a4a0aac26f8f8d881218127c5c08d02e93e261e3811a9f0f0cc46824757803a1d5a7c2c3d5067a3b1a73bc34b1ced37be1988dee9f070c041734f81820a041c7468abe9cff0d0473f8e729eeb03f44d24e719632269602e8057063e06b40348119036a328c52646b7884e0d5a071c07501c516ce1a580628a5726943694291852216cc12c86b70bed149629583250a49049e7ba81271ce13dfe03a80da9efb0b5401680148eaf0d0c3ab452180da32b228ec51d0a420cb27bdca8b02222c427bcc567094e08fc2ce4f778ade081a653c4c7194d3dd62b482069ee718dc1278c849ee30f8c2264f6f8d46081a7b6c5af19c53da615486069ecb18442fcc5ab0bf13d7607480609e933a0c7074d99803e008432a4bc9868e2f22693c2d505ae3c8a3b5c76b0029188e3118c84859b15ec16649c599ae36624e0c2230721134e69a83d6891f019c34b81d6871b357c033422d9d1a302206fc0df1abe3d7452b822d164a0c460348dba845b3d7452b8bf706222ddc5d882b119b2300421880ed00c23a845658e0b17d9037e5fb8f5d14ae0c445bb89c3138e27144e08c110a7e150419f860b1eca00a418181bb1a4e300476e86f10dd21cb463c8c8b00ce001c00f8021020a10a47b48c09069e0bdc17c838d08fa123c25b850f0a160a5c26985f90ea61954116822b00a2013c05a8069164a041c7a48acb04ba037a7b5c1d5046e075a7b4c31116ee0cfc0dd8067021e383c5928acb1eba295c0348f3d81ea015a693cf5d14ae0c0c6938b251eba360452b4d2786222ddc7ae8a57037600a419f843706b61bc4374872d18f2019c082810f18120d3c6938f3d05f13d9e07d805c9ecb2fdc6088bed067e008c1888b77037601947b1cc790dd21c2a7a5cf4b075d3d866d98c790dd23a8a708ce111b653d7e07b80589ba337446d94f0198f23c02789c34b1e253d761888b771eba36cc608801b17ee0d046af80649ebb31e43748ef117ed3d6e1588d72806f007401b870a9eb300a40274f5784ba06aa7aac38505f93d3e0118d98862336fc5928bb11e9e2fdc18880f702062b2c60083b719f610c437586f31a6a19cc34483d7020e033c13381409ea70cfc21785d11d321c7e38f83d69ea301b402b4f4f81ca0c465fb805700da3bc4592834106213d36194801486231ba463c83109e971b943764e0581f232d232dc01f0216018a01ac65b00690c460358a570036030c7108105020e0c446048d13159517c603a8071079217c47024f4981ca040c07e80f718022c943388aca9e8f114c24a4f458682006c1ac80379cc600da188c10701ee2b2a067c3b7020e0342030c10702821a0c340867318f2019c0308311000e033a08ac079022a03727a1c0ed05653d060cb816c9e7f11d423385629e7b11f42f9850e86bb10641ae4f3b82f6121e2278486976f005c37586e90dda1b2c36a865f176e0b82793c33f06b5103e1a3840e9dff10dc7934ef78ea617e2704cef71dfd2f260118c790daa382403246dd999a008c5e486dc9e7300741c48c6905dd3cde1db80e9019d35d6076841d076635d279ac01705bd3cce1828d6a9cef0ecc3708c79083a388408780191ced103e36a8c7900461cd40318385081d3cc600e82f08dfb0b7c37e83d29e4310dc05c8f209e5f0bfc2388d6a9e5b1bec36682dc9c4700ac7114f2b86660b9a794c0171c313c960f081ac9b1f0b546c746a9889e1aa2342cf250d093c9e1af86ed1e4b197c70c4f23814e0e4a790c0390cbe1bb41af4dd780360d046eb80349e3f39c409382089e3b0bc472e83589e370cec78cc43706ad3c5e1a387349e2b0d041ab4f138222030a788c4091e1f0aac3034f0d8b16090404d86548103020400a4049809213241864dab864e36aa6e3cba903662db2052c0171b8e3c2a050c0a50142005207fc0ff06fa0252785c01700693c261a080649e0f07fc0b84f0583fe080c04a4f03838a071c1154f018dd20d623a2cc7718f20d2c3a24eff88ba0b8277ec34100cd3bee0888bf29df3107c1aec33d06b93bde67883589deb33c416e4e718ad239c2779c5970b2a148a778c34106b1328e00d8eaa8cbb005c32e4c8785ba328c63e40b183ae00cc2158c86815702c405580149ddf025c04881ff1b953bb6267833f0d553bae3758e729dd313b4740ce8106b5103e082840e9dcf1cfc0674ee587660cf43564ee3876e03a47274ee180c600047654edf80460bc21f6c41f06ad0f9e1f3831d07d93b7621483569db717541ec4ed989b606ba76bc6fd07b13b561eb8ed38cee1c02768c2df0dfa0f52767c37307a53b3600e82ee9d9710a41b983571d93) (q (ReplayFast.packedGroup 6 0x402e3658de2a0130ec465a500783fe05b2802c36f06d9400e0da8066a00314d40e181f29fff1ba468f4fe983fe3fa2636c65f18d934ce2fd8d329ffb04d478a4d33838634ca6f6c3411c1132766bb8b328c1337b475b8c9d0a9218226c9c0f31b253fee285872d0de23a8a7fcc34b0d55122e398817088c700a417d445788c6122c22b4ff7899e13c201ac01b006935c66b88ea29feb0c541e94d9380ea364a7f9c33b06a932de1b78cb69fe33df411549f7860627da6d7c5b11b5d3b2676483589fdf19a436c8be49eb30c0c7ac45098b1a163c2844e438732390a03fc1a506061ccc03f80509f2b10747ca4fed899e32427f5c2d90029142e19f850a89cb13940d64fe9848608aa76dc0eb1db53b5e1b98ed71b5906660cc816e9fcf03f4047450b899e142a621cc4309ed082e1b78f34812f082c04b4fe588523eac733c33f1ccd3f8e01d83549fb306cc7ec4fe18baa03ac1eb4fb786e610a41678ef90dd63edc7724fdf97860bf27eec03b09ed3f6e14d82c49fb3175427b407380e600527ebc10501f10d1626783450d553f5626783450d593f4e32282c89fa30e243ff4fcf8366175474a4fcd853e181a7e5c0171c113f2608483b907fd3f1e24982fc9d9b1c2c19d86eb0dd21bb436586d50cbe3b3479a4fc58e6a1bac7e1c6cb1b590f9608183e49f8311647dd4fbf8832288a7dec48d05f913d60d985d5099e13d27ddc18902dd3ee626681ac9b4706cc2ea80ed1b453ede18a86cb1a6a13a616e84e907a53ed622c82dc9c7f03dc71f47419ef21c5c3a04ecd9d9a0e7455f4fb3861e22027d8c70f0e2a1b1a640c0170e1632043764faf836a345a6c8c0c51b213eb60018c771e6d3eae1db8eec9f530e8c40d4fa784e6049a7d2c07900293e8e10181ff01253e862188b929f3b07fc2a7855f08f605c27c8c0bf00e602421b8c3711b5d35960d081970455345e0d98d6481b3383468b40b3817e01cc05940a9815203627c7c1091ecd3e0627189529eeb111c47d4d29834234a27b3c0e70565359e0d98d669ecb0edc7b24e95899e3a527b2c0e907a93cee19a8f669e730edc7398d719dda1ba20ccc1991ae11a6667486989e6301d407b809081c70f1c0714f199cde0cb2151c29d0585036615180d902493bc607b8f7e93c703b420e8d750df20aca2f2c33513c50f9e6a985e507cd39061e08e40886710cc15a81409dc707fc0b94edf876e0ecc5064ed5945610bc5104eb5867e0cec5994e71883210bc5a94e498b2e0bf26f2c01d176d362619e83b90d5535b619f833b184535ae1db83b315b503461dc810901a13526101820101c1345e6a8801499e30f2c6b64cd5835e365c0d64cd39d6a13fa666c33f1ce5332e678835e997b1bac1ae4c978dc61ba24dac3491b110c4e18989b48be303cc2f84bab8aa62eaa64ac34b1c9119c60748670991b0d0c79c46dd868e1b7263ac33b1ce511061a9844098db005c6b14127846a049a067c0e9019d2f961a38ccc805700ac6f24be385163d925efc3471dbd2f6e2518f3a8d8f128c3634bd58666341222bc4e308ad2f3e05388b6891313742444bc38b3232f2129c57904a52ed66788ef093f331d406a49f7805235224e4c9c906b1278e1e08d8e939333c417049b587661064282835d133b33541ff49538b0e11ea49ac3411d9519d60608cb68ca3334c29144b188a612c463641fd88ee05ba0fdc6750a2e017402b89c9066a278c4fb800d126a01a44be865101da26d2006c341059e07f40fd801b002e0d6400686f28ca319d402e89e3068219444ce833513ee0c740fc84311ce61bac37986730d12033c4a98cb5020a3d0c4da46758ca226740fc80e501fa03dc081897d136a254c4fb82b1019e041c63b8681028210c44f1465193c6194400086750a2e015c4e4806b002e24d233ac3410ce91946328801b126a3b1403589f900b6015c19a89f701ca07e407e80f712fa26d44a984310baa0edc76a80ce8ca30d040fe81fb0cea017428b8057066a272403689f7059e25f43288b6b8dd239ca33ac1fd01ca03f408180f712fa27dc33a895281f303e468b4b19860235aa586c63519952afe00e8f0a949b0cec79849c580460d1c4e28c8c917f0694236816e911309542d1473586823b721fecbcf06822c341fe8cab17a90ff658c86eb1f2204b437486d51a6a2c3445f83fd157e3e3c52683cd01d20edc21883d506de2dac5da8333060a0c046828bc3089a325c444839b0e692dae1fe8ee3157d2c661ab8f191ce210a45ea4b0d917e0ff455f8f8f149a01a458c81190682041c5868b6b17c52c361a08f8f149a0d643748c7900c600040118bc306020c0c5da8e0917bd22fe1fe8abf1f1e2934586806b00d22c6408c84370682041c5ed8be3117e0d5c00c8e8897b73e3c5268b0d02320d040348b1916d710dc1ab833707fa2afc7c78a4d00d22c640838119068201ac5b586eb0dd219cc63c806300ce001c01181bb1e6e2f0c5f28bd505aa136c6808ea701ca1d145ed48bf82320d045b58f8f149a139c1ab86e918f2018c0338023036a06ec5e18be50e6e0d44270854305ee14a464a88be961b3dd458c8119086e21fc655844c87fb03dc1fe49a5869e0cb21fec11907fa37245ea43fd934a2c642188341079a0ff45ed835b0de21ba43968b0d1f023e72586cc791f1e29346808be31a722dac1a08fa117ca) (ReplayFast.packedGroup 6 0x81c3478190841308cc10440d98b1e113c7d840bf80ea36442a38561194235fc06c808b017e35940b880150b0a354206cc0750a8e158465080d88a8f151c2a945618ac2153c1c147cf98f2373a35ec01d06762edc1ac440d8776103466d86bc880f01046454401880e1004196479b994a145c07e806e8b67006c2d942c18af6168a13ece9b1499080e10081aa82d3153c2b081ff04060e0c04a416783fe080c7f340ff821200fc0ff820301fe215449840ff807e09f44cc806d01fe270c1a0801b0f361b2436986cd18f2198c37680631e160d5c08280b5082a05a40b382c102021f3a3cdc03f01fe270c79a836f01fa3c1213ec0ff1386005c0ff834100361e6c03286670cd21b2c32f82e11be2116413e40ff807e07fc10183410212211c4cc879b01fe27d442b8931003621a6032885d98f221663748edc90af00fc0ff820310ab03047f3479b836a06ec3cd48479b8600fa3e7c9fd085e27d23cdc2011a2a27ea3cac9cd02811a5e02d831f035d00fe01f81cb04d7086c10e820104d613840e481aa8b4b072c105455d83763aaa135c201035d099634b8d16841701bc652403f807e0994084820a84d308040ff83330356016c0ee816c841703443ca8c790b4a15741a0820b1256006c13480c2841715742d2820b01ee15744a784310426087c67d86eb1a6a2504063826b2029082e06d894b121a145c10589448f2b1ba42d2855d0f2a03dc06d479599f6252a3bcc3351ca515762d2855c89f313e433bc6e919f5157610d821f0192048408383410aba153c10081ff04061de4035875d10ae215400a801900c631e43748cfb0bde19dc4d44779820e0d043b0892b086203a41db84f90d021bdc09f83d5016a09aa3b0c1070682030c63c86e91a611a6e63c8b6a8cef09b442e45a58426087c0ff8203020632ac047806b018d13e663c8c770e7d036e10d821f0402080c06d84f91a9109a6710810504d1082e218801719f6375c37580b50d96082c7d142698402080c4a58d4113d9099601f826904c909c60cf900684d309a42d28213043e07fc101867712ce040c138467784d2256c2d28fc512211696035895b09ce15742a785611956259c1c189570bde0dcc2ea888484d309a466c896684d30d042148213043e329428b826900d6039406383570dd634d41ed826b86de3e8a134c5d512ad09964bc810984023b62068c19d200d00fe01f82d50d362554134899304ca105400c8e21008331e43748f14807f261c1348265008224542238561043e0e5c4c3899312aa086c1008e41127e04940848389117621643cd803e808309a44c98265082a255410080411322390449f810907723232020c269132601044aa81ff06ba1bac69a8673130203b47ca8de704da0dbc0688d59127d09a64aa826b122a09a44c882011cfe04140838ef1127d09ae13589870aaf0b54014869a84d70cec134899112aa39cc3798201040619bc33b873f1a7624fc0828d4084d3099410d8213087a0b2c4d08269008209944aa82011c8224fc4c082b501ce09ac08188ad04da22a2135c21d0436084c2ab81ff07c60f747c842698426099421e89a104360b2c0208955043e245406380b9130208040ff82b51122225444b826b07c6223a020c04100de1692020c2690082086c10982cb12aa07fc47389a1056a2602134c21b042601041658265082a25540ff8269007e011416a87cb0ef2261c09983e186760d5c55a86e884d301044d0821b04260b2c13281ff10d207fc3b0855d0a9e086c10985a30896113443983bb0c36185443a887710e20f84756404184d201bc02042698f9e010413487951326255410d821f03fe04a408788b88f2b01147d142698f9e264c020826512aa086c10f81ff06de211c4c88269127e04940848795007e22e2423c95510d603940748847127d21ae4c989550436087c0ff82030252043c73087951c35211e10d821f0402080c09480da84d30f7c13447cf808209944aa81ff040610f44c887cf00de404401e83411ce61bac374808f0ce631e407b873f127d1f3e4c889550a9e084c2b0821f03fe260c1c1837311d61f3c01f8915018e02e4449403f807e1a6a020c2650a9e15840ff88c713221694020898307060dcc4364041808240422d2c9550426087c0ff8915018e02e442340418a9e084c2b0821f03fe00a41c9886f10d6010418288470b4a0e8c43948c7840210f4720899312aa086c10f81ff127e0494084885484e3031c047426987823522132c955086e260410d8213058608040ff826511d223bc13488cc84cb08040ff826511ca09c4464426583fe098c13288c6a04702441238094a0430024776501581da405280fc45909e10836106846f02e940767d586e89e8f360c2784c7198e23d1c0b7501b88ee0ba265ecee5197940661868df28dbf0b441d986df0ead405e2e68ff6a02b17541ed4d9d855e3672809c0f71b794046169869a8ddf1bbc1ae400b80161bda01dc03b1c3d331e05a83ae833715446634035869a00d20cac19b032a08aa7abc1c11ead1cfe083873f1e6d403e00a8183045540366c38cd48c430ad40a283a90c413e467c88095040608aa6e0c07501e6023a6d0c30305ed358e05f8dc0999724d45a3458799960b822aac6631ac5154e2aa838288ab06748038d8502da34a42c3847b0aa60b642ac845519aa06b403a81c11b41)))) (q (q (ReplayFast.packedGroup 6 0x3a4338810700061a1409f407180e22dec4578e79173522be0388b7b0a2e03f4583843106be03dc55780fd160e10c41db80e5115e01c45bd86eb1a6a255c1ea44f9868213e2457c07116f62e9c66c8b9b0a2e039407b80fd07fa2abc58385d5076e10c438f8cfa80e301c466c8b9a80e301c44578b0680e30d040388ba319f61bac374867318f21cfc55783c71d16041477048af9f8a0c4451e44018852351a038ccd917362e4419e8071155e22bc2008a3c915f22bc5838b9119b22e6c4238dd916f60cdc7db8ba680e301d44578b0701fa33645cd8b9108320cf4038831d1bb228f400d8e7d16f60d5c37586ed134b1b2c6674071915e2c1c66c8b9b17220cf40388105134a376451e885d0b6526964578b0700e2041407e820d19b22e6c5c8841906663a1451e80bf0ce922be66c8b9b115e03b41fe48af99b22e6c5c8841907de04b422489a5155e03dc03a884f00de26b46f3836f0122011445749ad972233643778b9a934b043c09683ef019203a43a281230d021bdc0a08f95116609d41fe499381d235324c3c3311f051d2e014874a92c3000470448f59dda399a479c6690db21d5a258c0f500b900ee01d8f268467129c11941cd82f207340c7424583fe0914115404f842e089c063404d80520c04026804f197212c423148f180462252463c6e90d6d22567108e830d6d1c562188e708a1b0d34286470f887e264a106c0751cd108262ba82088347068c10645cb878638f2059c025016516fe05788c68b5b00fc4b0455381fe277a228c32b1cdd0e1e2e081ae86cb041c2168373076e393c7688fad0ded0cbe03a8e69017d03ee07d811885cf039439440fb930e2ec417380fb14920c0467f82e7130e2ec407d8a49060200a41c38b15136626bc5e984310e563cac5d58585065e1bac69a836501ca03a455d837914850d96180872b1e5616141b7802917560ccc5e982d3136626bc6e683d5121a0ec41db834f065a2aec17b83650ac616fc71f432f870e33ec58a40fb870e2c5421b835f130e2ec42288bd3065e0e1c58a86e918f2017407d8abb0682395a228c98717620ccc1c38b1500ba3a1c07b8aba880321747894387930e37545d842e785ce33645e942e7977e0cec21483570dd231e4011889500c624340828e8d177e0cec21483570dd21b5478b838717be11f40118c791e1205f40da8895121a018c37586731a6a261c5d8833305a20b4c4d889ad15760edc39f86ad162a1334228850317c20d4c5e4852d18e617ec20083fd05ce0f541e980e5019616b42e5855311e223cc387830d05ca1c5424f848511e90b9e4c38bb106660dbc1738d05097a3764186469b86761a6c3a3499387763ae24c3c9871492264c4d28dbf162926964c38a49134a1d8455d49a5934a2c5421b80f71e2a269458a86e918f2261c524801b1d0a38840828d13121926964c38a49132626460368f3c930f26945df8023132224341a08311162a34c421b89870dd224d463c8bd300c621541dd81051c0a2aea4e1c3c7020a03724d2c73313860d0469886eb0dd219cc63c8cd900ea26945e9499193da2da44e686e918f20d041888b15021e39d44c8806693db27343748c7900d60c4458a8e21000224d46558bd2939b1adc4e1c31116291d2e181874a935304147454987802e29241a083570dd61ba43398c79130e2da40358d39195603f407b8bd3162a269639f8aba930f008c78481b5080e261a4d0c3f31219266601185fb06a614a429181b508fa37e24c9cb6902320d041ac801b0dd231e47848db3132306d44c3cd2317c1260e1a0889493030d2c63c86ab001238821a2c2d10689066e79b80031c31038e08f825d01c501ce2708d77035a09ac6948cd5038e07142a8819b1afe01ca4bccec707a9255e1b78dee929f31e46fe494586b60dbc6a24915800237f2486c91512ae2f5c19b8d0100b601a4588894f128a046419f8e730dd61ba43398c790e7e24324abc94f12ae2c4408c8945067e245473986eb0dd219cc63c873f156e256c0358b67191639d48108967820a0ec4745495b81ee015a4abc311122925560148c7a928b24544a28311162125164a2894f99b22f424a5cd5f1d410c161828d18928b04641a0894490e71bac43986e8928b04642188bd9122a0d6c37586e90ce631e439f8ab71a4601d40da873318fa2eea48ac119148e006c48a8bd9127f357c755491582322454523801b127e2c44036855d16cd25060c4900a927f291c00d8119067e0d6475586e9036a31e40318e57035a041455b832b1d1524c61ac8e6319f12456523805b122a0ccc5d7491582320d0400b83351d962f42488cd791d55243607b8ab691df006c0318ffd19f123ae0c58f2091d303941ed48e79b6623967e18666856f0adc1fe48cd869a39d2464c01706763b2a463c4051bd522ee1a08e0900023aaa45cc249011d22b628c82a90c0522a615381c8912f31b43344895883e0d5c72e8be4912710641d98f848ddf323c377489188b22f52447c38117a922161a9852d0a4e17ec2a14877820a3a3243ac3c705aa2692439c67318f21cfa438c34f00520be4258804e90df0de41b6486d86a634ca435c5d510cd15566d68017003615543694857886239cc3758d3519d2368a42ac1071a75211e07e85528b470d2c1c48c691e2d154e0348dbc8a8f093c2bc86430b4508ce30d8fa68323) (q (ReplayFast.packedGroup 6 0x218669a86ad1d2e0f5a371c341126a3b740008e8880a70674029808702d9069e03581a7200119f61ff81b50be614a233cc02906060142301c6eb0dda01d407b89a48ab7403427e449781ee3402249cf631a75103e26d833706590eb63158602870f16bc12d437b82223c4c1dc89f885ff062c7a24073967a01cc592834119b22d1c76e8b3d0dd231e41bd800105fd0dee7848c8b036a348c5ad42ff99b2332a039c51700e611c45e58bd480e72d540e5807316b6145c6528333039627140378b310e6602147c140738a2e3294169806f01ee01ca179c6c90d9a103c37684151fe5076e0dd8ea0837302ac05940b78e8a1bda052c0b7014a2a240dc8ed919760a840da80ef151a136c19b8c8915220d0427f835908b21bac37486cb18f2339c17041b9953206cc54540ef89b60cc476c847719a502ee00d852a816f02dc548402d805a124c17c40b7816e27fc05d8a8d01de37d42ad8a8e81df02ec5468333016e27fc17980a5127a24e41a083590dd231e424b8a8f06023e0c58c873311a2161423483690a7e158c4e586b9070d02ee1798a9706820d643758ce901762a647f6837b117502ee1a083590dd231e466c8a93122a3b2a05bc341017602dc54640bb802e24d466c8a92816f24ec49b80a515120bcc54b818b06b21bb432f8039017602dc378842b03aa076c14381b90caa19e43758d3505fe2a5420f8cd915260eb46e6867d01dd0eb60528a8903161bb432f803907520e741d6467d8766373413b83d285ff0bcc54b80a51512062c1ac86f10dd21bb432f8039127624dc05d80b7085607540ed82870372195463c867c837306d40528a8903720bfa33ec3ef050e19f408980c2875b0294544818b0dda1b943788653095611645ea8d3f06de2a4c21483ac85e70bcc5478a910ab70cec7808497814a2a2463e874706f706d417fcd2315350bce54882f305fe22fc54c42ff85e61cdc54d80a51512069449b823d1b06387a179c0a513fe2a441bd82ff151a005c49a806f05e50dee052806f10c10bd600d8e1085e732ac549423d83761c7439387250ab61b8c34e86f10a1a075c30b8f26814b02944ff806b00b60cd45498ca5151a2a447628a991a7203940ce8a8b0baa10a46c188ae814b02945468ea5160e08f454b8a91014a2a34169893d1272328c74f81b5151e06b4271832b06f201dc179423d952e02945468a91127a24e43958f2b194606d46bb8a9b1d3e2a3c0d6849713620c9417a40a59522006c75580171522079454c83411c122a5c0e589371276029422c837a814b0d0400d801705c2029436486d30d9a31e433186ed00c637c47518293013605e411e8d7a83cb136c19b8cad1db232ec0e081e5191213f224bcc99092e138c1b48f7c9623136c19b8dde960f35dc54d4af586623e1c2e5847295d707dc1448c7f04e5190e127864305810a9e1538de084e715bc1398206957715ec4444931834e3d62448c36f11211b9e18a84171d9d157e1ef838284e30f741c1410984e204222a7c4cf069a1b9a138c4e7126209ac2af854f04e211ec77140d181a209aa084c1090aa524c6134826a843b087410981a91f3908061358201200e077c0d54605890220122adc33f099e1c7437185090e4e1a7463c81bb0a1a322c03381d71ed60a2c81083f71b3216c477b440b88160aac05786050ab60e5a2f4ceab126200dc3748179047a31e40c780630d160a4c04d86a688e711cc2f44aaf95fe2abc57e45c38b86354255bc29b03c60b2a55ac28d04b128f6322854292630d044984183947a060c0d54a3d9e9a06ba12dc28f04b51e361fa82970bf10db63c6801485e70054179836c818f031c51e4aaf883a106457d4a9d82c63f4a123c24701f603b40758a98886b107c21a424781f62d1c0738ae682ab091c0aa8b1f01ce2b12123cbad156203a4584415581da03ac54640c7818e0554123829b0586057c34b4a4d8536060c7f44a49805a0d447e340c7818e057c0438056818f091c0634a4787d61132521c595053e3fa251ec1550355129e253883a9153030418744a7894e1eb20aac29902aa091c16180c7810e34e4063415582aa057c02b417f82fe22a2349c6b10d2528b63858e5d1e2d21c61db8cdf0832371239fc3a11e2d0f9639f8af507ca36ea026c87100991cfe39f8b6507ca32aa39fc73f0231168e087841d0766168a4e1c4e111091cfe1a083e513862d8463a84f90e7e2a7418d8f5e93870d0416a8edd0e7f0f9437586e90ce631e439f8a9d00ea3d7c18e8e8b020a386c03143e587ca270c5b0802905aa04640348af519b22d9427c8cf71539270e1f2811900d22bd466c8b6518ea008c27c86e9112a2a7463c890d01ee01d44e18d3a93fb0d0477549fb926a000444a49f586e63d2c76e43e587ca1e6c5af44758b9638da1f2ca2d19b22d9400b893502310df61be83e488cf136c76c84fb09fa11d4233900d0b7635442b183c9065927b61a081070cef018c63c867693bf043c46649cd86821b243668c790daa1bb469d8f1707e60d5a0e1c1c31a2926ce0bf81c893631cac2728d9e89c706b4272831f09c626be6cf8e370ac616240b949ad8862394473945058a0a0a422e0c5c119a9255e0878aec880b101472348af86e63cb41ed46df86861b7a342c0a308120492338c10f020e2baa295c0170a5517a616985e91c6901c60388b90827f) (ReplayFast.packedGroup 6 0x5f434f86a7013e1e8c5e8c2ab1f192f2e1ce87fe976b2ed43fa4bbf907a18744144bb7976e35a2070c327002603845ae80dc959f2b3c30d8615108905860b087649777160416982d70705187e414861f10752ede5db882f0c2a20aa5dbc61f0c2e210a5dac83f0c2e20a25d8c803175f0b4c16a84c5060d2e9e1d4877a906f0b5c16a8836974715ec1c1417182e2132c4054793826a0c9c18d80130f260fac30d8791157622e25cdc39d10352dee41d883f0c1a20f25b0c1350026023c04a8163157614e25aec40919912d6619481e3035923be16c82d511dd129e253883096a72d4c5ac882f0c1a20b25acc6130c3221125a9c8411086183c41545738f3e1e3c3ef85730f052d0616982d50611145616c82d50a2a31ba59acb35108a185c4164b358c3a184441749e993d2210430f882c95af004c04942718b0209c2567c8430c222102542c3290359299e09a89e90c3618447888842897704d43fc87f70c1a18643fd8f110fd9012e025830884a7094c25d49eb87361fa24f4c61b0c3a20aa4e9c7870c361dea4e6c24302d924461cd87ea91df144c24a483788060e3a3f8c4a30f591ef62ca85b51aa109ce11782728f4f1e9c40147b3808a024a3d7c8091016183440645e38bc61ef2302c6050f611e9e25088088e8320ec41a84a50f5917862f088388c0b1e9c30d87ae8bc320dc30d87f08ae31f9c404861b1015150e41e883b0c361fd229cc829107a186441d449b907e184441e446790120d9e1cf87fe85e71df41d58808855f3c6c3748c7910a9076600880130ed506c666b8854826b06c4038813503b2312c5b08b4107fa0b2415881b30f6506c609a81b104be0b5460d832900d629cc00b81ad036a077463e900b0ccd097e18d805a83b332b416a813518360b6416981d900d6097c29c8531188e0c2c24a86051899097e09a89e913d60ca418d82d9064213ec27e857f0bc2376a0ecc071026a27a44f582d518362d845a0831b06420ff416482b11976119c0da825f117e311c24d8c7d0fe219b43f3842b008e076425d84a50fed097e5b0806e836304d41698bfa826b2d84169825f00e206c46808ec5026a150c594413584be01c40d88ec506ce0b541a0813514ce005c15786c90da61b3463c86630dda23ba09ac34104be01c40d88ec506ce340409a82af002e336407b8a7d142a21cc63a41358046225419383210d921b4c36682f318f2198c3768a851a763fcc09a8abe855f097c03881b11d8a32b41b382d509ce0ca418d82d905a60b8416f84590ae237a427d853903d607b424a830b07fa1f9c3d48805055e05ec22784a31d250d9e16a8b6106520c6c59a8a2b002e006c1b382e108b237a427d8b5d0a723a745ac436796c20b5459a8327064227341798b528363097c038831b05a60d9c02d805d00d606c42a1c10301ee150a0d8c25f00e20c6c02e805b00d60d9c16a81b10e8203dc67d834110e62b5c6408a1483630c6c0d8474185aa0c9c1908c5f184a29f419d8023002e3f2c44a8c5b18aa067c1798de28a87296c6028e87159d0d9e5b082d5166a008c5bd425f96c20b540e5891104be2cd41b3894b0a810d9e5b0825f05aa2cd419d83590dd231e40118db11e11097e48881cb16c2097c2a183fd05920ac43b283670fcd1cee1d187ea86cf072c5b0832905a60b540d6806f008e22fc3d384bb181e126c1b387f68a87072c2a1425f8396097c2a1c9110a86150428083fd03962d8415882c90fce1cec26484b5098a1fbc3d387f10fee1d04363425f9a02097c19d891106b21ba436a8b6103960b241fe82b10fce0ca418d87b313a61fe427f827908b212f43e589c90e62021c00087f70ef60e8c17749d3865203dc806425f99b2097a1b3c4a50fe1097e16a89d316c2072c16483fd056200fc1948c25086206bc0d681b506ce097c7ae8ad686cf0ca418d82d71e7e0d9c2e284fe92232d8419482d517362cd401189109737072c5b083fd05920ac43fa4b91806e3f044e44b7b865224425b5c017176a0b845b4c4591f763d125b3c6cb0cbe0b845b2cfc11be12d8618d8dd296bf0b541698306962b1ffc693877c960f204440a8a9b85ae0b541d5839f0efe3c8c4074a998afe11ea54bc78b0fb609bc3fc4473866211ca54ac06b12b52a4e0148da09523389c159486190c21baa32ec01b0cb9092e795872b06de116462183d883d3092c0f48ce48bb718342d585da951f078c7ed415f82be352a3e3c5bb0bdd1a3e57e842915f5178e3e4861b0f8d104e0128fa486cf0b5c3fc8f3f0bc504961b383828147028c1558409024a33247208448814f029c0518412839b15bc103868f03992a367b786b295173db4078867b0d691d3e71182fc8227032c089457381961d3a0c8c57303212a260af8c828e9f026c0894529897a0c1a151c74f0545061629181850a5127fe198847709f527e645e8d5689333fac24c4193850e05e411b8192936b36cc0dd834d1cb526c62178fe31bb926967a4835c927b2414483861b11ed24ee63c84cf0d56002464549399aa63c621bacd5306ea1ae475d46c5802e27222f1c6c502e517762ee85e31aa124de18a84f088370ecc2e6841a8b7316e468e4915844208540d4467f82fa141c2424113851e338c089867f0d6923460bc81d1031d143e2fa89b50a1e0c5423e83fb070a118a18bc3b306920c5a33bc3410ced))) (q (q (ReplayFast.packedGroup 6 0x17cc09b8b5316f6029c30687f702f6063e0b2877282f704d430680c7059105e6546825a818f07b43b940a7826a04dc2f98b53010e1fe4420817902f6205c05383a90f11029e193832102c6031c053844a82f704dc04387f9026a17cc5bd817b03da1dd20bdc5f3026a04dc5bd8201010e1fe40bc858903022d4c121817b059506061948327044a0a642e1417b82ca1dd20bcc137026a17cc5bd817902f613243d7417b826a04dc2f9817a82f304dc09a85f302f205ee5af87ae82f31ec409b88410fae15a411a80870ff204d42f98b7b05a60b5424f817910661ebc25a88390612113c0188ec30d161a3438987030cfe1b1c23087c90a02139c0f1854082f304dc09a85f316f612f43d7417782ca0b2a09bc135013a04dc0bb810b102609240bd87d70aea327c2a3849f02f2202a0bdc135026e05dc08588130ada027464f8547093e201c0bcc4cb097204d441e858d0b561f4c41887ad106a07dc118844f02f2349c40d83610cb21a7c38682070b9e11820bcc36f15ad05de41e860f105104de04e85a71016094c5d8809d0b4e04d4307813702e3200408587fc826f04d4307809d049e163416b82d51002327c24f84b3098e20143d4817b04921f340fb8231026e1ffc1c98d27080a02643be879904120a5c63f4137846205ec09a860f100204dc348839d031e1df40e58a9c826f1c6433f8a8f0f7d027604387f5175e1f9a043c135010e17cc3088acf09362ebc4054087855a04d40438845026e150c42081711066027424f84a111de178204ec087108a04d409b82ad108208ec0b888330ae2150c16982d5013a14640bb85e30e321a4418384c911a2181204ec087108a04d409b89e9055a210411d8171106615c441b881f0a860b4c16a8e6d0fc60e8c1cd8309060e1e2440b8031096a132404585e10c0a02743eb41778a86140428c85130bc617840be848482e304d415681370ae204dc09a82ad0a860b4c16a8528826f021c09b880b09822d7a09bc087026e20f2085c01315760b040858cee826f021c09b84c5101504de043873102e10366262859e813b128c0bd82630321021e09a861d026e021c06c809d166a2efc456854919c205e204ec0d9026e021c110817703022ebc28a880d106e22b42a485a90b7a222467087a90ffa200c3be87ff0fba201411b817b0ada02742c8836103f20a14354418182ee04d416c82d50936204c41888370a3e15b4403881b106a132c2c883610fe2113c12487d303ee09cc34f86a50cb21c442e3846082ef04d42bc888904a6126c4098785106e2e6a06cc137010e04d40bb8181044206dc06c849b175e203206cc32906420b5441b8b5d1e222f442d481cd01b212bc1298526839b0c845af8baf0972137a06cc501100e1ea43fe88030ffe1f74289856d06c207e406c8804836f132c4068bd10a9233844034181826a18740db4179830205e20bbc137010e04d430e8177036f2efc65381b702f305e41298822836f04d45df8181898a20020bcc459091505de09b80870302329c09b8087030205dc1298275175e06dc24f84b302f21f0c3d58237039a09243e841798ad613bc0bc422185a60b5c2bd810b0f260e0a0bcc7a90f7e20140e7823702f2113c74941b7826e06040bb808704a62ebc398880304ea20343d487bf0f9a23bc11b81cd094620120c0c087026a126c3e287a1106e206c2c8809f100e132c3d68249046e05e457587d282ef04dc0438baf0f69042e16982d707be2e8a051c2d905aa20140c087a8810f04d430d82ad0f22150c56780870fc216f44568a84810f028c09a82ad0c3616bc13381b713a6042c11780870fa9042e09a85bf13d207e41568acf04421e8c144810b1ed2100c40e809f04b21acc1438654821716fc0fc87a305120ab416c82d50bc61eec0e78ab50d661ac436082b9021605dc0be849d0bc1042e08586548b7f1e8c1448acf055a150c28085130a3217842f1817d0f76073c55a8693037906de0fc82ad026a186c4f48acf0442028c3d182890a8608e404d81b70caa0aa614385130a3217840be85e2850f05dc09a854305b20b5424e85e102fa05ec2f186050552077c0e44221826a150c16c82d50b1e16442f0881d0a26127420182210c0d06de09a861b01461e8c13382890d6632fa051c135159e27a415685430556299c2048eb10a3217842f182ab081204d430d8b5d0fc2299c28c88e105aa102c7588903103a052405181350c3605f413381f90f0e08e404e8bd2826f04d430d82ad0026039413b85bf0a8627a456780e1036e1e1c706809118e604dc3f082850d0a1e8c15584091d620a1a342c2d305ae032c54583cd070506de07281350b7e27a456780e1055a150c13b861b05aa1a143d18131102a0a240458bcf0faa1abc40e81f7045e3ddc3f08591013e1a7c35085bd0d4e1b0445682b9036e178a40ac13104ee205463983d10fc20a140658a8a8b7f039400985bf1576092404a45bf81ca004c45c42878bc20a1c2c780e5026a27a456780e1055a150c13b861b05b20b5c1e6837f19861f840fc82850d5e022c3c38239026e2a2c06587a314ce16fc28c881d0bc602740be8bd38caa1acc66046af84ee039400987d5011e08bc7bb869f0d5e0e1c3d186858556053434242878b1e04d456789e9055a150c30d82d305ae0e0c65085891d6622b43ea881d0bc607dc1178f77050e) (ReplayFast.packedGroup 6 0x8460b88809047e00440098211045e202c02486450c5a1f9c406823106da082416982d70b0a157a118c28b0b560124305856505b20b4c13b82bb0d861b0439e87070b3a176c2ec849f0ffa139c658422f84be080431c857f026a1ef440686150fce07b4110c165059108460b888091006084411081a91015088611f80110026012430586450c5a3de43f3880d0e8608cc14586570f9a0aec046827706d908460b8880904131ff4103c39b07522c520b8c41505ae0b5431f81710092202c5868c850efa08641c98bca83ef07fc2c1856282af02bc5dd815683d31f1c0d741e38c3e1fd20eec1b300e507662c08577026d07362b384a10b3906de2bb87bc83530b4c16b8270833716043de418185b20b5c3a084a70b2e06042bf8cc483030b6416a81810929064616982d71c05063e67680a6830b0ca418d84fc82c7058c641418186520044190801305aa061424c852281e303c440d417f8432089c0d44137960e04dc1d483a7105504de3c181370f0d055e0bf878102ae1dfa0bfc17f02ae0e84408417f90320e9c407417d8c8218bc0bdc0af02bb05ec0ae8819075620720bdc7830f0e0e7c3c040af864e0b5c19082d5071e0e4c057841082f30b5c16a80af072d05862b785650fa905761d183a11055055e1ce83990f05054e1508ed882a3141c75f4087810e01243fc40a78092029c422414d8dba31820a4c29f030104de1d28a9a825f0cdc27f412b8c1e1e32089c1dd02fd00b61a8802c80931714024410b820e066a070c3471331031e18f8450813b03a41b24099887a103203fc02900fd022e1688fd4809703b42194049811604d404e80490a7202640f6804a8133022c04c82c88097004400987730c321daa024c0e101160264025824d156e031c16a804900220b4c18384b5030e0c24022844b05ae3c8c10080a70eee165414f8409016608aa025c0e101160264053804b02160b22025c0c701c2022c04c82c903d20b4c00882d503da012a085c1ed0eed032e09780cb0149038606382d305aa0c240708785018e01143b840e181c2029c41f88371f5103c61d1878481c3027441d40c7900e02740458099026a031c0f487ae818f029c40680e10022022c04c80c7049a0144037876681c32d64045409d81160264053824f013a2ebc40680c799ca07b43b3409d8116093c04c80a7058e0a7c41f408b813a04d404380990fee18643f6808b0895026e08880a48117021c09a87f70c321fb404587cb046a07dc05387fb080610243f58797018e1f6c2d7826d01360e8c3bd40c7813e021c3fb858b026a150c05387fb05b20b5c2de8cc31cda22b428085130bc61784149817d04221c5c75e839b0fde16143f4409b810e029c3fd81350fee18643f684030fd6102404d808913d5026e04387970fee022c3e582350ade05e43c5408b814e021c3fd813505b20b5c12487f70c321fb404d878b018e330c08587eb01c210243cb80f1025e1dec04589ea81c3021c05387fb013209243fb81350c321fb404d80e10226048c3cb411385ae0b6405380870ff6031c661809904921fdc09a86190fda026c3c5832706360414078812f0ef6022c1f5844882170b5c16c80a7010e1fec0638cc304921fdc09a86190fda026c3c582d50806102c635879701e204bc3bd40c7810e026412487f7026a18643f6809b064e0c6c2c48a468137021c05387fb011a1fa43fb88371221026604380990136031c3f687f5021609543f384c519d5042e3fa877b02160e9c3f4410b81b21f9a063c09b010e026408580a70ff620dc3f581610fd20e743bd409b8132026c0ae810b0026058c048409b8132029c19382d706420b5404d822304360a7c14e8299030220bc3f287a5082215f41cb87d9104209b44d0409b8136026412782c48137029c5ac883f057e02641278d771d820eb204cc1350226026409580c70c32029c04d81d8825707b40b285388133044c09a80c70c32162c053808705b20b4c2a187fb0fda05343bd824102a21f6c0fc813709760524155840917a2140428c85130a6a14c4070812b0a92178c2f0847b01320a340be87ef04221c5c75e4137810e031c09a86190fda05343bd813702a3029c04387fb1992100c39d414d826a031c30c80870fda029c3fd812d029a055c0708c7301e1044e09a80c70c32029c04381130ff61fb40a88cc908061fac1d181610ef5054609a80c70c32021c08987ed02a605443b24153810e044c09a80c70c321fb409bc12d01e2056c3b240f1810e1e5c3ed85af0f162a5c12d80cb0d661ad4351867b01e20f443f481370ef6022c3e582351eed04de14781f9014e021c3fd81350a860aa47864113826a031c30c812d014e0c9c0088013026e039404d8b530a721dac14f814f15121edc3cf80dd0f0609ec63987df03f216bc14783870ae61acc1f78f0d1f9a3ac428c882502fa1f0204dc1350c3204dc072812d064e004c0a9816502c603743ae87770eb2026c63987628137026c14f877103f216bc137828f04b6044c35983ef1e1a3f3475885190eda05f43af4137826e05740b2875a826f0044009878f02b21daa063c0a7010e1fdc421829f026e090c16280870fee04d4063818f0a7104de04387f7026e05ec063808716c21fda0bdc1590ee504de04387f7014e210c14f81371aba1e1a09bc0b5010e1fdc009877302b2023a053c087026a)) (q (ReplayFast.packedGroup 6 0xde0a6833b006e3e4c57b4037806e007449f4037829a1c2c3758ce9006e005c0a84037829a00dc38581890dd633a4365816f08b20b840a8cb25164e13d4584414d86762c7c00b8b90825704ac5b58b1a826f360c4e4412b82562be40a68031026e2cbc0c58150826f0ccc2388e3b1a0a2cb41b7842906be1bac69a813700b90546598833305d22c2c019845903660d6437586f119d210ac27981d5099a35e20a6c12b029300c409cc06f195904de072842907aa03dc1db80a4825700c4752812a826b00c480c412b86820ccc02e810305d22cb4585845908ee2cc42ea83590dd633a47fb8c9c8253004467b412781e63dfa089c3cb139503c62c28d5a81b3040c1e080ad802201d406e820d015a04a2057c4cf1369029e74189de81470cec78e409f85a20ecc6c54093804e061a044c493145a3a8404f82931af5004e267823d09e50046009825f0112011c008408985a60b541848010810f10641f0404986763fcc72e82f0808b30b40a68b54802705bc0248013097a0042009c049012602240228013010e0044327883b02f220dc078409380920114009808701121922024c2d305aa0c1c0084013802602bc0248011014605e40be4013808a028c00880930026029c0cd8329008a024c05180af0092044c323829f04be3c9412f815904be0b540af80d9116e0572089c0a30126011412f8329064e0c6c16982d70af6093c09c838307d2056479282c2815f01140578841107a0114127825f03da19040c740af808a028c41682d705aa044c40f8f23015d044e0518045073e20b2057c3ab0f11029e193831b011a0fa40c840a38126011416b82d50c8600440bc80af0322028c42087890746207c41b838f087a029a051c0930c86028c41d809300220b5c16a80af0322012421e838f014605e407840af81461f4c02280930c86004405180af022620ec024860b05a60b54183849f024d044e02280930c86004416982d5060e02bc024860b02c2127c13c87bb046a3c7a057c83d0147097c0b281ed1fa5024e0228093053e028c08980af0c62058c41b8049103e21041d18788815f028c09b811301260a7c0af825e8147024c022825f06523c943158049102e093c14f825f015e2a243c483a71059024e051801104be05940898179150a0a6c00982810125028e008825f02ee028c09b40d98432350a051c045014e190412f801301220564127825f00263e8c049857d030a05c40a482c303ce05ba044c4c10021011612f82d300260b540088151011206040228135176e2ed426280d906161cc43d9404581120544008825f1682011405185e702ad028e00881510112028c0c0812b04be2d04023857702e23c1c0ec85df02d505c616c82d3098211ea051c01101460ca40bd8171036f03d4806417b8022022412f80450c6605ea0c0c0a304be06dc0c0863b039906de051825f02b2004402381e700dd0606051825f02b202240a8801102260b2431b806f0302273416141a9942229e427c8a268303097c022812b064e0b5c19082d504460a74208839702b905c612f82d305aa0c2c29e806e81470044009817102f206042c9808f0146177c1244181811200440bc817b82a205ea0b8c01104be0b4c16a8171011205440ab416b808a055a044c013011200440bc81a9012102260db801102f20234044863d0c6a078404486350c7206dc2c183e304be056c19481e903fe004412f832906360b4c16a85dd09f611b40b5830b030225dc4d582b100d6265a0dbc1b707c600440bc80131776024a0f0c7e9174e1fda0ecc5930aee3542044c08904bd07360f68cdc836f0044009819b82f2023a0a8c01105a60b540a8819b043e084c45b81790c4615841ee815c82f3097c0bbc2d305aa05c20a8c01104be0b4c16a815102e301141844151802616542da80a3012504ee6b781188273086c0a4412b83c6193409a40af84be05dc04340a385b20b5c0fb408982b63dc2008c807040202bc0518011011218a40db80868113028c044880080231f9c400880d0022022640482f310020b541d287fd179e0d9a008c617026a18cc405801104ea1ed2008c617026a18cc405812b0eaa195c3a887070b56004400983cf0ffa054415e813902760db4044877c82a308dc11c87a90efa131c166412b97c604ac1f783f10f3205e43ff40af8146097c057811302a20a7c3138a89100e08040ec87bc82a302bc0518801101a201c31d81350c263dcc404411384be078454240af90160124057862f100d02be40580490146200405784670c82201a051c80702e21ea40518211101207ac30586450c7218b43f3880b101a16ac0e684bf040e054408987be83d705c43d482111012080409a8049101607ac3f38615101a1ef42c08208842318fc65342078092182c2b282d905a60b5c3a88707040e1ff42c2838319620f3427385d682270a2c2d580490c16097c16b82d517c6044c2fb41cd851616ac11d80490c16166c12f82d705aa200c3d381cd0e721c4c3a6867f17c617dc3df811387de14041c781130ffe0fe43cc41eb8c72097c0f5822082e3097c0b888090422072c1178231101618e409a823304421f9a119c61503a2203426187be846305c4404880305ae0b54024860b0c8a18b47bc87e7101a1ce40e887130e9a1efc5f1851507de20141c78fd117b508be117880b009219143f381d30f69) (ReplayFast.packedGroup 6 0x11c4182821b045229e210dc305195a0b8c0374045843e08d41168045006e086c478823e845b00dc116823306760b4463a86e918f21b5401184f90cee225463e8bdf15da04142818e4b1d1508d610f8037046a08b44788c4e846b23c4628421f806e087c12082350436319c121869b09f22e9454a8aee843700fc10d8ec51a0203dc0af421b843600da127c4f901ee2bc211ac037045a090c11a81a518ea1bac365824d82de1164124c37305b9090e21883e1020a3a340d44241843e090462b8c5914ee3b140ed8b94848300dc1168c5d14f2076c5cb806b1e36016c374831f18f23e7a116c8bf0481087e1f78037006200741218c81045a090410f4243806e090c6408bfe848700c401b824119023002120ccad162201ba11fcc81180d08f60768f5a8477175449b822e84730cec1688bdd1e722ae2114cfbb1e41089619b8333180105462268410824308a411281211a1500360ed84cf06763a8c378872d0a12005c0068150842f10dc2034209841201c415a83e483c7085c0f1423780ea34445cf423580461b74116c4f90cee04141164233804610c41f0889509f204146328e8d15e508c61578ae48403314c69886e918f2080469d422d845a2b2a117c5d51a35088e3a381bb04c908865ea888f1b51087e74384971591086e27c8497141d086602088548427008c1f0889504230804629420985620ada103c0ed01d2280a100c105020e3a3457441ff86a6060203bc07710dd07de1a981bc83db04a40524011802227e20f5c011127107a600885b883cf004415341e38022403a055c01101550786008840e8143004405041d980223e6a0e6c0110a3906f60088d2c8373004470b419b80223a9a0c3c011134d060600888bc82f70044288417180220cb203ec01100f9005600880148103004404041379ca60c7c7628a9502f6004402b869700b634a418f81ad19aa0a842a485591afe269c03e84eb08f500de0438cab010e329409b8d77006d05ae29b886c806f00dc09b816b1666021c01b8cad16622cb458585d5099e3a8c3758d8519d2407a0b5c02302af3aac0da8bc71ca504de09b8341006e055c57c8b1b16162cb459881dd0baa061a0abc94b02ae04dc01b8171014a05ac1f28b030baa06020abc15715f904de0438cac806f021c01b8a1d144204dc4a58a28826f076c50b819b195a289a043ccd9026e01ac01b8a21143a28640438a27033728642ea819b1aee28a20cdc0231d3a133c7518a250dd6067c6748f46810f04dc035803714422874011808714523a745888a24810f125c68080a501ca0edc043818f144605f45154047808e05ba0c6cdfb0dd104de66c813682f306940b740e189c2038209bc17915fa0f940378137092e2c0c2ea8af9067606040c6868f06ad060657c8023160a3a7475184cf16021bac67481a51e8d05e609b806f030205ac4a5801112be00fc69184131a523c0a0b5c15702d625745998179161505ae75a870b0dd231e407b8d3b02d604148044181892e04da0abceb502ae2cb209bc06f014a04dc0c080ef03362be42708023060a3a8424980a3036a044423e888515fd066e07780a503360edc4a58b0b166205de07585d5068205da0cdc0ef014a2cb45a380230336124c75080a3022206d423e89c31685066e58781b306660294799845909c2008c19d83590dd61ba46748c7909ee37dc5a58b430a6603820c8c7450dd1060609b80a503022be457e83e500460edc075808715fe063c038817d09c203842998eab036a028c23e888482fb13540be418f8ba210bc0c2c71f1e29060609b806f030206144a58b1b16162cc40d985d50682061e0c78187165d063e58581b30baa0d041ac86eb034a33a46be816e831b1ba463c8524830f11747ee8358830b252c5964181826e01bc01f816082fb14bc07040878222021a0b0c4d502c205ee2a88cd482c3004465d8d29038a3c0c15381b8826f0294037816102e20ccc09b8af9160a2bf41f28b0305a2008c1db85d5099e3bb474e871d160213c422c8f32826f3ad409b895d16662c2c59681799662058e27a81b3047904de19980a502c6076c1db8b1716b603ac0d9813682ef0d64375842909a5058e4b28b49161e2d1c0b181b31e661164009417182e22be45828afd16060b4480e870a82e33ad40b88b3316362c2c5968b31059e0edc7e7417182ae0edc0b5c2d100461c2c75586eb036a3ee4356416182c201ba0b1cb49138a2d120b0c03f1a02057e0088cbb1db234a41508261039215441138f410106403a0aec5c1035d055e5a48f010e8d04de2ea83590dd634d467483d9112213da09ac3b308321bbc1eb412b89b6156a044c33506f900de01b8d77025600dc0ab81370666017409a815d039600740af8e9d12fa058422c8ca309260a4c13e8483003a3a7438586ed0cbe1bc4329858f011206f40c6869500723c34255416182ae04dc0188d4e82bf1c2c37482d116ae040c07b8b451f5602920aec01d16aa3a745ad413582ae04d409b4157826e3a9401b4151803a0cec2f48ea2826f33640a880370256007409b8ecd02ae2c8a09bc33b0e161ba463c82d1033e04dc58f8b251aee2c9c2678fab014a34ec4b386aa826f0cec00b813682a3336401b812b003a2c440a886bd02af3a746bb8b2682a32d144648b22829b0eec748414980de32aa01bccd90256052401b80310415))))) (q (q (q (ReplayFast.packedGroup 6 0x3b1422a401d89ce340407f80fd01ee057c09c400d85da008c00e800d004a36fc01b84931d3a024a012c01d05da009407e80f7006e021c176802501fa00dc006801d004627140b04093912a024a012c025003a003428b802316e23aac4e281b51a46300a043c43704322a9200ec025010e003400e80231d3a0bb4097870b092628b475080a30dd604141c281b508fa34d467480b302660ccc4238037086213e40ab805d01ee348c55e4133836a008c1768311006e00fc44a84f902663bc407b80751a2232d46c88dab181626fc191832b04560a9429641339a462b32097c0231d3a0cec176817d0666211c01b8e7309f21ba463c8c7d036a017407b8d2315e501ee1998d0504420dbc26e83d5076205c203bc23715550076011800d1d3a021c10f833b05da01ec6df8037007e10c4739889509f21bac3748d3519d21b5478b8385025e0ccc174851701ee00740ab830d121a250c55e8f2b03fe38ba00ec333003a2bb44a881ff1b3e0f0c03b412f85da36fc01b802309f23a746bb818c80f700340438023004a087c19d82ed047e00dc03784311ce619dc27c86e90dda1b5432f8bdf194a0414037802305da00dc44a830b025e01ec43f8881147a18fc43d88830266129401c417d80463a744a58c10825f29547468a04811734d46748156801b0bb400680fd1ea20bb400680fd004a087c19d808b12960d643748c790e8e145c606408b81fa145c5ba40878046009410f833b05da0cdc0458e9d025e340465680fd01ee021c0378e73112a13e4374817d203606320bec4d50a6238745e48353158d04be19b82ed1bb204bc01b408b85da022a024c3851a46071c0e28d290456079c05940258046009417681db1d3a012401b8161912a124c049c94b04210126188817c804b05f40b0821f06760bb401181db1d3a01240358093006e10c473984f90dd634d46748d3900b62a540728319063e36140128459046608ec55e409381fa34e2024c02303b605840be833b05da0c4401b8e730cee13e444a86e9020a31e436a8f17070a02cc0118e9d009214940494049807e0bb401b80231d3a0b6c19d85250466012442b819703422af448689b701c608aa0edc17d05da0c44006416182fa340407b84e701fe3b140afc16102bd04be19d812e82fb0cec176823f001a076c120817d1f9638240008e9d1aee29ea0bec24105da08fc006817d0d7a29e2120c2ed047e003401b817d067639cc37586cb04920bb40068037067609020edc2ed047e003401b817d0676076c73986eb0d96090c124c45d0491090e19d82ed001a00dc0ed82419ce637941218023112a2a020edc6bd146a076c4a58a7a812f02f404b8eee847f008c10b418f9c2604e20bec33705da0cec0118e13006e003424b88951d3a063c09c817d15d23c0442a417d8a623aa46f484590afe05f453a8ae3020e38c20bec17d03fe17aa0c7c0231d3a225419b82db067639cc27c8de5031a280c506820709aa0d4c0be8171142a0ec40c74231862a08c211cc429045908d608a8d92846310a41b984e8845b17547fa8d6684530f140b8421f80460bb424f800d042f03f47558213836a08065e3805c8117384c006407b8592082443d400d92960032012c19d0dd21bcc63c868918fa06d40f782ad028a02d46c68025004e05bc0b68ca9148614b2022c025149a05b2006c045006e01ec00683330046080421889ed04261a6c79386eb0dd234d4674808b18f20ec469d8105042e055c72983e4842f10c41998e8b05d2116411d823884270ccc5e68af08403003473e823082af08ec4489014801b139c011800d086227b40ab869b1e4e1bac374808b18f20ec469d810504023a2c22a8aa8840310c479386e918f234ec08286eb01160ec401189ed1d16283c4648ac882af10c4011824f15e20f8444a81051a26318a006c02317fe31640ed800d172a055c53b407b867600dc03d833308e234141b78023040210c44f68e730dd634d480a82130d363a941f24213860a0ccc752806f1ebe2af2100c023112a08047518eab0dd61ba40dd808b18f20ec442a8d3b020a3a947458aa480f7008c03d843113da084c34d8f270dd61ba469a8ce9011631e41d88d3b020a085c7458a9f033e05bc22c823b1561085e2188f270dd231e469d81050dd6022c1d886cb00461a6c4f6800d042e069412642179d1628041b9819f1f6a05ba109c07b18ea1ba463c8c7d036a10c41f08105004622544f6818d034a00fc024809300d634e40f98053097a3612049caad1d1a2e82024c02313da063463a86e90daa3c5c1c2843107c204140598c7918fa06d4024847d0676215c0d58d29012626dc7198abc831b008c0c68a59159a39fc44a81051d1a302a0c6c43100460f8444a81051902284c7468a8280f700fc0c6807b03b61c2c37586e9011631e41d888551a7604147458aa500d604da03dc02300f61c2c75586e9036a31e40d68855063e2f34562407b8046076c006870b1d5628d449686eb0dd206d40cf86cb011631e436a816f035a0ec442a8f1708b211bc3328a0b070a0b7403d9004831b10dc109412f831a39ca022c037008a0ccc10b821b025e13e45e68aee825f0cec68084771bde03941b789ad0b8a136c097421b860a3a94105401d950e2bcc00e8677112a04147468c64842f011401b821b18ae31640118df3061a3b1410b8b948437) (q (ReplayFast.packedGroup 6 0x2dcc136831115fd09b61a0845d001a27241ac8b8100021ba40148c791cf6076e0948aa680e301240448b9f132a0424038826d03b62e7c5c9826d066610a44868d0d1a6a06442588aa684db336457f8b9304fa33ec3758d3519d2055c486408983d601241578089051e3184604826d15010a3e04482af03d6012416e82c505ae1174171818b0a561b142548019067211f414742e3917606d40dd8d2315050b7653f8f61003624fc63140899baa022216cc6b91b490abe1888088825f2f0c00a408983d601240448b4f18c20abc5a7834106b21bcc344812f18a224345a7843701b22bb416ac1071ecd04be0068c29005213e40948aec811307ac0248089025e0b5216bca55194606d40dd8d2318150b565a68b21057722ec0da81bb1a462d42097c089009207ac21b82bb121a0ac41af8d0f0de206242158d17036a04ba169c1230ce222d2044c04905aa25c401f82d3082a10d41758d3f077a022216ac43705a7336422382bb11ad0b367c18733010a0172157c8eb150109fe0948ac6815302a40d541eb80920abc038827f1baa2dcc1a0800d170207ac5d08ea30dda197c15f8a37002e2d9436241eb9baa2dcc1a0800d17022654084873706a228dc00b8ecb172603f4221833509120b341bf837703d50abe1578db704fd0b361f38eb8858b003416282cc857f01a44fb42af855e09fc0248311057d0b365308f6118550b1600682c714c10afe15f8a751ec2006c49f8c52857f0afc16282c7803624fa162c2bf14aa0b0649a8001127d0afe15f87350dd61ba43658c791b5a36cc60542bf94aa2a0c0778934855f375413fc049055e2bfc15f82c1146e09fc7cc8b7285830afc0068b8106062bfc486810301b222c40738aa6857f2bfc5c9827d06820afc51b806f00363a1c553901316e6180c1ab42bf801a2e04181827d1ee90aee0d9890c855f336402482b700920aec15742bd8376142a15dc303088e10d447d42b780de111c21a8886855f00dc1a0800d183a30a442b890c84ff00346ca8b8084f71cdc5d0408186062552024c27f04f602046db80810292020419a8b89167230fc0248c4103760d3448681b30562123c0838d5500b9012639b8c150a4a19a436c8c1500460d1c4ee89db00920bba040cbf3171230fc6198081055e29ac15b88e718810ade5f98c3f1866020415782b7091a2fcc15b835113ba276c15cc0fd09c2348c02e81af0a4619440e2831d046a31ca15bca6b182a239429242af80d22e2448682a983662192040cc33187e2e241548c41010229ac6d9866719d20aae27a811881030aa46208b89187e069415580290cf22ce46198bf3088e0dcc216808111fd0aae59c8c1504460462154cbf3167230cc154855514d50aa661f8737182a14943338d35167230cc5f98373085a405408c427b84fe38ec13d42a7832239641ec427f99b22e2461f8c3304fe09ec5f982cf069a243427a8fcf0e3a0ec46b58c791d160414466427b84f60ccc15385b71b0d0a96337854e84ff30fc6198b89187a310413d85c5054a2fcc22e890d1fb21c843668c9314d624347ec87231a7a09fc1888b3884ff06cc15880ed1ac209fa152c27b188227744ed82a4854f17bc64d84791a090a96199854b09c206bc3e385bb0a9a26ba13dcc33171230fc48681b30baa237210ac60b120e085413d860d193e241210ac60b12123f34668821484f7182c13d8215842a24f214dc43b05350a7e1a68e56853b10ec08387951a3d0a6e22582088533182c224820883a31bc4374872d0dc20742104c2c9041223da14bc33d06ae1ba463c8f968527054c4d942158c0e180410a85490b410a3e7ef801484cf0f341334241876e09020afc04302bd04be65d812e816706e405942818c160a02078c59901e10576195815c844b0cd411241d18692143a0c9c1d103250136172804c8407080c271428d921a04644498bb8851700dc595428786d60e3a142c41f16e50a0e7aa83fa83a723dc46b81d311890a0621d8715084a2d0a13ecaaf084e3e8213dc909120e184447b427986a200a4139805119fa02ac6b24277810605b2139c5991c9100b6454802c817b33c406e402d805a02f2138c8ed119e09e447e409580ea0cbc04a426f80360d2c6f88cf500c909b600b82fe84cf10c476a4265821e39fa131c01b1129030651a8a01018228da130c447086a21fa12fcca50a2e03d4037425b88623efa12cc33d133a0d5a12ace8f0b95094e1a08c790dc219f477e424f81d61d12126c11108323a12121c107116509060748107069610747c7823f8d061a043398c791dcd08de07387448457358c115411796fe13e455040c181d6021a05fc0c10cea03cc2f88117017d08ce59b8e211865026e087809a8453008c7f78df684431cfc09e421f821e3d0a10cc2191a02135469181af0a36078406b815c84330cdc75484d51a4606bc0e38497191105c628d815d02e10816102828282bf11dc198815f05d107f66bb8a5881df00042ae40439be603bc0fe80430251079e0c883e483b7110c1df41a188ba0dcc77a419788b23f620c8c3b71fc10636055839482fb3cd405a8cb682c31364114415f9be611b426d816f099227fa09cc17302fe0912013c015004e0722099c0f500da36f2097c16f02da3e040d640b386a606f4270815c8147357c5794093886200da043c19106b9003666c800c804b) (ReplayFast.packedGroup 6 0x345f6833d138e154c76e86e918f21b842d98f13020a2b2c2f88127015209740164041808236ca0b2cbf7001a2fb46008419067a0ecc0b28b25021e029c608835106b61ba4122898082cb300477c86e901f6093c05f8aca80ff003c017804900fe30dc0b28a79002e006c44a8b47083e3a146eb8105022202d42f88ae682cb0d040b2818d168e043c0538c5d06b21ba463c838c82cb003461082cf083e3c543748c79017e2b9c1dc81111b122334266824118b9029e053835e80ff012403f82cf06ba1bac3748ee518f2133449a80011af23c2203fc00f00920d2c0b28b3d083a043c03f80670cd634dc0c141658092003c1a5831114de006c119807f9abe06ec624400f805e0124007807f02ca073c58f86b70dd231e419e89df021e0e3460141cf839e294c00d82c70aba300a0e7c06910ca06cc5d6416580fe003c017804902ca073c03781ea839f003419e81cf006e094642b8ba8839f00a41ae86e90766106419e825109c20d44129812901350596024800f00fe09bc024802f06ba1ba463c8419050600243b787b9104e05943f981cf1e110a0e1ae86e918f20ecc7fc84cd035a06d44d28f090032006c00a8075140909be03481eb8ede07aa128c93b164e215c5d94245899a094a114cacd03222eca054c3b308320cf42708d25091a0d440da85231e1217cc00c828280ff003c02480a904520adc12281a502da01fc006833d165a1adc08786e918f2277c0338d5f1845091619e82451c1222ec00081b5037622546918b48848b0cf45a286b7021e1ba463c89df00ce357c62c42298152003c0248311067a08a477c86e901fa31e410081b51d56383c00c8129141508a600b8b690d8907ae65e805710ca03940e9c4ed0269068e1a88fbc82ff01fc0b640bd92c22252054c1d3001f02a401781eb17e201240078b1d00de08a2007c049005e02a40f58a5117e2006c1a583b302fe091420b800f17f224ec38e82aa801f115c1a589bb137a348c270848d06a206d40e3852300ca17cc335870507fe0fec0828efb070a2b0c17e874f01ea003c0d180bc848b2fc400d834b07662f9c168828d17f2348c0da88f300c905fe5288bf106960ecc4de8bf503160aa45fc8d2309c206d40e381c5035e0c3c13782571186000c0bf824504a20dec6e08ac28553133c6d982f50cce001435641eb83d602a40248a69055206d40dd8d23187108a602b80f70232026c4f141eb815208a4037804900b60c7c0d681b5055207ac50f4229855e08a402480a904d60ae400b83b305520dcc20b81b51da2039410042b98232249c1a583b3059e3f3c5388351091a0ae2157c049076602a401782af054a0aa40da81ad1a46133436f8c18854b0b3c1528db28553006c00b834b05510abe18482ae84530124054802f076608a400b8119036f17540db422994da11741148118855f0abc52e42a980ca09bc4a086668467239403241b786e6105c37e40a9805e01240548bf1036e2fc40f58b1c836f01a41d9834b023206cc3dc81190baa06cc74a81b717f108a60d985d511b60b7446e41b789c2015c0db88dc81530124114823306960aa459b810f02322cdc0d982b1091e1ccc0da80a911690aa603482a9023108ce114802f009208cc08c83b3059e0d2c16b8fcf167e1cdc59d845d1fb21c74127873300ea0292119c069057e04642ea82e302320dcc13686f7049e3cf456e4229805e01241668c13004608a47f782328453304c11480bf15b10b3602482cd05ca07ac14542e580d204641b9826d0dee093c79e8ad085c71174445888d05bb152c54c42cd859a012204fc0230686027a166c023068604642ea809f97ca027c70386e6851b0a943a341d39f6e01220acc129158900be66c802e81130034610402f82b200bc0248089067a03ec6ea8037031a00346108e730de6145c34480f71f1e2b520acc02f009202240ac8ca500d23934180818d1ee902160148085002905660e9814982b205220e9c0891baa0ada0c6c419084e2d1a017ccd903a600bc04480490666211c01b8447086a1adc00686f30d12017407288d7031a06cc480828d021e390a0e9c02f06660b32017ccd9005d05661998db4805f01240448159005e082a0e6c94517a900be19e800d005e06cc6528517177203940ad8419076604d44138ee882b3082c1998f2f0112012420f805d05ba329412f815911ae057447b81d30366073c48a83fd11c618240e68eb684830d441294235841a08d20a3c41f11f5022602480891baa051c66c8241182e2cf42d18c3684830ccc58c846908f2393459e855313c230dc08c824115be0a1e07b8cf1015908f601483690029060e7a180fa828f2cf45378183182e1d5c36d8d371c56051c61b418386663cbc622818b017200e43308d37028e336461b4147847a0462017c33300ba0b7465288d701ea051c45a83f307ea235446f8287015631cc0c1802f002902266ea808885bb0ccc02e815b19490abe1c4818d11f102261578cab011201ba157c049011201bc157408986660b34044804885af043c4f142af888e0abc443408999b20222147c09b024622d2044c447051e105c04488d6858b0c0447d42af8846105c59b428f98261b7459b426d8766105c2ea83d283d7043c4f18118811306cc08c4071888e108c47d4049809207ac0448b9f173a01c45b9845d068209b43628a3684db))) (q (q (ReplayFast.packedGroup 6 0x135c23284ff09f614ec2354011821201ec008807b1b860ccc02e80e500360cfc07b812b08623a1c73988950dd61ba469a8ce918f2055c032890d128603560da80d4825705cc05240119b860ccc02e80b701ca0ccc07b815d002213e473f895112ae021e1a7818119e63a3c2e589ae80230ccc19f897b014a10a41db8087039a10045a7847906de0d3c2e5801081af136c1a7815d1c01035610180c986f2172a05bc4db08ee32ec4ff81df02dd01ee03d8dc3067e00dc73986eb19d234d400680931d0e0ccc0ab8bcd156501ee6e180371d4a0c346f9800d066613e45e68ad48073173409a40058056370c0848005076e00e427c803700f62d6c4bf8d0101ca1004043836f16a22f542e580d480f700dc1db80c906660f3410c897b048e021c2008b4f06de07fc23a4039800a0edc0848e87007205dc58b403988521cd437586e91a6a06441a0801b18f2018c7438037076e03241998f7b12b201740ff80e512f207341b785cb1b3d001608480051cfa029403d8af31a0234c405c86ed0cbe00e46f7847703123e2a03dc0a5001a10c419983cd0432254456a8351048e34c439486eb15da34d40ff807b011711a412a8d9e800b39f40528ca3011606d47dc800481430ccc27081c300ba035c6c7408b886233ec03cc08b0dd500160068ab300360d04199805d01ca029421883cd19f6328c73f88950dda1bcc0da81050cbe1a2477f80b91ae6001401c82ad1d0206240f883b1157a24341a8853702f60542015c0b700f204246df8a1b09f210c448b8919140a28fc076802b14aa0ecc4fe8f531a6a296c12983d714ae171419b84db1c8900ae0068a4f0862246c1e3834f03c2295c79386eb1a6a33a411d84591eae00ac0b740799b7e02dc03c83cd014202941db815516123d4c59481fd164a0cdc29d812a83fb01e405283cd02aa05ce19f84cf194606d40d582571b362162050c0b700f2042405084f9067e2b2c42e801b067e37f2050c4311e4e1bac69a8e87156240541b78ce90476116426786e904b209344a3800d1582328c0da81ad02e6172c107866480f303dc19f801b040206d4434402b832a047403c80a1005502de05b81fc84b30ecc4c04229866e136c43a40b79b7e02dc6bb8b2704520f1c4d48e7e816f02dc6df8259043230241318b2484b3302c5938c1105ce340205bc0b71aee302c1328b26849b2c847438ac684532c9c7438acc816f35dc0368c0b00ae264420c822901ca02dc566423381ee0cba0f5c4f503761c9c34e8d168007182c299800282a703b420e81ea804f340465d829302a609dc01341eb821e2a444ef41d1801a2dfa0e7c34f030105f625b84bf1a060c6458c4127868206841ac4125801a2fa2088ce0d024a0242077ca4917863df206ac34f08e502fe0dd81d0813f175416883b7178a1aac36b86f7054d01c60068c22809303bc76540098012003c0248cd900e1000e024800f001201c45c680031606109c19e8b77021e0b3c35b88950dd61ba400380d90ce631e43708aab1dfa3f241dc8e3901aa3624073850480e32e340018b03067a2e5c03880bf14723b7437986891326027a05fc00316062e5c0388333171a109c4cd8109017e2e0c01483011f062c641b7858517560a1c55580e90e8a03e637b8f64817f00345c64071971a27ec5bb40038006360451c8b8d083e3a14082811101f22aaa001cb8d172e000c51c80710e6a1ba463c8f13013f39f4555407194722e3420c833d16ee09341ab801715561bac6eb86cb02f9000e4238b8d172e2ddc1b980bf1556000c07580fa800710641d98ed1000621c2004ccd90012027c007804900e2003413e812715fa111c0e782c516fd051e13a8140824f01c404f8049001e00240938447056e0c040a34127801a00dc4c2898904a60f92038c09f001e01244c6898b15f60a0c5c34009824e003c0388b710092027c0f5826f083e03640918a9f02060ee408786b7112a096437586e9000e002444f86731dda0a12038c049001e027c09381eb04de08cc66c8070850b0354073829080e3073c05e8b95060601c2137ccd915f9097600b8e24839f109c0e7423384662e1c12e83b901b22a8a093c049001e027c13783cd088e0ecc1428419051a3edc0938b7906a2043c20c83b30e6a22543748009048a32f2146cfb715ed0a1657d898b131a0a0e129811884df0ecc12e8037001a27ec5b6425d95f61c245be4253869610741d98d7504a61bdc267898084a7043c1d98d7501da1bdc3808c790dc226043448e210cb6019c1ff84d10282008475f82951b39027e6ea809e81830f341f28e7d0181027e024800f013e0c44129825d16e20a14517833d06ae1ba463c8f130b663f5c54f425d813e094c12e809f067a0fb400b86eb16ce1bb212ecdb71469094e7db8241945e0d74109c01b0dd231e407e82131e1108ce00681b799b22dfa04fcdd516de027c519801707ca06dc6db8b86836f0ecc0db41eb99b22e1a04fc09f108e2dba04fc1191b022e1c1b985d504da027c37d8b7d057e1b341248b8a839f0a5c51a41838b2e0bea05ec33d017905965ca87371731049e41388f4815336447f840a7884e029a03fcd23185d010606c809b00c500be211802c801f3364007402d86960ee4073823f1ecd003e0178049001e01fc5fb816514ae006c0168895164900b65fb8c010832059452b80411822) (ReplayFast.packedGroup 6 0x3724003c03b009203345b580911442001c53d8d310de210ac27081ad036a345c5224091858200ec1a080cd00922dac0038a2910ae292a024cb6b009224ac496800d14be001c53d80cd06820d643758d230d9606d40e388bb1d5629dc00c800103460b8405584590331012606680d3001a2dac0248fb714c1012601d80d3018203d41a083590dd231e409582db1a4601740da831d1d563bf408a8019020a024402440c196d60304066834106b21bac3658d35059e3b7c1188e8082572dac00382cf150632f41ae84cd0dd633a406681cb16d6001c70a816f032e292a069c0cd00760d041ac86eb0d9633a469a8b6b059e3e241b98429046208b45e28a02819b04045b58a7916d6001c08082c1150d01ee0d0835e809333f40d1830e800f00ec0dd8007009201ec1678ea31ae23fec37886e90b1e1cb463c810b0a1a23341fb892e800f00ec0e5800700de32ac024803b037601ec7fd81250b1e042c1b98928800f36dc7c4803b0376012403d82cf1d4615746b88ffb0dd61ba4003858f0ce631e408588cd03f224a448580cd01a5012666c8048824b0cfc2ae80011d910126080807b009229e2085c1bb1176003419f82cf1d4615746b88ffb0de20004010872d13923b24286845f08b6121c1b18dae8203040401d4049867e012401d41018396063a03dcf6100f5030621480c08077336401d40e79bfe324206ec4e5035618940f7403b8216037403d81090076039c06380f700ea003452f892d078e3a34106811d1efa065469540e78076042c07380c781ee031c02e40e7800a00ec74681050dc500ee03d810b01ba00ec0f280e70352040412d8edf026a17540c241019442282c53a8101118d00ee03d810b01ba00140a381a90076039c0998267024a173469081350dd61bc43798d350dea1a241ed81910c42029201dc0e702d600ea073c093148a28840738a0a8127024c1038a18807704ac5228a21141629ec08384370076116422e816f033e29da095c12b059e0cfc7f28135014a17541b989ac828f079406e4133948a28845058a7d056a0a72092ca2b09f22852085cdbf01b904063a28a7481bb0374655806f1b6e037603d8a35031e28e406e8a3700f600141678419076623d451d8d23036a3aac4d280190252280206ec34100f600141678edd0dc61bac0828d350d963a341188bc51401035607b8f5f018f0c740564099866a0404659870f087e0eec1a98d0903d2031c04c40cf96922254629407b96d6001603d80cf145e00140a48a34818f0cd40cd84dd06a20404387843f1966031c0f4838b0299033e03d8005019e2dc400d8eab036a040c10040cf80f60524163807b000a2e641a083331d46328c37481b518f201740d681ab0186097c652832506560414552806f02b63c4c3978b9280f7033c03d800519b2294a067c00500f6033c71580d481af003453140d5801a297a01dc4cf1e4e00ec37586f319d21a240a384f0819f001403d8e791aee29ec1998dc314420174072833f125a03dc5058437020e0d7c3748c790e8a019c06a8a748183107c53a407b9aee001403d80c119b20492060ccd91ada00346118333001a3a8c3748caf18f200dc72b805d01ee2b4a03dc00500f60302064c1071c52395a060ccd918060d0400d8ea30dd231e406181051b7e2c7c44a8e5717fa3a34562407b99b203041a083331b8610d41aa86e918f201ec199805d01ee3e5c0648c5280f70d0421a83550dd231e45a18bcd00f503267cb829f15c5030673c8dc301820ccc0648bcd019e1d8457440cf9d461ba463c801b1d560a7c0da894d040503064b580d51945020e0ff80c9010502862cc818280f7026c2d9402b831a3142002c00500f628bc01580c106820ccc10c8a3908520d643758d350372079c500402b800a01ec5178a3b04be28040508a39085200ac79340a1801a28c405080d7146d02861f2835d0dd2093c12f8a0080f701ec002801b06821cd437586e90dda19cc63c865f00c604140508af70216388406740a1800a01ec050824116e6001410c8b7708521cd43758d351f12079c54f40a1800a0d0400d87350dd231e403181050dda197c375867316f2028457b80110216033e5b98e8d153d02861098734810738dc6cf838105b23a3a00ac0150106145a049c0ed01d6029203cc3cd00f102465e183910792037203dc0050f3501e6218868e80571bac69a81e6800b00ac002807b00f200340488a0714820edc10c8a630386370c12b80370126033c769822e81230864531891f123a0ccc0998037148200e40dc8a60807303b401c825280f3003403c8a071b8613e401b4079801a04cc049803714ca290424b8a6300f23c9a008cc79002101ee015800500f60d046e1842902a2086404880a102a30d040a88155149504ae0958a2882ab370c514843100f239ca0a8ca871b8628a427c8497142504ae27c8a1280f70cfc084807b1cfa370c2148091825604d41ad86eb1a6a33a40484135943213e4501409182ae0242095ca2709f22842048c191014901ee1e68dc3012204ac03d891309f2243a095c229012334040728dc3067e0f3424b8edf02563d4c223809104b60ccc19f835b104e2182008c10f00220962095c33f140628644398ccc812314ec76e8a1510e628aa008c3131df9001601580110009013e0489023009e1c6a03dc333069e058457a838106f2)) (q (ReplayFast.packedGroup 6 0x117421b835f0b0e1ba40008c7907de0d0445d855d00c606d46918210811b2e5421b845d068234c42c386e9000231e40318e7b020a3a34552407b811a01ec0028311024e25d44b989350216000449f8b56811b01ec0028311168a25944b4810b1176357c5a4407b800a0c4457e807900f62c02042c00d001e0d04128407199b20094046808500e20014188804788520d7c3758d3519d2368c006800f000a2ea47058046811b01c4045c0050622003c2148f150dd634d45848005006e00a40c881ec810b01c403ec00f000a0c4457b84f9001a2a7c7058b6c80e30014188800f163e341c69886f30d12016e002800f06222c7c5b8800d17d200a45d682d502b1014e218807a808b11744574025800a01ac0128dbf00b60c7418c8d39152a014c0ce81211b0a12f40fa81f3008a01f46c64047801e2c2427c8ab0804b0014007802480772a4c3a58341070a02d44fa402d8dda1b941b983ae803f06ec7fd4015800a003c22a401386a2340c2488029060233f4199872b1e5603c411e81ff1972270413c400f8026007c007803b000a0d44681849100520c040508cfd062200541a0803f043239cc27c86e91cee0ccc3958f2b08f203c411e81ff02262bb2009c01f086e004c007803b000a0d44681849100520c040508cfd0622005401f821906661cac795847901e208f407d837503fe044c6288ae7013600b2009c013000a0c4400a800f04322c0c01d83511a0612440148301014233f401f83330e563cac23c80f106de08f41ba81ff02262e5c13e8b9f155639dc07c403b801e086400a80fb000a004c1888037001a33646108b83086e00341a08e7309f21bcc56a86891e8604140878e8d18510056007803b000a0d44681849100520c0467e8311002900ee1a08359003e10dc1a0800f0dd61ba469a8ce918f200ec0238157121a13840d6810f2005011e00780130de210ac00f800d036e011c026cbb91f5e348a023c01f001e0864009803b001213840d68f3b02ba146c75d403b866602cc0074015807e0ccc3958f2b01e207fc0428bc319720054047401f800a0c4401b80290602003c67e812f000a0c4401d8036801300141888008801f336400740098012182c14d400f801e007c0388051003e003c01b800d177200140098b7f0562009c0068bb900262dfc0dd8c21036602c200fc01f0086001200fc00f003e014401b401f8026003c006801f170a30c41a088571781007e00680130862003c19f801f17060d7c05388730dd230a456a8c7910ee233200fc013001e10c479386eb19d234d40ab84cf067e1bc439685090dd231e4006800504b2007c0108459202e13c42e485d307ca2ef44d182bd12761434466847f076a04342a287530bf1008665280470e55007e182800480273954002400f811a0144009804d001e008462e8b97168e31444ef801f18f23ffc004400f8116003c046cdf50009003e028804d002600840028301169e2c0c5ad818d003e0d7c05f800e8117022c0028301130e004c1a080c106de10c41ad86eb1a6a3404072889307b617140468271121903060098051088d022e00980510862013400f82990011004e009805186220012010c01306820084273804d04fa0d6c3758d3519d2007c00480510c162e645c98afd089217d408788c11e1e2422028c4e7003e002400283011e560dbc028841b17410146273800506021cac00f8459202e0022026c005060201ac395804d1e5500ee01f80068043072c01080130682139c00283010e56007c22c80090c160a04224835b0dd633a47fb85c5060a0852010c0130682072c273800506023cac1b7801f0012182c1408449004208245a440218b9a3a6437585171a6a23a200fc00506023cac39580290a7e05f425680511972118a009c03f000a001e1808029069e0bdc1c58d0301420ccc3958f2b08a616140c08562800b336400380130116294c214808b000e004c529808b000e004c01d8005003e06cc51f401f800e022c009834106b61ba4378842b019a296463c86eb19d203040968341000e004c0458917123200ec0028d23036a019477e8f6b03aa075c00f802103120a24353816f0d7e11644d88fd91d5d033600380130116245c01d800502c628fa060c08b002600ec003800514360d0442b8a3e81573be4048c6f10dd21cb463c87488027006c49f8012806706cc01940138116001c00281cb0076004c273853f1f660244037408b9baa022a041c1b311b1004e16380130106024600d82168107001c00281cb00de015c34b805b063e06b470a82a1039209dc7be403390ae03b46974013858e001c006803317de001c002800d137200ec0e58dc700263f046e840338066001c00281cb029100ce1638007000a003404182c70666001c002800d0076139c2388d0506de00cc1ac86eb0dd234d46748c791b6600ec0038005184608e45e0408b800e1694002403b8076022c06b800d011600ec003815f149d020e7b08bee8077001c00281cb0116040452b81490202022c0038a5714f200ec540835d0dd203ec1278e7d142100ee00381010116295c199893301fe00ec0418a8680770404045800714ae0ccc002893301fe157400c81cf00760172045c007000a072c3cd8101000e001400d83410aba0d6460886e90f9e348a01dc08b030d001e0038103007501261a8833509c206f42f2815c8077) (ReplayFast.packedGroup 6 0x452e401f8002304a00ec00116f900660008a68802b000453940118002287a006c001146500260008924800b000466c8c35166e001453480fd1b7e2e1c0c582f50a2e005c5f84005800233641888b3680030004023801c8003007c0008cd9002203ec0028311004a0024218802a801300541588341000a00441ad86f30d1200243a580b5028a050c076810f18a100260088015001a022410f8c288003007c00480050032004407d8e0b0001002600a802503960022012c0050032004407d80ff19b2003c000c015086e34c437486f318f21a2416a8000801f00a41a7827301ee3a3403a83c7041a04740544001801e0d04008801515ce24d41b98001024a028c0324019802203ec1a08015001a0d643798689003230a4213810f1e8633646104019802200541a083590de61a2407d800d0032022421884f91e8621dc56a4019802200541a083590dd231e400683350776006403381071e762b5200fc005002a0c440088072803306ec0fb8c30802b004400a8019001e33645cb86e309f204140878aab01ee01da00ac00500320044006802d002a127c00f84f900d6020454a8ad4803f01ac610893118ad00660028019002203fc01f4019802200141888b02801f0044007800506222c9421b834106b60044007800506222c9421b800d17da037c37486f318f21a2400f84f91596009460883510032302408783b3048a096200cc011001e001400c8311164a10dc07d88771e850096008800f003200141888b2509f22b2c05388cd10ee302200fc011001e001400c8311164a10dc11280fb05aa2f345654019801e00440028b7700322c9400f84f9152a2b2a00fc011001e00145bb82251ca5006600780111b7e2dda008c0050066011c188801f0022336401b8019007200ec08786b70dd231e477e81b5001a348c0124039803200e400240198032001201bc005006e029c01cc03b001a013460e4037868202ac0028311001e2c844b7896d0215006601d80368023007c02380050066127c024800d00820b3c66c801100a2006439b8165133e07ec01c83e480330d0400f8047009200141888cd904fa0d6c3748c790066003402082cf002201440878067036a014a008c341000a0c4413e835b0dd2133c02d88950022362400c81291549016e002800d17262e0427c802903b5014e0238d231709014613d8b808083012400680050066007c023800f16e62db435b873716f233640204049803e011c00283110066003c01b8aff15ee1cdc1678b05099e32f41374025800a0c4401b8c23178200945c240418dd20d04007809100222dc2019c041003e00cc0238051017a1adc3748c79021e3bf40da804900b6029c0298d2318b1016e5ca80539f720962024c005008e0c4402886b70dd231e40878efd036a003402d80a700fe014c0248bdc80b7001418883e501b208dc5544041803e00cc0288047008201ec002804706222c0401b80511626014e0d980491e7614fc1474041808201ea028c04700a6016c5ce8051000a0c440068c27173a24340d980491e7614fc169405b808e014c1a08ded11760d6400081b50dd231e473d805b121a0d041ac86eb19d234d445d81b51bda000422e80050622018c0dd88571a46033a031c00506222e4c13e823a80b70014188890d00b606cc7dc80e680b703645534053800a0c4457f82bb1699010619e8005062238241ac80010dd231e40204051989e0136012890c808f0014068803f80d6003c09b4033803e00cc01f800503960c4421a804d06820d6c3798689008e016a026c0050622003c0458b1e807f072c1a0803f009a0026004853f066a348c2708f3b02e101360028311001e00dc77c809100922c9a01fc00d000a072c188800f164200fc5f54033803e003c0028033009a0144188827d16e62bdc1a08b7106b61bac69a8d7507c9014602680050052003c03583411b7e10d422387691a7236340728863016a0d5c379868900a2014c0e98cbc80a7003c59084f904fd01465fe8e2d163d0136002800f1b0200b457b803f8012012429f4033803e00cc016800500d6003c183805104c100ce0078b7313062db2016c779000900962188032803f009466c803f00c6001400f8071009a014c1a78a93070a1d2c05a84310059014e2188cfb0dd634d46748da309f21b8c0828052809b007c038802519b200fc0318005007600344e789d11a62042c3788c2308560132038c01f004a336401f8063086e01c403c834f000a2a4c1c2874b016a00b60168cfa80f300343718877022d01c600281d1007706940bf401f804a336401f8063000a0c4401b8029069e1cdc1818a9305f20e1423e8071003e10a401b834f0076001200fc0050622007c5a44071800a0c4401b8afd00f20d041b98edd0dda1d2c3728cc680c701c40028311085201f4031808500520d3c39b830305f211f4007834110ae0d6c378872d057a2eca031c00f000a00dc014834f0e6e0c0c1a082f9164e0d6c23e806280e30014188800f16e2341c0068be900520d3c39b830305f2300c23e8f2700c7325c15e4053801a3a34559403f804a01c466c807b007e018c029843119f61bac69a8ce91b460dcc7b286e3020a3a3455c406380a602743718877155100fe66c802500e201ec0028311007e0234006806313e627c44f78c1f0216316469181c50e66071c6948dca80c7)))) (q (q (ReplayFast.packedGroup 6 0xf1c01d8233114d018601a804f01ad00ee03a80e30392089c0f1403599b200d40058043009e002408d809b020606ec0958223015200ec00f4035806a002e00480c119b2018402184cf001209ac16d804f069a003405880b5085a0dcc00580391d1a0f1c08f806780ea03dc1198d91012a3cc46bf81d880c3018466c8009016a03b41f2406199b2010c2678009069a0b3c03980b506e63992021c08b00ce010c05780670116010c08182b1037610b40768061092e014a021c1bb02060ac4021804f0012046c24b809b0082024c2168060813f041c7b28e5f1199022e045808d013e02be66c8088813f00d4033408b80ce06ec027800902360d3408182b10116026c66c80ab044606cc247801f021e001c051409b80de32ac00c408b8206013c216809b013e0c14045409f83760ac40f58f5d00a1026e01a80d6811701d4399810303d6034c4e280d8810f041c099406780ce013c004800d008602fa033c009017e019c0048cd90169019e00480c1099e0ccc027800d069a10b418280371cfa049c01c8f8306de002a027c0670012046c038804f11ce0012033c11b001200c402780ff0aaa01bc65580b4809f00c4004811b00de013c6528080809f00c4004811b00de013c05f8cad1956023401a8088809f00c4004811b041500d60f58102804710e421680a680130d34004803500ce02e40278cd9092e021c21685550046014a043c0b9011204bc0234067806a013c00280090036046c1a6812d0101013e05b803580ce002408d8035019a02342aa8086806b019c004811b069a022c05c8035085a155401180530206031c0768e8d020a013a01ac009011602e40338cd90112005c12e8035014604140838e8d008d022e26780670012046c1a6800501020b3c6d686c918f21aac1d883b7014a39ac74540678012046c1a68067019a02e40818087085a03b4011804f0e5201440828e8d01a1021e66c80aa80cf0ccc134800900620d3403380b90206022c21680ed00461ca4752805d01ee044c024808700c6140401f8c71061a12046dc88988117002419982691d4a017466c80a901ca03dc0858729008e028c080801f010f05740434067899e0ccc13480090036046c1a680df000a0f3402e80f7014a019c145815d010e111c0508123082e026c3ce8c9480cf040c1e680a50002027a027ce290185008e07480c88013008c04580af026a002424b809d008100260578135085a0dcc08d834d01ae133c005804101ee017418e8e8b041a040c082842d06e6002c020807501ae045c0048125079a042416d82cf01da40542ea8e650dee1bec380809118f21b34344804f023a019c32d82490282328464d81950326228209ac42d1d8a34e4072809d01ee01446c281030baa116445740af8212046c06f80af0021022e0458cd90031022e084806b0ef2042c0254025813a2a540284023869a009409b808f026a3b1469c813b152a0234072808b00a6133c0118102826f3a94012c109004a01fc04780af80d6012e0ce8a95015d009608d834d1caa00440198cd90666145c00c810301ca03dc02083b7020e08fc080804b004a040c08b8009024a042405b815d01ae021c1298090801703a4083800b1ec904d672a87790111046e09a811b0622063a09ac521023504b66d6894f0d91046e0968005026a0c446df811b01ae239c060411b825a001408d8143082e0dcc1678136828701cc4738090826f133c09b83168237384c0968005026a0c440a188e701ae040c096800511ce0b3c188834d1f9e0ec41db811b0081050e0a18dbf0181050e0968005026a0d3416784cf028636b436486ab076e3e2407e8f510071050e1888dbf001904d60a1812d000a0c446ea808f011a36cc3338ce90269050e6df8dd5017d008e011809e815b03dc05640078aae001a007c557001d000e10c80028027155c009413b80d624c2079c0f3046904de2ea8102826b13d4081412f802e04ba099c10f009104be0838034825706cc68b86991fd9049e00e8039020306c47a740ff8036225c6d940dd82da254c0b740af9a5203740e081bf045500160028cd901fe040402d812705da36fc05a8311003236cc333866d0cd21b2c396865f031e369c0558089015e143415280170b620b7c170812b1be1049e02d801f01fa36fc05a831100321d1c33386690d96197c36c8f170a2e02240938abe8257116c22f837117b5049e00b8b628003000409d412580022482090c001124504660008c48822f0004493411380022522086c00113c1042e00089d88207000408c41018002275a07fc00113a903e60008b3e81e300044f240e78002279a06fc00112c503660008c4481af000453740d38002305a068c001187d033e0008c4a819b000459e40c180022e3205fc00116dd02f60008b8e816b00045c340b18002263a055c001186d02a60008c34814f000461d40a3800230ca050c001167102460008a6a811f0004528408d80022fda045c00117cd02260008bf0810b00045f9408180022c7203fc001137901f60008bf880f700046204079800229c203bc001187101ce0008b8880e3000457d406380022b7202dc001166d014e0008ac280a3000456f404d80022b82024c00115b5011e0008ad880830004504403f80022b4201cc001154500de0008b8a80670004536402d800230f2015c001167500a60008c18804b) (q (ReplayFast.packedGroup 5 0x34c08383b705aa0d1c11f401d82060b5c0d983330166048c2238243009100461588047003e041c42a86690cd61b6469b82211ecd003e73e800b99b200240e5800b00de003c08180010562004400e808d0aaa035a00ec10303661754270900d10cd004604480470032041c05c8f290d0e04f2007c0090396002c037895a80173364004800f00160044012801d0206000415881b3004610b401a85d5085a014c1b99015115e1bfc22c81a50d7608140ba4023820606cc15880010396008a012c00903960044005800f19b200740818001056206cc0128023808e041c01180550165008e45182a311350046005800f19b200240e581030022127c39b801d00460b24299803701c2009a01bc42d006a038401f40118022040c072800f19b200240e5801d0366008c1518025008e041c4294025885a1754012803583221be416a402580a601140314023820600740d982b110bd00760558035011900460058353001e336400481cb00b20c74008801d082217fc2fd8c73004621e4427885b019604c4424887d018a0b2a00ec011089a040c00082b110962134083863d008e01442ea88508023072c081800105460ac4426400b801e336400480870246111c005801101ca040c45982b303661a04068874500a1004666c800b001e021c223812300022272007ccd9001200441a983c701ee036c106800f003a11346848066803b0f1c07b820d06a614cc0dc831f1de6019a007c00f060e0f1c07b820d00ea072c08182b11b220b0c46588ab036603b4055401199b2035407b8075015a044401e81288017108c21680a28013336400580b50012002c00880c1085a040c07685d5115e116422e8179006d0046004800b0aaa0032005c00500220024084800b003a01ac00280e70095007600e8024806b0274028401d86e610b408190150df61b34124809d034e2a54031400b801635dc0028076801700142aa800a8013002405a8009000a02f405f803500e6010c00985a30039010e037800d05ce36f201ac333000a02cc05e4009806a001472a8008806b35dc002807d00f201dc21680b9000a39f409f804c804f02a439b801e802335dc03b400b9aee01e2004cd7700f9001600580050236002c027801100121404013811b0016037c2d6804f002200d4004834d0a0203340218081059e040c7e783b707660294050803b81ee00ec1004043819a0f3408181dd09ea175438e8e7d014a00041db834504960c0414540358016002408d80708017002c656800902361404013806e8017336401a80ab006a002c02182db0012046c2168373013e018402880f701b603ec07b810d037614040a980ed01a2) (ReplayFast.packedGroup 4 0x138469181af038e07146cb85510a92156423d813901b9003e66c80090062006c00080f51aee0874007834b00ba348c18e81b5038e071408a80650cce1b2c008807f1b2500466498dad0151003e042802d017601ca004c009001b3754000400b86220002004c00119b20c4404880190012105c6bb80070006005422285cd020617b40414009811e024400c803306e609243678c8f04da040a003c31100190006002800101f2001c10d8001010200046bb807109c2336402d8219019a0024037805701ee040c80681dd10d5002627081ad036a000466c805b06e6001c39b81a5051605bc22c8c86800f35dc004820b000208640668cd900b635dc038800900260a2c27081ad004206d422c8c7d0cce33a4003400980020864066802b1aee01c466c805b0102092422e86d10e4a001e7ec810280033364000800b002200140268077003e01e2000c0091d8a336400e800b0022001402680770002040c00780bd020e10b41db82d5000e08fc1a38028803f02e4216813e803b002c0088cd9000a013403e809d00ed003e002804d00f6040c00780bc8023125c004400b84320026002800b01e2039c08c80090396040c66c8077085a0b5c03d803b006a0132007c107005d002e00481cb0016082c0058cd90012003c081800100260044216801d00a2))) (q (q (ReplayFast.packedGroup 3 0x6cc1b984e11a4606bc8068d971942234a00cc3b701d63b5a007c00101fa05a47c4810b09c2348c0d781c7038a003c6cb401580be02642fe814b02cd001e00380090002042404c8f891b7e00e405f80b5076e36b41b986cf0206323c76d4013866602ca003c001000e0c4409080090132006408181b30baa3e2407e8041002303ac270900d1149001e0008d77000d00260008dd519b2002400084e101fa05a469181af038e07146cb8551001f328404b4009801e00246bb80030206336400885ed0842111400080f5006223f4184816901ea0174077831d11b203cc0d980b08023173c2ea80a6801f0024018800f1aee) (ReplayFast.packedGroup 2 0x35c0608dad002e197436486d301b21b543318cf90206000c7c48051076e03ac00c8ed10b8a174420a83a1019e3c5c2fd853301a6192c246814f0881000e046837301a2000c1d98417019e174437e40099b760002003c0090026002400080071f1203f408181b3002a003c2ea801b0022014a00dc1030baa)) (q (ReplayFast.packedGroup 1 0x2c0018001000a01dc03c83731b5a1b3c64781030baa09b400c807b1f120132003cdbf0001000e10c800d000e33640558001011a0dcc004806900da) (ReplayFast.packedGroup 0 0x2002c003818e80030034001800500fa000c002811919b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23695 : (runProg 6 (evenMask 217) (s23695,get4 s23695 0) p23695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h6 h7 h8 h36 h38 h44 h56 h70 h71 h74 h82 h85 h94 h104 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u10 := (R u74 Z459 74)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u86 := (R u85 (R u82 (R u70 Z1127 70) 82) 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s23695 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4564 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6767,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2411,Z7756,Z2411,Z2411⟩,Z3258⟩,⟨⟨(R u74 Z489 74),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1525,Z6875,Z1525,Z1525⟩,Z2600,Z3469⟩,⟨⟨(R u70 Z712 70),(R Z5819 u56 56),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1848,Z7430,Z1848,Z1848⟩,Z2806,Z3749⟩,⟨⟨(R u91 Z971 91),(R Z6450 u94 94),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u74 Z2163 74),Z7655,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z2978 121),Z4092⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4648,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z1387 91),Z6787,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2441 44),Z7784,(R u44 Z2441 44),(R u44 Z2441 44)⟩,(R Z3290 u56 56)⟩,⟨⟨(R u91 Z541 91),Z5086,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1590 91),Z7334,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2649,Z3564⟩,⟨⟨(R Z771 u71 71),(R Z5997 u104 104),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u101 Z1894 101),Z7448,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2852,Z3813⟩,⟨⟨(R u82 Z1029 82),Z6490,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u44 Z2230 44),Z7680,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3100,(R Z4240 u56 56)⟩⟩,⟨⟨⟨Z176,Z4724,Z176,Z176⟩,⟨(R u27 Z1404 27),(R Z6830 u94 94),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2471,(R Z7810 u104 104),Z2471,Z2471⟩,Z3308⟩,⟨⟨(R u74 Z602 74),(R Z5294 u56 56),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1652,Z7353,Z1652,Z1652⟩,Z2687,Z3615⟩,⟨⟨(R Z801 u8 8),(R Z6250 u94 94),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u37 (R u7 Z1962 7) 37),(R Z7467 u104 104),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,(R Z2909 u104 104),Z3862⟩,⟨⟨(R u85 Z1176 85),Z6557,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z2311 101),(R Z7703 u94 94),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3150 121),Z4396⟩⟩,⟨⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R (R Z4803 u8 8) u36 36) u86 86),(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R Z1496 u94 94),Z6851,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2563 u18 18),Z7843,(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3355⟩,⟨⟨(R Z669 u69 69),Z5529,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7375 u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u101 (R u85 Z2742 85) 101),Z3663⟩,⟨⟨Z821,(R Z6318 u104 104),Z821,Z821⟩,⟨(R u57 Z2067 57),(R Z7634 u94 94),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2944 121),(R Z4000 u8 8)⟩,⟨⟨Z1235,(R Z6620 u104 104),Z1235,Z1235⟩,⟨Z2369,(R Z7730 u94 94),Z2369,Z2369⟩,Z3192,Z4504⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4580 u36 36),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z6771 u104 104),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨Z2418,Z7760,Z2418,Z2418⟩,Z3263⟩,⟨⟨(R u74 Z498 74),(R Z4886 u8 8),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1559 27),Z7295,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2621,Z3475⟩,⟨⟨Z728,(R Z5849 u56 56),Z728,Z728⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7434 u94 94),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R Z2827 u56 56),Z3757⟩,⟨⟨Z989,Z6459,Z989,Z989⟩,⟨(R u44 Z2175 44),(R Z7662 u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2982 121),Z4116⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4660 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1392 91),Z6791,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2446 44),Z7788,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3295⟩,⟨⟨(R u91 Z550 91),Z5127,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1597 91),Z7339,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R (R Z2670 u36 36) u56 56),Z3574⟩,⟨⟨(R Z775 u71 71),Z6005,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u101 Z1899 101),Z7452,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2856,Z3818⟩,⟨⟨Z1040,(R Z6510 u94 94),Z1040,Z1040⟩,⟨(R u44 Z2239 44),(R Z7688 u94 94),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3105,(R Z4276 u36 36)⟩⟩,⟨⟨⟨Z187,(R Z4744 u8 8),Z187,Z187⟩,⟨(R u91 Z1424 91),(R Z6836 u94 94),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2485 u104 104),(R Z7815 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3312⟩,⟨⟨Z618,(R Z5447 u86 86),Z618,Z618⟩,⟨(R Z1656 u94 94),Z7358,(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2692,Z3632⟩,⟨⟨Z807,(R Z6264 u104 104),Z807,Z807⟩,⟨(R u37 Z1972 37),Z7477,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2931 121),Z3874⟩,⟨⟨(R Z1199 u71 71),Z6561,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u101 Z2320 101),(R (R Z7708 u94 94) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3166,Z4416⟩⟩,⟨⟨⟨(R u70 Z390 70),(R Z4827 u8 8),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1505,(R Z6857 u104 104),Z1505,Z1505⟩,(R u82 Z2577 82),Z3385⟩,⟨⟨Z675,Z5601,Z675,Z675⟩,⟨(R Z1761 u66 66),Z7386,(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2758,Z3689⟩,⟨⟨Z828,Z6327,Z828,Z828⟩,⟨(R u121 Z2100 121),(R Z7640 u94 94),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2950 57),(R Z4023 u8 8)⟩,⟨⟨Z1245,(R Z6626 u104 104),Z1245,Z1245⟩,⟨Z2379,Z7735,Z2379,Z2379⟩,(R Z3206 u94 94),Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4596,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z1377 27),Z6776,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2432,Z7766,Z2432,Z2432⟩,Z3268⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4980,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u27 Z1566 27),(R Z7299 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2632,Z3515⟩,⟨⟨(R u7 Z739 7),Z5970,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u37 Z1879 37),(R Z7439 u94 94),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2834,Z3780⟩,⟨⟨(R Z1013 u18 18),Z6470,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R Z2219 u108 108),(R Z7666 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 (R u27 Z3015 27) 57),Z4180⟩⟩,⟨⟨⟨Z141,(R Z4680 u56 56),Z141,Z141⟩,⟨(R u27 Z1396 27),Z6820,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2450,Z7794,Z2450,Z2450⟩,Z3300⟩,⟨⟨(R u91 Z558 91),(R (R Z5153 u36 36) u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1620,(R Z7343 u94 94),Z1620,Z1620⟩,Z2677,Z3591⟩,⟨⟨Z780,Z6018,Z780,Z780⟩,⟨(R u101 Z1937 101),Z7458,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2889,Z3833⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z6523 u94 94),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z2276,(R Z7694 u94 94),Z2276,Z2276⟩,(R u57 Z3117 57),Z4308⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4766 u8 8),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u91 Z1428 91),(R Z6840 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u57 Z2499 57),Z7834,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3317⟩,⟨⟨(R Z642 u5 5),(R (R (R Z5469 u36 36) u56 56) u86 86),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7362 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u37 Z2708 37),Z3639⟩,⟨⟨Z812,Z6284,Z812,Z812⟩,⟨(R u101 Z1996 101),Z7481,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2935 121),Z3882⟩,⟨⟨Z1206,Z6579,Z1206,Z1206⟩,⟨Z2348,(R Z7718 u94 94),Z2348,Z2348⟩,Z3174,Z4448⟩⟩,⟨⟨⟨Z406,(R (R Z4834 u8 8) u56 56),Z406,Z406⟩,⟨Z1511,(R Z6861 u104 104),Z1511,Z1511⟩,(R u82 Z2583 82),Z3441⟩,⟨⟨(R Z694 u10 10),(R Z5665 u36 36),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1788 u36 36),Z7393,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2774 u38 38) u56 56),Z3694⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z6332,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨(R u44 Z2119 44),Z7646,(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u57 Z2954 57),(R (R Z4036 u8 8) u56 56)⟩,⟨⟨(R Z1249 u86 86),Z6659,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2388,(R Z7742 u104 104),Z2388,Z2388⟩,(R Z3210 u94 94),Z4536⟩⟩⟩,⟨⟨⟨⟨Z88,Z4624,Z88,Z88⟩,⟨(R u91 Z1381 91),(R Z6782 u94 94),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2437,(R Z7774 u104 104),Z2437,Z2437⟩,Z3276⟩,⟨⟨Z512,(R Z5016 u36 36),Z512,Z512⟩,⟨(R u91 Z1580 91),Z7304,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2644,Z3546⟩,⟨⟨Z754,Z5991,Z754,Z754⟩,⟨(R u101 Z1889 101),(R Z7443 u94 94),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2841,Z3792⟩,⟨⟨(R u82 Z1019 82),Z6482,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u44 Z2224 44),Z7676,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4216 u36 36)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4704,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u27 Z1400 27),Z6826,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2454 44),(R Z7806 u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3304⟩,⟨⟨(R u44 Z583 44),(R Z5237 u36 36),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1627,(R Z7349 u94 94),Z1627,Z1627⟩,Z2681,Z3602⟩,⟨⟨Z793,Z6234,Z793,Z793⟩,⟨Z1958,(R Z7463 u104 104),Z1958,Z1958⟩,Z2898,Z3858⟩,⟨⟨Z1155,Z6533,Z1155,Z1155⟩,⟨(R u37 Z2291 37),(R Z7699 u94 94),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3137 121),(R (R Z4355 u56 56) u86 86)⟩⟩,⟨⟨⟨(R u70 (R (R Z295 u66 66) u69 69) 70),(R Z4776 u8 8),(R u70 (R (R Z295 u66 66) u69 69) 70),(R u70 (R (R Z295 u66 66) u69 69) 70)⟩,⟨(R Z1469 u21 21),Z6846,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2541,Z7838,Z2541,Z2541⟩,Z3341⟩,⟨⟨Z656,(R Z5492 u86 86),Z656,Z656⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7371 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u101 Z2734 101),Z3645⟩,⟨⟨Z817,(R Z6308 u94 94),Z817,Z817⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z7485,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2939 121),(R Z3976 u8 8)⟩,⟨⟨(R (R Z1226 u8 8) u56 56),(R Z6608 u104 104),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2354 u38 38),(R Z7725 u94 94),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3180,Z4468⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z4842 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1518,Z6871,Z1518,Z1518⟩,(R u82 Z2587 82),Z3454⟩,⟨⟨(R u74 Z704 74),(R (R Z5764 u36 36) u56 56),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1814,Z7425,Z1814,Z1814⟩,Z2784,Z3743⟩,⟨⟨(R u27 Z941 27),Z6338,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u74 Z2152 74),Z7650,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 Z2974 121),Z4072⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z6701,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2401,(R Z7746 u104 104),Z2401,Z2401⟩,Z3234,Z4548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4568 u36 36),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6768 u94 94),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2414,Z7757,Z2414,Z2414⟩,Z3259⟩,⟨⟨(R u74 Z491 74),(R (R Z4865 u8 8) u36 36),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1526,Z6876,Z1526,Z1526⟩,Z2604,Z3470⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z5829,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨Z1854,Z7431,Z1854,Z1854⟩,Z2819,Z3750⟩,⟨⟨(R u91 Z979 91),Z6454,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z2164 u108 108),Z7657,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2979 121),Z4096⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4652,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z1388 91),Z6788,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2442 44),Z7785,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3291⟩,⟨⟨(R u91 Z544 91),(R Z5091 u86 86),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1591 91),(R Z7335 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2651,Z3566⟩,⟨⟨(R Z772 u71 71),(R Z5998 u104 104),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u101 Z1895 101),Z7449,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2853,Z3814⟩,⟨⟨(R u82 Z1030 82),(R Z6497 u94 94),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u44 Z2233 44),Z7681,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R Z3101 u108 108),Z4244⟩⟩,⟨⟨⟨Z177,Z4728,Z177,Z177⟩,⟨(R u91 Z1421 91),(R (R Z6831 u94 94) u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2477,(R Z7811 u104 104),Z2477,Z2477⟩,Z3309⟩,⟨⟨(R u74 Z603 74),(R (R Z5378 u36 36) u56 56),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R Z1653 u94 94),(R Z7354 u104 104),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2688,Z3616⟩,⟨⟨(R Z802 u8 8),(R Z6252 u94 94),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u37 Z1969 37),Z7474,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z2911 u104 104),Z3864⟩,⟨⟨(R u85 Z1178 85),Z6558,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z2313 101),(R Z7704 u94 94),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3155,Z4400⟩⟩,⟨⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R Z4806 u8 8) u86 86),(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨Z1501,Z6853,Z1501,Z1501⟩,⟨(R u82 Z2571 82),Z7844,(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3359⟩,⟨⟨(R Z670 u69 69),(R Z5568 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1737 u38 38),Z7383,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u101 (R u85 Z2745 85) 101),Z3665⟩,⟨⟨Z822,(R Z6320 u104 104),Z822,Z822⟩,⟨(R u57 Z2070 57),(R (R Z7635 u94 94) u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2945 121),(R Z4004 u8 8)⟩,⟨⟨Z1236,(R Z6621 u104 104),Z1236,Z1236⟩,⟨Z2371,(R Z7731 u94 94),Z2371,Z2371⟩,Z3195,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4584 u36 36),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 (R u74 Z1347 74) 82),Z6773,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨Z2427,Z7761,Z2427,Z2427⟩,Z3264⟩,⟨⟨(R u74 Z501 74),(R (R Z4890 u8 8) u56 56),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1560 27),(R Z7296 u94 94),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2623,Z3508⟩,⟨⟨(R u7 Z729 7),Z5965,(R u7 Z729 7),(R u7 Z729 7)⟩,⟨(R Z1867 u104 104),(R Z7435 u94 94),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R Z2829 u56 56),Z3763⟩,⟨⟨Z1008,(R Z6461 u104 104),Z1008,Z1008⟩,⟨Z2207,(R Z7663 u104 104),Z2207,Z2207⟩,(R u57 (R u27 Z3003 27) 57),Z4148⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4664,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1393 91),Z6792,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2447 44),Z7789,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3297⟩,⟨⟨(R u91 Z554 91),(R Z5138 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1598 91),Z7340,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R Z2673 u36 36) u56 56),Z3575⟩,⟨⟨(R Z776 u71 71),Z6006,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u101 Z1901 101),(R Z7453 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2857,Z3823⟩,⟨⟨(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R Z6520 u94 94),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86)⟩,⟨(R u44 Z2242 44),(R (R Z7689 u94 94) u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 Z3106 57),Z4292⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4751 u8 8),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u91 Z1425 91),(R Z6837 u94 94),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7816 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3314⟩,⟨⟨Z621,(R (R Z5454 u36 36) u86 86),Z621,Z621⟩,⟨Z1657,Z7359,Z1657,Z1657⟩,Z2693,Z3633⟩,⟨⟨Z808,Z6270,Z808,Z808⟩,⟨(R u37 (R u7 Z1973 7) 37),Z7478,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,(R u121 Z2932 121),Z3875⟩,⟨⟨Z1201,(R Z6570 u104 104),Z1201,Z1201⟩,⟨(R u101 Z2322 101),(R (R Z7709 u94 94) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3170,Z4428⟩⟩,⟨⟨⟨(R u70 Z391 70),(R (R Z4828 u8 8) u36 36),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1506,(R Z6858 u104 104),Z1506,Z1506⟩,Z2579,Z3386⟩,⟨⟨Z681,(R Z5608 u36 36),Z681,Z681⟩,⟨(R Z1763 u66 66),Z7388,(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2760,Z3690⟩,⟨⟨(R u82 Z924 82),Z6328,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u121 Z2106 121),(R Z7642 u94 94),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2951 57),(R Z4024 u8 8)⟩,⟨⟨Z1246,(R Z6628 u104 104),Z1246,Z1246⟩,⟨Z2380,Z7736,Z2380,Z2380⟩,(R Z3207 u94 94),Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4608 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1378 91),Z6777,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2434,(R Z7770 u104 104),Z2434,Z2434⟩,Z3270⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4982,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u27 Z1570 27),Z7301,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2639,Z3538⟩,⟨⟨Z747,Z5972,Z747,Z747⟩,⟨(R u37 Z1880 37),(R Z7440 u94 94),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2837,Z3784⟩,⟨⟨Z1014,Z6474,Z1014,Z1014⟩,⟨(R Z2220 u108 108),Z7673,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 (R u91 Z3029 91) 121),Z4184⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4688,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z1397 27),(R Z6821 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2451,(R Z7803 u104 104),Z2451,Z2451⟩,Z3301⟩,⟨⟨Z560,(R Z5215 u86 86),Z560,Z560⟩,⟨Z1621,(R Z7344 u94 94),Z1621,Z1621⟩,Z2678,Z3593⟩,⟨⟨Z783,Z6020,Z783,Z783⟩,⟨(R u101 (R u70 Z1938 70) 101),Z7459,(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,Z2890,Z3835⟩,⟨⟨Z1110,(R Z6524 u94 94),Z1110,Z1110⟩,⟨(R u37 Z2278 37),(R Z7695 u94 94),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z3118 57),(R Z4328 u86 86)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z4769 u8 8) u86 86),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u91 Z1429 91),Z6842,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2516 121),Z7835,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3326⟩,⟨⟨(R Z643 u5 5),(R Z5479 u86 86),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7364,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u37 Z2714 37),Z3641⟩,⟨⟨Z813,Z6285,Z813,Z813⟩,⟨(R u101 Z1998 101),Z7482,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2936 121),Z3883⟩,⟨⟨Z1212,Z6600,Z1212,Z1212⟩,⟨(R Z2350 u38 38),(R Z7720 u94 94),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3175,(R Z4456 u56 56)⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4835 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1513,(R Z6862 u104 104),Z1513,Z1513⟩,Z2584,Z3443⟩,⟨⟨(R u74 Z698 74),Z5673,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1800,Z7395,Z1800,Z1800⟩,(R (R Z2776 u38 38) u56 56),Z3696⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u86 86),Z6333,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u86 86),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u86 86)⟩,⟨(R u44 Z2128 44),Z7647,(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u57 Z2955 57),(R Z4040 u8 8)⟩,⟨⟨(R Z1250 u86 86),Z6660,(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨Z2389,(R Z7743 u104 104),Z2389,Z2389⟩,Z3211,(R Z4539 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4636 u56 56),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z1383 91),Z6783,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2438,(R Z7775 u104 104),Z2438,Z2438⟩,Z3277⟩,⟨⟨(R u27 Z518 27),(R Z5058 u86 86),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1584 91),Z7305,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2645,Z3550⟩,⟨⟨Z760,Z5992,Z760,Z760⟩,⟨(R u101 Z1890 101),Z7444,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2842,Z3799⟩,⟨⟨(R u82 Z1026 82),Z6484,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u44 Z2226 44),Z7677,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3052,Z4224⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4712 u56 56),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u27 Z1401 27),Z6827,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2455,(R Z7807 u104 104),Z2455,Z2455⟩,Z3305⟩,⟨⟨(R u44 Z585 44),(R Z5269 u36 36),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1628,(R Z7350 u94 94),Z1628,Z1628⟩,Z2684,Z3603⟩,⟨⟨Z796,Z6235,Z796,Z796⟩,⟨(R u37 Z1959 37),(R Z7464 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2900,Z3859⟩,⟨⟨(R u7 Z1158 7),(R Z6538 u104 104),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u101 Z2304 101),(R Z7700 u94 94),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3138 121),(R Z4360 u86 86)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z296 u66 66) u69 69) 70) u86 86),(R Z4777 u8 8),(R (R u70 (R (R Z296 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z296 u66 66) u69 69) 70) u86 86)⟩,⟨Z1470,Z6847,Z1470,Z1470⟩,⟨Z2547,Z7839,Z2547,Z2547⟩,Z3351⟩,⟨⟨(R Z665 u69 69),(R (R Z5495 u56 56) u86 86),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1712,(R Z7372 u104 104),Z1712,Z1712⟩,(R u101 (R u85 Z2736 85) 101),Z3647⟩,⟨⟨Z818,Z6310,Z818,Z818⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7486,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2940 121),(R Z3980 u8 8)⟩,⟨⟨(R (R Z1227 u8 8) u56 56),(R Z6610 u104 104),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2355 u38 38),(R Z7726 u94 94),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3181,Z4472⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R Z4849 u8 8) u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1520,Z6872,Z1520,Z1520⟩,Z2588,Z3456⟩,⟨⟨(R u70 Z706 70),(R (R Z5770 u36 36) u56 56),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1815,(R Z7426 u104 104),Z1815,Z1815⟩,(R Z2802 u86 86),Z3745⟩,⟨⟨(R u27 Z945 27),Z6340,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2160,Z7651,Z2160,Z2160⟩,(R u121 Z2975 121),Z4080⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),Z6702,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2403,(R Z7747 u104 104),Z2403,Z2403⟩,Z3245,Z4552⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4572 u36 36),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1307,Z6769,Z1307,Z1307⟩,⟨Z2415,Z7758,Z2415,Z2415⟩,Z3260⟩,⟨⟨(R u74 Z492 74),(R Z4874 u8 8),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u27 Z1554 27),Z6877,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2616,Z3471⟩,⟨⟨Z724,(R Z5847 u56 56),Z724,Z724⟩,⟨Z1860,Z7432,Z1860,Z1860⟩,Z2821,Z3754⟩,⟨⟨(R u91 Z980 91),Z6457,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2170,Z7658,Z2170,Z2170⟩,(R u121 Z2980 121),(R Z4108 u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4656,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1389 91),Z6789,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2443,Z7786,Z2443,Z2443⟩,Z3292⟩,⟨⟨(R u91 Z546 91),(R Z5100 u86 86),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1592 91),Z7337,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2656,Z3568⟩,⟨⟨Z773,(R Z5999 u104 104),Z773,Z773⟩,⟨(R u101 Z1896 101),Z7450,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2854,Z3816⟩,⟨⟨(R u82 Z1031 82),(R (R Z6502 u94 94) u104 104),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u44 Z2235 44),Z7682,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R Z3102 u108 108),Z4252⟩⟩,⟨⟨⟨Z185,Z4732,Z185,Z185⟩,⟨(R u91 Z1422 91),(R Z6833 u94 94),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7812 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3310⟩,⟨⟨(R u74 Z605 74),(R Z5399 u56 56),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1654 u94 94),Z7356,(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2690,Z3619⟩,⟨⟨(R Z803 u8 8),Z6254,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u37 Z1970 37),Z7475,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2929 57),Z3866⟩,⟨⟨(R u85 Z1187 85),Z6559,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z2316 101),(R (R Z7706 u94 94) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3158,(R Z4408 u56 56)⟩⟩,⟨⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R (R Z4809 u8 8) u56 56) u86 86),(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨Z1502,Z6854,Z1502,Z1502⟩,⟨Z2573,Z7846,Z2573,Z2573⟩,Z3382⟩,⟨⟨Z671,Z5591,Z671,Z671⟩,⟨Z1752,Z7384,Z1752,Z1752⟩,(R u101 (R u85 Z2746 85) 101),Z3666⟩,⟨⟨Z823,Z6325,Z823,Z823⟩,⟨(R u121 Z2093 121),(R Z7637 u94 94),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2947 57),(R Z4008 u8 8)⟩,⟨⟨Z1237,(R Z6622 u104 104),Z1237,Z1237⟩,⟨Z2377,(R Z7732 u94 94),Z2377,Z2377⟩,Z3196,Z4512⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4588 u36 36),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u82 Z1348 82),Z6774,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2429,Z7764,Z2429,Z2429⟩,Z3265⟩,⟨⟨(R u74 Z504 74),(R (R Z4899 u8 8) u56 56),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1564 27),Z7297,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2626,Z3509⟩,⟨⟨(R u7 Z732 7),Z5966,(R u7 Z732 7),(R u7 Z732 7)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z7436 u94 94) u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R Z2830 u56 56),Z3775⟩,⟨⟨Z1009,(R Z6463 u104 104),Z1009,Z1009⟩,⟨Z2214,(R Z7664 u104 104),Z2214,Z2214⟩,(R u57 (R u27 Z3012 27) 57),(R Z4152 u36 36)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4668,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1394,(R Z6818 u94 94),Z1394,Z1394⟩,⟨(R u44 Z2448 44),Z7791,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3298⟩,⟨⟨(R u91 Z555 91),Z5146,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1606,Z7341,Z1606,Z1606⟩,Z2674,Z3577⟩,⟨⟨Z777,Z6008,Z777,Z777⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7455,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2858,Z3824⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R Z6521 u94 94),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z7691 u94 94),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R u57 Z3110 57),(R Z4300 u56 56)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4757 u8 8),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u91 Z1426 91),(R Z6838 u94 94),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7817 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3315⟩,⟨⟨Z622,(R Z5457 u86 86),Z622,Z622⟩,⟨(R Z1658 u94 94),Z7360,(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2700,Z3635⟩,⟨⟨Z810,Z6272,Z810,Z810⟩,⟨(R u37 (R u7 Z1974 7) 37),Z7479,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,(R u121 Z2933 121),Z3880⟩,⟨⟨Z1202,(R Z6572 u104 104),Z1202,Z1202⟩,⟨Z2329,(R (R Z7710 u94 94) u104 104),Z2329,Z2329⟩,Z3172,(R Z4432 u36 36)⟩⟩,⟨⟨⟨(R u70 Z393 70),(R Z4829 u8 8),(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1507,(R Z6859 u104 104),Z1507,Z1507⟩,(R u82 Z2580 82),Z3388⟩,⟨⟨Z687,(R Z5610 u36 36),Z687,Z687⟩,⟨Z1765,Z7389,Z1765,Z1765⟩,Z2762,Z3691⟩,⟨⟨(R (R u82 (R (R Z930 u66 66) u81 81) 82) u86 86),Z6329,(R (R u82 (R (R Z930 u66 66) u81 81) 82) u86 86),(R (R u82 (R (R Z930 u66 66) u81 81) 82) u86 86)⟩,⟨Z2112,Z7643,Z2112,Z2112⟩,(R u57 Z2952 57),(R Z4032 u8 8)⟩,⟨⟨Z1247,Z6654,Z1247,Z1247⟩,⟨Z2381,Z7738,Z2381,Z2381⟩,(R Z3208 u94 94),Z4528⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z4612,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R u91 Z1379 91),Z6778,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2435,(R Z7771 u104 104),Z2435,Z2435⟩,Z3271⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4991,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u27 Z1571 27),Z7302,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2641,Z3539⟩,⟨⟨Z751,Z5982,Z751,Z751⟩,⟨(R u37 Z1885 37),(R Z7441 u94 94),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2839,Z3786⟩,⟨⟨(R u82 Z1016 82),Z6476,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z2221 u108 108),Z7674,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 (R u91 Z3038 91) 121),Z4204⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4696 u56 56),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u27 Z1398 27),Z6823,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2452 44),(R Z7804 u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3302⟩,⟨⟨Z565,(R (R Z5218 u56 56) u86 86),Z565,Z565⟩,⟨Z1622,(R (R Z7345 u94 94) u104 104),Z1622,Z1622⟩,Z2679,Z3595⟩,⟨⟨Z784,Z6021,Z784,Z784⟩,⟨(R u101 (R u70 Z1940 70) 101),Z7460,(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,Z2892,Z3837⟩,⟨⟨Z1148,(R Z6525 u94 94),Z1148,Z1148⟩,⟨(R u37 Z2281 37),(R Z7696 u94 94),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z3132 121),(R (R Z4332 u36 36) u86 86)⟩⟩,⟨⟨⟨(R u70 Z288 70),(R Z4771 u8 8),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u91 Z1430 91),Z6843,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2519 121),Z7836,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3327⟩,⟨⟨(R Z644 u5 5),(R (R Z5484 u56 56) u86 86),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7367,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u101 Z2729 101),Z3642⟩,⟨⟨Z815,Z6302,Z815,Z815⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z7483,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u121 Z2937 121),Z3886⟩,⟨⟨(R (R Z1224 u8 8) u56 56),(R Z6605 u104 104),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2351 u38 38),(R Z7722 u94 94),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3178,Z4460⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4836 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1515,Z6869,Z1515,Z1515⟩,(R u82 Z2585 82),Z3446⟩,⟨⟨(R u70 Z699 70),Z5687,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨Z1812,(R Z7423 u94 94),Z1812,Z1812⟩,(R (R Z2777 u38 38) u56 56),Z3727⟩,⟨⟨(R (R u82 (R Z935 u66 66) 82) u86 86),Z6335,(R (R u82 (R Z935 u66 66) 82) u86 86),(R (R u82 (R Z935 u66 66) 82) u86 86)⟩,⟨Z2148,Z7648,Z2148,Z2148⟩,(R u57 Z2956 57),(R Z4044 u8 8)⟩,⟨⟨(R Z1253 u86 86),Z6662,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨Z2392,(R Z7744 u104 104),Z2392,Z2392⟩,Z3219,(R Z4540 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4640,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1384 91),Z6784,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2439,Z7782,Z2439,Z2439⟩,Z3280⟩,⟨⟨(R u27 Z522 27),Z5066,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1585 91),(R Z7332 u94 94),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2646,Z3551⟩,⟨⟨Z763,Z5993,Z763,Z763⟩,⟨(R u101 Z1891 101),(R Z7445 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2847,Z3810⟩,⟨⟨(R u82 Z1027 82),Z6485,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u44 Z2227 44),Z7678,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3074,Z4227⟩⟩,⟨⟨⟨Z172,(R Z4716 u56 56),Z172,Z172⟩,⟨(R u27 Z1402 27),Z6828,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2464,(R Z7808 u104 104),Z2464,Z2464⟩,Z3306⟩,⟨⟨(R u74 Z592 74),(R Z5270 u36 36),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1629,(R Z7351 u94 94),Z1629,Z1629⟩,Z2685,Z3613⟩,⟨⟨(R Z798 u8 8),Z6236,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u37 Z1960 37),(R Z7465 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2903,Z3860⟩,⟨⟨(R Z1170 u21 21),(R Z6540 u104 104),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z2307 101),(R Z7701 u94 94),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3144 121),Z4380⟩⟩,⟨⟨⟨(R (R u70 (R (R Z298 u66 66) u69 69) 70) u86 86),(R Z4782 u8 8),(R (R u70 (R (R Z298 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z298 u66 66) u69 69) 70) u86 86)⟩,⟨(R u85 Z1487 85),(R Z6848 u104 104),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2553,Z7840,Z2553,Z2553⟩,Z3352⟩,⟨⟨(R Z666 u69 69),(R (R Z5504 u56 56) u86 86),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z7373 u104 104),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u101 Z2738 101),Z3651⟩,⟨⟨Z819,Z6313,Z819,Z819⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z7488,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,(R u121 Z2941 121),(R Z3984 u8 8)⟩,⟨⟨Z1233,(R Z6612 u104 104),Z1233,Z1233⟩,⟨Z2367,(R Z7728 u94 94),Z2367,Z2367⟩,Z3186,(R Z4476 u36 36)⟩⟩,⟨⟨⟨(R u74 Z486 74),(R Z4852 u8 8),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1522,Z6873,Z1522,Z1522⟩,Z2594,Z3463⟩,⟨⟨(R u74 (R u70 Z708 70) 74),(R Z5772 u36 36),(R u74 (R u70 Z708 70) 74),(R u74 (R u70 Z708 70) 74)⟩,⟨Z1817,Z7428,Z1817,Z1817⟩,(R Z2803 u86 86),Z3746⟩,⟨⟨(R u27 Z954 27),Z6341,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u74 Z2161 74),(R Z7652 u104 104),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 Z2976 121),(R Z4084 u36 36)⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),Z6706,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2404,Z7754,Z2404,Z2404⟩,Z3251,(R Z4556 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4576 u36 36) u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1330 u10 10),Z6770,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2416,Z7759,Z2416,Z2416⟩,Z3262⟩,⟨⟨(R u74 Z497 74),(R (R Z4885 u8 8) u56 56),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1558 27),Z6881,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2618,Z3472⟩,⟨⟨(R u7 Z726 7),(R Z5848 u56 56),(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R (R Z1865 u104 104) u108 108),Z7433,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2824,Z3756⟩,⟨⟨(R Z985 u81 81),Z6458,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u44 Z2172 44),(R Z7661 u104 104),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2981 121),Z4112⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4659 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1390 91),Z6790,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2444,Z7787,Z2444,Z2444⟩,Z3294⟩,⟨⟨(R u91 Z548 91),Z5106,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1596 91),Z7338,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2662,Z3572⟩,⟨⟨(R Z774 u71 71),(R Z6000 u104 104),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u101 Z1898 101),Z7451,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2855,Z3817⟩,⟨⟨Z1034,(R (R Z6504 u94 94) u104 104),Z1034,Z1034⟩,⟨(R u44 Z2236 44),Z7686,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R Z3103 u108 108),Z4272⟩⟩,⟨⟨⟨Z186,(R Z4738 u8 8),Z186,Z186⟩,⟨(R u91 Z1423 91),(R Z6834 u94 94),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7814 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3311⟩,⟨⟨(R Z616 u108 108),(R Z5436 u86 86),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1655 u94 94),Z7357,(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2691,Z3620⟩,⟨⟨Z805,Z6256,Z805,Z805⟩,⟨(R u37 (R u7 Z1971 7) 37),Z7476,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,(R u121 Z2930 121),Z3868⟩,⟨⟨(R u85 Z1189 85),Z6560,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z2317 101),(R (R Z7707 u94 94) u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3160,Z4412⟩⟩,⟨⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R Z4811 u8 8) u86 86),(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨Z1504,Z6855,Z1504,Z1504⟩,⟨(R u82 Z2574 82),Z7849,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3384⟩,⟨⟨Z674,(R Z5598 u36 36),Z674,Z674⟩,⟨(R Z1760 u66 66),Z7385,(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2753,Z3670⟩,⟨⟨Z825,Z6326,Z825,Z825⟩,⟨(R u121 Z2096 121),(R Z7638 u94 94),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2948 57),(R (R Z4012 u8 8) u36 36)⟩,⟨⟨Z1244,(R Z6624 u104 104),Z1244,Z1244⟩,⟨Z2378,(R Z7733 u104 104),Z2378,Z2378⟩,Z3198,(R Z4516 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4592,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 (R u74 Z1353 74) 82),Z6775,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨Z2430,Z7765,Z2430,Z2430⟩,Z3267⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4910,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u27 Z1565 27),Z7298,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2630,Z3512⟩,⟨⟨(R u7 Z733 7),Z5968,(R u7 Z733 7),(R u7 Z733 7)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z7438 u94 94),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R Z2831 u56 56),Z3776⟩,⟨⟨(R Z1011 u18 18),(R Z6464 u104 104),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R Z2217 u108 108),(R Z7665 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 (R u27 Z3014 27) 57),Z4164⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4672,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u27 Z1395 27),Z6819,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2449,Z7792,Z2449,Z2449⟩,Z3299⟩,⟨⟨(R u91 Z557 91),(R Z5150 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1618,Z7342,Z1618,Z1618⟩,Z2675,Z3589⟩,⟨⟨Z778,Z6009,Z778,Z778⟩,⟨(R u101 Z1936 101),Z7457,(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2887,Z3830⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),(R Z6522 u94 94),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z7692 u94 94),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u57 Z3112 57),Z4304⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4761 u8 8),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u91 Z1427 91),Z6839,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2490 57),Z7833,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3316⟩,⟨⟨(R Z640 u5 5),(R (R Z5466 u36 36) u86 86),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7361,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u37 Z2703 37),Z3637⟩,⟨⟨Z811,Z6282,Z811,Z811⟩,⟨(R u101 Z1995 101),Z7480,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2934 121),Z3881⟩,⟨⟨Z1203,Z6577,Z1203,Z1203⟩,⟨Z2341,(R (R Z7711 u94 94) u104 104),Z2341,Z2341⟩,Z3173,Z4436⟩⟩,⟨⟨⟨(R (R Z404 u71 71) u104 104),(R Z4830 u8 8),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1510,(R Z6860 u104 104),Z1510,Z1510⟩,(R u82 Z2582 82),Z3390⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z5656,(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨(R Z1787 u36 36),Z7392,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2771,Z3692⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u86 86),Z6331,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u86 86),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u86 86)⟩,⟨Z2117,(R Z7644 u104 104),Z2117,Z2117⟩,(R u57 Z2953 57),(R (R Z4035 u8 8) u56 56)⟩,⟨⟨(R Z1248 u86 86),Z6657,(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨Z2382,Z7739,Z2382,Z2382⟩,(R Z3209 u94 94),Z4532⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4616,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1380 91),Z6781,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2436 44),(R Z7773 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3274⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5010,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u27 Z1572 27),Z7303,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2642,Z3545⟩,⟨⟨Z753,Z5989,Z753,Z753⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z7442 u94 94),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2840,Z3789⟩,⟨⟨(R u82 Z1018 82),Z6480,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z2222,Z7675,Z2222,Z2222⟩,(R u121 (R u91 Z3040 91) 121),Z4212⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4700,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z1399 27),Z6824,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2453 44),(R Z7805 u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3303⟩,⟨⟨(R u44 Z574 44),(R Z5220 u86 86),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1626,(R Z7348 u94 94),Z1626,Z1626⟩,Z2680,Z3596⟩,⟨⟨Z789,Z6233,Z789,Z789⟩,⟨(R u101 (R u70 Z1941 70) 101),(R Z7462 u104 104),(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,Z2894,Z3854⟩,⟨⟨(R u7 Z1154 7),(R Z6528 u94 94),(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u37 Z2285 37),(R (R Z7697 u94 94) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3136 121),(R Z4344 u86 86)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z294 u66 66) u69 69) 70) u86 86),(R Z4772 u8 8),(R (R u70 (R (R Z294 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z294 u66 66) u69 69) 70) u86 86)⟩,⟨Z1447,Z6845,Z1447,Z1447⟩,⟨(R Z2537 u81 81),Z7837,(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3339⟩,⟨⟨Z654,(R (R Z5490 u56 56) u86 86),Z654,Z654⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7369,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u101 Z2732 101),Z3644⟩,⟨⟨Z816,(R Z6306 u94 94),Z816,Z816⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7484,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2938 121),Z3891⟩,⟨⟨(R (R Z1225 u8 8) u56 56),(R Z6607 u104 104),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2353 u38 38),(R Z7724 u94 94),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3179,Z4464⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4837 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1516,Z6870,Z1516,Z1516⟩,(R u82 Z2586 82),Z3449⟩,⟨⟨(R u74 (R u70 Z702 70) 74),(R Z5734 u56 56),(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,⟨Z1813,Z7424,Z1813,Z1813⟩,(R (R Z2779 u38 38) u56 56),Z3742⟩,⟨⟨Z936,Z6336,Z936,Z936⟩,⟨(R u74 Z2150 74),Z7649,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 Z2973 121),(R Z4048 u8 8)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z6665,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2398,(R Z7745 u104 104),Z2398,Z2398⟩,Z3233,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4644,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z1385 91),(R Z6785 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2440 44),Z7783,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3283⟩,⟨⟨(R u27 Z531 27),(R Z5069 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1586 91),Z7333,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2647,Z3563⟩,⟨⟨Z766,Z5995,Z766,Z766⟩,⟨(R u101 Z1892 101),Z7447,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2850,Z3811⟩,⟨⟨(R u82 Z1028 82),Z6487,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u44 Z2229 44),Z7679,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R Z3099 u108 108),Z4228⟩⟩,⟨⟨⟨Z174,(R Z4720 u56 56),Z174,Z174⟩,⟨(R u27 Z1403 27),(R Z6829 u94 94),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2465,(R Z7809 u104 104),Z2465,Z2465⟩,Z3307⟩,⟨⟨(R u74 Z593 74),(R (R Z5273 u36 36) u56 56),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1640,(R Z7352 u94 94),Z1640,Z1640⟩,Z2686,Z3614⟩,⟨⟨(R Z799 u8 8),Z6246,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 Z1961 37),(R Z7466 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z2908 u104 104),Z3861⟩,⟨⟨(R u85 Z1175 85),Z6552,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z2310 101),(R Z7702 u94 94),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3149 121),(R Z4384 u36 36)⟩⟩,⟨⟨⟨(R u7 Z320 7),(R (R Z4802 u8 8) u86 86),(R u7 Z320 7),(R u7 Z320 7)⟩,⟨(R u85 Z1493 85),Z6850,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2558,Z7841,Z2558,Z2558⟩,Z3353⟩,⟨⟨(R Z668 u69 69),(R (R Z5505 u56 56) u86 86),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z7374 u104 104),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u101 Z2740 101),Z3661⟩,⟨⟨Z820,Z6316,Z820,Z820⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z7633 u94 94),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2943 121),(R Z3996 u8 8)⟩,⟨⟨Z1234,(R Z6618 u104 104),Z1234,Z1234⟩,⟨Z2368,(R Z7729 u94 94),Z2368,Z2368⟩,Z3187,Z4488⟩⟩,⟨⟨⟨(R u74 Z488 74),(R (R Z4861 u8 8) u36 36),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1524,Z6874,Z1524,Z1524⟩,Z2595,Z3465⟩,⟨⟨(R u74 Z710 74),(R Z5798 u56 56),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1847,Z7429,Z1847,Z1847⟩,(R Z2804 u86 86),Z3747⟩,⟨⟨(R u91 Z967 91),Z6344,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u74 Z2162 74),Z7654,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z2977 121),Z4088⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),Z6764,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2406,Z7755,Z2406,Z2406⟩,Z3257,(R Z4560 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23695 ok23695)
